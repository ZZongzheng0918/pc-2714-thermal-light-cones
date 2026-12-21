"""Assemble the PC-2714 research lemmas using the authorized local task."""
from pathlib import Path
import argparse
import hashlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TASK_SHA = "648ca906d5827e18c3e72d6155a44cadff7ac74dd4be2ed668b7effaaf214e88"
PARTS = ("Propagation.lean", "Ballistic.lean.inc", "Spin.lean.inc",
         "Upper.lean.inc", "Commuting.lean.inc", "Dressing.lean.inc",
         "Layers.lean.inc", "Nearest.lean.inc", "Hub.lean.inc",
         "Gaussian.lean.inc",
         "Probe.lean.inc",
         "Fiber.lean.inc",
         "CutCost.lean.inc",
         "Buffers.lean.inc",
         "Mesh.lean.inc",
         "Power.lean.inc",
         "EdgeLocal.lean.inc",
         "Average.lean.inc",
         "Path.lean.inc",
         "Reduction.lean.inc", "FlowBounds.lean.inc", "Affine.lean.inc",
         "Dyson.lean.inc",
         "Duhamel.lean.inc",
         "HeatFilter.lean.inc",
         "HeatEntries.lean.inc",
         "Transport.lean.inc",
         "Laplace.lean.inc",
         "HalfPole.lean.inc",
         "Packets.lean.inc",
         "Kernel.lean.inc",
         "Gibbs.lean.inc",
         "Step.lean.inc",
         "TimeAverage.lean.inc",
         "Drift.lean.inc",
         "Current.lean.inc",
         "Strip.lean.inc", "FluxTree.lean.inc", "Window.lean.inc",
         "Orbit.lean.inc",
         "Net.lean.inc",
         "Extrapolate.lean.inc",
         "Annihilator.lean.inc",
         "Cosine.lean.inc",
         "Balance.lean.inc",
         "Tails.lean.inc", "TailBound.lean.inc", "Grid.lean.inc", "Cover.lean.inc",
         "Detrend.lean.inc",
         "Nodes.lean.inc", "Band.lean.inc", "Phase.lean.inc",
         "Tangent.lean.inc", "Channels.lean.inc", "Dephase.lean.inc",
         "Remainder.lean.inc", "Switches.lean.inc",
         "Gates.lean.inc", "Corner.lean.inc", "Relay.lean.inc",
         "Scale.lean.inc", "Pairing.lean.inc",
         "Order.lean.inc", "Velocity.lean.inc",
         "Entropy.lean.inc", "Corridor.lean.inc", "Resonance.lean.inc", "Protected.lean.inc",
         "Excursion.lean.inc", "Ramp.lean.inc",
         "CellMass.lean.inc", "BandWidth.lean.inc",
         "Slab.lean.inc", "Reservoir.lean.inc",
         "Ordered20.lean.inc", "Parity20.lean.inc", "Energy21.lean.inc", "Ladder21.lean.inc", "Detector22.lean.inc", "Return23.lean.inc", "Echo23.lean.inc", "History24.lean.inc", "Detection25.lean.inc", "Work26.lean.inc", "Shell27.lean.inc", "Flow28.lean.inc", "Filter29.lean.inc", "Clip30.lean.inc", "Delay31.lean.inc", "Sender32.lean.inc", "Windows33.lean.inc", "Swap34.lean.inc", "Buffer35.lean.inc", "Cascade36.lean.inc", "Selection37.lean.inc", "Current38.lean.inc", "Packet39.lean.inc", "Drift40.lean.inc", "Receiver41.lean.inc", "Resonance42.lean.inc", "Overlap43.lean.inc", "Return44.lean.inc")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def assemble(challenge):
    raw = challenge.read_bytes()
    if hashlib.sha256(raw).hexdigest() != TASK_SHA:
        raise ValueError("Unrecognized task revision. Check the SHA-256 of Challenge.lean.")
    task = raw.decode("utf-8")
    defs = task[task.index("open scoped"):task.index(
        "open PC002714 in\ntheorem linear_thermal_frobenius_light_cone")]
    parts = []
    names = []
    for part in PARTS:
        text = (ROOT / "src" / part).read_text(encoding="utf-8")
        if part == PARTS[0]:
            assert text.startswith("import Mathlib\n")
            text = text[len("import Mathlib\n"):]
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", text):
            raise ValueError("Unexpected proof escape in " + part)
        # All declarations here are named and occur at the start of a line.
        ns = []
        for line in text.splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
                ns.pop()
            else:
                m = re.match(r"^(?:@\[[^]]+\] )?theorem (\S+)", line)
                if m:
                    names.append(".".join(ns + [m[1]]))
        if ns:
            raise ValueError("Unclosed namespace in " + part)
        parts.append(text.strip())
    if not names or len(names) != len(set(names)):
        raise ValueError("Missing or duplicate declarations")
    audit = "\n".join("#print axioms " + name for name in names)
    return "import Mathlib\n\n" + defs + "\n\n".join(parts) + "\n\n" + audit + "\n", names


def audit_log(log, names):
    if any(word in log for word in ("sorryAx", "error:", "error(", "warning:")):
        raise ValueError("Unexpected diagnostics")
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    seen = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
    for decl, deps in entries:
        extra = {x.strip() for x in deps.split(",")} - STANDARD
        if extra:
            raise ValueError((decl, extra))
        seen.add(decl)
    if set(names) != seen:
        raise ValueError("Mismatched theorem list " + str(set(names) ^ seen))
    print("Axioms checked for", len(seen), "theorems")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("challenge", type=Path)
    p.add_argument("--check", action="store_true", help="Run Lean with Mathlib on LEAN_PATH")
    p.add_argument("--record", action="store_true", help="Compare input and names with recorded run")
    args = p.parse_args()
    src, names = assemble(args.challenge)
    target = ROOT / "tmp" / "ShellMotion.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    data = src.encode("utf-8")
    target.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    print("Generated locally", target.name, len(data), "bytes", digest, len(names), "theorems", flush=True)
    if args.record:
        record = (ROOT / "records" / "lean.txt").read_text(encoding="utf-8")
        if digest + "  ShellMotion.lean" not in record:
            raise ValueError("Different assembled input")
        audit_log(record, names)
    if args.check:
        result = subprocess.run(["lean", "-j4", target.name], cwd=target.parent,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout.decode("utf-8")
        sys.stdout.write(log)
        result.check_returncode()
        audit_log(log, names)


if __name__ == "__main__":
    main()
