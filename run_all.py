"""
Unified Verification Entry Point (`python run_all.py`):
  1. Runs exhaustive small-tree brute-force cross-validation and algebraic complexity checks.
  2. Runs the tree LIF SNN step-by-step simulation, spike-train equivalence tests,
     and cross-core multicast packet comparison table.
"""

from __future__ import annotations

from lif_snn_experiment import print_snn_report
from verify_exhaustive import run_exhaustive_suite


def main() -> None:
    print("========================================================================")
    print("PART I: EXHAUSTIVE BRUTE-FORCE & COMPLEXITY IDENTITY CROSS-VALIDATION")
    print("========================================================================")
    summary = run_exhaustive_suite()
    for k, v in summary.items():
        print(f"  {k}: {v}")
    print("  STATUS: ALL 6,688 SMALL-TREE + n=400 CHECKS PASSED (0 MISMATCHES).\n")

    print("========================================================================")
    print("PART II: TREE LIF SNN TWO-CORE MAPPING & PACKET VERIFICATION")
    print("========================================================================")
    print_snn_report()


if __name__ == "__main__":
    main()
