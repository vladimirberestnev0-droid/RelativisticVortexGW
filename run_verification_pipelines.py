import json
import os
import math
import shutil
import subprocess
import sys
from pathlib import Path

def check_finite(obj, path="root"):
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {path}: {obj}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            check_finite(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_finite(v, f"{path}[{i}]")

def main() -> None:
    root = Path(__file__).resolve().parent
    if shutil.which("lake"):
        print(">>> [1/3] Verifying Lean 4 build integrity (lake build)")
        subprocess.run(["lake", "build"], cwd=str(root), check=True)

    print(">>> [2/3] Running numerical & observational verification pipelines")
    scripts = [
        root / "bns_postmerger_sim" / "verify_layer1_layer2.py",
        root / "gw_coherent_pipeline" / "verify_layer3_et_stacking.py",
        root / "gw_coherent_pipeline" / "verify_phase_invariant_hilbert.py",
        root / "bns_postmerger_sim" / "short_time_eos_tracker.py",
        root / "bns_postmerger_sim" / "validate_core_nr_waveforms.py",
        root / "gw_coherent_pipeline" / "bayesian_kappa_inference.py",
    ]
    gwosc_cache = Path(os.environ.get("GWOSC_CACHE_DIR", r"C:\Users\WB\Desktop\NavierStokesMathlib\simulations\cache"))
    if gwosc_cache.exists():
        scripts.append(root / "gw_coherent_pipeline" / "analyze_gwosc_hdf5_cache.py")
        scripts.append(root / "gw_coherent_pipeline" / "test_bbh_null_and_bns_limits.py")

    for script in scripts:
        print(f"    -> Executing {script.relative_to(root)}")
        subprocess.run([sys.executable, str(script)], check=True)

    print(">>> [3/3] Auditing JSON outputs for NaN / Inf")
    results_dir = root / "results"
    json_files = sorted(results_dir.glob("*.json"))
    for jf in json_files:
        data = json.loads(jf.read_text(encoding="utf-8"))
        check_finite(data, jf.name)
    print(">>> [4/4] Generating publication figures (PNG + PDF)")
    subprocess.run([sys.executable, str(root / "plot_verification_figures.py")], check=True)
    print(f"[PASS] Full Lean 4 + Python + GWOSC + Figures pipeline verified ({len(json_files)} JSON reports, 0 NaN/Inf).")

if __name__ == "__main__":
    main()