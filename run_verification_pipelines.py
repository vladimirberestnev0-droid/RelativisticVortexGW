import json
import math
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
    scripts = [
        root / "bns_postmerger_sim" / "verify_layer1_layer2.py",
        root / "gw_coherent_pipeline" / "verify_layer3_et_stacking.py",
    ]
    gwosc_cache = Path(r"C:\Users\WB\Desktop\NavierStokesMathlib\simulations\cache")
    if gwosc_cache.exists():
        scripts.append(root / "gw_coherent_pipeline" / "analyze_gwosc_hdf5_cache.py")

    for script in scripts:
        print(f">>> Running {script.relative_to(root)}")
        res = subprocess.run([sys.executable, str(script)], check=True)
        assert res.returncode == 0

    results_dir = root / "results"
    json_files = sorted(results_dir.glob("*.json"))
    for jf in json_files:
        data = json.loads(jf.read_text(encoding="utf-8"))
        check_finite(data, jf.name)
    print(f"[PASS] Verified {len(json_files)} JSON reports with 0 NaN / 0 Inf.")

if __name__ == "__main__":
    main()