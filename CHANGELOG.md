# Changelog

## 2026-12-29T14:40:00Z

- Initial release of `oeis-a389713-lean`.
- Added `OEISA389713.lean` (`160` lines, `6,445` bytes, SHA256 `a9acd7cb080f35cdd42e2351ea059750335f551f4849d0c89a9a5c89150dbadf`): standalone zero-import Lean `4.37.1` proof of exact growth bounds, gap parity, and kernel-verified 15-term prefix for OEIS A389713 (`formal-conjectures#12848`).
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all `8/8` exported theorems strictly within `[propext, Classical.choice, Quot.sound]` (`a389713_prefix_15_ok` uses `[propext, Classical.choice]`).
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
