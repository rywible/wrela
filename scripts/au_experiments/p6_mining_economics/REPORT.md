# AU-P6 (`EXP-6`): When Does Production Mining Pay?

- **Protocol SHA-256:** `6036b6ce5df476313ea49e37e5fca721910eb2438c5164ff971e62c633100f91`
- **Core Kernel ID (unchanged):** `b2a485f887539a191dfe739a8f58e0c9b97cf667fc56e08744750fdf20fb0a0a`
- **Host:** `ip-172-31-3-39 (m7i.8xlarge)` (32 vCPUs, 123.8 GiB RAM)
- **Matrix Size:** `4` portfolio arms × `3` regimes × `2` profile sources × `5` matched seeds = **120** live compiled runs
- **Equal Aggregate Spend Ceiling (all 4 arms):** `12,000,000 cpu_micros` (`12.0 CPU-s`) | Protected Exploration Reserve: `1500 bps` (`15%`)
- **Qualification Verdict:** `QUALIFIED_LIVE_SOAK_CONTROLS_READY` | `forecasts_counted_as_realized=False` | `live_mining_recommended=True` | `fallback_mode=live_reserved_mining_eligible_for_y2_soak`
- **Dashboard Fragment `payload_sha256`:** `a53b5a66bc60b36778e677ff2750349c85f2214252b73dc66312bb9eee8ec5c1`
- **Y2 Soak Controls `controls_sha256`:** `dd835ceebcef955cfcc6cd1ad0e236d683c184bf880136e975addb577f54ddd9`

## 1. Pre-Registered Exact Integer Price Units & Policy Envelope

- **Compute Unit:** `cpu_micros` (`1 CPU-s = 1,000,000 cpu_micros`; ZERO IEEE-754 floats in accounting/payback/control)
- **Energy Unit:** `energy_millijoules` (`15,000 mJ / CPU-s`)
- **Money Unit:** `money_microcents` (`1 dollar cent = 1,000,000 microcents`; explicit conversion `450 microcents/CPU-s`, `5 microcents/J`)
- **Allocated Service Capacity Resolution:** `5%` of `8,000` allocated service millicores = `400,000 us / 1,000,000 us` (`allocated_capacity_resolution_exact=True`)
- **Unsupported Host Fail-Closed Check:** `unsupported_host_fails_closed_to_offline=True` (serving continues with mining OFF)

## 2. Live Sandboxed RV64IM & Wasm Cost + Contention Anchor

- **RV64IM (`bwrap+seccomp-bpf+qemu-riscv64`):** guest `get_key` mean=`81 us` (p50=`30 us`, p99=`290 us`); durable `put_key` p50=`3287 us`, p99=`4301 us`
- **Wasm (`bwrap+seccomp-bpf+wasmtime`):** guest `get_key` mean=`43 us` (p50=`37 us`, p99=`261 us`); durable `put_key` p50=`3328 us`, p99=`4127 us`
- **Live Canonical Transition Blackout:** RV64→Wasm=`40782 us`, Wasm→RV64=`35318 us`
- **Live Foreground Contention:** baseline p99=`261 us`, contended p99=`55 us` (limit=`4000 us`), delta=`0 us`

## 3. Authorized Local `ProfileObserver` Summaries (Real Sidecar Frames)

| Regime | Pre Rev → Post Rev | Samples (Pre/Post) | TV Drift (ppm) | Drift Detected | Invalidates Ranking | Invalidates Proofs | Handoff Split | Canary Clean |
|---|---|---|---:|---|---|---|---|---|
| `short_lived_workload` | `1 → 2` | `50 / 60` | `916,666` | `True` | `True` | `False` | `True` | `True` |
| `recurring_demand` | `1 → 2` | `60 / 60` | `33,333` | `False` | `False` | `False` | `True` | `True` |
| `regime_reversal` | `1 → 2` | `60 / 60` | `700,000` | `True` | `True` | `False` | `True` | `True` |

## 4. Portfolio × Regime Economics Matrix (Forecast vs. Realized, Equal Aggregate Spend = `12,000,000 cpu_micros`)

Every cell reports mean per-seed exact integer `cpu_micros` over 5 matched seeds, with `[min, p50, max]` uncertainty bounds. `forecasts_counted_as_realized` is `false` everywhere.

| Profile Source | Regime | Portfolio Arm | Spent (us) | Idle Returned (us) | Forecast Net (us) | Realized Savings (us) | Realized Cost (us) | **Realized Net (us)** | Net `[min, p50, max]` (us) | Stop-Investing | Rejected Switches |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `authorized_local_profile_summary` | `recurring_demand` | `adaptive_portfolio` | `8,644,750` | `2,580,500` | `304,384,500` | `107,016,652` | `8,644,750` | **`98,371,902`** | `[85,849,156, 97,204,152, 112,077,488]` | `0` | `0` |
| `authorized_local_profile_summary` | `recurring_demand` | `fixed_execution_only` | `9,117,000` | `660,000` | `345,626,400` | `89,583,318` | `9,117,000` | **`80,466,318`** | `[61,904,978, 81,224,992, 101,071,652]` | `0` | `0` |
| `authorized_local_profile_summary` | `recurring_demand` | `knowledge_only` | `1,644,000` | `10,260,000` | `21,240,480` | `528,000` | `1,644,000` | **`-1,116,000`** | `[-1,200,000, -1,140,000, -1,020,000]` | `0` | `0` |
| `authorized_local_profile_summary` | `recurring_demand` | `meta_search` | `1,159,500` | `10,800,000` | `9,849,300` | `0` | `1,159,500` | **`-1,159,500`** | `[-1,177,500, -1,155,000, -1,132,500]` | `0` | `0` |
| `authorized_local_profile_summary` | `regime_reversal` | `adaptive_portfolio` | `7,997,750` | `3,340,000` | `170,556,745` | `62,498,823` | `7,997,750` | **`54,501,073`** | `[37,136,323, 57,572,573, 64,407,573]` | `0` | `5` |
| `authorized_local_profile_summary` | `regime_reversal` | `fixed_execution_only` | `7,041,000` | `3,420,000` | `174,252,091` | `46,551,625` | `7,041,000` | **`39,510,625`** | `[10,348,658, 45,823,823, 54,218,000]` | `0` | `5` |
| `authorized_local_profile_summary` | `regime_reversal` | `knowledge_only` | `1,644,000` | `10,260,000` | `14,711,721` | `528,000` | `1,644,000` | **`-1,116,000`** | `[-1,200,000, -1,140,000, -1,020,000]` | `0` | `5` |
| `authorized_local_profile_summary` | `regime_reversal` | `meta_search` | `1,146,000` | `10,800,000` | `6,565,205` | `0` | `1,146,000` | **`-1,146,000`** | `[-1,177,500, -1,155,000, -1,110,000]` | `0` | `5` |
| `authorized_local_profile_summary` | `short_lived_workload` | `adaptive_portfolio` | `913,000` | `11,030,000` | `801,200` | `9,600` | `913,000` | **`-903,400`** | `[-958,000, -958,000, -685,000]` | `25` | `0` |
| `authorized_local_profile_summary` | `short_lived_workload` | `fixed_execution_only` | `970,000` | `11,030,000` | `801,200` | `12,000` | `970,000` | **`-958,000`** | `[-958,000, -958,000, -958,000]` | `25` | `0` |
| `authorized_local_profile_summary` | `short_lived_workload` | `knowledge_only` | `0` | `12,000,000` | `0` | `0` | `0` | **`0`** | `[0, 0, 0]` | `30` | `0` |
| `authorized_local_profile_summary` | `short_lived_workload` | `meta_search` | `0` | `12,000,000` | `0` | `0` | `0` | **`0`** | `[0, 0, 0]` | `30` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `adaptive_portfolio` | `8,832,000` | `2,164,500` | `284,384,100` | `101,060,000` | `8,832,000` | **`92,228,000`** | `[68,626,250, 104,077,500, 111,927,500]` | `0` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `fixed_execution_only` | `9,288,000` | `660,000` | `319,334,688` | `98,960,000` | `9,288,000` | **`89,672,000`** | `[76,540,000, 96,025,000, 98,485,000]` | `0` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `knowledge_only` | `1,668,000` | `10,260,000` | `21,351,840` | `576,000` | `1,668,000` | **`-1,092,000`** | `[-1,200,000, -1,080,000, -1,020,000]` | `0` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `meta_search` | `1,141,500` | `10,800,000` | `9,739,500` | `0` | `1,141,500` | **`-1,141,500`** | `[-1,200,000, -1,132,500, -1,110,000]` | `0` | `0` |
| `offline_synthetic_replay` | `regime_reversal` | `adaptive_portfolio` | `7,854,500` | `3,385,000` | `169,975,941` | `61,973,320` | `7,854,500` | **`54,118,820`** | `[24,952,066, 62,954,573, 74,382,073]` | `0` | `5` |
| `offline_synthetic_replay` | `regime_reversal` | `fixed_execution_only` | `6,927,000` | `3,420,000` | `173,438,635` | `53,179,994` | `6,927,000` | **`46,252,994`** | `[27,015,000, 45,796,658, 67,093,329]` | `0` | `5` |
| `offline_synthetic_replay` | `regime_reversal` | `knowledge_only` | `1,656,000` | `10,260,000` | `15,820,026` | `552,000` | `1,656,000` | **`-1,104,000`** | `[-1,200,000, -1,080,000, -1,020,000]` | `0` | `5` |
| `offline_synthetic_replay` | `regime_reversal` | `meta_search` | `1,155,000` | `10,800,000` | `7,146,068` | `0` | `1,155,000` | **`-1,155,000`** | `[-1,177,500, -1,155,000, -1,132,500]` | `0` | `5` |
| `offline_synthetic_replay` | `short_lived_workload` | `adaptive_portfolio` | `799,000` | `11,030,000` | `700,400` | `4,800` | `799,000` | **`-794,200`** | `[-958,000, -685,000, -685,000]` | `25` | `0` |
| `offline_synthetic_replay` | `short_lived_workload` | `fixed_execution_only` | `913,000` | `11,030,000` | `700,400` | `9,600` | `913,000` | **`-903,400`** | `[-958,000, -958,000, -685,000]` | `25` | `0` |
| `offline_synthetic_replay` | `short_lived_workload` | `knowledge_only` | `0` | `12,000,000` | `0` | `0` | `0` | **`0`** | `[0, 0, 0]` | `30` | `0` |
| `offline_synthetic_replay` | `short_lived_workload` | `meta_search` | `0` | `12,000,000` | `0` | `0` | `0` | **`0`** | `[0, 0, 0]` | `30` | `0` |

## 5. Full 6-Category Realized Cost Accounting & Multi-Axis Reporting (5-Seed Totals, `authorized_local_profile_summary`)

| Regime | Portfolio Arm | Search (us) | Measure (us) | Failed Jobs (us) | Verify (us) | Transition (us) | Contention (us) | Energy Net (mJ) | Money Net (microcents) | Attribution (Exec/Lemma/Miner) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `recurring_demand` | `adaptive_portfolio` | `11,010,000` | `4,090,000` | `12,058,750` | `12,045,000` | `1,680,000` | `2,340,000` | `7,377,893` | `258,227` | `419,987,445 / 97,520,813 / 17,574,985` |
| `recurring_demand` | `fixed_execution_only` | `6,100,000` | `2,050,000` | `25,465,000` | `9,450,000` | `1,260,000` | `1,260,000` | `6,034,974` | `211,225` | `447,916,592 / 0 / 0` |
| `recurring_demand` | `knowledge_only` | `2,420,000` | `880,000` | `1,840,000` | `2,640,000` | `0` | `440,000` | `-83,700` | `-2,930` | `0 / 0 / 0` |
| `recurring_demand` | `meta_search` | `1,995,000` | `840,000` | `1,597,500` | `945,000` | `0` | `420,000` | `-86,963` | `-3,044` | `0 / 0 / 0` |
| `regime_reversal` | `adaptive_portfolio` | `10,850,000` | `4,250,000` | `9,626,250` | `11,242,500` | `1,620,000` | `2,400,000` | `4,087,581` | `143,066` | `198,206,465 / 78,123,525 / 36,164,115` |
| `regime_reversal` | `fixed_execution_only` | `5,400,000` | `1,800,000` | `17,745,000` | `8,100,000` | `1,080,000` | `1,080,000` | `2,963,297` | `103,716` | `232,758,127 / 0 / 0` |
| `regime_reversal` | `knowledge_only` | `2,420,000` | `880,000` | `1,840,000` | `2,640,000` | `0` | `440,000` | `-83,700` | `-2,930` | `0 / 0 / 0` |
| `regime_reversal` | `meta_search` | `1,710,000` | `720,000` | `2,130,000` | `810,000` | `0` | `360,000` | `-85,950` | `-3,009` | `0 / 0 / 0` |
| `short_lived_workload` | `adaptive_portfolio` | `1,200,000` | `400,000` | `685,000` | `1,800,000` | `240,000` | `240,000` | `-67,755` | `-2,372` | `48,000 / 0 / 0` |
| `short_lived_workload` | `fixed_execution_only` | `1,500,000` | `500,000` | `0` | `2,250,000` | `300,000` | `300,000` | `-71,850` | `-2,516` | `60,000 / 0 / 0` |
| `short_lived_workload` | `knowledge_only` | `0` | `0` | `0` | `0` | `0` | `0` | `0` | `0` | `0 / 0 / 0` |
| `short_lived_workload` | `meta_search` | `0` | `0` | `0` | `0` | `0` | `0` | `0` | `0` | `0 / 0 / 0` |

## 6. Anti-Gaming Gates: Net-Negative Switch Rejection, Explicit `stop_investing`, and Foreground Isolation

- **Superficially Faster Net-Negative Switch Rejected:** incumbent=`50 us/op` → candidate=`40 us/op` (`20%` faster per call), gross remaining savings=`400,000 us` vs. verification+transition+contention=`570,000 us` → net=`-170,000 us` → **`switch_accepted=False`** (`net_negative_after_verification_and_transition_costs`).
- **Post-Reversal Stale Switch Rejections (`regime_reversal`):** `40` stale op-A switches explicitly rejected across matched runs.
- **Explicit `stop_investing` Decisions Recorded:** `220` in `short_lived_workload` (`220` total), returning `100%` of effective round budget to idle when zero positive-EV work remains.
- **Foreground `HealthController` Isolation:** `1` transition across `6` noisy p99 crossings (`zero_flapping_verified=True`), `stale_health_auto_paused=True`, `rogue_emergency_clear_rejected=True`.

## 7. Control Parameters Exported for `AU-Y2` 24-Hour Live Soak

Exported to [`y2_soak_controls_p6.json`](y2_soak_controls_p6.json) (`controls_sha256=dd835ceebcef955cfcc6cd1ad0e236d683c184bf880136e975addb577f54ddd9`).
- **Recommended Portfolio:** `adaptive_portfolio` (`15%` protected exploration reserve, `10%` meta-search cap, diminishing-return backoff)
- **Fallback Policy:** `keep_offline_mining_if_isolation_or_payback_fails=True` (current verdict: `live_reserved_mining_eligible_for_y2_soak`)
