# AU-P6 (`EXP-6`): When Does Production Mining Pay?

- **Protocol SHA-256:** `f6f3a079ae1409a82dbb25699f463b7bdd85899c7f50b1247e7a628acb6d2357`
- **Core Kernel ID (unchanged):** `b2a485f887539a191dfe739a8f58e0c9b97cf667fc56e08744750fdf20fb0a0a`
- **Host:** `ip-172-31-3-39 (m7i.8xlarge)` (32 vCPUs, 123.8 GiB RAM)
- **Matrix Size:** `4` portfolio arms × `3` regimes × `2` profile sources × `5` matched seeds = **120** live compiled runs
- **Equal Aggregate Spend Ceiling (all 4 arms):** `12,000,000 cpu_micros` (`12.0 CPU-s`) | Protected Exploration Reserve: `1500 bps` (`15%`)
- **Qualification Verdict:** `QUALIFIED_LIVE_SOAK_CONTROLS_READY` | `forecasts_counted_as_realized=False` | `live_mining_recommended=True` | `fallback_mode=live_reserved_mining_eligible_for_y2_soak`
- **Dashboard Fragment `payload_sha256`:** `aa4dfc0781c0a60d6b31f139649432103c6781ebdb764efd47865f6d9ced3538`
- **Y2 Soak Controls `controls_sha256`:** `5ecd72b5b5016d8e3bfb266a41fa2330f6195a74e98f9a8b8cf587729dde8f75`

## 1. Pre-Registered Exact Integer Price Units & Policy Envelope

- **Compute Unit:** `cpu_micros` (`1 CPU-s = 1,000,000 cpu_micros`; ZERO IEEE-754 floats in accounting/payback/control)
- **Energy Unit:** `energy_millijoules` (`15,000 mJ / CPU-s`)
- **Money Unit:** `money_microcents` (`1 dollar cent = 1,000,000 microcents`; explicit conversion `450 microcents/CPU-s`, `5 microcents/J`)
- **Allocated Service Capacity Resolution:** `5%` of `8,000` allocated service millicores = `400,000 us / 1,000,000 us` (`allocated_capacity_resolution_exact=True`)
- **Unsupported Host Fail-Closed Check:** `unsupported_host_fails_closed_to_offline=True` (serving continues with mining OFF)

## 2. Live Sandboxed RV64IM & Wasm Cost + Contention Anchor

- **RV64IM (`bwrap+seccomp-bpf+qemu-riscv64`):** guest `get_key` p50=`19 us` (mean=`33 us`, p95=`67 us`, p99=`538 us`, warmup=`64`, measured=`128`); durable `put_key` p50=`3331 us`, p99=`4986 us`
- **Wasm (`bwrap+seccomp-bpf+wasmtime`):** guest `get_key` p50=`32 us` (mean=`33 us`, p95=`49 us`, p99=`60 us`, warmup=`64`, measured=`128`); durable `put_key` p50=`3449 us`, p99=`4785 us`
- **Live Canonical Transition Blackout:** RV64→Wasm=`39432 us`, Wasm→RV64=`35932 us`
- **Live Foreground Contention (`4` SHA-256 workers):** baseline p50=`32 us` / p99=`60 us`, contended p50=`27 us` / p99=`377 us` (limit=`4000 us`), p50 delta=`0 us`, p99 delta=`317 us`
- **Diminishing-Return Backoff (`adaptive_portfolio`, `recurring_demand`):** `total_backoff_skips=13` (`BackoffCooldown` on `rv64_deadend`)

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
| `authorized_local_profile_summary` | `recurring_demand` | `adaptive_portfolio` | `7,225,000` | `3,986,000` | `180,437,980` | `54,649,995` | `7,225,000` | **`47,424,995`** | `[27,431,331, 48,080,660, 58,892,329]` | `0` | `2` |
| `authorized_local_profile_summary` | `recurring_demand` | `fixed_execution_only` | `7,296,000` | `2,940,000` | `180,209,250` | `53,416,661` | `7,296,000` | **`46,120,661`** | `[32,356,664, 47,856,660, 59,343,329]` | `0` | `1` |
| `authorized_local_profile_summary` | `recurring_demand` | `knowledge_only` | `1,644,000` | `10,260,000` | `21,277,560` | `528,000` | `1,644,000` | **`-1,116,000`** | `[-1,260,000, -1,140,000, -1,020,000]` | `0` | `0` |
| `authorized_local_profile_summary` | `recurring_demand` | `meta_search` | `1,044,000` | `10,920,000` | `20,908,800` | `0` | `1,044,000` | **`-1,044,000`** | `[-1,080,000, -1,040,000, -1,020,000]` | `0` | `0` |
| `authorized_local_profile_summary` | `regime_reversal` | `adaptive_portfolio` | `6,876,800` | `4,748,000` | `112,101,137` | `36,190,161` | `6,876,800` | **`29,313,361`** | `[23,168,161, 30,844,161, 30,864,161]` | `0` | `5` |
| `authorized_local_profile_summary` | `regime_reversal` | `fixed_execution_only` | `5,970,000` | `5,130,000` | `91,317,181` | `35,101,595` | `5,970,000` | **`29,131,595`** | `[24,160,161, 30,259,331, 31,610,161]` | `0` | `5` |
| `authorized_local_profile_summary` | `regime_reversal` | `knowledge_only` | `1,704,000` | `10,260,000` | `14,852,147` | `648,000` | `1,704,000` | **`-1,056,000`** | `[-1,140,000, -1,020,000, -1,020,000]` | `0` | `5` |
| `authorized_local_profile_summary` | `regime_reversal` | `meta_search` | `1,056,000` | `10,920,000` | `14,612,410` | `0` | `1,056,000` | **`-1,056,000`** | `[-1,080,000, -1,060,000, -1,040,000]` | `0` | `5` |
| `authorized_local_profile_summary` | `short_lived_workload` | `adaptive_portfolio` | `1,436,000` | `10,310,000` | `1,663,040` | `6,200` | `1,436,000` | **`-1,429,800`** | `[-1,434,000, -1,434,000, -1,414,000]` | `25` | `0` |
| `authorized_local_profile_summary` | `short_lived_workload` | `fixed_execution_only` | `1,260,000` | `10,490,000` | `1,538,000` | `6,200` | `1,260,000` | **`-1,253,800`** | `[-1,254,000, -1,254,000, -1,253,000]` | `25` | `0` |
| `authorized_local_profile_summary` | `short_lived_workload` | `knowledge_only` | `290,000` | `11,710,000` | `29,800` | `0` | `290,000` | **`-290,000`** | `[-290,000, -290,000, -290,000]` | `25` | `0` |
| `authorized_local_profile_summary` | `short_lived_workload` | `meta_search` | `176,000` | `11,820,000` | `125,040` | `0` | `176,000` | **`-176,000`** | `[-180,000, -180,000, -160,000]` | `25` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `adaptive_portfolio` | `7,070,600` | `4,245,200` | `180,037,880` | `51,160,000` | `7,070,600` | **`44,089,400`** | `[36,069,000, 45,960,000, 52,897,000]` | `0` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `fixed_execution_only` | `7,310,000` | `2,940,000` | `166,605,312` | `49,360,000` | `7,310,000` | **`42,050,000`** | `[37,890,000, 39,090,000, 52,690,000]` | `0` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `knowledge_only` | `1,680,000` | `10,260,000` | `21,504,000` | `600,000` | `1,680,000` | **`-1,080,000`** | `[-1,140,000, -1,080,000, -1,020,000]` | `0` | `0` |
| `offline_synthetic_replay` | `recurring_demand` | `meta_search` | `1,036,000` | `10,920,000` | `20,699,880` | `0` | `1,036,000` | **`-1,036,000`** | `[-1,060,000, -1,040,000, -1,000,000]` | `0` | `0` |
| `offline_synthetic_replay` | `regime_reversal` | `adaptive_portfolio` | `6,772,800` | `4,631,600` | `109,893,376` | `35,526,661` | `6,772,800` | **`28,753,861`** | `[16,204,661, 30,098,661, 38,758,661]` | `0` | `5` |
| `offline_synthetic_replay` | `regime_reversal` | `fixed_execution_only` | `5,720,000` | `5,130,000` | `88,460,611` | `31,479,993` | `5,720,000` | **`25,759,993`** | `[16,796,662, 24,013,324, 39,796,661]` | `0` | `5` |
| `offline_synthetic_replay` | `regime_reversal` | `knowledge_only` | `1,716,000` | `10,260,000` | `15,936,360` | `672,000` | `1,716,000` | **`-1,044,000`** | `[-1,080,000, -1,020,000, -1,020,000]` | `0` | `5` |
| `offline_synthetic_replay` | `regime_reversal` | `meta_search` | `1,064,000` | `10,920,000` | `15,725,352` | `0` | `1,064,000` | **`-1,064,000`** | `[-1,080,000, -1,060,000, -1,040,000]` | `0` | `5` |
| `offline_synthetic_replay` | `short_lived_workload` | `adaptive_portfolio` | `1,432,000` | `10,310,000` | `1,562,240` | `6,000` | `1,432,000` | **`-1,426,000`** | `[-1,434,000, -1,434,000, -1,414,000]` | `25` | `0` |
| `offline_synthetic_replay` | `short_lived_workload` | `fixed_execution_only` | `1,260,000` | `10,490,000` | `1,437,200` | `6,000` | `1,260,000` | **`-1,254,000`** | `[-1,254,000, -1,254,000, -1,254,000]` | `25` | `0` |
| `offline_synthetic_replay` | `short_lived_workload` | `knowledge_only` | `266,000` | `11,710,000` | `29,800` | `0` | `266,000` | **`-266,000`** | `[-290,000, -290,000, -230,000]` | `25` | `0` |
| `offline_synthetic_replay` | `short_lived_workload` | `meta_search` | `172,000` | `11,820,000` | `125,040` | `0` | `172,000` | **`-172,000`** | `[-180,000, -180,000, -160,000]` | `25` | `0` |

## 5. Full 6-Category Realized Cost Accounting & Multi-Axis Reporting (5-Seed Totals, `authorized_local_profile_summary`)

| Regime | Portfolio Arm | Search (us) | Measure (us) | Failed Jobs (us) | Verify (us) | Transition (us) | Contention (us) | Energy Net (mJ) | Money Net (microcents) | Attribution (Exec/Lemma/Miner) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `recurring_demand` | `adaptive_portfolio` | `7,930,000` | `3,250,000` | `10,369,000` | `10,626,000` | `1,750,000` | `2,200,000` | `3,556,875` | `124,492` | `236,908,311 / 6,229,161 / 30,112,486` |
| `recurring_demand` | `fixed_execution_only` | `4,920,000` | `1,840,000` | `17,960,000` | `8,640,000` | `1,680,000` | `1,440,000` | `3,459,050` | `121,068` | `267,083,309 / 0 / 0` |
| `recurring_demand` | `knowledge_only` | `2,420,000` | `880,000` | `1,840,000` | `2,640,000` | `0` | `440,000` | `-83,700` | `-2,930` | `0 / 2,640,000 / 0` |
| `recurring_demand` | `meta_search` | `1,785,000` | `735,000` | `1,440,000` | `840,000` | `0` | `420,000` | `-78,300` | `-2,741` | `0 / 0 / 0` |
| `regime_reversal` | `adaptive_portfolio` | `9,719,000` | `4,085,000` | `4,546,000` | `11,324,000` | `2,030,000` | `2,680,000` | `2,198,503` | `76,949` | `130,410,480 / 28,437,695 / 22,102,615` |
| `regime_reversal` | `fixed_execution_only` | `5,670,000` | `2,160,000` | `8,790,000` | `9,720,000` | `1,890,000` | `1,620,000` | `2,184,870` | `76,472` | `175,507,976 / 0 / 0` |
| `regime_reversal` | `knowledge_only` | `2,970,000` | `1,080,000` | `690,000` | `3,240,000` | `0` | `540,000` | `-79,200` | `-2,772` | `0 / 3,240,000 / 0` |
| `regime_reversal` | `meta_search` | `2,040,000` | `840,000` | `960,000` | `960,000` | `0` | `480,000` | `-79,200` | `-2,772` | `0 / 0 / 0` |
| `short_lived_workload` | `adaptive_portfolio` | `1,360,000` | `520,000` | `2,610,000` | `1,960,000` | `350,000` | `380,000` | `-107,235` | `-3,755` | `27,250 / 0 / 3,750` |
| `short_lived_workload` | `fixed_execution_only` | `1,020,000` | `380,000` | `2,450,000` | `1,800,000` | `350,000` | `300,000` | `-94,035` | `-3,293` | `31,000 / 0 / 0` |
| `short_lived_workload` | `knowledge_only` | `550,000` | `200,000` | `0` | `600,000` | `0` | `100,000` | `-21,750` | `-762` | `0 / 0 / 0` |
| `short_lived_workload` | `meta_search` | `340,000` | `140,000` | `160,000` | `160,000` | `0` | `80,000` | `-13,200` | `-462` | `0 / 0 / 0` |

## 6. Anti-Gaming Gates: Net-Negative Switch Rejection, Explicit `stop_investing`, and Foreground Isolation

- **Superficially Faster Net-Negative Switch Rejected:** incumbent=`50 us/op` → candidate=`40 us/op` (`20%` faster per call), gross remaining savings=`400,000 us` vs. verification+transition+contention=`580,000 us` → net=`-180,000 us` → **`switch_accepted=False`** (`net_negative_after_verification_and_transition_costs`).
- **Post-Reversal Stale Switch Rejections (`regime_reversal`):** `40` stale op-A switches explicitly rejected across matched runs.
- **Explicit `stop_investing` Decisions Recorded:** `200` in `short_lived_workload` (`200` total), returning `100%` of effective round budget to idle when zero positive-EV work remains.
- **Foreground `HealthController` Isolation:** `1` transition across `6` noisy p99 crossings (`zero_flapping_verified=True`), `stale_health_auto_paused=True`, `rogue_emergency_clear_rejected=True`.

## 7. Control Parameters Exported for `AU-Y2` 24-Hour Live Soak

Exported to [`y2_soak_controls_p6.json`](y2_soak_controls_p6.json) (`controls_sha256=5ecd72b5b5016d8e3bfb266a41fa2330f6195a74e98f9a8b8cf587729dde8f75`).
- **Recommended Portfolio:** `adaptive_portfolio` (`15%` protected exploration reserve, `10%` meta-search cap, diminishing-return backoff)
- **Fallback Policy:** `keep_offline_mining_if_isolation_or_payback_fails=True` (current verdict: `live_reserved_mining_eligible_for_y2_soak`)
