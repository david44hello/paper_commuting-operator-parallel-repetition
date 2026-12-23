# Cryptographic Timestamp Proof — paper_commuting-operator-parallel-repetition (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_commuting-operator-parallel-repetition (v2)`
- **Proof Package Generated:** `2026-12-23 11:50:54 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6fb992ec6f64384a9f25b91f1b1c89ab53fddb9b88a3f7427dab30f354c5772a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:50:53 UTC** (signed by DigiCert, serial `0x141D8E907246C9692EC2C1E3CB166155`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `commuting_operator_parallel_repetition_v2_frozen.pdf` | 912,738 | `27a17db747be5e6849ee2c2420839101cb36886eab6bc7bbb249a4a086ea8555` |
| `commuting_operator_parallel_repetition_v2.tex` | 156,910 | `d987572122bee969c6f795de3ca5132285a2d51dfa28a9474f3bc5eee95a3c56` |
| `commuting_operator_parallel_repetition_v2_source.zip` | 156,121 | `5d68eb935ebfd1281065c575866b84187338db40b3e9d46505cbd4ab21a9090d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6fb992ec6f64384a9f25b91f1b1c89ab53fddb9b88a3f7427dab30f354c5772a`) at **`2026-12-23 11:50:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `commuting_operator_parallel_repetition_v2_frozen.pdf.tsr` certifies `commuting_operator_parallel_repetition_v2_frozen.pdf` (SHA-256 `27a17db747be5e6849ee2c2420839101cb36886eab6bc7bbb249a4a086ea8555`) at **`2026-12-23 11:50:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6fb992ec6f64384a9f25b91f1b1c89ab53fddb9b88a3f7427dab30f354c5772a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `commuting_operator_parallel_repetition_v2_frozen.pdf.ots` certifies `commuting_operator_parallel_repetition_v2_frozen.pdf` (SHA-256 `27a17db747be5e6849ee2c2420839101cb36886eab6bc7bbb249a4a086ea8555`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25564528
- **GitHub:** https://github.com/david44hello/paper_commuting-operator-parallel-repetition/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25564528`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_commuting-operator-parallel-repetition/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_commuting-operator-parallel-repetition`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `commuting_operator_parallel_repetition_v2_frozen.pdf` and `commuting_operator_parallel_repetition_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
