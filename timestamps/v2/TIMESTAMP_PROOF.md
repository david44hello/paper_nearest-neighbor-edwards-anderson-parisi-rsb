# Cryptographic Timestamp Proof — paper_nearest-neighbor-edwards-anderson-parisi-rsb (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nearest-neighbor-edwards-anderson-parisi-rsb (v2)`
- **Proof Package Generated:** `2026-12-24 05:54:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `864bb23f08ef90a51acc0345ff9e726c57867abcecf1d671390dee5982b55a67`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:54:10 UTC** (signed by DigiCert, serial `0x9F1BE1765F301E9BB5CA0E7324D20334`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf` | 573,950 | `da7a418a3a346a89d76360e590f3feab7851fdbac5f4b245d55c5ed0890474ce` |
| `nearest_neighbor_edwards_anderson_parisi_rsb_v2.tex` | 124,787 | `0b835f38411d536dec3e6070d8cd740f7f07f247e3bea78850908932c7eedf21` |
| `nearest_neighbor_edwards_anderson_parisi_rsb_v2_source.zip` | 45,284 | `5908eee731d3268f5a643f871636fbd0bd737f0409b80d60d9c28fea389b1821` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `864bb23f08ef90a51acc0345ff9e726c57867abcecf1d671390dee5982b55a67`) at **`2026-12-24 05:54:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf.tsr` certifies `nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf` (SHA-256 `da7a418a3a346a89d76360e590f3feab7851fdbac5f4b245d55c5ed0890474ce`) at **`2026-12-24 05:54:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `864bb23f08ef90a51acc0345ff9e726c57867abcecf1d671390dee5982b55a67`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf.ots` certifies `nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf` (SHA-256 `da7a418a3a346a89d76360e590f3feab7851fdbac5f4b245d55c5ed0890474ce`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25587361
- **GitHub:** https://github.com/david44hello/paper_nearest-neighbor-edwards-anderson-parisi-rsb/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25587361`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_nearest-neighbor-edwards-anderson-parisi-rsb/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_nearest-neighbor-edwards-anderson-parisi-rsb`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf` and `nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
