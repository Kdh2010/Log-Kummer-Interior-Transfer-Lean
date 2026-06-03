# Lean 4 supplementary files for "Log-Kummer Interior Transfer and the Riemann Hypothesis"

This repository contains the supplementary Lean 4 files associated with the manuscript:

**Log-Kummer Interior Transfer and the Riemann Hypothesis**  
Dohyun Kim

## Scope

The Lean 4 files verify only the formal implication chain stated in the manuscript after the analytic, automorphic, and log-geometric input assertions have been supplied.

They do not formalize the analytic, automorphic, or log-geometric constructions themselves.

## Requirements

The Lean version is specified in `lean-toolchain`.

## Checking the files

Install Lean 4 using `elan`, then run:

    cd Lean
    lake build

## Repository structure

    lean-toolchain
    lakefile.lean
    lake-manifest.json
    Lean/
      ...

## Related manuscript

A preprint version of the manuscript is available on Zenodo.

PDF: https://doi.org/10.5281/zenodo.20530305

DOI: 10.5281/zenodo.20530305
