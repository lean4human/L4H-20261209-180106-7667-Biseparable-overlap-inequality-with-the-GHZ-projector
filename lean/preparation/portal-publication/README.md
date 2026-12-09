# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Biseparable overlap inequality with the GHZ projector

## Original statement

    Let $\mathcal H=(\mathbb C^d)^{\otimes n}$, $|g\rangle=d^{-1/2}\sum_j|j\rangle^{\otimes n}$, $G=|g\rangle\langle g|$, and $P$ the diagonal projector onto computational words with at most two distinct symbols. Claim: for every biseparable unit vector $\phi$ (a product $u\otimes v$ across some nonempty proper cut $A|A^c$), $d\,\langle\phi,G\phi\rangle\le\langle\phi,P\phi\rangle$.

## Source or original work

    Mathesis: xu-et-al-2023-noisy-ghz-witness-bound-gap, version 1.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23919078-a-strict-gap-in-the-noisy-ghz-equality-question-of-xu-et-al-section-4-2/blob/d5505f91621162a7c68fd76b42d6833da8c7f456/versions/v1/manuscript/note.tex
    Statement location: quote_1: bytes 4990..5088 sha256 42e9eb069aed88faff639b6f0f7b548341e3f2062d242b144993f496c0792bc4; quote_2: bytes 2551..2667 sha256 c01632c51de8834fb4172542cbff0506ea775b58b8614a6a789b372584dd9524
    Mathesis target: mathesis-papers/10.5281-zenodo.23919078-a-strict-gap-in-the-noisy-ghz-equality-question-of-xu-et-al-section-4-2/direct-f17bbeb26dd80c9135cd6bcd
    Source SHA-256: 27b8d6e9e87091fc2c89a500c8c3a6c55120b2f81846bf6a725a45d040d0db78
    Target SHA-256: 4fe829f4ae23813d686bcf7eada742dc3ec04286793a20dda73a64f52cbdacd1
    Public package SHA-256: c5f39b475403fed8382fd8e00d6cdae2ae8bbe370007b6448acb90520f82725a

## Definitions and assumptions

    definitions: $\mathcal H=(\mathbb C^d)^{\otimes n}$; $G=|g\rangle\langle g|$ with $|g\rangle=d^{-1/2}\sum_j|j\rangle^{\otimes n}$; $P$ the diagonal projector onto computational words with at most two distinct symbols. A unit vector $\phi$ is biseparable if $\phi=u\otimes v$ across some nonempty proper cut $A|A^c$ of the $n$ parties.
    
    domains: $n,d$ natural numbers; $\phi$ a complex vector on $(\mathbb C^d)^{\otimes n}$.
    
    quantifiers: For all $n,d$ and all biseparable unit $\phi$.
    
    assumptions: $\phi$ biseparable and $\|\phi\|=1$.
    
    boundaries: For $n\leq1$ there are no nonempty proper cuts so the statement is vacuous there; for $d=2$, $P=I$. The inequality is not strict in general (equality e.g. for $\phi=|0\rangle^{\otimes n}$).
    
    nonvacuity: For $n\geq2$, $d\geq1$, $|0\rangle^{\otimes n}$ is a biseparable unit vector (product across any cut); the note applies the lemma to all $n,d\geq3$.
    
    prerequisites: Cauchy–Schwarz; words constant on each side of a cut use at most two symbols.
