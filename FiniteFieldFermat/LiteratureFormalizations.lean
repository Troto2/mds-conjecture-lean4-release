import FiniteFieldFermat.GRSInverseTheorem
import FiniteFieldFermat.MDSProductSingleton
import FiniteFieldFermat.AlternantSchurDefect
import FiniteFieldFermat.GoppaIsotropy
import FiniteFieldFermat.GabidulinRigidity
import FiniteFieldFermat.SegreTangents
import FiniteFieldFermat.SegreConicMDS
import FiniteFieldFermat.MDSDualAndBallLemma
import FiniteFieldFermat.BallMDSConjecture
import FiniteFieldFermat.BallDeBeuleMDS
import FiniteFieldFermat.InclusionBallot
import FiniteFieldFermat.ExteriorMatchingDescent
import FiniteFieldFermat.ExteriorLiftingComplex
import FiniteFieldFermat.ExteriorLiftingTheorems
import FiniteFieldFermat.LocalMatchingTheorem
import FiniteFieldFermat.LinearRangeMDS

/-!
# `FiniteFieldFermat.LiteratureFormalizations`

Entry point aggregating pure-kernel Lean 4 formalizations of published / preprint theorems
by other authors (staged here cleanly for future extraction to a dedicated formalization repository):

- **MDS Conjecture Chain**:
  - B. Segre (1955): `SegreTangents`, `SegreConicMDS`
  - S. Ball (2012): `MDSDualAndBallLemma`, `BallMDSConjecture`
  - S. Ball & J. De Beule (2012): `BallDeBeuleMDS`
  - X. Fan (2026, arXiv:2610.03740): `InclusionBallot`, `ExteriorMatchingDescent`,
    `ExteriorLiftingComplex`, `ExteriorLiftingTheorems`, `LocalMatchingTheorem`, `LinearRangeMDS`
- **Schur-Product, Alternant/Goppa, and Rank-Metric Gabidulin Literature**:
  - `GRSInverseTheorem`, `MDSProductSingleton`, `AlternantSchurDefect`,
    `GoppaIsotropy`, `GabidulinRigidity`
-/
