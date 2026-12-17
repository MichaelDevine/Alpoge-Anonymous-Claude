module

public import Proofs.Measure.MeasureZmodPrime113
import Proofs.Measure.MeasureZmodPrimeLt2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
namespace AuxNs112
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X G L P R T T' W : AuxNs112 a}
include hM
theorem eq_of_nnreal_lem_493 (hL : L.AuxNs5483) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0}
    (hT : Le T (C • L)) (hT' : Le T' (C • L)) (hc : AuxNs415 T T') (h0 : aux_sym_1324 T T' = 0)
    (hW : AuxNs3724 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : AuxNs3724 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (aux_sym_138 p s) = T.aux_sym_9018 s ⊞₂ T'.aux_sym_9018 s :=
  aux_sym_6479.eq_of_nnreal_lem_493 hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem of_nnreal_lem_281 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (h : AuxNs415 P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : AuxNs112 a, AuxNs3724 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ AuxNs6722 Y Q ∧
      AuxNs415 P Q ∧ AuxNs415 R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  aux_sym_6479.of_nnreal_lem_281 hM hR hP h sat hθ hle
end AuxNs112

end aux_sym_4249.aux_sym_1256
