module

public import Proofs.Measure.MeasurePolyMatrixLe7
public import Proofs.Measure.MeasurePolyMatrixLe9
public import Proofs.Measure.MeasurePolyMatrixEq21
public import Proofs.Measure.MeasurePolyMatrix12
import Proofs.Measure.MeasureZmodPrimeEq64
import Proofs.Measure.MeasureZmodPrimeDefs20

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem AuxNs1729.aux_lem_6381 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L)
    (j : ℕ) : ∃ S : AuxNs2888 M, (∀ y, auxDef_1809 L y → ∀ a, S.AuxNs99 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 (aux_sym_138 p s)) (L (aux_sym_138 p s)) ≤ 3 / 2 * √M.aux_sym_127 / p ^ j :=
  AuxNs2337.aux_lem_6381 p hL ha j

private theorem aux_lem_5040 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) :
    AuxNs2337.AuxNs4669 p L {y | auxDef_1809 L y} := by
  refine AuxNs2337.AuxNs4669.aux_lem_14633 fun ε hε => ?_
  have lim : Tendsto (fun j : ℕ => (3 / 2 * √M.aux_sym_127 / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds hε)).exists
  obtain ⟨S, aux_sym_940, aux_sym_3679⟩ := AuxNs1729.aux_lem_6381 p hL ha j
  have aux_sym_1808 : AuxNs2337.AuxNs4669 p S.aux_sym_1808 {y | auxDef_1809 L y} := ⟨fun C y hy ω w hw s =>
    S.aux_lem_4977 p C y (fun v aux_sym_6589 => aux_sym_940 _ (hy v aux_sym_6589)) ω w hw s, fun y hy _ _ ne =>
    have h := (aux_sym_138 p).injective.ne ne
    (S.aux_lem_28589 h).aux_iff_lem_232.1 fun a => S.aux_lem_13534 (aux_sym_940 y hy a) h⟩
  exact (aux_sym_1808.aux_lem_203 j).approx fun s => (aux_sym_3679 s).trans hj

theorem of_zmod_nnreal_lem_34 (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → aux_sym_6424 M) (hy : ∀ v ∈ C, auxDef_1809 L (y (aux_sym_138 p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • L v ⊞₂ y v) (aux_sym_138 p s) =
      aux_sym_3839 C ω • L (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) := by
  refine (AuxNs2337.AuxNs4669.aux_lem_14633 (Y := {y | auxDef_1809 L y}) fun ε hε => ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', aux_sym_3679, aux_sym_4773⟩ := AuxNs1729.dist_le_lem_26 p hM hL hε
  refine AuxNs2337.aux_sym_49.aux_lem_7524 (φ := φ) (hφ := hφ) <|
    ((aux_lem_5040 p hL' ha').mono ?_).approx aux_sym_3679
  rintro _ ⟨y, hy, rfl⟩; exact aux_sym_4773 y hy

end aux_sym_4249.aux_sym_1256
