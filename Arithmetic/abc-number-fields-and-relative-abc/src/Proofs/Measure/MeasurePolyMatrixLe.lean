module

public import Proofs.Measure.MeasurePolyMatrixLe2
public import Proofs.Measure.MeasurePolyMatrixLe4
public import Proofs.Measure.MeasurePolyMatrixEq9
public import Proofs.Measure.MeasurePolyMatrix4
import Proofs.Measure.MeasureAlgHomZmodEq2
import Proofs.Measure.MeasureZmodPrimeDefs7

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem AuxNs1729.aux_lem_6381 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) (j : ℕ) :
    ∃ S : AuxNs2888 M, (∀ y, auxDef_1809 L y → ∀ a, S.AuxNs99 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 (aux_sym_138 p s)) (L (aux_sym_138 p s)) ≤ 3 / 2 * √M.aux_sym_127 / p ^ j :=
  AuxNs2337.aux_lem_6381 p hL ha j

private theorem aux_lem_22567 (S : AuxNs2888 M) : AuxNs2337.AuxNs4669 p S.aux_sym_1808 {y | ∀ a, S.AuxNs99 (y.step a)} :=
  ⟨S.aux_lem_4977 p, fun _ hy _ _ ne => have ne' := (aux_sym_138 p).injective.ne ne
    (S.aux_lem_28589 ne').aux_iff_lem_232.1 fun a => S.aux_lem_13534 (hy a) ne'⟩

private theorem aux_lem_5040 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) :
    AuxNs2337.AuxNs4669 p L {y | auxDef_1809 L y} := by
  refine .aux_lem_14633 fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.aux_sym_127)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, aux_sym_940, aux_sym_3679⟩ := hL.aux_lem_6381 p ha j
  exact (((aux_lem_22567 p S).mono aux_sym_940).aux_lem_203 j).approx fun s => (aux_sym_3679 s).trans hj

private theorem aux_lem_14806 (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) :
    AuxNs2337.AuxNs4669 p L {y | auxDef_1809 L y} := by
  refine .aux_lem_14633 fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, aux_sym_3679, aux_sym_4773⟩ := hL.dist_le_lem_26 p hM hε
  have h_step_14630 : AuxNs2337.AuxNs4669 p L' (aux_sym_3844.aux_decl_926 φ hφ '' {y | auxDef_1809 L y}) :=
    (aux_lem_5040 p hL' ha).mono (Set.forall_mem_image.2 aux_sym_4773)
  exact (h_step_14630.approx (L := fun v => aux_sym_3844.aux_decl_926 φ hφ (L v)) aux_sym_3679).aux_lem_7524

theorem of_zmod_nnreal_lem_34 (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → aux_sym_6424 M) (hy : ∀ v ∈ C, auxDef_1809 L (y (aux_sym_138 p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • L v ⊞₂ y v) (aux_sym_138 p s) =
      aux_sym_3839 C ω • L (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) :=
  (aux_lem_14806 p hM hL).fibre C y hy ω w hw s
end aux_sym_4249.aux_sym_1256
