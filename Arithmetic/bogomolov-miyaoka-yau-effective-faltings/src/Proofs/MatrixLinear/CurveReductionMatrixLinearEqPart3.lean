module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2940
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart6
public import Proofs.MatrixLinear.CurveReductionSubmodulePrimeSpectrum

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField AbcStatement

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m : ℕ} {G : ℕ → ℕ} {i b : ℕ}

private theorem matrix_linear_eq_of_lin_indep_sum_lem {L V : Type} [Field L] [AddCommGroup V] [Module L V] {M : ℕ} {β : Fin M → V}
    (hβ : LinearIndependent L β) {y z : Fin M → L}
    (h : ∑ j, y j • β j = ∑ j, z j • β j) : y = z := by
  have := Fintype.linearIndependent_iff.mp hβ (y - z) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem sum_le_of_card_lem_16 (hG : CoreArithmeticNs3170 G) (hα : Nat.card α ≤ G^[i] b) (hm : m ≤ G^[i] b) {M : ℕ}
    {β : Fin M → K} {T : (Fin m → α) → Fin M → F} (hT : ∀ τ j, ht (T τ j) ≤ J)
    (h_step_hyp_45116 : ∀ τ, ∏ l, e (τ l) = ∑ j, T τ j • β j) {w : K} (hw : CoreArithmeticNs2940 F J e m (G^[i] b) w) :
    ∃ y : Fin M → F, (∀ j, (coreArithmeticDef_1356 F J).size (y j) ≤ G^[i + 3] b) ∧ w = ∑ j, y j • β j := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun j => ∑ τ, c τ * T τ j, fun j => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin m → α)).card ≤ G^[i + 2] b :=
      hG.up (hG.card_le_lem_1088 (hG.card_le_lem_160 (hG.card_le_lem_784 hm) hα)) (by omega)
    refine (coreArithmeticDef_1356 F J).log_card_sum_le_lem_2 hG hcard fun τ _ => (coreArithmeticDef_1356 F J).tensor_liouville_le_lem_8 hG (hG.up (hc τ) (by omega)) ?_
    have val_fld_5822 : (coreArithmeticDef_1356 F J).size (T τ j) ≤ 1 :=
      core_arithmetic_iff_lem_228.mpr (by rw [Nat.cast_one, one_mul]; exact (hT τ j).trans (le_max_right 1 J))
    exact val_fld_5822.trans hG.matrix_linear_le_lem_14
  · simp only [h_step_hyp_45116, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

theorem CombinatoricsGraphNs914.sum_le_of_submodule_card_lem (hG : CoreArithmeticNs3170 G) (he : CombinatoricsGraphNs914 F m e J) (hα : Nat.card α ≤ G^[i] b)
    (hm : m ≤ G^[i] b) {ι : Type*} [Fintype ι] (hι : Nat.card ι ≤ G^[i] b) {u : ι → K} {w : K}
    (hu : ∀ a, CoreArithmeticNs2940 F J e m (G^[i] b) (u a)) (hw : CoreArithmeticNs2940 F J e m (G^[i] b) w)
    (h : w ∈ Submodule.span F (Set.range u)) :
    ∃ c : ι → F, (∀ a, (coreArithmeticDef_1356 F J).size (c a) ≤ G^[i + 10] b) ∧ w = ∑ a, c a • u a := by
  classical
  obtain ⟨M, β, hβ, hT⟩ := he
  choose T h_le_hyp_6890 h_step_hyp_45116 using hT
  choose y hy h_step_hyp_48096 using fun a => sum_le_of_card_lem_16 hG hα hm h_le_hyp_6890 h_step_hyp_45116 (hu a)
  obtain ⟨z, hz, hzeq⟩ := sum_le_of_card_lem_16 hG hα hm h_le_hyp_6890 h_step_hyp_45116 hw
  set A : Matrix (Fin M) ι F := Matrix.of fun j a => y a j
  have h_not_hyp_8 : ∀ d : ι → F, ∑ a, d a • u a = ∑ j, (A.mulVec d) j • β j := by
    intro d
    simp only [h_step_hyp_48096, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have h_exists_hyp_340 : ∃ c, A.mulVec c = z := ⟨d, matrix_linear_eq_of_lin_indep_sum_lem hβ (by rw [← h_not_hyp_8 d, hd, hzeq])⟩
  obtain ⟨c, hc, h_step_hyp_61688⟩ := matrix_linear_le_of_matrix_card_lem_2 hG (i := i + 3) (A := A)
    (hG.up hι (by omega)) (fun k l => hy l k) hz h_exists_hyp_340
  refine ⟨c, fun a => hG.up (hc a) (by omega), ?_⟩
  rw [h_not_hyp_8, h_step_hyp_61688, ← hzeq]

end Arithmetic2.CurveReduction
