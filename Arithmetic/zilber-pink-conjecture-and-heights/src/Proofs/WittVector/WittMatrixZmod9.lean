import Proofs.Matrix.MatrixZmodPrime13

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3577

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_lem_276 {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : AuxNs265 p) {M : Matrix σ A (AuxNs265 p)} (hM : AuxNs564 M) :
    AuxNs564 (matrixDef_287 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold AuxNs564 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → aux_sym_1256.aux_sym_7932 p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixDef_287, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def matrixFinsetSumDef {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : AuxNs265 p) (w : Matrix σ A (AuxNs265 p))
    (S : Finset B) : Matrix σ A (AuxNs265 p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem of_matrix_finset_lem {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : AuxNs265 p) (w : Matrix σ A (AuxNs265 p))
    (S : Finset B) : matrixFinsetSumDef top bot t w S = matrixDef_287 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixFinsetSumDef, matrixDef_287]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem of_matrix_finset_lem_3 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : AuxNs265 p) {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w)
    (S : Finset B) : AuxNs564 (matrixFinsetSumDef top bot t w S) := by
  rw [of_matrix_finset_lem]
  refine of_matrix_lem_276 ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem of_matrix_finset_lem_5 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : AuxNs265 p) (w : Matrix σ A (AuxNs265 p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixFinsetSumDef top bot t w (insert β S) =
      (matrixFinsetSumDef top bot t w S).updateRow (top β)
        (matrixFinsetSumDef top bot t w S (top β) + ((p : AuxNs265 p) ^ 0 * t) • matrixFinsetSumDef top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixFinsetSumDef, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem eq_of_matrix_zmod_lem_14 [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n}
    {κ : ℝ} {ζ : AuxNs5297 W n} (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (top bot : B → σ) (t : AuxNs265 p)
    (b : σ × Fin n → ℝ≥0) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrixDef_287 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixFinsetSumDef top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixFinsetSumDef]
    | insert β S hβ ih =>
      have aux_sym_8036 : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [of_matrix_finset_lem_5 hinj t w hβ, hR.aux_sym_4519 Z _ b (top β) (bot β) 0 t aux_sym_8036 aux_sym_5944 (of_matrix_finset_lem_3 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixDef_287 top bot t w = matrixFinsetSumDef top bot t w Finset.univ := by
    ext α l
    simp only [matrixDef_287, matrixFinsetSumDef]
  rw [hu]
  exact key _

end AuxNs3577

theorem aux_lem_21121 : AuxNs3577 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b aux_sym_5944 hw hinj hb
  have h_step_45126 : ∀ t, ξ Z (matrixDef_287 top bot t w) b = ξ Z w b := fun t =>
    AuxNs3577.eq_of_matrix_zmod_lem_14 hR Z w top bot t b aux_sym_5944 hw hinj hb
  have hm : aux_sym_2564 κ top bot b = 0 := by
    unfold aux_sym_2564
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨aux_sym_1256.aux_sym_6479.aux_lem_25337 _, ?_, ?_, ?_⟩
  · rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, h_step_45126]
  · exact Eventually.of_forall fun t => by rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, h_step_45126]
  · simp only [h_step_45126, hm, aux_sym_10033.AuxNs4528.aux_eq_lem_1582, aux_sym_10033.AuxNs4528.aux_sym_92, aux_sym_10033.AuxNs4528.aux_eq_zero_lem_167, ENNReal.toReal_zero, sub_zero, le_refl]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
