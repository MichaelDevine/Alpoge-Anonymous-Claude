module
public import Proofs.PolynomialRings.CurvesMatrixDetProd

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

section Aux
variable {L F : Type} [Field L] [Field F]

private theorem matrix_linear_eq_lem_4102 (z : CoreArithmeticNs62 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [CoreArithmeticNs62.val, hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  rw [← map_mul]
  rfl

private theorem witt_subspace_eq_zero_lem_178 (z : CoreArithmeticNs62 L F) : z.val 1 = 1 := by
  simp only [CoreArithmeticNs62.val, z.A.one_mem, ↓reduceDIte]
  rw [← map_one z.φ]
  rfl

private theorem witt_subspace_eq_lem_294 (z : CoreArithmeticNs62 L F) {x u : L} (hx : x ∈ z.A) (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A)
    (h0 : z.val u ≠ 0) : z.val (x / u) = z.val x / z.val u := by
  have coeff_ne_zero_of_val_lem : u ≠ 0 := by
    rintro rfl
    apply h0
    simp only [CoreArithmeticNs62.val, z.A.zero_mem, ↓reduceDIte]
    rw [← map_zero z.φ]
    rfl
  have hinv : z.val u⁻¹ = (z.val u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← matrix_linear_eq_lem_4102 z hu hu', mul_inv_cancel₀ coeff_ne_zero_of_val_lem, witt_subspace_eq_zero_lem_178]
  rw [div_eq_mul_inv, matrix_linear_eq_lem_4102 z hx hu', hinv, div_eq_mul_inv]

end Aux

theorem witt_subspace_ne_zero_lem_124 : IsPolynomialRingsEqPred1454 := by
  intro hT k F L Z M ν _ _ _ _ _ _ _ _ _ D z 𝒰 co S Ξ c p v E h𝒰 hS h_eq_hyp_6180 h_step_hyp_60028 h_step_hyp_47216 a b
    ha hb hunit
  have zmodDef_48 : ∀ i, ∀ u ∈ Ξ i,
      z.val (D i u / u) = z.val (D i u) / z.val u ∧ z.val (D i u / u) ≠ 0 := by
    intro i u hu
    obtain ⟨h_step_hyp_61774, h_step_hyp_10624⟩ := h_step_hyp_60028 i u hu
    obtain ⟨h_abs_le_hyp_170, h_integrable_hyp_26, hu0, -, hDA⟩ := h𝒰 u h_step_hyp_61774
    have hq := witt_subspace_eq_lem_294 z (hDA i).1 h_abs_le_hyp_170 h_integrable_hyp_26 hu0
    refine ⟨hq, ?_⟩
    rw [hq]
    exact div_ne_zero (h𝒰 _ h_step_hyp_10624).2.2.1 hu0
  have key : ∀ x : M → L, (∀ i, x i ∈ Ξ i) →
      matrixDetDef_4 p v (fun s => Sum.inr (co (x s))) = ∏ i, z.val (D i (x i) / x i) := by
    intro x hx
    have hA : ∀ i, x i ∈ z.A ∧ (x i)⁻¹ ∈ z.A ∧ ∀ s, D s (x i) ∈ z.A := fun i =>
      ⟨(h𝒰 _ (h_step_hyp_60028 i _ (hx i)).1).1, (h𝒰 _ (h_step_hyp_60028 i _ (hx i)).1).2.1,
        fun s => ((h𝒰 _ (h_step_hyp_60028 i _ (hx i)).1).2.2.2.2 s).1⟩
    rw [← hT k L F M D Ξ z x h_eq_hyp_6180 hx hA]
    unfold matrixDetDef_4
    congr 1
    ext s t
    simp only [Matrix.of_apply]
    rw [((h𝒰 _ (h_step_hyp_60028 t _ (hx t)).1).2.2.2.2 s).2, (h𝒰 _ (h_step_hyp_60028 t _ (hx t)).1).2.2.2.1]
  have coeff_ne_zero_of_val_lem : ∀ x : M → L, (∀ i, x i ∈ Ξ i) → ∏ i, z.val (D i (x i) / x i) ≠ 0 := fun x hx =>
    Finset.prod_ne_zero_iff.2 fun i _ => (zmodDef_48 i _ (hx i)).2
  have h := h_step_hyp_47216 (fun w s => Sum.inr (co (a s w))) (fun w s => Sum.inr (co (b s w)))
    (fun w => by rw [key _ fun i => ha i w]; exact coeff_ne_zero_of_val_lem _ fun i => ha i w)
    (fun w => by rw [key _ fun i => hb i w]; exact coeff_ne_zero_of_val_lem _ fun i => hb i w)
  have hif : ∀ w : FinitePlace F,
      ¬ ((∀ j, c j ≠ 0 → w (c j) = 1) ∧ ∃ s, w (p (Sum.inr (co (b s w)))) ≠ 1) := by
    rintro w ⟨hc, s, hs⟩
    apply hs
    have h_eq_hyp_3090 := h𝒰 _ (h_step_hyp_60028 s _ (hb s w)).1
    rw [h_eq_hyp_3090.2.2.2.1]
    refine hunit w (fun e he => ?_) s
    obtain ⟨he0, j, hj⟩ := hS e he
    rw [← hj]
    exact hc j (hj ▸ he0)
  simp only [hif, ite_false, sub_zero] at h
  simp only [key _ fun i => ha i _, key _ fun i => hb i _, map_prod] at h
  have h_log_hyp_340 : ∀ w : InfinitePlace F, Real.log (∏ i, w (z.val (D i (a i w) / a i w))) =
      ∑ i, Real.log (w (z.val (D i (a i w) / a i w))) := fun w =>
    Real.log_prod fun i _ => (InfinitePlace.pos_iff.2 (zmodDef_48 i _ (ha i w)).2).ne'
  have h_log_hyp_168 : ∀ w : FinitePlace F, Real.log (∏ i, w (z.val (D i (b i w) / b i w))) =
      ∑ i, Real.log (w (z.val (D i (b i w) / b i w))) := fun w =>
    Real.log_prod fun i _ => (FinitePlace.pos_iff.2 (zmodDef_48 i _ (hb i w)).2).ne'
  simp only [h_log_hyp_340, h_log_hyp_168] at h
  have hfin : ∀ i ∈ (Finset.univ : Finset M),
      (fun w : FinitePlace F => Real.log (w (z.val (D i (b i w) / b i w)))).HasFiniteSupport := by
    intro i _
    refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (zmodDef_48 i u hu).2).subset ?_
    intro w hw
    simp only [Function.mem_support] at hw
    simp only [Set.mem_iUnion]
    refine ⟨b i w, hb i w, ?_⟩
    intro h1
    simp only at h1
    exact hw (by rw [h1, Real.log_one])
  unfold infPlaceFinPlaceFinrankDef
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  beta_reduce
  rw [Finset.sum_add_distrib, Finset.sum_comm, sum_finsum_comm _ _ hfin]
  simpa only [Finset.mul_sum] using h

end Corollaries.Curves
