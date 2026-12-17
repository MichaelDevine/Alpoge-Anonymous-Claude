module

public import Proofs.Measure.MeasureMatrixDetEq9
import Proofs.Measure.MeasureIntegralDistLe3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs6519
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.aux_sym_127 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem aux_le_lem_6818 (σ) : 0 ≤ nnrealDef_38 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [aux_eq_lem_8261 hM h]; exact mul_nonneg (sq_nonneg _) (aux_le_lem_5696 _)
  · rw [aux_eq_zero_lem_589 hM h]
omit [Nonempty ι] in
theorem aux_lem_17093 (σ s) : aux_sym_740 (nnrealDef_183 hM ν ϑ r z σ s) (r * ϑ) := aux_lem_29692 hM σ s
omit [Nonempty ι] in
theorem aux_eq_lem_14869 (σ s s') : aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) = aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · refine (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 ?_
    rw [sum_lem_133 hM h, sum_lem_133 hM h, sum_eq_lem_647 hM h, sum_eq_lem_647 hM h, aux_eq_lem_7297,
      aux_eq_lem_7297]
  · rw [aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_1766 hM h]
omit [Nonempty ι] in
theorem aux_le_lem_5822 (aux_sym_4395 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ u : M.F) (h₀ : auxDef_4865 z₀ ϑ (r * ϑ))
    (hu : ∀ i a, aux_sym_6129 (aux_sym_6440.aux_sym_294 ((z i).step a)) u = aux_sym_6129 (aux_sym_6440.aux_sym_294 (z₀.step a)) u) (s : K) :
    aux_sym_6129 z₀ u ≤ aux_sym_6129 (nnrealDef_183 hM ν ϑ r z σ s) u := by
  have key : ∑ v : Fin (2 * r), aux_sym_6129 (aux_sym_6440.aux_sym_294 (z₀.step (((v : ℕ) + 1 - r) * ϑ))) u ≤
      aux_sym_6129 ((aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (s, 1)) u :=
    (Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm).trans_le
      (aux_sym_10033.aux_sym_233 (detDef_13 (ν ∘ σ) h (aux_sym_5829 ϑ r z σ)) (s, 1) (aux_ne_zero_lem_515 s) u)
  have := mul_le_mul_of_nonneg_left key ϑ.coe_nonneg
  rw [sum_eq_lem_815 aux_sym_4395 h₀ u, aux_sym_876 _ u, aux_lem_4436 hM h, aux_sym_876 u]
  exact (add_le_add_iff_left _).2 this
omit [Nonempty ι] in
theorem aux_eq_lem_10091 (aux_sym_4395 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ : M.F) (h₀ : auxDef_4865 z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a))
    (s : K) : (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 = z₀.aux_sym_181 := by
  have aux_sym_3879 : val (⊤ : M.Sub Unit) = 1 := hM
  have e := sum_eq_lem_815 aux_sym_4395 h₀ (aux_sym_6440.aux_sym_294 ⊤)
  simp only [aux_sym_6440.aux_eq_lem_4130, inf_top_eq, aux_sym_6440.aux_eq_lem_8348, aux_sym_3879] at e
  rw [aux_sym_876, aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul] at e
  rw [sum_eq_lem_647 hM h, e, mul_one]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun v _ => hu (σ v) _))
private theorem aux_le_lem_10198 {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have := Nat.cast_nonneg (α := ℝ) r
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (pow_nonneg this 4) hπ₀))
    (sq_nonneg (ϑ : ℝ)), mul_nonneg (mul_nonneg this (sub_nonneg.2 hπ)) (sq_nonneg (ϑ : ℝ))]
private theorem aux_le_lem_3342 {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π)
    (hπ : 80 * r ^ 3 * π ≤ 1) : 80 * r ^ m * π ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hm₀]
  · have : (r : ℝ) ^ m ≤ r ^ 3 := pow_le_pow_right₀ (by exact_mod_cast hr) hm
    nlinarith
private theorem aux_le_lem_449 (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) : 2 * r * π ≤ 1 := by
  have := aux_le_lem_3342 one_ne_zero (by norm_num) hπ₀ hπ
  rw [pow_one] at this
  nlinarith [mul_nonneg (Nat.cast_nonneg r) hπ₀]
theorem aux_le_lem_4529 (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 hM ν ϑ r z σ (ν i))) + nnrealDef_38 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (aux_le_lem_2326 hM aux_sym_4395 hν hz).trans (aux_le_lem_10198 (by norm_num) (aux_le_lem_5465 hν) hπ)
theorem dist_le_lem_58 (L : AuxNs2646 M hM) (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) {ξ : aux_sym_6440 L.S} (hξ : L.AuxNs83 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (nnrealDef_183 hM ν ϑ r z σ s) (L.aux_sym_7362 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := aux_le_lem_5465 hν
  obtain ⟨err, p, m, d⟩ := dist_le_lem_42 aux_sym_4395 hν (aux_le_lem_449 hπ₀ hπ) hz hξ
  exact ⟨err, p, m.trans (aux_le_lem_10198 (by norm_num) hπ₀ hπ), d⟩
section Compare
variable {N : aux_sym_3844.{0} K} (hN : N.aux_sym_127 = 1) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
omit [Infinite K] in
private theorem dist_eq_lem_36 (x y : M.F) :
    dist (aux_sym_3844.aux_decl_926 φ hφ x) (aux_sym_3844.aux_decl_926 φ hφ y) = dist x y :=
  (aux_sym_3844.aux_lem_16599 φ hφ).dist_eq x y
omit [Fintype ι] [Nonempty ι] in
private theorem aux_lem_16776 (aux_sym_4395 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (s : K) : nnrealDef_183 hN ν ϑ r (fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) σ s =
      aux_sym_3844.aux_decl_926 φ hφ (nnrealDef_183 hM ν ϑ r z σ s) := by
  rw [aux_eq_lem_10535 hN h, aux_eq_lem_10535 hM h, aux_decl_235,
    aux_sym_10033.aux_eq_lem_1171 φ hφ (detDef_13 (ν ∘ σ) h (aux_sym_5829 ϑ r z σ)) _ rfl
      (fun v => (aux_sym_6440.aux_eq_lem_1166 _ _ _ _).symm), ← aux_sym_3844.aux_sym_10195]
  exact aux_sym_6440.ext (funext fun a => rfl)
omit [Field K] [Infinite K] in
private theorem aux_sym_3478 (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ} (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) :
    ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  by_contra! aux_sym_8036
  have low : ∀ σ, 2 * B - 2 * B * aux_sym_8494 ν σ ≤ f σ := fun σ => by
    by_cases h : Function.Injective (ν ∘ σ)
    · simp [aux_sym_8494, h, (aux_sym_8036 σ h).le]
    · simp [aux_sym_8494, h, h₀ σ]
  have e := Finset.expect_le_expect (s := Finset.univ) fun σ _ => low σ
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at e
  have b := mul_le_mul_of_nonneg_left (aux_le_lem_5409 (r := r) hν) hB.le
  have c := mul_le_mul_of_nonneg_left (aux_le_lem_3342 two_ne_zero (by norm_num) (aux_le_lem_5465 hν) hπ)
    hB.le
  nlinarith
private theorem dist_le_lem_368 (L : AuxNs2646 M hM) (L' : AuxNs2646 N hN) (aux_sym_4395 : 0 < ϑ)
    (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ))
    (hz' : ∀ i, auxDef_4865 (aux_sym_3844.aux_decl_926 φ hφ (z i)) ϑ (r * ϑ)) {ξ : aux_sym_6440 L.S} {aux_sym_444 : aux_sym_6440 L'.S}
    (hξ : L.AuxNs83 ν ϑ z ξ) (h_step_26704 : L'.AuxNs83 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) aux_sym_444) (s : K) :
    dist (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ)) (L'.aux_sym_7362 s aux_sym_444) ≤ 7 * √r * ϑ := by
  obtain ⟨e₁, p₁, m₁, d₁⟩ := dist_le_lem_58 hM L aux_sym_4395 hν hπ hz hξ
  obtain ⟨e₂, p₂, m₂, d₂⟩ := dist_le_lem_58 hN L' aux_sym_4395 hν hπ hz' h_step_26704
  have hB : (0 : ℝ) < 10 * r * ϑ ^ 2 := by
    have : (0 : ℝ) < ϑ := aux_sym_4395
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨σ, hσ, hf⟩ := aux_sym_3478 hν hπ hB (f := fun σ => e₁ σ + e₂ σ)
    (fun σ => add_nonneg (p₁ σ) (p₂ σ)) (by simp only [Finset.expect_add_distrib]; linarith)
  have a₁ := d₁ σ hσ s
  have a₂ := d₂ σ hσ s
  rw [aux_lem_16776 hM hN φ hφ aux_sym_4395 hσ s] at a₂
  have aux_sym_9805 := dist_triangle (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ))
    (aux_sym_3844.aux_decl_926 φ hφ (nnrealDef_183 hM ν ϑ r z σ s)) (L'.aux_sym_7362 s aux_sym_444)
  rw [dist_eq_lem_36, dist_comm (L.aux_sym_7362 s ξ)] at aux_sym_9805
  have hS : (7 * √(r : ℝ) * ϑ) ^ 2 = 49 * r * ϑ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  refine aux_sym_9805.trans (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ϑ.coe_nonneg)).2
  rw [hS]
  nlinarith [sq_nonneg (dist (nnrealDef_183 hM ν ϑ r z σ s) (L.aux_sym_7362 s ξ) -
    dist (aux_sym_3844.aux_decl_926 φ hφ (nnrealDef_183 hM ν ϑ r z σ s)) (L'.aux_sym_7362 s aux_sym_444))]
end Compare
omit hM in
private theorem dist_le_lem_269 {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM) (aux_sym_4395 : (0 : ℝ) < ϑ)
    (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ)
    (hz : ∀ i, aux_sym_740 (z i) R) {ξ : aux_sym_6440 L.S} (hξ : L.AuxNs83 ν ϑ z ξ) :
    ∃ ζ, L.AuxNs83 ν ϑ (fun i => (z i).aux_decl_82 ϑ 0 aux_sym_4395) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := hM
  have h₂ := aux_le_lem_449 (aux_le_lem_5465 hν) hπ
  obtain ⟨ζ, hζ, -⟩ := L.aux_lem_249 hν aux_sym_4395 (R := r * ϑ) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ aux_sym_4395.le]) _
    fun i => (aux_lem_14899 aux_sym_4395 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.aux_sym_10973 hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using aux_sym_6440.dist_le_lem_299 aux_sym_4395 (z i) (θ := 0)
theorem dist_le_lem_97 {N : aux_sym_3844.{0} K} (hN : N.aux_sym_127 = 1) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (L : AuxNs2646 M hM)
    (L' : AuxNs2646 N hN) (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (hz : ∀ i, aux_sym_740 (z i) R) {ξ : aux_sym_6440 L.S}
    {aux_sym_444 : aux_sym_6440 L'.S} (hξ : L.AuxNs83 ν ϑ z ξ)
    (h_step_26704 : L'.AuxNs83 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) aux_sym_444) (s : K) :
    dist (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ)) (L'.aux_sym_7362 s aux_sym_444) ≤ 9 * √r * ϑ := by
  have h_step_11649 : (0 : ℝ) < ϑ := aux_sym_4395
  have r₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : 1 * (ϑ : ℝ) ≤ r * ϑ) h_step_11649
  have hR' : R ≤ r * ϑ := by linarith
  have h_step_841 : ∀ x : M.F, aux_sym_740 x R → aux_sym_740 (aux_sym_3844.aux_decl_926 φ hφ x) R := fun x hx =>
    ⟨(congrArg (φ.app Unit) hx.1).trans φ.aux_eq_lem_15408,
      fun a ha => (congrArg (φ.app Unit) (hx.2 a ha)).trans φ.aux_sym_7875⟩
  obtain ⟨ζ, hζ, h_step_36285⟩ := dist_le_lem_269 L h_step_11649 hν hπ hR' hz hξ
  obtain ⟨ζ', hζ', h_step_23675⟩ := dist_le_lem_269 L' h_step_11649 hν hπ hR'
    (z := fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) (fun i => h_step_841 _ (hz i)) h_step_26704
  have c := dist_le_lem_368 hM hN φ hφ L L' aux_sym_4395 hν hπ ((Nat.cast_pos (α := ℝ)).1 (by linarith))
    (fun i => aux_lem_14899 h_step_11649 (hz i) hR')
    (fun i => aux_lem_14899 h_step_11649 (h_step_841 _ (hz i)) hR') hζ hζ' s
  have t := dist_triangle4 (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ)) (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ζ))
    (L'.aux_sym_7362 s ζ') (L'.aux_sym_7362 s aux_sym_444)
  rw [dist_eq_lem_36] at t
  have e₁ := (L.dist_le_lem_216 s ξ ζ).trans h_step_36285
  have e₂ := (L'.dist_le_lem_216 s ζ' aux_sym_444).trans ((dist_comm ζ' aux_sym_444).trans_le h_step_23675)
  have := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 r₁) h_step_11649.le
  linarith
end aux_sym_4249.aux_sym_1256
