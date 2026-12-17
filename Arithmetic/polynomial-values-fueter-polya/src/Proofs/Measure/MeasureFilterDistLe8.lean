module

public import Proofs.Measure.MeasureDetFilterEq
import Proofs.Measure.MeasureIntegralDistLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs6519
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.aux_sym_127 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem aux_le_lem_6818 (σ) : 0 ≤ nnrealDef_38 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [aux_eq_lem_8261 hM h]
    exact mul_nonneg (sq_nonneg _) (aux_le_lem_5696 _)
  · rw [aux_eq_zero_lem_589 hM h]
omit [Nonempty ι] in
theorem aux_lem_17093 (σ s) : aux_sym_740 (nnrealDef_183 hM ν ϑ r z σ s) (r * ϑ) := aux_lem_29692 hM σ s
omit [Nonempty ι] in
theorem aux_eq_lem_14869 (σ s s') : aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) = aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)]
    simp only [sum_lem_133 hM h, sum_eq_lem_647 hM h, aux_eq_lem_7297]
  · rw [aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_1766 hM h]
omit [Nonempty ι] in
theorem aux_le_lem_5822 (aux_sym_4395 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : auxDef_4865 z₀ ϑ (r * ϑ)) (hu : ∀ i a, aux_sym_6129 (aux_sym_6440.aux_sym_294 ((z i).step a)) u = aux_sym_6129 (aux_sym_6440.aux_sym_294 (z₀.step a)) u) (s : K) :
    aux_sym_6129 z₀ u ≤ aux_sym_6129 (nnrealDef_183 hM ν ϑ r z σ s) u := by
  have pos := aux_sym_10033.aux_sym_233 (detDef_13 _ h (aux_sym_5829 ϑ r z σ)) _ (aux_ne_zero_lem_515 s) u
  rw [sum_eq_lem_815 aux_sym_4395 h₀, aux_sym_876 (nnrealDef_183 hM ν ϑ r z σ s), aux_lem_4436 hM h, aux_sym_876 u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem aux_eq_lem_10091 (aux_sym_4395 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : auxDef_4865 z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 = z₀.aux_sym_181 := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := hM
  have aux_sym_5647 := sum_eq_lem_815 aux_sym_4395 h₀ (aux_sym_6440.const 1)
  simp only [aux_sym_6440.aux_eq_lem_12277, aux_sym_876 _ (aux_sym_6440.const 1), aux_sym_6440.aux_eq_lem_2372, aux_sym_6440.aux_eq_lem_8348, hm, one_mul, mul_one] at aux_sym_5647
  rw [sum_eq_lem_647 hM h, aux_sym_5647]
  simp only [aux_sym_5829, auxDef_8489, hu]
  rfl

private theorem aux_le_lem_10198 {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem aux_le_lem_3342 {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem aux_le_lem_4529 (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 hM ν ϑ r z σ (ν i))) + nnrealDef_38 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (aux_le_lem_2326 hM aux_sym_4395 hν hz).trans (aux_le_lem_10198 (by norm_num) (aux_le_lem_5465 hν) hπ)
theorem dist_le_lem_58 (L : AuxNs2646 M hM) (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) {ξ : aux_sym_6440 L.S} (hξ : L.AuxNs83 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (nnrealDef_183 hM ν ϑ r z σ s) (L.aux_sym_7362 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := aux_le_lem_5465 hν
  have hπ₁ := aux_le_lem_3342 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := dist_le_lem_42 aux_sym_4395 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (aux_le_lem_10198 (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : aux_sym_3844.{0} K} (hN : N.aux_sym_127 = 1) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)

omit [Infinite K] in
private theorem dist_eq_lem_36 (x y : M.F) : dist (aux_sym_3844.aux_decl_926 φ hφ x) (aux_sym_3844.aux_decl_926 φ hφ y) = dist x y :=
  aux_sym_6440.dist_eq_lem_38 _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem aux_lem_16776 (aux_sym_4395 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    nnrealDef_183 hN ν ϑ r (fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) σ s = aux_sym_3844.aux_decl_926 φ hφ (nnrealDef_183 hM ν ϑ r z σ s) := by
  have hom := aux_sym_10033.aux_eq_lem_1171 φ hφ (detDef_13 _ h (aux_sym_5829 ϑ r z σ))
    (detDef_13 _ h (aux_sym_5829 ϑ r (fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [aux_eq_lem_10535 hN h, aux_eq_lem_10535 hM h, hom]
    ext1
    funext a
    simp only [aux_sym_3844.aux_decl_926, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 aux_sym_4395.ne', aux_sym_6440.aux_sym_824]
  · ext1
    funext a
    change (aux_sym_6440.aux_sym_294 (φ.app Unit (aux_sym_5829 ϑ r z σ v))).step a = φ.app Unit ((aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)).step a)
    simp only [aux_sym_6440.aux_sym_4019]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem aux_sym_3478 (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := aux_le_lem_3342 two_ne_zero (by norm_num) (aux_le_lem_5465 hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * aux_sym_8494 ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, aux_sym_8494 ν σ) ≤ 1 / 4 := (aux_le_lem_5409 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [aux_sym_8494, h] using hσ⟩
  · simp only [aux_sym_8494, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem dist_le_lem_368 (L : AuxNs2646 M hM) (L' : AuxNs2646 N hN) (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ))
    (hz' : ∀ i, auxDef_4865 (aux_sym_3844.aux_decl_926 φ hφ (z i)) ϑ (r * ϑ)) {ξ : aux_sym_6440 L.S} {aux_sym_444 : aux_sym_6440 L'.S} (hξ : L.AuxNs83 ν ϑ z ξ)
    (h_step_26704 : L'.AuxNs83 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) aux_sym_444) (s : K) :
    dist (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ)) (L'.aux_sym_7362 s aux_sym_444) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := dist_le_lem_58 hM L aux_sym_4395 hν hπ hz hξ
  obtain ⟨e', h_step_2939, e₁', e₂'⟩ := dist_le_lem_58 hN L' aux_sym_4395 hν hπ hz' h_step_26704
  obtain ⟨σ, h, hσ⟩ := aux_sym_3478 hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (h_step_2939 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← dist_eq_lem_36 φ hφ] at h₁
  rw [aux_lem_16776 hM hN φ hφ aux_sym_4395 h] at h₂
  refine (dist_triangle_left _ _ (aux_sym_3844.aux_decl_926 φ hφ (nnrealDef_183 hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (aux_sym_3844.aux_decl_926 φ hφ (nnrealDef_183 hM ν ϑ r z σ s)) (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ)) -
    dist (aux_sym_3844.aux_decl_926 φ hφ (nnrealDef_183 hM ν ϑ r z σ s)) (L'.aux_sym_7362 s aux_sym_444))]
end Compare

omit hM in
private theorem dist_le_lem_269 {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM) (aux_sym_4395 : (0 : ℝ) < ϑ) (hν : AuxNs96 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, aux_sym_740 (z i) R) {ξ : aux_sym_6440 L.S}
    (hξ : L.AuxNs83 ν ϑ z ξ) : ∃ ζ, L.AuxNs83 ν ϑ (fun i => (z i).aux_decl_82 ϑ 0 aux_sym_4395) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := hM
  have hπ₀ := aux_le_lem_5465 hν
  have hπ₁ := aux_le_lem_3342 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.aux_lem_249 hν aux_sym_4395 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (aux_lem_14899 aux_sym_4395 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.aux_sym_10973 hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using aux_sym_6440.dist_le_lem_299 (θ := 0) aux_sym_4395 (z i)

theorem dist_le_lem_97 {N : aux_sym_3844.{0} K} (hN : N.aux_sym_127 = 1) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (L : AuxNs2646 M hM) (L' : AuxNs2646 N hN)
    (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, aux_sym_740 (z i) R) {ξ : aux_sym_6440 L.S} {aux_sym_444 : aux_sym_6440 L'.S} (hξ : L.AuxNs83 ν ϑ z ξ)
    (h_step_26704 : L'.AuxNs83 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ hφ (z i)) aux_sym_444) (s : K) :
    dist (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ)) (L'.aux_sym_7362 s aux_sym_444) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := aux_sym_4395
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, aux_sym_740 (aux_sym_3844.aux_decl_926 φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := dist_le_lem_269 L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := dist_le_lem_269 L' pos hν hπ hr' hz' h_step_26704
  have aux_sym_5647 := dist_le_lem_368 hM hN φ hφ L L' aux_sym_4395 hν hπ (by exact_mod_cast hr₁)
    (fun i => aux_lem_14899 pos (hz i) hr') (fun i => aux_lem_14899 pos (hz' i) hr') hζ hζ' s
  have h₁ := (dist_eq_lem_36 φ hφ _ _).trans_le ((L.dist_le_lem_216 s ξ ζ).trans d)
  have h₂ := (L'.dist_le_lem_216 s aux_sym_444 ζ').trans d'
  have h₃ := dist_triangle4_right (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ξ)) (L'.aux_sym_7362 s aux_sym_444) (aux_sym_3844.aux_decl_926 φ hφ (L.aux_sym_7362 s ζ)) (L'.aux_sym_7362 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end aux_sym_4249.aux_sym_1256
