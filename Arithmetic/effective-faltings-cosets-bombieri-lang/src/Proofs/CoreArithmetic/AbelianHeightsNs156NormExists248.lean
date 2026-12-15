module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Complex Arithmetic2.V.EffectiveForm MatrixLinearNs1572

private theorem norm_exists_lem_248 (c b z w : ℂ) : dist (c * z + b) (c * w + b) = ‖c‖ * dist z w := by
  rw [dist_eq, dist_eq, ← norm_mul]
  congr 1
  ring

private theorem core_arithmetic_ne_zero_lem_106 {a : ℂ} (ha : a ≠ 0) (b : ℂ) {p q e : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) : ∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      (fun z ↦ a * z + b) ⁻¹' absDef_524 p q e = absDef_524 a' b' c' := by
  refine ⟨p * a.re + q * a.im, q * a.re - p * a.im, e - p * b.re - q * b.im, ?_, ?_⟩
  · by_contra! h0
    have hn : normSq a ≠ 0 := (normSq_pos.2 ha).ne'
    rcases hpq with hp | hq
    · refine hp ((mul_eq_zero.1 (?_ : p * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.re * h0.1 - a.im * h0.2
    · refine hq ((mul_eq_zero.1 (?_ : q * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.im * h0.1 + a.re * h0.2
  · ext z
    simp only [Set.mem_preimage, absDef_524, Set.mem_ofPred_eq, add_re, mul_re, add_im, mul_im]
    constructor <;> intro h <;> linear_combination h

private theorem norm_eq_lem_328 {a : ℂ} (ha : a ≠ 0) (b u₀ : ℂ) (r : ℝ) :
    (fun z ↦ a * z + b) ⁻¹' Metric.sphere u₀ r = Metric.sphere ((u₀ - b) / a) (r / ‖a‖) := by
  ext z
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hz : a * z + b - u₀ = a * (z - (u₀ - b) / a) := by
    field_simp
    ring
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_eq, hz, norm_mul]
  rw [eq_div_iff hn.ne', mul_comm]

private theorem CoreArithmeticNs3112.core_arithmetic_prop_lem_3300 {Γ : Set ℂ} (hΓ : CoreArithmeticNs3112 Γ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : CoreArithmeticNs3112 ((fun z ↦ a * z + b) ⁻¹' Γ) := by
  rcases hΓ with ⟨p, q, e, hpq, rfl⟩ | ⟨u₀, r, hr, rfl⟩
  · obtain ⟨a', b', c', hab, hpre⟩ := core_arithmetic_ne_zero_lem_106 ha b (e := e) hpq
    exact Or.inl ⟨a', b', c', hab, hpre⟩
  · rw [norm_eq_lem_328 ha]
    exact Or.inr ⟨_, _, div_pos hr (norm_pos_iff.2 ha), rfl⟩

private theorem core_arithmetic_le_lem_856 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g * G (g * g) ≤ G' g := by
  have hG := hL.1
  have hsq : g * g ≤ G^[1] g := hG.tensor_liouville_le_lem_8 (i := 0) le_rfl le_rfl
  exact hL.le (hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 2 g) (hG.abelian_heights_le_lem_2 hsq)) (by norm_num)

theorem core_arithmetic_eq_lem_22436 : IsAbelianHeightsEqPred748 := by
  intro G G' hL hN g S p hS hB hcol
  obtain ⟨hinj, hpS, hpd⟩ := hB
  obtain ⟨t, ht, hdt⟩ := hpd 0 1
  have hd : p 1 - p 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  set c := (p 1 - p 0)⁻¹ with h_step_hyp_13634
  have hc : c ≠ 0 := inv_ne_zero hd
  have hct : ‖c‖ * t = 1 := by
    rw [← hdt, dist_comm, dist_eq, h_step_hyp_13634, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]
  have core_arithmetic_mem_lem_832 : ‖c‖ = (t : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left hct
  set σ : ℂ → ℂ := fun z ↦ c * z + -(c * p 0) with hσ
  have h_step_hyp_17474 (z w : ℂ) : dist (σ z) (σ w) = ‖c‖ * dist z w := norm_exists_lem_248 c _ z w
  have h_inj_hyp_160 : σ.Injective := fun z w h ↦ mul_left_cancel₀ hc (add_right_cancel h)
  have down {k : ℕ} {z w : ℂ} (h : AbelianHeightsFieldNs k z w) : AbelianHeightsFieldNs (k * g) (σ z) (σ w) := by
    obtain ⟨s, hs, artin_galois_eq_lem_3870⟩ := h
    refine ⟨s / t, hs.core_arithmetic_eq_lem_300 ht, ?_⟩
    rw [h_step_hyp_17474, artin_galois_eq_lem_3870, core_arithmetic_mem_lem_832]
    push_cast
    ring
  have up {k : ℕ} {z w : ℂ} (h : AbelianHeightsFieldNs k (σ z) (σ w)) : AbelianHeightsFieldNs (g * k) z w := by
    obtain ⟨s, hs, artin_galois_eq_lem_3870⟩ := h
    refine ⟨t * s, ht.mul hs, ?_⟩
    rw [h_step_hyp_17474] at artin_galois_eq_lem_3870
    push_cast
    rw [← artin_galois_eq_lem_3870, ← mul_assoc, mul_comm (t : ℝ), hct, one_mul]
  have hS' : IsNormExistsPred32 (σ '' S) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ := hS z hz w hw
    refine ⟨q / t, ?_⟩
    rw [← dist_eq, h_step_hyp_17474, dist_eq, hq, core_arithmetic_mem_lem_832]
    push_cast
    ring
  have hB' : CombinatoricsGraphNs176 (g * g) (σ '' S) (σ ∘ p) :=
    ⟨h_inj_hyp_160.comp hinj, fun i ↦ ⟨p i, hpS i, rfl⟩, fun i j ↦ down (hpd i j)⟩
  have h₀ : (σ ∘ p) 0 = 0 := add_neg_cancel _
  have h₁ : (σ ∘ p) 1 = 1 := by
    change c * p 1 + -(c * p 0) = 1
    rw [← mul_neg, ← mul_add, ← sub_eq_add_neg, h_step_hyp_13634, inv_mul_cancel₀ hd]
  have h₂ : ((σ ∘ p) 2).im ≠ 0 := by
    intro core_arithmetic_eq_of_has_deriv_lem
    refine hcol ((collinear_iff_of_mem (Set.mem_insert _ _)).2 ⟨p 1 - p 0, ?_⟩)
    have zmodDef_48 : (σ ∘ p) 2 = c * (p 2 - p 0) := by
      change c * p 2 + -(c * p 0) = _
      ring
    have core_arithmetic_eq_of_has_deriv_lem_2 : (((σ ∘ p) 2).re : ℂ) = c * (p 2 - p 0) := by
      rw [← zmodDef_48]
      exact Complex.ext (by simp) (by simpa using core_arithmetic_eq_of_has_deriv_lem.symm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨((σ ∘ p) 2).re, ?_⟩⟩
    rw [vadd_eq_add, Complex.real_smul, core_arithmetic_eq_of_has_deriv_lem_2, h_step_hyp_13634]
    field_simp
    ring
  have back {T U : Set ℂ} (hU : TensorLiouvilleNs52 (G (g * g)) U (σ ∘ p)) (hTU : ∀ z ∈ T, σ z ∈ U) :
      TensorLiouvilleNs52 (G' g) T p :=
    fun z hz i ↦ (up (hU _ (hTU z hz) i)).mono (core_arithmetic_le_lem_856 hL g)
  obtain h_step_hyp_47996 | ⟨Γ, hΓ, ⟨e, he⟩, h_step_hyp_47996⟩ := hN (g * g) (σ '' S) (σ ∘ p) hS' hB' h₀ h₁ h₂
  · exact Or.inl (back h_step_hyp_47996 fun z hz ↦ ⟨z, hz, rfl⟩)
  · exact Or.inr ⟨σ ⁻¹' Γ, hΓ.core_arithmetic_prop_lem_3300 hc _, ⟨e, he⟩,
      back h_step_hyp_47996 fun z hz ↦ ⟨⟨z, hz.1, rfl⟩, hz.2⟩⟩

end Corollaries.AbelianHeightsNs156
