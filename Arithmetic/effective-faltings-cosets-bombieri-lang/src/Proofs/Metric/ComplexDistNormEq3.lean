module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Complex aux_sym_5167.V.aux_sym_7037 AuxNs3904

private theorem dist_norm_eq_of_complex_lem_4 (c b z w : ℂ) : dist (c * z + b) (c * w + b) = ‖c‖ * dist z w := by
  rw [dist_eq, dist_eq, ← norm_mul]
  congr 1
  ring

private theorem ne_zero_of_complex_lem_4 {a : ℂ} (ha : a ≠ 0) (b : ℂ) {p q e : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) : ∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      (fun z ↦ a * z + b) ⁻¹' aux_sym_9995 p q e = aux_sym_9995 a' b' c' := by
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
    simp only [Set.mem_preimage, aux_sym_9995, Set.mem_ofPred_eq, add_re, mul_re, add_im, mul_im]
    constructor <;> intro h <;> linear_combination h

private theorem dist_norm_eq_of_complex_lem_3 {a : ℂ} (ha : a ≠ 0) (b u₀ : ℂ) (r : ℝ) :
    (fun z ↦ a * z + b) ⁻¹' Metric.sphere u₀ r = Metric.sphere ((u₀ - b) / a) (r / ‖a‖) := by
  ext z
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hz : a * z + b - u₀ = a * (z - (u₀ - b) / a) := by
    field_simp
    ring
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_eq, hz, norm_mul]
  rw [eq_div_iff hn.ne', mul_comm]

private theorem AuxNs5338.of_complex_lem_805 {Γ : Set ℂ} (hΓ : AuxNs5338 Γ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : AuxNs5338 ((fun z ↦ a * z + b) ⁻¹' Γ) := by
  rcases hΓ with ⟨p, q, e, hpq, rfl⟩ | ⟨u₀, r, hr, rfl⟩
  · obtain ⟨a', b', c', hab, hpre⟩ := ne_zero_of_complex_lem_4 ha b (e := e) hpq
    exact Or.inl ⟨a', b', c', hab, hpre⟩
  · rw [dist_norm_eq_of_complex_lem_3 ha]
    exact Or.inr ⟨_, _, div_pos hr (norm_pos_iff.2 ha), rfl⟩

private theorem aux_sym_1442 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g * G (g * g) ≤ G' g := by
  have hG := hL.1
  have hsq : g * g ≤ G^[1] g := hG.aux_sym_351 (i := 0) le_rfl le_rfl
  exact hL.le (hG.aux_sym_351 (hG.aux_sym_582 2 g) (hG.aux_le_lem_6 hsq)) (by norm_num)

theorem aux_lem_29017 : auxDef_8953 := by
  intro G G' hL hN g S p hS hB hcol
  obtain ⟨hinj, hpS, hpd⟩ := hB
  obtain ⟨t, ht, hdt⟩ := hpd 0 1
  have hd : p 1 - p 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  set c := (p 1 - p 0)⁻¹ with h_step_12036
  have hc : c ≠ 0 := inv_ne_zero hd
  have hct : ‖c‖ * t = 1 := by
    rw [← hdt, dist_comm, dist_eq, h_step_12036, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]
  have aux_sym_7077 : ‖c‖ = (t : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left hct
  set σ : ℂ → ℂ := fun z ↦ c * z + -(c * p 0) with hσ
  have h_step_15412 (z w : ℂ) : dist (σ z) (σ w) = ‖c‖ * dist z w := dist_norm_eq_of_complex_lem_4 c _ z w
  have h_step_25961 : σ.Injective := fun z w h ↦ mul_left_cancel₀ hc (add_right_cancel h)
  have down {k : ℕ} {z w : ℂ} (h : AuxNs654 k z w) : AuxNs654 (k * g) (σ z) (σ w) := by
    obtain ⟨s, hs, aux_sym_4289⟩ := h
    refine ⟨s / t, hs.aux_decl_448 ht, ?_⟩
    rw [h_step_15412, aux_sym_4289, aux_sym_7077]
    push_cast
    ring
  have up {k : ℕ} {z w : ℂ} (h : AuxNs654 k (σ z) (σ w)) : AuxNs654 (g * k) z w := by
    obtain ⟨s, hs, aux_sym_4289⟩ := h
    refine ⟨t * s, ht.mul hs, ?_⟩
    rw [h_step_15412] at aux_sym_4289
    push_cast
    rw [← aux_sym_4289, ← mul_assoc, mul_comm (t : ℝ), hct, one_mul]
  have hS' : complexNormDef_10 (σ '' S) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ := hS z hz w hw
    refine ⟨q / t, ?_⟩
    rw [← dist_eq, h_step_15412, dist_eq, hq, aux_sym_7077]
    push_cast
    ring
  have hB' : AuxNs1289 (g * g) (σ '' S) (σ ∘ p) :=
    ⟨h_step_25961.comp hinj, fun i ↦ ⟨p i, hpS i, rfl⟩, fun i j ↦ down (hpd i j)⟩
  have h₀ : (σ ∘ p) 0 = 0 := add_neg_cancel _
  have h₁ : (σ ∘ p) 1 = 1 := by
    change c * p 1 + -(c * p 0) = 1
    rw [← mul_neg, ← mul_add, ← sub_eq_add_neg, h_step_12036, inv_mul_cancel₀ hd]
  have h₂ : ((σ ∘ p) 2).im ≠ 0 := by
    intro aux_sym_6739
    refine hcol ((collinear_iff_of_mem (Set.mem_insert _ _)).2 ⟨p 1 - p 0, ?_⟩)
    have aux_sym_1515 : (σ ∘ p) 2 = c * (p 2 - p 0) := by
      change c * p 2 + -(c * p 0) = _
      ring
    have aux_sym_8919 : (((σ ∘ p) 2).re : ℂ) = c * (p 2 - p 0) := by
      rw [← aux_sym_1515]
      exact Complex.ext (by simp) (by simpa using aux_sym_6739.symm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨((σ ∘ p) 2).re, ?_⟩⟩
    rw [vadd_eq_add, Complex.real_smul, aux_sym_8919, h_step_12036]
    field_simp
    ring
  have back {T U : Set ℂ} (hU : AuxNs1615 (G (g * g)) U (σ ∘ p)) (hTU : ∀ z ∈ T, σ z ∈ U) :
      AuxNs1615 (G' g) T p :=
    fun z hz i ↦ (up (hU _ (hTU z hz) i)).mono (aux_sym_1442 hL g)
  obtain h_step_42453 | ⟨Γ, hΓ, ⟨e, he⟩, h_step_42453⟩ := hN (g * g) (σ '' S) (σ ∘ p) hS' hB' h₀ h₁ h₂
  · exact Or.inl (back h_step_42453 fun z hz ↦ ⟨z, hz, rfl⟩)
  · exact Or.inr ⟨σ ⁻¹' Γ, hΓ.of_complex_lem_805 hc _, ⟨e, he⟩,
      back h_step_42453 fun z hz ↦ ⟨⟨z, hz.1, rfl⟩, hz.2⟩⟩

end AuxNs3019.AuxNs1893
