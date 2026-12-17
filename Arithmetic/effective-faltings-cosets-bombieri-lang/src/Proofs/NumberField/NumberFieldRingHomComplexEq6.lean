module

public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

private theorem eq_of_ring_hom_lem_108 {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (α β γ δ z w : K) :
    φ (auxDef_9986 α β γ δ z w) = auxDef_9986 (φ α) (φ β) (φ γ) (φ δ) (φ z) (φ w) := by
  simp [auxDef_9986]

private theorem aux_le_lem_6996 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 ^ (2 * G (G g) + 1) ≤ G' g := by
  have hG := h.1
  have hb : G (G g) ≤ G^[2] g := le_rfl
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.aux_le_lem_4309 g) (by norm_num))
  have h3 : 3 ≤ G^[4] g := le_trans (by norm_num) (hG.up (hG.aux_le_lem_4309 g) (by norm_num))
  exact h.le (hG.aux_sym_32 h3 (hG.aux_sym_266 (hG.aux_sym_351 h2 hb) h1)) (by norm_num)

theorem aux_lem_12141 : auxDef_9834 := by
  intro G G' hL hD hC hQ hF g S p hS hp hp0 hp1 hp2
  obtain ⟨hinj, hpS, hpd⟩ := hp
  have aux_sym_6653 : ∀ i, AuxNs654 g (p i) 0 := fun i => by rw [← hp0]; exact hpd i 0
  have aux_sym_1538 : ∀ i, AuxNs654 g (p i) 1 := fun i => by rw [← hp1]; exact hpd i 1
  have h_step_42514 : (0 : ℂ) ∈ S := by rw [← hp0]; exact hpS 0
  have h_step_46688 : (1 : ℂ) ∈ S := by rw [← hp1]; exact hpS 1
  obtain ⟨F, _, _, τ, φ, h_step_9688, h_step_54477, h_step_11359, h_step_43670⟩ :=
    hQ g S (p 2) hS h_step_42514 h_step_46688 (hpS 2) hp2 (aux_sym_6653 2) (aux_sym_1538 2)
  choose q hq using fun i => Set.mem_range.mp (h_step_11359 (hpS i))
  have hT : algHomDef_70 τ (φ ⁻¹' S) := by
    intro x hx y hy
    obtain ⟨t, hdist⟩ := hS _ hx _ hy
    refine ⟨t, φ.injective ?_⟩
    rw [map_mul, h_step_54477, map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hdist]
    simp
  have h_step_38262 : ∀ i, q i ∈ φ ⁻¹' S := fun i => by
    rw [Set.mem_preimage, hq]
    exact hpS i
  have h_step_26535 : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have h_step_19629 : ∀ i, ht (q i) ≤ G g := fun i =>
    h_step_43670 _ (by rw [hq]; exact aux_sym_6653 i) (by rw [hq]; exact aux_sym_1538 i)
  have h_step_42453 : ∀ x ∈ φ ⁻¹' S, ht x ≤ G (G g) → ∀ i, AuxNs654 (G' g) (φ x) (p i) := by
    intro x hx hxh i
    have hb : (G g : ℝ) ≤ G (G g) := by exact_mod_cast (hL.1.aux_sym_117 _).le
    obtain ⟨t, hdist⟩ := hS _ hx _ (hpS i)
    rw [← hq i]
    refine (hD F τ φ h_step_54477 _ x (q i) hxh ((h_step_19629 i).trans hb) ⟨t, ?_⟩).mono (aux_le_lem_6996 hL g)
    rw [Complex.dist_eq, hq, hdist]
  rcases hF (G g) F τ (φ ⁻¹' S) q h_step_9688 hT h_step_26535 h_step_38262 h_step_19629 with
    aux_sym_3246 | ⟨α, β, γ, δ, aux_sym_8036, ⟨e, he⟩, hoff⟩
  · left
    intro z hz i
    obtain ⟨x, rfl⟩ := h_step_11359 hz
    exact h_step_42453 x hz (aux_sym_3246 x hz) i
  right
  have h_step_2799 : ∀ x, auxDef_9986 α β γ δ x (τ x) = 0 →
      auxDef_9986 (φ α) (φ β) (φ γ) (φ δ) (φ x) (starRingEnd ℂ (φ x)) = 0 := fun x h => by
    rw [← h_step_54477, ← eq_of_ring_hom_lem_108, h, map_zero]
  have hne' : φ α ≠ 0 ∨ φ β ≠ 0 ∨ φ γ ≠ 0 ∨ φ δ ≠ 0 := by
    simpa only [map_ne_zero] using aux_sym_8036
  have aux_sym_3145 : φ (q (e 0)) ≠ φ (q (e 1)) := fun h => by
    simpa using e.injective (h_step_26535 (φ.injective h))
  obtain ⟨Γ, hΓ, hon⟩ := hC _ _ _ _ _ _ hne' aux_sym_3145 (h_step_2799 _ (he 0)) (h_step_2799 _ (he 1))
  refine ⟨Γ, hΓ, ⟨e, fun k => ?_⟩, ?_⟩
  · rw [← hq]
    exact hon _ (h_step_2799 _ (he k))
  · rintro z ⟨hz, h_step_13574⟩ i
    obtain ⟨x, rfl⟩ := h_step_11359 hz
    exact h_step_42453 x hz (hoff x hz fun h => h_step_13574 (hon _ (h_step_2799 x h))) i

end AuxNs3019.AuxNs1893
