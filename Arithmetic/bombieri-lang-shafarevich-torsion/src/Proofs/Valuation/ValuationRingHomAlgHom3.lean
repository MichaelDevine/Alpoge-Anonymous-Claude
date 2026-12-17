module
public import Proofs.General.AuxDefs20

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal

namespace AuxNs972

def valuationRingHomSubringDef {A Ψ : Type} [CommRing A] [Field Ψ] (W : Valuation Ψ ℝ≥0) (σ τ : A →+* Ψ) (I : Set ℝ≥0)
    (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I) : Subring A where
  carrier := {a | W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I}
  mul_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul]; exact mul_le_one' ha hb
    · rw [map_mul, map_mul]; exact mul_le_one' ha' hb'
    · refine hI ?_ (hmax _ he _ hd)
      rw [map_mul, map_mul, show σ a * σ b - τ a * τ b = σ a * (σ b - τ b) + (σ a - τ a) * τ b by ring]
      refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_left zero_le ha
      · rw [map_mul]; exact mul_le_of_le_one_right zero_le hb'
  one_mem' := ⟨by simp, by simp, by simpa using h0⟩
  add_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add]; exact Valuation.map_add_le _ ha hb
    · rw [map_add]; exact Valuation.map_add_le _ ha' hb'
    · refine hI ?_ (hmax _ hd _ he)
      rw [map_add, map_add, show σ a + σ b - (τ a + τ b) = (σ a - τ a) + (σ b - τ b) by ring]
      exact Valuation.map_add _ _ _
  zero_mem' := ⟨by simp, by simp, by simpa using h0⟩
  neg_mem' := by
    intro a ⟨ha, ha', hd⟩
    refine ⟨by rwa [map_neg, Valuation.map_neg], by rwa [map_neg, Valuation.map_neg], ?_⟩
    rwa [map_neg, map_neg, show -σ a - -τ a = -(σ a - τ a) by ring, Valuation.map_neg]

theorem le_of_valuation_ring_hom_lem_6 {A Ψ : Type} [Field A] [Algebra aux_sym_7787 A] [Field Ψ] {W : Valuation Ψ ℝ≥0}
    {σ τ : A →+* Ψ} {I : Set ℝ≥0} (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I)
    (h1 : ∀ r ∈ I, r < 1) {S : Set A} (hF : AuxNs5502 (W.comap τ) Set.univ S)
    (hS : ∀ a ∈ S, W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I) {x : A} (hx : W (τ x) ≤ 1) :
    W (σ x) ≤ 1 ∧ W (τ x) ≤ 1 ∧ W (σ x - τ x) ∈ I := by
  have mem : ∀ y ∈ Subring.closure S, W (σ y) ≤ 1 ∧ W (τ y) ≤ 1 ∧ W (σ y - τ y) ∈ I := fun y hy =>
    (Subring.closure_le (t := valuationRingHomSubringDef W σ τ I hI h0 hmax)).2 hS hy
  obtain ⟨a, ha, b, hb, hb1, hab⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  obtain ⟨h_step_12232, -, aux_sym_5150⟩ := mem a ha
  obtain ⟨-, -, aux_sym_7917⟩ := mem b hb
  have h_step_20271 : W (σ b) = 1 := by
    rw [show σ b = (σ b - τ b) + τ b by ring, Valuation.map_add_eq_of_lt_right, hb1]
    rw [hb1]; exact h1 _ aux_sym_7917
  have hσ : σ x * σ b = σ a := by rw [← map_mul, hab]
  have hτ : τ x * τ b = τ a := by rw [← map_mul, hab]
  refine ⟨?_, hx, hI ?_ (hmax _ aux_sym_7917 _ aux_sym_5150)⟩
  · have := congrArg W hσ
    rw [map_mul, h_step_20271, mul_one] at this
    exact this ▸ h_step_12232
  · have e : (σ x - τ x) * (σ b * τ b) = σ a * (τ b - σ b) + (σ a - τ a) * σ b := by
      rw [← hσ, ← hτ]; ring
    have := congrArg W e
    rw [map_mul, map_mul, h_step_20271, hb1, mul_one, mul_one] at this
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, Valuation.map_sub_swap]; exact mul_le_of_le_one_left zero_le h_step_12232
    · rw [map_mul, h_step_20271, mul_one]

theorem aux_lem_24913 {F E Ω Ψ : Type} [Field F] [Field E] [Field Ω] [Field Ψ] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E]
    [Algebra aux_sym_7787 Ω] [Algebra aux_sym_7787 Ψ] {s : aux_sym_3292} {W : Valuation Ψ ℝ≥0} {e : Ω →ₐ[aux_sym_7787] Ψ} {b : E →ₐ[aux_sym_7787] Ψ}
    (h : aux_sym_311 s W e b) (k : F →ₐ[aux_sym_7787] Ω) : aux_sym_311 s W (e.comp k) b := by
  intro n x hx y
  exact h n (k ∘ x) (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem of_valuation_alg_hom_lem {F E Φ Ψ : Type} [Field F] [Field E] [Field Φ] [Field Ψ] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E]
    [Algebra aux_sym_7787 Φ] [Algebra aux_sym_7787 Ψ] {s : aux_sym_3292} {W : Valuation Ψ ℝ≥0} (l : Φ →ₐ[aux_sym_7787] Ψ) {a : F →ₐ[aux_sym_7787] Φ}
    {b : E →ₐ[aux_sym_7787] Φ} (h : aux_sym_311 s W (l.comp a) (l.comp b)) : aux_sym_311 s (aux_sym_6637 W l) a b := by
  intro n x hx y
  simpa [map_sum, map_mul] using h n x (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem of_valuation_alg_hom_lem_4 {Φ Ψ : Type} [Field Φ] [Field Ψ] [Algebra aux_sym_7787 Φ] [Algebra aux_sym_7787 Ψ] {s : aux_sym_3292}
    {W : Valuation Ψ ℝ≥0} (hW : valuationAlgHomNnrealDef s W) (l : Φ →ₐ[aux_sym_7787] Ψ) : valuationAlgHomNnrealDef s (aux_sym_6637 W l) :=
  ⟨fun c => by simpa using hW.1 c, fun x => by simpa using hW.2 (l x)⟩

theorem eq_of_valuation_alg_hom_lem_7 {F Φ Ψ : Type} [Field F] [Field Φ] [Field Ψ] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Φ] [Algebra aux_sym_7787 Ψ]
    (W : Valuation Ψ ℝ≥0) (l : Φ →ₐ[aux_sym_7787] Ψ) (a : F →ₐ[aux_sym_7787] Φ) : aux_sym_6637 (aux_sym_6637 W l) a = aux_sym_6637 W (l.comp a) :=
  Valuation.ext fun _ => rfl

end AuxNs972

open AuxNs972 in
public theorem aux_lem_21084 : AuxNs3212 := by
  intro _ hP hC hL hR _ hE h_step_16102 h_step_19766 F _ _ G s g Ω _ _ w₀ u u' x hw₀ hu' hcu hcx hcong H
  obtain ⟨T, hT⟩ := id hcx
  obtain ⟨Ψ, _, _, b', e, hbe⟩ := (hP F Ω).1 g T hT.frame.basis
  obtain ⟨W, hW, h_step_39649, h_step_10076, h_step_31574⟩ := hE F Ω Ψ b' e s g x w₀ hbe hcx hw₀
  have h_step_38980 : ∀ y, W (e y) = w₀ y := fun y => by rw [← h_step_10076]; rfl
  have hu'' : ∀ f, w₀ (u' f) = w₀ (u f) := fun f => DFunLike.congr_fun hu' f
  have h_step_51927 : aux_sym_311 s W e b' := (hL F Ω Ψ b' e s W hW h_step_31574).1
  have h_step_30624 : ∀ k : F →ₐ[aux_sym_7787] Ω, aux_sym_6637 W (e.comp k) = aux_sym_6637 w₀ k := fun k =>
    Valuation.ext fun f => h_step_38980 (k f)
  obtain ⟨τ₁, h_step_46062, h_step_20586, pt₁⟩ := h_step_19766 F G s g T Ω Ψ b' e u hT.frame.basis hbe
  obtain ⟨τ₂, h_step_37264, -, pt₂⟩ := h_step_19766 F G s g T Ω Ψ b' e u' hT.frame.basis hbe
  obtain ⟨c, hc⟩ : ∃ c, c = (τ₁ : Ψ →ₐ[aux_sym_7787] Ψ).comp b' := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Ψ ≃ₐ[aux_sym_7787] Ψ, τ = τ₁.symm.trans τ₂ := ⟨_, rfl⟩
  rw [← hc] at h_step_20586 pt₁
  have h_step_13612 : (τ : Ψ →ₐ[aux_sym_7787] Ψ).comp c = (τ₂ : Ψ →ₐ[aux_sym_7787] Ψ).comp b' := by
    ext f; subst hτ hc; simp
  have fix : ∀ y, τ (e y) = e y := fun y => by
    have h : τ₁.symm (e y) = e y := τ₁.symm_apply_eq.2 (h_step_46062 y).symm
    rw [hτ, AlgEquiv.trans_apply, h, h_step_37264]
  obtain ⟨Φ, _, _, i₁, i₂, h12⟩ := (hP F F).1 g T hT.frame.basis
  have lift : ∀ k : F →ₐ[aux_sym_7787] Ω, aux_sym_6637 w₀ k = aux_sym_6637 w₀ u →
      ∃ l : Φ →ₐ[aux_sym_7787] Ψ, l.comp i₁ = e.comp k ∧ l.comp i₂ = b' := by
    intro k hk
    have hd := (hL F F Ψ (e.comp k) b' s W hW (aux_lem_24913 h_step_51927 k)).2.2 g (by rw [h_step_30624, hk]; exact hcu)
    exact ((hP F F).2 Ψ (e.comp k) b').2.2 Φ i₁ i₂ h12 hd
  obtain ⟨l, hl₁, hl₂⟩ := lift u rfl
  obtain ⟨l', hl'₁, hl'₂⟩ := lift u' hu'
  obtain ⟨μ, hμ, -⟩ := G.add i₁ i₂ (((hP F F).2 Φ i₁ i₂).2.1.1 h12).1
  have h_step_32383 : l.comp μ = c := G.injective _ _ (by
    rw [← G.map_pt l μ, hμ, map_add, G.map_pt l i₁, G.map_pt l i₂, hl₁, hl₂, pt₁, add_comm])
  have h_step_40675 : l'.comp μ = (τ₂ : Ψ →ₐ[aux_sym_7787] Ψ).comp b' := G.injective _ _ (by
    rw [← G.map_pt l' μ, hμ, map_add, G.map_pt l' i₁, G.map_pt l' i₂, hl'₁, hl'₂, pt₂, add_comm])
  have h_step_23358 : aux_sym_311 s (aux_sym_6637 W l) i₁ i₂ := of_valuation_alg_hom_lem l (by rw [hl₁, hl₂]; exact aux_lem_24913 h_step_51927 u)
  have h₁ : aux_sym_6637 (aux_sym_6637 W l) i₁ = aux_sym_6637 w₀ u := by rw [eq_of_valuation_alg_hom_lem_7, hl₁, h_step_30624]
  have h₂ : aux_sym_6637 (aux_sym_6637 W l) i₂ = x := by rw [eq_of_valuation_alg_hom_lem_7, hl₂, h_step_39649]
  obtain ⟨h_step_8752, h_step_12597⟩ := hR F F Φ i₁ i₂ s (aux_sym_6637 W l) (of_valuation_alg_hom_lem_4 hW l) g h12 (h₁ ▸ hcu) h_step_23358
  obtain ⟨h_step_49530, h_step_26344⟩ := H Φ i₁ i₂ μ h12 hμ (aux_sym_6637 W l) (h_step_12597 (by rw [h₂]; exact hT.place)) h_step_23358 h₁ h₂
  rw [eq_of_valuation_alg_hom_lem_7, h_step_32383] at h_step_26344
  have h_step_49216 : aux_sym_311 s W c e := by
    have := h_step_16102 F Ω Ψ b' e s W hW g Φ i₁ i₂ μ l u h12 hl₁ hl₂ (by rw [h_step_39649]; exact hcx)
      (by rw [h_step_32383]; exact h_step_26344) h_step_31574 h_step_49530
    rwa [h_step_32383] at this
  have hΦ : ∀ z, W (l z) ≤ 1 → W (l' z) ≤ 1 ∧ W (l' z - l z) < 1 := by
    intro z hz
    have := le_of_valuation_ring_hom_lem_6 (σ := (l' : Φ →+* Ψ)) (τ := (l : Φ →+* Ψ)) (isLowerSet_Iio 1)
      (show (0 : ℝ≥0) < 1 from zero_lt_one) (fun r hr r' hr' => max_lt hr hr') (fun r hr => hr) h_step_8752 ?_ hz
    · exact ⟨this.1, this.2.2⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have e₁ : l (i₁ f) = e (u f) := DFunLike.congr_fun hl₁ f
      have e₂ : l' (i₁ f) = e (u' f) := DFunLike.congr_fun hl'₁ f
      have hf' : w₀ (u f) ≤ 1 := by rw [← h_step_38980, ← e₁]; exact hf
      show W (l' (i₁ f)) ≤ 1 ∧ W (l (i₁ f)) ≤ 1 ∧ W (l' (i₁ f) - l (i₁ f)) < 1
      rw [e₁, e₂, ← map_sub]
      simp only [h_step_38980, hu'']
      exact ⟨hf', hf', hcong f hf'⟩
    · have e₁ : l (i₂ f) = b' f := DFunLike.congr_fun hl₂ f
      have e₂ : l' (i₂ f) = b' f := DFunLike.congr_fun hl'₂ f
      have hf' : W (b' f) ≤ 1 := by rw [← e₁]; exact hf
      show W (l' (i₂ f)) ≤ 1 ∧ W (l (i₂ f)) ≤ 1 ∧ W (l' (i₂ f) - l (i₂ f)) < 1
      rw [e₁, e₂, sub_self, map_zero]
      exact ⟨hf', hf', zero_lt_one⟩
  obtain ⟨S, hS1, h_step_48384⟩ := (hC F s (aux_sym_6637 W c)).2 g h_step_26344
  have gen : ∀ f ∈ S, W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) < 1 := by
    intro f hf
    have h1 : τ (c f) = l' (μ f) := (DFunLike.congr_fun h_step_13612 f).trans (DFunLike.congr_fun h_step_40675 f).symm
    have h2 : c f = l (μ f) := (DFunLike.congr_fun h_step_32383 f).symm
    rw [h1, h2]
    exact hΦ (μ f) (by rw [← h2]; exact hS1 f hf)
  obtain ⟨ρ, h_step_44124⟩ : ∃ ρ, ρ = S.sup fun f => W (τ (c f) - c f) := ⟨_, rfl⟩
  have hρ : ρ < 1 := by rw [h_step_44124]; exact (Finset.sup_lt_iff (by simp)).2 fun f hf => (gen f hf).2
  have hFs : ∀ f, W (c f) ≤ 1 → W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ := by
    intro f hf
    have := le_of_valuation_ring_hom_lem_6 (σ := (τ : Ψ →+* Ψ).comp (c : F →+* Ψ)) (τ := (c : F →+* Ψ))
      (I := Set.Iic ρ) (isLowerSet_Iic ρ) (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr')
      (fun r hr => lt_of_le_of_lt hr hρ) h_step_48384 ?_ hf
    · exact ⟨this.1, this.2.2⟩
    rintro y (hy | ⟨q, hq, rfl⟩)
    · have hy' : y ∈ S := Finset.mem_coe.1 hy
      show W (τ (c y)) ≤ 1 ∧ W (c y) ≤ 1 ∧ W (τ (c y) - c y) ≤ ρ
      exact ⟨(gen y hy').1, hS1 y hy', by rw [h_step_44124]; exact Finset.le_sup (f := fun f => W (τ (c f) - c f)) hy'⟩
    · show W (τ (c (algebraMap aux_sym_7787 F q))) ≤ 1 ∧ W (c (algebraMap aux_sym_7787 F q)) ≤ 1 ∧
        W (τ (c (algebraMap aux_sym_7787 F q)) - c (algebraMap aux_sym_7787 F q)) ≤ ρ
      rw [c.commutes, τ.commutes, sub_self, map_zero, hW.1 q]
      exact ⟨hq, hq, zero_le⟩
  obtain ⟨h_step_30581, -⟩ := hR F Ω Ψ c e s W hW g h_step_20586 h_step_26344 h_step_49216
  have hΨ : ∀ y, W y ≤ 1 → W (τ y - y) ≤ ρ := by
    intro y hy
    have := le_of_valuation_ring_hom_lem_6 (σ := (τ : Ψ →+* Ψ)) (τ := RingHom.id Ψ) (I := Set.Iic ρ) (isLowerSet_Iic ρ)
      (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr') (fun r hr => lt_of_le_of_lt hr hρ)
      (S := c '' {f | W (c f) ≤ 1} ∪ e '' {y | W (e y) ≤ 1}) (by rw [Valuation.comap_id]; exact h_step_30581) ?_ hy
    · exact this.2.2
    rintro _ (⟨f, hf, rfl⟩ | ⟨z, hz, rfl⟩)
    · show W (τ (c f)) ≤ 1 ∧ W (c f) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ
      exact ⟨(hFs f hf).1, hf, (hFs f hf).2⟩
    · show W (τ (e z)) ≤ 1 ∧ W (e z) ≤ 1 ∧ W (τ (e z) - e z) ≤ ρ
      rw [fix, sub_self, map_zero]
      exact ⟨hz, hz, zero_le⟩
  refine ⟨Ψ, inferInstance, inferInstance, W, c, e, τ, ρ, hW, h_step_10076, h_step_49216, h_step_26344, fix, ?_, hρ, ?_⟩
  · rw [h_step_13612, pt₂, pt₁, map_sub, G.map_pt, G.map_pt]; abel
  · intro f
    by_cases hf : f = 0
    · simp [hf]
    obtain ⟨q, hq⟩ := hW.2 f
    have aux_sym_2439 : s.v q ≠ 0 := by rw [← hq]; exact (Valuation.ne_zero_iff W).2 hf
    have ha0 : algebraMap aux_sym_7787 Ψ q ≠ 0 := fun h0 => aux_sym_2439 (by rw [← hW.1 q, h0, map_zero])
    obtain ⟨y, hy⟩ : ∃ y, y = f * (algebraMap aux_sym_7787 Ψ q)⁻¹ := ⟨_, rfl⟩
    have hfy : f = y * algebraMap aux_sym_7787 Ψ q := by rw [hy, inv_mul_cancel_right₀ ha0]
    have hy1 : W y ≤ 1 := le_of_eq (by rw [hy, map_mul, map_inv₀, hq, hW.1 q, mul_inv_cancel₀ aux_sym_2439])
    calc W (τ f - f) = W (τ y - y) * s.v q := by
          rw [hfy, map_mul, τ.commutes, ← sub_mul, map_mul, hW.1 q]
      _ ≤ ρ * W f := by rw [hq]; exact mul_le_mul_of_nonneg_right (hΨ y hy1) zero_le

end aux_sym_5167.aux_sym_6953.AuxNs4104
