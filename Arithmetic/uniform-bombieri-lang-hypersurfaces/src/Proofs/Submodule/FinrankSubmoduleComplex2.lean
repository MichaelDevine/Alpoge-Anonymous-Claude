import Proofs.General.AuxLemmas772

noncomputable section

open Filter Set Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_lem_23556 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {L : X → ℝ}
    (hL : U.AuxNs179 L) : U.AuxNs627 L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem norm_exp_le_of_finrank_lem (aux_sym_8186 : AuxNs263) {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n}
    {L : X → ℝ} {K K' : Set (AuxStruct22 n)} {C₀ C₁ c : ℝ} (hU : U.auxDef_10289) (hL : U.AuxNs179 L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.AuxNs151 π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).aux_decl_379 (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).aux_sym_124 ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (h_step_12170 : ∀ (X : Type) [TopologicalSpace X] (U' : aux_sym_2191 X n) (V : Submodule ℂ (X → ℂ)), U'.mvpolyEvalDef_9 →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.aux_sym_8435 f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.aux_sym_124 ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.aux_sym_377 * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.AuxNs151 π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).aux_decl_379 (L ∘ π))) :
    ∃ f ∈ (U.pull π).aux_decl_379 (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.aux_sym_377 * ‖f w‖ ^ 2 := by
  have hcov := aux_sym_8186.cover n X X' U π e hU.1 hπ
  have h_step_37212 : (U.pull π).mvpolyEvalDef_9 := hcov.1
  have h_step_6903 : (U.pull π).AuxNs627 (L ∘ π) := hcov.2.2.2.2.2.1 L (aux_lem_23556 hL)
  have hfin := ((aux_sym_8186.fld_1041 n X' (U.pull π) h_step_37212).2 (L ∘ π) h_step_6903).2.1
  have h_step_26873 := (aux_sym_8186.mass n X' (U.pull π) h_step_37212).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).aux_decl_379 (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).aux_decl_379 (L ∘ π) := fun f hf => (Set.ext_iff.1 h_step_26873 f).1 hf
  have aux_sym_6647 : ∀ f ∈ (U.pull π).aux_decl_379 (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
    intro f hf h_step_17180
    have h0 := hbound X' π e 0 hπ le_rfl f hf (fun ξ hξ => by
      refine le_of_eq (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_)
      have h_step_43403 : (U.pull π).p z ∈ K := (show (U.pull π).p z = ξ from hz.2) ▸ hξ
      simp [h_step_17180 z hz.1 h_step_43403])
    funext z
    by_cases hz : π z ∈ U.Ω
    · have h1 := h0 (π z) hz {z} (by simp)
      simpa using h1
    · exact hf.2.1 z hz
  have hV0 : V ≠ ⊥ := by
    intro hbot
    have h1 : (dim ((U.pull π).aux_decl_379 (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, h_step_6581, hK1, w, hw, h_step_36820, hrank⟩ := h_step_12170 X' (U.pull π) V h_step_37212 rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, aux_sym_6647 f (hmem f hf)⟩
  have hfb := hmem f h_step_6581
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, h_step_36820, ?_⟩
  have aux_sym_8921 : ((U.pull π).aux_sym_377 : ℝ) = e * U.aux_sym_377 := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.aux_sym_377 * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).aux_sym_377 * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.aux_sym_377 * ‖f w‖ ^ 2) := by rw [aux_sym_8921]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem aux_lem_23231 : auxDef_13112 := by
  intro aux_sym_8186 h_step_19381 h_step_6070 h_step_12986 h_step_53029 n d A X Z h_step_54141 h_step_41108 h_step_26969 U y π ι L c hU hy hinj aux_sym_3375 hL hc h_step_25427
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := h_step_6070 n X U L hU hL
  obtain ⟨K', C₁, hK', h_step_12170⟩ := h_step_12986 n U.Δ K hK
  have hcover : ∀ j, U.AuxNs151 ((A.F j).proj y) (A.F j).deg := fun j => (h_step_19381 d X y hy hinj).1 (A.F j) n U
  have h_step_6366 : ∀ j, ∃ f : (A.F j).Over y → ℂ, f ∈ (U.pull ((A.F j).proj y)).aux_decl_379 (L ∘ (A.F j).proj y) ∧
      (∀ x ∈ U.Ω, ∀ B : Finset ((A.F j).Over y), (∀ z ∈ B, (A.F j).proj y z = x) →
        ∑ z ∈ B, ‖f z‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).aux_decl_379 (L ∘ (A.F j).proj y)) →
        ∃ w, (A.F j).proj y w ∈ U.Ω ∧ U.p ((A.F j).proj y w) ∈ K' ∧ c ≤ C₁ * U.aux_sym_377 * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).aux_decl_379 (L ∘ (A.F j).proj y))
    · obtain ⟨f, hf, hb, hw⟩ :=
        norm_exp_le_of_finrank_lem aux_sym_8186 hU hL hbound h_step_12170 (A.F j).deg_pos (hcover j) hc hj
      exact ⟨f, hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩
    · refine ⟨0, ⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun h => absurd h hj⟩
  choose f hfb h_step_40648 h_step_39643 using h_step_6366
  have hq : ∀ j (z : Z), y (π z) = (A.F j).q (A.r j (ι z)) := fun j z => by
    rw [(A.quotient j).2.2.1 (ι z)]; exact (aux_sym_3375.2.2.2 z).symm
  let φ : ∀ j, Z → (A.F j).Over y := fun j z => ⟨(π z, A.r j (ι z)), hq j z⟩
  let s : ℕ → Z → ℂ := fun j z => f j (φ j z)
  have h_step_16802 : AuxNs186 A.G π U.Ω :=
    { covering := fun x _ => aux_sym_3375.1.covering x (mem_univ x)
      cont := aux_sym_3375.1.cont
      inv := aux_sym_3375.1.inv
      surj := fun x _ => aux_sym_3375.1.surj x (mem_univ x)
      trans := fun z z' _ h => aux_sym_3375.1.trans z z' (mem_univ _) h }
  have h_step_38609 : Continuous π := continuousOn_univ.1 (by simpa using aux_sym_3375.1.covering.continuousOn)
  have h_step_36079 : ContinuousOn L U.Ω :=
    ((aux_sym_8186.aux_sym_11016 n X U hU.1).2.2.2.2.2.2.2.2 L (aux_lem_23556 hL)).1
  have h_step_52819 : ∀ j, (U.pull π).aux_sym_8435 (s j) := by
    intro j O σ hσ
    have hφ : Continuous (φ j) := (h_step_38609.prodMk ((A.quotient j).1.comp aux_sym_3375.2.1)).subtype_mk (hq j)
    have h_step_16355 : (U.pull ((A.F j).proj y)).auxDef_2664 O (φ j ∘ σ) :=
      ⟨hσ.1, hφ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    exact (hfb j).1 O (φ j ∘ σ) h_step_16355
  have hsum : ∀ B : Finset A.G, ∀ᶠ j in atTop, ∀ (k : A.G) z, π z ∈ U.Ω →
      ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (π z)) := by
    intro B
    have h_step_16059 : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → p.1 * p.2⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (A.residual.2 _ (by rwa [Ne, mul_inv_eq_one])).mono fun _ h _ => h
    filter_upwards [(eventually_all_finset _).2 h_step_16059] with j hj k z hz
    have h_step_20685 : Set.InjOn (fun g => φ j ((k * g) • z)) B := by
      intro g hg g' hg' heq
      by_contra aux_sym_8036
      refine hj (g, g') (Finset.mk_mem_product hg hg') aux_sym_8036 ?_
      have h1 : A.r j (ι ((k * g) • z)) = A.r j (ι ((k * g') • z)) :=
        congrArg (fun w : (A.F j).Over y => w.1.2) heq
      simp only [aux_sym_3375.2.2.1] at h1
      have h2 : A.r j (((k * g) * (k * g')⁻¹) • ((k * g') • ι z)) = A.r j ((k * g') • ι z) := by
        rw [smul_smul, inv_mul_cancel_right]; exact h1
      have h3 := (A.quotient j).2.2.2 _ _ h2
      have h4 := (A.residual.1 j).1.conj_mem _ h3 k⁻¹
      have h5 : g * g'⁻¹ = k⁻¹ * ((k * g) * (k * g')⁻¹) * k⁻¹⁻¹ := by group
      rw [h5]; exact h4
    have hB : ∀ w ∈ B.image (fun g => φ j ((k * g) • z)), (A.F j).proj y w = π z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact aux_sym_3375.1.inv _ _
    calc ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 = ∑ w ∈ B.image (fun g => φ j ((k * g) • z)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) h_step_20685).symm
      _ ≤ max C₀ 0 * Real.exp (L (π z)) := h_step_40648 j (π z) hz _ hB
  have hM : 0 < C₁ * U.aux_sym_377 := by
    obtain ⟨j, hj⟩ := h_step_25427.exists
    obtain ⟨w, -, -, hw⟩ := h_step_39643 j hj
    by_contra hneg
    have : C₁ * U.aux_sym_377 * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * U.aux_sym_377)) := Real.sqrt_pos.2 (div_pos hc hM)
  have h_step_37040 : ∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K' ∧ Real.sqrt (c / (C₁ * U.aux_sym_377)) ≤ ‖s j z‖ := by
    refine h_step_25427.mono fun j hj => ?_
    obtain ⟨w, h_step_45681, hwK, hwc⟩ := h_step_39643 j hj
    obtain ⟨z₀, hz₀⟩ := aux_sym_3375.1.surj ((A.F j).proj y w) (mem_univ _)
    obtain ⟨e, he⟩ := (A.quotient j).2.1 w.1.2
    have h_step_12378 : A.q e = A.q (ι z₀) := by
      rw [← (A.quotient j).2.2.1 e, he, aux_sym_3375.2.2.2 z₀, hz₀]; exact w.2.symm
    obtain ⟨g, hg, -⟩ := A.principal.trans (ι z₀) e (by rw [aux_sym_3375.2.2.2 z₀]; exact hinj _) h_step_12378
    have hφw : φ j (g • z₀) = w := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (aux_sym_3375.1.inv g z₀).trans hz₀
      · change A.r j (ι (g • z₀)) = w.1.2
        rw [aux_sym_3375.2.2.1, hg, he]
    refine ⟨g • z₀, ?_, ?_, ?_⟩
    · rw [aux_sym_3375.1.inv]; rw [hz₀]; exact h_step_45681
    · rw [aux_sym_3375.1.inv]; rw [hz₀]; exact hwK
    · change Real.sqrt (c / (C₁ * U.aux_sym_377)) ≤ ‖f j (φ j (g • z₀))‖
      rw [hφw]
      have hle : c / (C₁ * U.aux_sym_377) ≤ ‖f j w‖ ^ 2 := by
        rw [div_le_iff₀ hM]; linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact h_step_53029 n X Z A.G U π L K' (max C₀ 0) (Real.sqrt (c / (C₁ * U.aux_sym_377))) s hU.1 h_step_16802 h_step_36079 hK' hc' h_step_52819
    hsum h_step_37040

end aux_sym_5167.aux_sym_7962.Order
