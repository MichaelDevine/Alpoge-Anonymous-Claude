import Proofs.General.AuxLemmas812

noncomputable section

open Filter Set Topology aux_sym_5167.aux_sym_7962.Order

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open AuxNs5459 (AuxStruct22)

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

theorem aux_lem_25275 : auxDef_14279 := by
  intro aux_sym_8186 h_step_6070 h_step_12986 h_step_53029 h_step_14446 X h_step_54141 A i k V L c hV hL hc h_step_25427
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := h_step_6070 k (A.AuxNs345 i) V L hV hL
  obtain ⟨K', C₁, hK', h_step_12170⟩ := h_step_12986 k V.Δ K hK
  have hcover : ∀ j (h : i ≤ j), V.AuxNs151 (A.aux_sym_302 h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((h_step_14446 X A j).2.2.2.2.2 i h).2.2 k V
  have hrel : ∀ j, i ≤ j → 0 < (A.N j).relIndex (A.N i) ∧
      ((A.N j).relIndex (A.N i) : ℝ) ≤ (A.N j).index := by
    intro j h
    have hmul := Subgroup.relIndex_mul_index (A.anti h)
    have hj := (h_step_14446 X A j).1
    have hi := (h_step_14446 X A i).1
    refine ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega, ?_⟩
    rw [← hmul]; exact_mod_cast Nat.le_mul_of_pos_right _ hi
  have h_step_6366 : ∀ j, ∃ f : A.AuxNs345 j → ℂ, (¬ i ≤ j → f = 0) ∧ ∀ h : i ≤ j,
      f ∈ (V.pull (A.aux_sym_302 h)).aux_decl_379 (L ∘ A.aux_sym_302 h) ∧
      (∀ x ∈ V.Ω, ∀ B : Finset (A.AuxNs345 j), (∀ w ∈ B, A.aux_sym_302 h w = x) →
        ∑ w ∈ B, ‖f w‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.N j).index ≤ dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 (L ∘ A.aux_sym_302 h)) →
        ∃ w, A.aux_sym_302 h w ∈ V.Ω ∧ V.p (A.aux_sym_302 h w) ∈ K' ∧ c ≤ C₁ * V.aux_sym_377 * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 (L ∘ A.aux_sym_302 h))
    · obtain ⟨h, hdim⟩ := hj
      obtain ⟨he, hle⟩ := hrel j h
      obtain ⟨f, hf, hb, hw⟩ := norm_exp_le_of_finrank_lem aux_sym_8186 hV hL hbound h_step_12170 he (hcover j h) hc
        ((mul_le_mul_of_nonneg_left hle hc.le).trans hdim)
      exact ⟨f, fun hn => absurd h hn, fun _ => ⟨hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩⟩
    · refine ⟨0, fun _ => rfl, fun h => ⟨⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun hd => absurd ⟨h, hd⟩ hj⟩⟩
  choose f aux_sym_706 hf using h_step_6366
  let s : ℕ → A.Z → ℂ := fun j z => f j (Quotient.mk'' z)
  have h_step_4792 := (h_step_14446 X A i).2.2.2.1
  have h_step_16802 : AuxNs186 (A.N i) (Quotient.mk'' : A.Z → A.AuxNs345 i) V.Ω :=
    { covering := fun x _ => h_step_4792.covering x (mem_univ x)
      cont := h_step_4792.cont
      inv := h_step_4792.inv
      surj := fun x _ => h_step_4792.surj x (mem_univ x)
      trans := fun z z' _ h => h_step_4792.trans z z' (mem_univ _) h }
  have h_step_36079 : ContinuousOn L V.Ω :=
    ((aux_sym_8186.aux_sym_11016 k (A.AuxNs345 i) V hV.1).2.2.2.2.2.2.2.2 L (aux_lem_23556 hL)).1
  have h_step_52819 : ∀ j, (V.pull (Quotient.mk'' : A.Z → A.AuxNs345 i)).aux_sym_8435 (s j) := by
    intro j O σ hσ
    by_cases hij : i ≤ j
    · have aux_sym_1068 : Continuous (Quotient.mk'' : A.Z → A.AuxNs345 j) := continuous_quotient_mk'
      have h_step_16355 : (V.pull (A.aux_sym_302 hij)).auxDef_2664 O ((Quotient.mk'' : A.Z → A.AuxNs345 j) ∘ σ) :=
        ⟨hσ.1, aux_sym_1068.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact ((hf j hij).1).1 O _ h_step_16355
    · have h0 : s j = 0 := funext fun z => by simp [s, aux_sym_706 j hij]
      rw [h0]; exact differentiableOn_const 0
  have hsum : ∀ B : Finset (A.N i), ∀ᶠ j in atTop, ∀ (a : A.N i) z, (Quotient.mk'' z : A.AuxNs345 i) ∈ V.Ω →
      ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := by
    intro B
    have h_step_16059 : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → (p.1 : A.G) * (p.2 : A.G)⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · refine (A.residual.2 _ ?_).mono fun _ h _ => h
        rw [Ne, mul_inv_eq_one]; exact fun h => hp (Subtype.ext h)
    filter_upwards [eventually_ge_atTop i, (eventually_all_finset _).2 h_step_16059] with j hij hj a z hz
    have h_step_20685 : Set.InjOn (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.AuxNs345 j)) B := by
      intro g hg g' hg' heq
      by_contra aux_sym_8036
      refine hj (g, g') (Finset.mk_mem_product hg hg') aux_sym_8036 ?_
      obtain ⟨m, hm⟩ := Quotient.exact heq
      have h1 : ((m : A.G) * ((a * g' : A.N i) : A.G)) • z = ((a * g : A.N i) : A.G) • z := by
        rw [mul_smul]; exact hm
      have h2 := (A.principal.trans z (((a * g : A.N i) : A.G) • z) (mem_univ _)
        (A.principal.inv _ z)).unique h1 rfl
      have h3 : (m : A.G) = (a : A.G) * ((g : A.G) * (g' : A.G)⁻¹) * (a : A.G)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq.2 h2, Subgroup.coe_mul, Subgroup.coe_mul]; group
      have h4 := (A.residual.1 j).1.conj_mem _ (h3 ▸ m.2) (a : A.G)⁻¹
      simpa [mul_assoc] using h4
    have hB : ∀ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.AuxNs345 j)),
        A.aux_sym_302 hij w = Quotient.mk'' z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact h_step_4792.inv _ _
    calc ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2
          = ∑ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.AuxNs345 j)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) h_step_20685).symm
      _ ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := ((hf j hij).2.1) _ hz _ hB
  have hM : 0 < C₁ * V.aux_sym_377 := by
    obtain ⟨j, h, hd⟩ := h_step_25427.exists
    obtain ⟨w, -, -, hw⟩ := (hf j h).2.2 hd
    by_contra hneg
    have : C₁ * V.aux_sym_377 * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * V.aux_sym_377)) := Real.sqrt_pos.2 (div_pos hc hM)
  have h_step_37040 : ∃ᶠ j in atTop, ∃ z, (Quotient.mk'' z : A.AuxNs345 i) ∈ V.Ω ∧ V.p (Quotient.mk'' z) ∈ K' ∧
      Real.sqrt (c / (C₁ * V.aux_sym_377)) ≤ ‖s j z‖ := by
    refine h_step_25427.mono fun j ⟨h, hd⟩ => ?_
    obtain ⟨w, h_step_45681, hwK, hwc⟩ := (hf j h).2.2 hd
    obtain ⟨z, rfl⟩ := Quotient.mk''_surjective w
    refine ⟨z, h_step_45681, hwK, ?_⟩
    have hle : c / (C₁ * V.aux_sym_377) ≤ ‖f j (Quotient.mk'' z)‖ ^ 2 := by
      rw [div_le_iff₀ hM]; linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact h_step_53029 k (A.AuxNs345 i) A.Z (A.N i) V Quotient.mk'' L K' (max C₀ 0) (Real.sqrt (c / (C₁ * V.aux_sym_377))) s hV.1
    h_step_16802 h_step_36079 hK' hc' h_step_52819 hsum h_step_37040

end aux_sym_5167.aux_sym_7962.AuxNs896
