import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem AuxNs1351 : auxDef_11825 := by
  intro hc hK hSK aux_sym_10652 k F _ _ _ _ X hg Q
  have hM := hc.aux_sym_7194
  have hA := hc.aux_sym_3120
  have hC := hc.fld_124
  have hV := hc.aux_sym_7926
  have hK0 : ∀ P', Q.AuxNs2755 P' → Q.Y.K P' = 0 := fun P' hm => ((hSK k F X hg Q).2 P' hm).1
  have uniq : ∀ Δ₁ Δ₂ : aux_sym_9762 Q.Φ Q.G, Q.AuxNs463 Δ₁ → Q.AuxNs463 Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂
    by_contra aux_sym_8036
    have hm₁ : ∀ f, Δ₁.aux_decl_218 0 (Q.j f) := h₁.1
    have hm₂ : ∀ f, Δ₂.aux_decl_218 0 (Q.j f) := h₂.1
    obtain ⟨E, hE⟩ : ∃ E : AuxNs84 Q.Φ Q.G, E = (3 : ℤ) • Q.Y.K - Finsupp.single Δ₂ 1 := ⟨_, rfl⟩
    have hg' : (2 : ℤ) ≤ aux_sym_2928 Q.Φ Q.G := by rw [Q.aux_sym_9579]; exact_mod_cast hg
    have aux_sym_8921 : 2 * (aux_sym_2928 Q.Φ Q.G : ℤ) ≤ E.aux_sym_377 := by
      rw [hE, aux_lem_22815, aux_eq_lem_11932, finsupp_eq_lem_38, hc.fld_1093 _ _ Q.Y]
      linarith
    obtain ⟨q, h_step_49614, aux_sym_2439, h_step_49821⟩ := ((hK Q.Φ Q.G Q.Y).2 E).2.2.2.2.1 aux_sym_8921 Δ₁
    have h_step_26162 : E Δ₂ = -1 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₂ h₂.1, Finsupp.single_eq_same]
      norm_num
    have h_step_20940 : E Δ₁ = 0 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₁ h₁.1, Finsupp.single_eq_of_ne aux_sym_8036]
      norm_num
    have hq3 : q ∈ Q.Y.R 3 0 := by
      refine aux_le_lem_9854 hc.aux_sym_3971 ?_ h_step_49614
      rw [Finsupp.le_def]
      intro P
      have h0 : (0 : ℤ) ≤ Finsupp.single Δ₂ 1 P := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      rw [hE, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      linarith
    rw [(aux_sym_10652 k F X hg Q).2.2 3 (by norm_num)] at hq3
    have aux_sym_4918 : ∀ g ∈ Submodule.span Q.Φ (Q.j '' X.R 3 0), Δ₁.aux_decl_218 0 g ∧ Δ₂.aux_decl_218 0 g ∧ Δ₁.val g = Δ₂.val g := by
      intro g hgs
      induction hgs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨hm₁ f, hm₂ f, by rw [h₁.2 f, h₂.2 f]⟩
      | zero =>
        have e₁ := Δ₁.alg_hom_eq_lem_71 hM hA hC hV 0
        have e₂ := Δ₂.alg_hom_eq_lem_71 hM hA hC hV 0
        rw [map_zero] at e₁ e₂
        exact ⟨Δ₁.aux_sym_10205 0, Δ₂.aux_sym_10205 0, by rw [e₁, e₂]⟩
      | add x y _ _ hx hy =>
        exact ⟨hA _ _ Δ₁ 0 _ _ hx.1 hy.1, hA _ _ Δ₂ 0 _ _ hx.2.1 hy.2.1, by
          rw [Δ₁.aux_lem_530 hM hA hC hV hx.1 hy.1, Δ₂.aux_lem_530 hM hA hC hV hx.2.1 hy.2.1, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        have g₁ := Δ₁.aux_sym_1816 hC c
        have g₂ := Δ₂.aux_sym_1816 hC c
        refine ⟨by simpa using Δ₁.aux_sym_1014 hM g₁ hx.1, by simpa using Δ₂.aux_sym_1014 hM g₂ hx.2.1, ?_⟩
        rw [Δ₁.aux_lem_585 hM hA hC hV g₁ hx.1, Δ₂.aux_lem_585 hM hA hC hV g₂ hx.2.1, Δ₁.alg_hom_eq_lem_71 hM hA hC hV,
          Δ₂.alg_hom_eq_lem_71 hM hA hC hV, hx.2.2]
    have key := aux_sym_4918 q hq3
    have aux_sym_1561 := (hc.aux_sym_3971 _ _ E q).1 h_step_49614
    have h2 : Δ₂.aux_decl_218 1 q := by have := aux_sym_1561 Δ₂; rwa [h_step_26162, neg_neg] at this
    have aux_sym_3543 : Δ₂.val q = 0 := Δ₂.aux_lem_611 hM hA hC hV (by rwa [map_zero, sub_zero])
    have h1 := Δ₁.aux_sym_1310 hV key.1
    rw [key.2.2, aux_sym_3543, map_zero, sub_zero, Δ₁.aux_iff_lem_967 aux_sym_2439] at h1
    rw [h_step_20940, add_zero] at h_step_49821
    omega
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let ev := Algebra.TensorProduct.productMap (AlgHom.id k Q.Φ) Q.i
  let ψ := AlgEquiv.ofInjective φ Q.inj
  let aux_sym_6025 : φ.range.toSubring →+* Q.Φ := ev.toRingHom.comp (ψ.symm : φ.range →+* Q.Φ ⊗[k] F)
  have hφ : ∀ (c : Q.Φ) (f : F), φ (c ⊗ₜ f) = algebraMap Q.Φ Q.G c * Q.j f := fun c f => by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have aux_sym_398 : ∀ (c : Q.Φ) (f : F), ev (c ⊗ₜ f) = c * Q.i f := fun c f => by
    simp [ev, Algebra.TensorProduct.productMap_apply_tmul]
  have hI : RingHom.ker aux_sym_6025 ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_step_11608 : ∀ x, φ x ∈ φ.range.toSubring := fun x => AlgHom.mem_range_self φ x
  have hdiff : ∀ f : F, Q.j f - algebraMap Q.Φ Q.G (Q.i f) ∈ B.nonunits := by
    intro f
    refine hIB ⟨ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1), ?_, ?_⟩
    · show ev (ψ.symm (ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1))) = 0
      rw [AlgEquiv.symm_apply_apply, map_sub, aux_sym_398, aux_sym_398, one_mul, map_one, mul_one, sub_self]
    · show ((ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1) : φ.range) : Q.G) = _
      rw [AlgEquiv.ofInjective_apply, map_sub, hφ, hφ, map_one, one_mul, map_one, mul_one]
  have h_step_27973 : ∀ f : F, Q.j f ∈ B := fun f => by
    have := hAB (h_step_11608 (1 ⊗ₜ f))
    rwa [hφ, map_one, one_mul] at this
  have h_step_30259 : ∀ c : Q.Φ, algebraMap Q.Φ Q.G c ∈ B := fun c => by
    have := hAB (h_step_11608 (c ⊗ₜ 1))
    rwa [hφ, map_one, mul_one] at this
  have aux_sym_8036 : B ≠ ⊤ := by
    intro htop
    have h := (B.mem_nonunits_iff_or).1 (hdiff X.x)
    rw [htop] at h
    rcases h with h | h
    · have := congrArg Q.Y.D h
      rw [map_sub, ← Q.frame.1, Q.Y.hD, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact h (ValuationSubring.mem_top _)
  let Δ : aux_sym_9762 Q.Φ Q.G := ⟨B, h_step_30259, aux_sym_8036⟩
  have h_step_6936 : ∀ x ∈ B.nonunits, Δ.aux_decl_218 1 x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hxB : x ∈ B := (B.valuation_le_one_iff x).1 ((B.mem_nonunits_iff.1 hx).le)
    have hinv : x⁻¹ ∉ B := ((B.mem_nonunits_iff_or).1 hx).resolve_left hx0
    have h0 : 0 ≤ Δ.aux_sym_61 x := (Δ.aux_iff_lem_967 hx0).1 ((hc.aux_sym_1768 _ _ Δ x).1 hxB)
    right
    by_contra hlt
    have hx1 : Δ.aux_sym_61 x⁻¹ = 0 := by rw [Δ.aux_eq_lem_15486 hM hx0]; omega
    exact hinv ((hc.aux_sym_1768 _ _ Δ x⁻¹).2 (Or.inr hx1.symm.le))
  have hΔ : Q.AuxNs463 Δ := by
    refine ⟨fun f => (hc.aux_sym_1768 _ _ Δ (Q.j f)).1 (h_step_27973 f), fun f => Δ.aux_lem_611 hM hA hC hV (h_step_6936 _ (hdiff f))⟩
  exact ⟨Δ, hΔ, fun Δ' h' => uniq Δ' Δ h' hΔ⟩

end aux_sym_5167.AuxNs6291.AuxNs417
