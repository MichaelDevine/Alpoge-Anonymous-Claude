import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem MatrixLinearNs508 : IsMatrixLinearEqPred1650 := by
  intro hc hK hSK val_fld_6544 k F _ _ _ _ X hg Q
  have hM := hc.val_eq_lem_308
  have hA := hc.artinGaloisDef_482
  have hC := hc.val_fld_270
  have hV := hc.val_fld_4816
  have hK0 : ∀ P', Q.PolynomialRingsNs910 P' → Q.Y.K P' = 0 := fun P' hm => ((hSK k F X hg Q).2 P' hm).1
  have uniq : ∀ Δ₁ Δ₂ : Place Q.Φ Q.G, Q.CoreArithmeticNs238 Δ₁ → Q.CoreArithmeticNs238 Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂
    by_contra coeff_ne_zero_of_val_lem
    have hm₁ : ∀ f, Δ₁.suppSumProdDef 0 (Q.j f) := h₁.1
    have hm₂ : ∀ f, Δ₂.suppSumProdDef 0 (Q.j f) := h₂.1
    obtain ⟨E, hE⟩ : ∃ E : SchemesCurvesNs8 Q.Φ Q.G, E = (3 : ℤ) • Q.Y.K - Finsupp.single Δ₂ 1 := ⟨_, rfl⟩
    have hg' : (2 : ℤ) ≤ genus Q.Φ Q.G := by rw [Q.finrank_mem_lem_8]; exact_mod_cast hg
    have IsPolyCoeffNatDegLePred6 : 2 * (genus Q.Φ Q.G : ℤ) ≤ E.deg_ne_lem := by
      rw [hE, tot_deg_le_of_mvpoly_poly_lem_258, matrix_linear_eq_lem_10116, polynomial_rings_eq_lem_1690, hc.val_fld_2456 _ _ Q.Y]
      linarith
    obtain ⟨q, h_ne_zero_hyp_1862, polynomial_rings_eq_lem_1442, h_step_hyp_56282⟩ := ((hK Q.Φ Q.G Q.Y).2 E).2.2.2.2.1 IsPolyCoeffNatDegLePred6 Δ₁
    have h_step_hyp_29610 : E Δ₂ = -1 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₂ h₂.1, Finsupp.single_eq_same]
      norm_num
    have h_step_hyp_23638 : E Δ₁ = 0 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₁ h₁.1, Finsupp.single_eq_of_ne coeff_ne_zero_of_val_lem]
      norm_num
    have hq3 : q ∈ Q.Y.R 3 0 := by
      refine artin_galois_le_lem_3462 hc.val_fld_2362 ?_ h_ne_zero_hyp_1862
      rw [Finsupp.le_def]
      intro P
      have h0 : (0 : ℤ) ≤ Finsupp.single Δ₂ 1 P := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      rw [hE, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      linarith
    rw [(val_fld_6544 k F X hg Q).2.2 3 (by norm_num)] at hq3
    have artin_galois_eq_lem_4406 : ∀ g ∈ Submodule.span Q.Φ (Q.j '' X.R 3 0), Δ₁.suppSumProdDef 0 g ∧ Δ₂.suppSumProdDef 0 g ∧ Δ₁.val g = Δ₂.val g := by
      intro g hgs
      induction hgs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨hm₁ f, hm₂ f, by rw [h₁.2 f, h₂.2 f]⟩
      | zero =>
        have e₁ := Δ₁.val_iff_lem_102 hM hA hC hV 0
        have e₂ := Δ₂.val_iff_lem_102 hM hA hC hV 0
        rw [map_zero] at e₁ e₂
        exact ⟨Δ₁.matrix_linear_le_lem_2294 0, Δ₂.matrix_linear_le_lem_2294 0, by rw [e₁, e₂]⟩
      | add x y _ _ hx hy =>
        exact ⟨hA _ _ Δ₁ 0 _ _ hx.1 hy.1, hA _ _ Δ₂ 0 _ _ hx.2.1 hy.2.1, by
          rw [Δ₁.artin_galois_mem_lem_22 hM hA hC hV hx.1 hy.1, Δ₂.artin_galois_mem_lem_22 hM hA hC hV hx.2.1 hy.2.1, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        have g₁ := Δ₁.artin_galois_eq_lem_1500 hC c
        have g₂ := Δ₂.artin_galois_eq_lem_1500 hC c
        refine ⟨by simpa using Δ₁.matrix_linear_le_lem_176 hM g₁ hx.1, by simpa using Δ₂.matrix_linear_le_lem_176 hM g₂ hx.2.1, ?_⟩
        rw [Δ₁.artin_galois_mem_lem_24 hM hA hC hV g₁ hx.1, Δ₂.artin_galois_mem_lem_24 hM hA hC hV g₂ hx.2.1, Δ₁.val_iff_lem_102 hM hA hC hV,
          Δ₂.val_iff_lem_102 hM hA hC hV, hx.2.2]
    have key := artin_galois_eq_lem_4406 q hq3
    have IsSumExistsPred28 := (hc.val_fld_2362 _ _ E q).1 h_ne_zero_hyp_1862
    have h2 : Δ₂.suppSumProdDef 1 q := by have := IsSumExistsPred28 Δ₂; rwa [h_step_hyp_29610, neg_neg] at this
    have matrix_linear_eq_lem_4296 : Δ₂.val q = 0 := Δ₂.matrix_linear_eq_lem_226 hM hA hC hV (by rwa [map_zero, sub_zero])
    have h1 := Δ₁.matrix_linear_prop_lem_254 hV key.1
    rw [key.2.2, matrix_linear_eq_lem_4296, map_zero, sub_zero, Δ₁.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442] at h1
    rw [h_step_hyp_23638, add_zero] at h_step_hyp_56282
    omega
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let ev := Algebra.TensorProduct.productMap (AlgHom.id k Q.Φ) Q.i
  let ψ := AlgEquiv.ofInjective φ Q.inj
  let matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : φ.range.toSubring →+* Q.Φ := ev.toRingHom.comp (ψ.symm : φ.range →+* Q.Φ ⊗[k] F)
  have hφ : ∀ (c : Q.Φ) (f : F), φ (c ⊗ₜ f) = algebraMap Q.Φ Q.G c * Q.j f := fun c f => by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (c : Q.Φ) (f : F), ev (c ⊗ₜ f) = c * Q.i f := fun c f => by
    simp [ev, Algebra.TensorProduct.productMap_apply_tmul]
  have hI : RingHom.ker matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_iff_hyp_24 : ∀ x, φ x ∈ φ.range.toSubring := fun x => AlgHom.mem_range_self φ x
  have hdiff : ∀ f : F, Q.j f - algebraMap Q.Φ Q.G (Q.i f) ∈ B.nonunits := by
    intro f
    refine hIB ⟨ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1), ?_, ?_⟩
    · show ev (ψ.symm (ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1))) = 0
      rw [AlgEquiv.symm_apply_apply, map_sub, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, one_mul, map_one, mul_one, sub_self]
    · show ((ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1) : φ.range) : Q.G) = _
      rw [AlgEquiv.ofInjective_apply, map_sub, hφ, hφ, map_one, one_mul, map_one, mul_one]
  have h_val_hyp_168 : ∀ f : F, Q.j f ∈ B := fun f => by
    have := hAB (h_iff_hyp_24 (1 ⊗ₜ f))
    rwa [hφ, map_one, one_mul] at this
  have h_eq_hyp_5226 : ∀ c : Q.Φ, algebraMap Q.Φ Q.G c ∈ B := fun c => by
    have := hAB (h_iff_hyp_24 (c ⊗ₜ 1))
    rwa [hφ, map_one, mul_one] at this
  have coeff_ne_zero_of_val_lem : B ≠ ⊤ := by
    intro htop
    have h := (B.mem_nonunits_iff_or).1 (hdiff X.x)
    rw [htop] at h
    rcases h with h | h
    · have := congrArg Q.Y.D h
      rw [map_sub, ← Q.frame.1, Q.Y.hD, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact h (ValuationSubring.mem_top _)
  let Δ : Place Q.Φ Q.G := ⟨B, h_eq_hyp_5226, coeff_ne_zero_of_val_lem⟩
  have h_mem_hyp_566 : ∀ x ∈ B.nonunits, Δ.suppSumProdDef 1 x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hxB : x ∈ B := (B.valuation_le_one_iff x).1 ((B.mem_nonunits_iff.1 hx).le)
    have hinv : x⁻¹ ∉ B := ((B.mem_nonunits_iff_or).1 hx).resolve_left hx0
    have h0 : 0 ≤ Δ.nat_deg_exists_lem x := (Δ.matrix_linear_iff_lem_570 hx0).1 ((hc.val_fld_892 _ _ Δ x).1 hxB)
    right
    by_contra hlt
    have hx1 : Δ.nat_deg_exists_lem x⁻¹ = 0 := by rw [Δ.artin_galois_eq_lem_9850 hM hx0]; omega
    exact hinv ((hc.val_fld_892 _ _ Δ x⁻¹).2 (Or.inr hx1.symm.le))
  have hΔ : Q.CoreArithmeticNs238 Δ := by
    refine ⟨fun f => (hc.val_fld_892 _ _ Δ (Q.j f)).1 (h_val_hyp_168 f), fun f => Δ.matrix_linear_eq_lem_226 hM hA hC hV (h_mem_hyp_566 _ (hdiff f))⟩
  exact ⟨Δ, hΔ, fun Δ' h' => uniq Δ' Δ h' hΔ⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
