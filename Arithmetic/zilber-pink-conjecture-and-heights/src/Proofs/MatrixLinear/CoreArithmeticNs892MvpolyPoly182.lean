import Mathlib
import Proofs.MatrixLinear.HProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.CoreArithmeticNs892

open Finset

noncomputable abbrev mvpolyPolyDef_182 : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem combinatorics_graph_eq_lem_852 (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : prodDef_94 v (a + b) = prodDef_94 v a * prodDef_94 v b := by
  simp only [prodDef_94, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mvpoly_poly_supp_mem_lem_126 (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * prodDef_94 v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem submodule_mem_of_sum_lem (MatrixLinearNs1282 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : MatrixLinearStateNs z δ (MatrixLinearNs1282 : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : MatrixLinearNs1282 => prodDef_94 (x u) β) ∈ Submodule.span ℂ
      (((PolynomialRingsNs6 z δ D).image (fun γ => fun u : MatrixLinearNs1282 => prodDef_94 (x u) γ) : Finset (MatrixLinearNs1282 → ℂ)) :
        Set (MatrixLinearNs1282 → ℂ)) := by
  set V := Submodule.span ℂ
    (((PolynomialRingsNs6 z δ D).image (fun γ => fun u : MatrixLinearNs1282 => prodDef_94 (x u) γ) : Finset (MatrixLinearNs1282 → ℂ)) :
      Set (MatrixLinearNs1282 → ℂ)) with hV
  suffices main : ∀ s : mvpolyPolyDef_182.syn, ∀ b : Fin 8 →₀ ℕ, mvpolyPolyDef_182.toSyn b = s → ∑ j, b j = D →
      (fun u : MatrixLinearNs1282 => prodDef_94 (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ PolynomialRingsNs6 z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have h_eq_hyp_6070 : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [PolynomialRingsNs6, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, h_subset_hyp_4, matrix_eq_zero_lem_168⟩ := Finset.exists_subset_card_eq h_eq_hyp_6070
    obtain ⟨G, h_ne_zero_hyp_1506, h_step_hyp_59874, h_le_hyp_6126, h_step_hyp_25874⟩ := hS J matrix_eq_zero_lem_168
    set γ := mvpolyPolyDef_182.degree G with h_step_hyp_14522
    have hγ : γ ∈ G.support := (mvpolyPolyDef_182.degree_mem_support_iff G).mpr h_ne_zero_hyp_1506
    have IsPolyCoeffNatDegLePred6 : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := h_step_hyp_59874 (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra coeff_ne_zero_of_val_lem
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr coeff_ne_zero_of_val_lem⟩
      exact hj (MvPolynomial.mem_supported.mp h_le_hyp_6126 this)
    have h_le_hyp_5350 : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := IsPolyCoeffNatDegLePred6 γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := h_subset_hyp_4 hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with h_step_hyp_25416
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le h_le_hyp_5350
    have h_step_hyp_44948 : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [IsPolyCoeffNatDegLePred6 γ hγ] at this
      omega
    have h_mem_hyp_962 : ∀ d ∈ G.support.erase γ, (fun u : MatrixLinearNs1282 => prodDef_94 (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have h_ne_hyp_162 : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : mvpolyPolyDef_182.toSyn d < mvpolyPolyDef_182.toSyn γ :=
        lt_of_le_of_ne (mvpolyPolyDef_182.le_degree hd') (fun h => h_ne_hyp_162 (mvpolyPolyDef_182.toSyn.injective h))
      refine ih (mvpolyPolyDef_182.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [IsPolyCoeffNatDegLePred6 d hd']; omega
    have witt_subspace_eq_zero_lem_174 : ∑ d ∈ G.support, G.coeff d • (fun u : MatrixLinearNs1282 => prodDef_94 (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        combinatorics_graph_eq_lem_852]
      have := h_step_hyp_25874 u u.2
      rw [mvpoly_poly_supp_mem_lem_126] at this
      calc ∑ d ∈ G.support, G.coeff d * (prodDef_94 (x u) ⇑b₁ * prodDef_94 (x u) ⇑d)
          = prodDef_94 (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * prodDef_94 (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at witt_subspace_eq_zero_lem_174
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : MatrixLinearNs1282 => prodDef_94 (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left witt_subspace_eq_zero_lem_174]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (h_mem_hyp_962 d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end PolynomialRingsNs360.H.CoreArithmeticNs892

namespace PolynomialRingsNs360.H

theorem abelian_heights_eq_lem_1458 : PolynomialRingsNs38 := by
  intro n τ MatrixLinearNs1282 x z δ D _ hS
  have hle : submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅ ≤ Submodule.span ℂ
      (((PolynomialRingsNs6 z δ D).image (fun γ => fun u : MatrixLinearNs1282 => prodDef_94 (x u) γ) : Finset (MatrixLinearNs1282 → ℂ)) :
        Set (MatrixLinearNs1282 → ℂ)) := by
    rw [submoduleDef_58, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : MatrixLinearNs1282 => mono τ x β 0 (u : ℂ)) = fun u : MatrixLinearNs1282 => prodDef_94 (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact CoreArithmeticNs892.submodule_mem_of_sum_lem MatrixLinearNs1282 x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((PolynomialRingsNs6 z δ D).image (fun γ => fun u : MatrixLinearNs1282 => prodDef_94 (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (PolynomialRingsNs6 z δ D).card := Finset.card_image_le

end PolynomialRingsNs360.H
