import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet119

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs1662

open Finset

noncomputable abbrev aux_sym_1403 : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem aux_eq_lem_2634 (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : aux_decl_790 v (a + b) = aux_decl_790 v a * aux_decl_790 v b := by
  simp only [aux_decl_790, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mvpoly_complex_eq_lem_34 (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * aux_decl_790 v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem submodule_complex_mem_of_sum_lem (aux_sym_4990 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : AuxNs343 z δ (aux_sym_4990 : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : aux_sym_4990 => aux_decl_790 (x u) β) ∈ Submodule.span ℂ
      (((aux_sym_22 z δ D).image (fun γ => fun u : aux_sym_4990 => aux_decl_790 (x u) γ) : Finset (aux_sym_4990 → ℂ)) :
        Set (aux_sym_4990 → ℂ)) := by
  set V := Submodule.span ℂ
    (((aux_sym_22 z δ D).image (fun γ => fun u : aux_sym_4990 => aux_decl_790 (x u) γ) : Finset (aux_sym_4990 → ℂ)) :
      Set (aux_sym_4990 → ℂ)) with hV
  suffices main : ∀ s : aux_sym_1403.syn, ∀ b : Fin 8 →₀ ℕ, aux_sym_1403.toSyn b = s → ∑ j, b j = D →
      (fun u : aux_sym_4990 => aux_decl_790 (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ aux_sym_22 z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have h_step_34892 : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [aux_sym_22, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, h_step_1327, aux_sym_5952⟩ := Finset.exists_subset_card_eq h_step_34892
    obtain ⟨G, h_step_41509, h_step_52989, h_step_22058, h_step_22868⟩ := hS J aux_sym_5952
    set γ := aux_sym_1403.degree G with h_step_12806
    have hγ : γ ∈ G.support := (aux_sym_1403.degree_mem_support_iff G).mpr h_step_41509
    have aux_sym_8921 : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := h_step_52989 (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra aux_sym_8036
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr aux_sym_8036⟩
      exact hj (MvPolynomial.mem_supported.mp h_step_22058 this)
    have h_step_19181 : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := aux_sym_8921 γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := h_step_1327 hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with h_step_22476
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le h_step_19181
    have h_step_39682 : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [aux_sym_8921 γ hγ] at this
      omega
    have h_step_11902 : ∀ d ∈ G.support.erase γ, (fun u : aux_sym_4990 => aux_decl_790 (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have h_step_20077 : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : aux_sym_1403.toSyn d < aux_sym_1403.toSyn γ :=
        lt_of_le_of_ne (aux_sym_1403.le_degree hd') (fun h => h_step_20077 (aux_sym_1403.toSyn.injective h))
      refine ih (aux_sym_1403.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [aux_sym_8921 d hd']; omega
    have aux_sym_6647 : ∑ d ∈ G.support, G.coeff d • (fun u : aux_sym_4990 => aux_decl_790 (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        aux_eq_lem_2634]
      have := h_step_22868 u u.2
      rw [mvpoly_complex_eq_lem_34] at this
      calc ∑ d ∈ G.support, G.coeff d * (aux_decl_790 (x u) ⇑b₁ * aux_decl_790 (x u) ⇑d)
          = aux_decl_790 (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * aux_decl_790 (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at aux_sym_6647
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : aux_sym_4990 => aux_decl_790 (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left aux_sym_6647]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (h_step_11902 d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end aux_sym_1422.H.AuxNs1662

namespace aux_sym_1422.H

theorem aux_lem_14760 : AuxNs138 := by
  intro n τ aux_sym_4990 x z δ D _ hS
  have hle : submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅ ≤ Submodule.span ℂ
      (((aux_sym_22 z δ D).image (fun γ => fun u : aux_sym_4990 => aux_decl_790 (x u) γ) : Finset (aux_sym_4990 → ℂ)) :
        Set (aux_sym_4990 → ℂ)) := by
    rw [submoduleComplexFinsetDef, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : aux_sym_4990 => mono τ x β 0 (u : ℂ)) = fun u : aux_sym_4990 => aux_decl_790 (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact AuxNs1662.submodule_complex_mem_of_sum_lem aux_sym_4990 x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((aux_sym_22 z δ D).image (fun γ => fun u : aux_sym_4990 => aux_decl_790 (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (aux_sym_22 z δ D).card := Finset.card_image_le

end aux_sym_1422.H
