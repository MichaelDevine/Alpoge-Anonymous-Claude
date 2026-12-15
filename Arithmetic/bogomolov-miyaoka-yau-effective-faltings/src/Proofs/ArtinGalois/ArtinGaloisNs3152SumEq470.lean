import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem sum_eq_lem_470 (hC : LinearRecurrenceNs64) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ)
    {m : ℕ} (c : Fin m → k) (r : Fin m → F) :
    P.mvpoly_poly_tot_deg_exists_lem z i (∑ j, c j • r j) = ∑ j, c j * P.mvpoly_poly_tot_deg_exists_lem z i (r j) := by
  obtain ⟨φ, hφ, -⟩ := hC.val_fld_4782 k F P z hz
  have key : ∀ f, P.mvpoly_poly_tot_deg_exists_lem z i f = (φ f).coeff i := by
    intro f
    have h_supp_eq_hyp_44 : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.nat_deg_exists_lem f, fun j hj => ?_⟩).isPWO
      by_contra h
      exact Function.mem_support.mp hj (by simp [Place.mvpoly_poly_tot_deg_exists_lem, not_le.mp h])
    simp only [hφ f, Place.sum_exists_lem_8, h_supp_eq_hyp_44, dite_true]
  rw [key, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC' : algebraMap k (LaurentSeries k) (c j) = HahnSeries.C (c j) := by
    exact LaurentSeries.algebraMap_apply k (c j)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hC', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    key, smul_eq_mul]

end

theorem artin_galois_iff_lem_804 : IsArtinGaloisEqPred814 := by
  intro hC k F _ _ _ _ C u n r hu hint hsum
  obtain ⟨T, hT⟩ : ∃ T : Finset (Place k F), ∀ x, x ∈ T ↔ C x ∧ x.nat_deg_exists_lem u ≠ 0 :=
    ⟨_, fun x => (abs_sum_ne_zero_lem_6 hC C hu).mem_toFinset⟩
  have h_step_hyp_30152 : ∀ x, C x → 0 ≤ x.nat_deg_exists_lem u := fun x hx => (x.matrix_linear_iff_lem_570 hu).1 (hint x hx).1
  have h_card_hyp_132 : ∑ x ∈ T, (x.nat_deg_exists_lem u).toNat = n := by
    have h1 : ∑ x ∈ T with C x, x.nat_deg_exists_lem u = n :=
      (sum_mem_lem_402 C (fun x => x.nat_deg_exists_lem u) T fun x h1 h2 => (hT x).2 ⟨h1, h2⟩).symm.trans hsum
    rw [Finset.filter_true_of_mem fun x hx => ((hT x).1 hx).1] at h1
    have h2 : ((∑ x ∈ T, (x.nat_deg_exists_lem u).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_sum, ← h1]
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (h_step_hyp_30152 x ((hT x).1 hx).1)
    exact_mod_cast h2
  let I := T.sigma fun x => Finset.range (x.nat_deg_exists_lem u).toNat
  let Φ : (Fin (n + 1) → k) →ₗ[k] (I → k) :=
    { toFun := fun c p => ∑ j, c j * p.1.1.mvpoly_poly_tot_deg_exists_lem p.1.1.polynomial_rings_exists_lem_18 (p.1.2 : ℤ) (r j)
      map_add' := by
        intro c c'
        funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext p
        simp [Finset.mul_sum, mul_assoc] }
  have hdim : finrank k (I → k) < finrank k (Fin (n + 1) → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_sigma, Fintype.card_fin]
    simp only [Finset.card_range]
    omega
  obtain ⟨c, h_le_hyp_15204, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hg0 : x.suppSumProdDef 0 (∑ j, c j • r j) := x.sum_mem_lem_1008 hC.artinGaloisDef_482 _ _ _ fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 (c j)) ((hint x hx).2 j)
  by_cases hg : ∑ j, c j • r j = 0
  · left
    rw [hg, zero_div]
  by_cases h_step_hyp_16180 : x ∈ T
  · have hz := x.matrix_linear_exists_lem_1188 hC.val_fld_3306
    have h_step_hyp_40776 : ∀ i : ℕ, i < (x.nat_deg_exists_lem u).toNat → x.mvpoly_poly_tot_deg_exists_lem x.polynomial_rings_exists_lem_18 i (∑ j, c j • r j) = 0 := by
      intro i hi
      have h : Φ c ⟨⟨x, i⟩, Finset.mem_sigma.2 ⟨h_step_hyp_16180, Finset.mem_range.2 hi⟩⟩ = 0 := by
        rw [LinearMap.mem_ker.mp h_le_hyp_15204]
        rfl
      rw [sum_eq_lem_470 hC x hz]
      exact h
    have hgn : 0 ≤ x.nat_deg_exists_lem (∑ j, c j • r j) := (x.matrix_linear_iff_lem_570 hg).1 hg0
    have hle : x.nat_deg_exists_lem u ≤ x.nat_deg_exists_lem (∑ j, c j • r j) := by
      by_contra hlt
      apply (hC.val_fld_4136 k F x x.polynomial_rings_exists_lem_18 _ hz hg).2
      have h := h_step_hyp_40776 (x.nat_deg_exists_lem (∑ j, c j • r j)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hgn] at h
    right
    rw [x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hg hu]
    omega
  · have h0 : x.nat_deg_exists_lem u = 0 := by
      by_contra h
      exact h_step_hyp_16180 ((hT x).2 ⟨hx, h⟩)
    rw [div_eq_mul_inv]
    simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 hg0 (x.core_arithmetic_ne_zero_lem_790 hC hu h0)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
