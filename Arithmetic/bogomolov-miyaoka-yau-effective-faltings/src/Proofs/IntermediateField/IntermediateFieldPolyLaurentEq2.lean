import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem sum_eq_lem_157 (hC : AuxNs2638) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) (i : ℤ)
    {m : ℕ} (c : Fin m → k) (r : Fin m → F) :
    P.aux_decl_4 z i (∑ j, c j • r j) = ∑ j, c j * P.aux_decl_4 z i (r j) := by
  obtain ⟨φ, hφ, -⟩ := hC.fld_2096 k F P z hz
  have key : ∀ f, P.aux_decl_4 z i f = (φ f).coeff i := by
    intro f
    have h_step_35415 : (Function.support fun i => P.aux_decl_4 z i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.aux_sym_61 f, fun j hj => ?_⟩).isPWO
      by_contra h
      exact Function.mem_support.mp hj (by simp [aux_sym_9762.aux_decl_4, not_le.mp h])
    simp only [hφ f, aux_sym_9762.aux_decl_412, h_step_35415, dite_true]
  rw [key, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC' : algebraMap k (LaurentSeries k) (c j) = HahnSeries.C (c j) := by
    exact LaurentSeries.algebraMap_apply k (c j)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hC', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    key, smul_eq_mul]

end

theorem aux_lem_30441 : auxDef_5042 := by
  intro hC k F _ _ _ _ C u n r hu hint hsum
  obtain ⟨T, hT⟩ : ∃ T : Finset (aux_sym_9762 k F), ∀ x, x ∈ T ↔ C x ∧ x.aux_sym_61 u ≠ 0 :=
    ⟨_, fun x => (aux_lem_19470 hC C hu).mem_toFinset⟩
  have h_step_26621 : ∀ x, C x → 0 ≤ x.aux_sym_61 u := fun x hx => (x.aux_iff_lem_967 hu).1 (hint x hx).1
  have h_step_40890 : ∑ x ∈ T, (x.aux_sym_61 u).toNat = n := by
    have h1 : ∑ x ∈ T with C x, x.aux_sym_61 u = n :=
      (sum_eq_of_finset_lem_29 C (fun x => x.aux_sym_61 u) T fun x h1 h2 => (hT x).2 ⟨h1, h2⟩).symm.trans hsum
    rw [Finset.filter_true_of_mem fun x hx => ((hT x).1 hx).1] at h1
    have h2 : ((∑ x ∈ T, (x.aux_sym_61 u).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_sum, ← h1]
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (h_step_26621 x ((hT x).1 hx).1)
    exact_mod_cast h2
  let I := T.sigma fun x => Finset.range (x.aux_sym_61 u).toNat
  let Φ : (Fin (n + 1) → k) →ₗ[k] (I → k) :=
    { toFun := fun c p => ∑ j, c j * p.1.1.aux_decl_4 p.1.1.aux_sym_350 (p.1.2 : ℤ) (r j)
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
  obtain ⟨c, h_step_55273, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hg0 : x.aux_decl_218 0 (∑ j, c j • r j) := x.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 (c j)) ((hint x hx).2 j)
  by_cases hg : ∑ j, c j • r j = 0
  · left
    rw [hg, zero_div]
  by_cases h_step_14262 : x ∈ T
  · have hz := x.aux_eq_lem_12895 hC.fld_1474
    have h_step_36023 : ∀ i : ℕ, i < (x.aux_sym_61 u).toNat → x.aux_decl_4 x.aux_sym_350 i (∑ j, c j • r j) = 0 := by
      intro i hi
      have h : Φ c ⟨⟨x, i⟩, Finset.mem_sigma.2 ⟨h_step_14262, Finset.mem_range.2 hi⟩⟩ = 0 := by
        rw [LinearMap.mem_ker.mp h_step_55273]
        rfl
      rw [sum_eq_lem_157 hC x hz]
      exact h
    have hgn : 0 ≤ x.aux_sym_61 (∑ j, c j • r j) := (x.aux_iff_lem_967 hg).1 hg0
    have hle : x.aux_sym_61 u ≤ x.aux_sym_61 (∑ j, c j • r j) := by
      by_contra hlt
      apply (hC.fld_1823 k F x x.aux_sym_350 _ hz hg).2
      have h := h_step_36023 (x.aux_sym_61 (∑ j, c j • r j)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hgn] at h
    right
    rw [x.aux_eq_lem_10546 hC.aux_sym_7194 hg hu]
    omega
  · have h0 : x.aux_sym_61 u = 0 := by
      by_contra h
      exact h_step_14262 ((hT x).2 ⟨hx, h⟩)
    rw [div_eq_mul_inv]
    simpa using x.aux_sym_1014 hC.aux_sym_7194 hg0 (x.aux_lem_32867 hC hu h0)

end aux_sym_5167.AuxNs6291.AuxNs6813
