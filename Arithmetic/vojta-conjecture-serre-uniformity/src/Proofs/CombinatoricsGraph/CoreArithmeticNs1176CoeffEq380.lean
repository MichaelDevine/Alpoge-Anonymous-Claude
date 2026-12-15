module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176CardNatDeg
public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmetic2214
public import Proofs.CombinatoricsGraph.ModularFormPolyCoeffLe
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

theorem coeff_eq_lem_380 (m k : ℕ) :
    ∃ P : ℂ[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧
      ∀ τ, (prodDef_144 m τ).coeff k = P.eval (discrDef_10 τ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨C ((1 : ℂ[X]).coeff k), fun n ↦ ?_, fun τ ↦ ?_⟩
    · rw [coeff_C, coeff_one]
      split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
    · simp [prodDef_144, coreArithmeticDef_1772]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ τ, prodDef_144 m τ =
      ((Finset.univ.val.map fun x : coreArithmeticDef_1772 m ↦ discrDef_10 (coreArithmeticDef_1466 x τ)).map
        fun t ↦ X - C t).prod := by
    intro τ
    rw [Multiset.map_map, prodDef_144, ← Finset.prod_coe_sort]
    rfl
  have hcard : ∀ τ, Multiset.card (Finset.univ.val.map fun x : coreArithmeticDef_1772 m ↦
      discrDef_10 (coreArithmeticDef_1466 x τ)) = (coreArithmeticDef_1772 m).card := by
    intro τ
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  rcases lt_or_ge (coreArithmeticDef_1772 m).card k with hk | hk
  · refine ⟨0, fun n ↦ by simpa using isIntegral_zero, fun τ ↦ ?_⟩
    rw [eval_zero, mvpoly_poly_tot_deg_le_lem_206]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  choose c hc using fun x : coreArithmeticDef_1772 m ↦ core_arithmetic_prop_lem_2214 x.2
  have hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm (coreArithmeticDef_1772 m), ∀ (i : coreArithmeticDef_1772 m) τ,
      discrDef_10 (coreArithmeticDef_1466 i (γ • τ)) = discrDef_10 (coreArithmeticDef_1466 (π i) τ) := by
    intro γ
    obtain ⟨e, he⟩ := matrix_linear_eq_lem_14094 m γ
    choose δ hδ using he
    exact ⟨e, fun i τ ↦ by rw [hδ i τ, matrix_mem_lem_76]⟩
  obtain ⟨Q, -, -, hQ⟩ := poly_coeff_le_of_ideal_lem (⊤ : Ideal (integralClosure ℤ ℂ))
    (ι := coreArithmeticDef_1772 m) (F := fun x τ ↦ discrDef_10 (coreArithmeticDef_1466 x τ)) hm hF
    (fun _ _ ↦ Submodule.mem_top) hc ((coreArithmeticDef_1772 m).card - k)
  refine ⟨C ((-1 : ℂ) ^ ((coreArithmeticDef_1772 m).card - k)) * Q.map (algebraMap _ ℂ), fun n ↦ ?_,
    fun τ ↦ ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isIntegral_one.neg.pow _).mul (Q.coeff n).2
  · rw [mvpoly_poly_tot_deg_le_lem_206, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, eval_mul, eval_C,
      eval_map_algebraMap, ← hQ]

end CoreArithmeticNs1176
