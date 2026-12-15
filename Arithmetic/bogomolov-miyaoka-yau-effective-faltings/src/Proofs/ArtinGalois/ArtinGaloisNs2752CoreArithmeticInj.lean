import Proofs.CoreArithmetic.ArtinGaloisNs2722ArtinGaloisEq
import Proofs.SchemesCurves.ArtinGaloisNs2752ProdEq496

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.WittSubspaceNs904

namespace Arithmetic2.ArtinGaloisNs2722.ArtinGaloisNs2752

def core_arithmetic_prop_of_inj_lem (G : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![1, Polynomial.X] G

theorem poly_eq_of_mvpoly_lem_86 {A : Type} [CommRing A] [Algebra ℚ A] (G : MvPolynomial (Fin 2) ℚ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (core_arithmetic_prop_of_inj_lem G) := by
  have h : (fun i => Polynomial.aeval a ((![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i)) = ![1, a] := by
    funext i
    fin_cases i <;> simp
  rw [core_arithmetic_prop_of_inj_lem, MvPolynomial.comp_aeval_apply, h]

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_98 {G : MvPolynomial (Fin 2) ℚ} (h : aeval poly_eq_lem_2.x G = 0) : core_arithmetic_prop_of_inj_lem G = 0 :=
  transcendental_iff.1 (RatFunc.transcendental_X (K := ℚ)) _ (by rw [← poly_eq_of_mvpoly_lem_86]; exact h)

theorem val_exists_lem_110 {F : Type} [Field F] [CharZero F] (t : F) : IsArtinGaloisPropPred76 poly_eq_lem_2 (![1, t] : Fin 2 → F) := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun G _ _ hG => ?_⟩
  exact (poly_eq_of_mvpoly_lem_86 G t).trans (by rw [artin_galois_eq_zero_of_mvpoly_poly_lem_98 hG, map_zero])

theorem artin_galois_prop_of_val_lem_20 {F : Type} [Field F] [CharZero F] (t : F)
    (ht : ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
      ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) :
    artinGaloisDef_1570.IsPolynomialRingsPropPred14 ({1 / 6} : Finset F) (![1, t] : Fin 2 → F) := by
  show ∀ O : ValuationSubring F, (∀ c ∈ ({1 / 6} : Finset F), c ∈ O) → ∀ (_ : Fin 1) (b : Fin 2),
    (![1, t] : Fin 2 → F) b ≠ 0 → (∀ i : Fin 2, (![1, t] : Fin 2 → F) i / (![1, t] : Fin 2 → F) b ∈ O) →
      (∃ _ : Fin 1, 1 ≤ O.valuation (aeval (![1, t] : Fin 2 → F) mvpolyPolyDef_68 / (![1, t] : Fin 2 → F) b ^ 6)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ _ : Fin 1,
          O.valuation (aeval (![1, t] : Fin 2 → F) mvpolyPolyDef_68 / (![1, t] : Fin 2 → F) b ^ 6) ^ 1 ≤ O.valuation x ^ 2
  intro O hO _ b hb hbO
  have core_arithmetic_eq_lem_23628 : O.valuation 6 = 1 := val_eq_lem_416 O (b := 1 / 6) (by simp) (hO _ (by simp)) (by norm_num)
  have hT : aeval (![1, t] : Fin 2 → F) mvpolyPolyDef_68 = t ^ 6 - 1 := by simp [mvpolyPolyDef_68]
  suffices key : 1 ≤ O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ∨
      (O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ≤ O.valuation (t ^ 6 - 1) ∧
        O.valuation (t ^ 6 - 1) < 1) by
    rw [hT]
    rcases key with key | ⟨hle, hlt⟩
    · exact Or.inl ⟨0, key⟩
    · obtain ⟨ξ, hξ, h_mem_hyp_2226⟩ := ht O core_arithmetic_eq_lem_23628 hlt
      exact Or.inr ⟨ξ, hξ, fun _ => by rw [pow_one]; exact hle.trans h_mem_hyp_2226⟩
  have hunit : ∀ r : F, O.valuation r = O.valuation (t ^ 6 - 1) →
      1 ≤ O.valuation r ∨ (O.valuation r ≤ O.valuation (t ^ 6 - 1) ∧ O.valuation (t ^ 6 - 1) < 1) := by
    intro r hr
    by_cases hlt : O.valuation (t ^ 6 - 1) < 1
    · exact Or.inr ⟨hr.le, hlt⟩
    · exact Or.inl (hr ▸ not_lt.1 hlt)
  fin_cases b
  · exact hunit _ (by simp)
  · have matrix_linear_exists_lem_1318 : t ≠ 0 := by simpa using hb
    have hinv : O.valuation     t⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hbO 0)
    rw [map_inv₀, inv_le_one₀   (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318))] at hinv
    rcases hinv.eq_or_lt with   h1 | h1
    · exact hunit _ (by simp    [map_div₀, ← h1])
    · refine Or.inl (le_of_eq   ?_)
      have h_val_lt_hyp_18 : O.valuation 1 < O.valuation (t ^ 6) := by
        rw [map_pow, map_one]
        exact one_lt_pow₀ h1    (by norm_num)
      simp [map_div₀, Valuation.map_sub_eq_of_lt_left _ h_val_lt_hyp_18, map_pow,
        pow_ne_zero 6 ((Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318)]

theorem mvpoly_poly_mem_lem_88 (i : Fin 2) :
    aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X i : MvPolynomial (Fin 2) ℚ) = artinGaloisDef_608 * coeff i := by
  fin_cases i <;> simp [coeff, artin_galois_ne_zero_lem_874, mul_div_cancel₀ _ artin_galois_ne_zero_lem_874]

theorem artin_galois_eq_lem_8508 (h : WittSubspaceNs904.MvpolyPolyStruct278) : ValAbsStruct14 := by
  intro F _ _ hF
  obtain ⟨G, g, -, hG, hfin⟩ := h ℚ (RatFunc ℚ) poly_eq_lem_2 artinGaloisDef_1570 1 2 1 ArtinGaloisStruct12 coeff (fun i => X i) artinGaloisDef_608
    ⟨∅, eq_top_iff.2 fun x _ => by simpa using SubfieldClass.ratCast_mem (⊥ : IntermediateField ℚ ℚ) x⟩
    coeff_eq_lem_504 artin_galois_ne_zero_lem_874 (fun i => ⟨isHomogeneous_X ℚ i, mvpoly_poly_mem_lem_88 i⟩)
  have hP : core_arithmetic_prop_of_inj_lem G ≠ 0 := fun h0 => hG ((poly_eq_of_mvpoly_lem_86 G RatFunc.X).trans (by rw [h0, map_zero]))
  refine ((Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ F) hP)).union
    ((hfin F {1 / 6} hF).image fun v => v 0)).subset fun t ht => ?_
  by_cases h0 : aeval (![1, t] : Fin 2 → F) G = 0
  · left
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (poly_eq_of_mvpoly_lem_86 G t).symm.trans h0
  · right
    refine ⟨fun _ => t, ⟨![1, t], val_exists_lem_110 t, h0, artin_galois_prop_of_val_lem_20 t ht, fun i => ?_⟩, rfl⟩
    fin_cases i
    show t * aeval (![1, t] : Fin 2 → F) (X 0 : MvPolynomial (Fin 2) ℚ) =
      aeval (![1, t] : Fin 2 → F) (X 1 : MvPolynomial (Fin 2) ℚ)
    simp

end Arithmetic2.ArtinGaloisNs2722.ArtinGaloisNs2752

namespace Arithmetic2.ArtinGaloisNs2722

theorem artin_galois_eq_lem_4872 : IsCoreArithmeticEqPred1856 :=
  ArtinGaloisNs2752.artin_galois_eq_lem_8508

end Arithmetic2.ArtinGaloisNs2722
