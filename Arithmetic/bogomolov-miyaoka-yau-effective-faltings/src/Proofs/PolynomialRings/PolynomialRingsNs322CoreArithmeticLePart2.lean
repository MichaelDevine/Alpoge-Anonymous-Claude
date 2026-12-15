import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs322
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev core_arithmetic_le_lem_3196 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def IsCoreArithmeticIffPred2 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (core_arithmetic_le_lem_3196 j) 1

def IsCardLtPred8 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem card_eq_lem_374 (J : Finset (Fin (r * k))) (i : Fin r) :
    IsCoreArithmeticIffPred2 J i = (J.filter fun j => core_arithmetic_le_lem_3196 j = i).card := by
  simp [IsCoreArithmeticIffPred2, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem card_deg_prod_mem_lem (J : Finset (Fin (r * k))) : (IsCoreArithmeticIffPred2 J).degree = J.card := by
  simp [IsCoreArithmeticIffPred2, map_sum]

theorem prod_mem_lem_184 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (IsCoreArithmeticIffPred2 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (core_arithmetic_le_lem_3196 j) := by
  rw [IsCoreArithmeticIffPred2, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem polynomial_rings_prop_lem_1084 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    IsCoreArithmeticIffPred2 (IsCardLtPred8 (k := k) μ) = μ := by
  ext i
  rw [card_eq_lem_374]
  have : ((IsCardLtPred8 (k := k) μ).filter fun j => core_arithmetic_le_lem_3196 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [IsCardLtPred8, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

section ConvexMeasureNs280
variable {F : Type} [Field F]

def polynomialRingsDef_338 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def MatrixLinearNs508 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (IsCoreArithmeticIffPred2 J) (c J)

theorem sum_prod_mem_lem_30 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    mvpolyPolyMvpolyDef_258 s (monomial (IsCoreArithmeticIffPred2 J) a) =
      ∑ I ∈ J.powerset, monomial (IsCoreArithmeticIffPred2 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (core_arithmetic_le_lem_3196 j)) := by
  rw [mvpolyPolyMvpolyDef_258, aeval_monomial, prod_mem_lem_184]
  have matrix_linear_le_lem_250 : ∀ j : Fin (r * k),
      (C (s (core_arithmetic_le_lem_3196 j)) + X (core_arithmetic_le_lem_3196 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (core_arithmetic_le_lem_3196 j) + C (s (core_arithmetic_le_lem_3196 j)) := fun _ => add_comm _ _
  simp only [matrix_linear_le_lem_250]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (core_arithmetic_le_lem_3196 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (IsCoreArithmeticIffPred2 I) 1 := by
    rw [IsCoreArithmeticIffPred2, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem sum_eq_lem_1174 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c) = ∑ I, monomial (IsCoreArithmeticIffPred2 I) (polynomialRingsDef_338 s c I) := by
  have h1 : mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c) = ∑ J, mvpolyPolyMvpolyDef_258 s (monomial (IsCoreArithmeticIffPred2 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [sum_prod_mem_lem_30, polynomialRingsDef_338, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have deriv_coeff_nat_deg_le_lem_6 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [deriv_coeff_nat_deg_le_lem_6, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold absProdMatrixDef
  split_ifs
  · rfl
  · simp

theorem polynomial_rings_eq_lem_2568 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (MatrixLinearNs508 c) := by
  rw [value_2, MatrixLinearNs508, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_mem_lem_184, absProdMatrixDef, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

end ConvexMeasureNs280

end Arithmetic2.AllDegreesForm.PolynomialRingsNs322
