module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def polynomialRingsDef_884 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) :
    MatrixLinearStruct240 m ≃ MatrixLinearStruct240 (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem polynomial_rings_eq_lem_4934 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (s : MatrixLinearStruct240 m) :
    matrixLinearDef_1016 (polynomialRingsDef_884 σ m s) = σ (matrixLinearDef_1016 s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem polynomial_rings_eq_lem_5120 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (s : MatrixLinearStruct240 m) :
    (polynomialRingsDef_884 σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem polynomial_rings_eq_lem_6452 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ)
    (n : MatrixLinearStruct240 m → Fin g → ℤ) (s : MatrixLinearStruct240 m) :
    matrixLinearDef_1440 (n ∘ (polynomialRingsDef_884 σ m).symm) (polynomialRingsDef_884 σ m s) = matrixLinearDef_1440 n s := by
  funext j
  simp [matrixLinearDef_1440, polynomial_rings_eq_lem_4934, hσ]

private theorem polynomial_rings_eq_lem_1884 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ)
    (n : MatrixLinearStruct240 m → Fin g → ℤ) :
    matrixDef_624 (n ∘ (polynomialRingsDef_884 σ m).symm) = matrixDef_624 n := by
  unfold matrixDef_624
  exact (Fintype.sum_equiv (polynomialRingsDef_884 σ m) _ _ fun s => by
    rw [polynomial_rings_eq_lem_6452 σ hσ]).symm

private theorem polynomial_rings_eq_lem_1810 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ)
    (n : MatrixLinearStruct240 m → Fin g → ℤ) :
    matrixLinearDef_1524 (n ∘ (polynomialRingsDef_884 σ m).symm) = matrixLinearDef_1524 n := by
  unfold matrixLinearDef_1524
  exact (Fintype.sum_equiv (polynomialRingsDef_884 σ m) _ _ fun s => by
    rw [polynomial_rings_eq_lem_6452 σ hσ, polynomial_rings_eq_lem_5120]).symm

private theorem sum_eq_lem_1930 (hM : 0 < M)
    {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ} (n : MatrixLinearStruct240 m → Fin g → ℤ) :
    matrixLinearDef_664 n = IsPolynomialRingsLtPred52 M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((matrixLinearDef_1016 s).1 j : ℕ) : ℤ)) * (((matrixLinearDef_1016 s).2 j : ℕ) : ℤ)) := by
  have prop_fld_1538 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [matrixLinearDef_664, IsPolynomialRingsLtPred52, ← Complex.exp_int_mul]
  congr 1
  simp only [matrixLinearDef_1440, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem polynomial_rings_eq_lem_1124 (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k) (t : ℤ) :
    φ (IsPolynomialRingsLtPred52 M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, IsPolynomialRingsLtPred52, Complex.exp_int_mul]

private theorem polynomial_rings_eq_lem_994 (M k a b r d : ℕ) (t : ℤ) (prop_fld_1538 : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem sum_prod_eq_lem_112 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k)
    {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ} (n : MatrixLinearStruct240 m → Fin g → ℤ) :
    φ (matrixLinearDef_664 n) = (∏ s : MatrixLinearStruct240 m, IsSumLtPred22 M k (matrixLinearDef_1016 s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, matrixLinearDef_1440 n s j *
        ((k * ((matrixLinearDef_1016 s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have prop_fld_1538 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [sum_eq_lem_1930 hM, polynomial_rings_eq_lem_1124 φ k hφ]
  simp only [IsSumLtPred22, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((matrixLinearDef_1016 s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [matrixLinearDef_1440, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact polynomial_rings_eq_lem_994 M k _ _ _ _ _ prop_fld_1538 (Nat.mod_add_div _ _)

private theorem polynomial_rings_prop_of_supp_prod_lem (k : ℕ)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (IsSumLtPred22 M k) (IsSumLtPred22 M k) x ^ m x =
      ∏ s : MatrixLinearStruct240 m, IsSumLtPred22 M k (matrixLinearDef_1016 s) := by
  rw [Fintype.prod_sigma]
  simp only [matrixLinearDef_1016, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem polynomial_rings_eq_lem_7190 (g M : ℕ) (hM : 0 < M) : IsMatrixCoprimeSuppMemPred g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := polynomialRingsDef_884 σ m
  let E : (MatrixLinearStruct240 m → Fin g → ℤ) ≃
      (MatrixLinearStruct240 (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have h_finite_hyp_10 : Finite {n : MatrixLinearStruct240 m → Fin g → ℤ //
      matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : MatrixLinearStruct240 m → Fin g → ℤ //
      matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v}
  have hcoeff : matrixDef_918 (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : MatrixLinearStruct240 m → Fin g → ℤ // matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v},
        matrixLinearDef_664 (E n.1) := by
    have key : ∀ n, (matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v) ↔
        (matrixDef_624 (E n) = A ∧ matrixLinearDef_1524 (E n) = v) := fun n => by
      rw [hE, polynomial_rings_eq_lem_1884 σ hσ1, polynomial_rings_eq_lem_1810 σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : MatrixLinearStruct240
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // matrixDef_624 n' = A ∧
        matrixLinearDef_1524 n' = v} => matrixLinearDef_664 n'.1).symm
  rw [hcoeff, matrixDef_918, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    polynomial_rings_prop_of_supp_prod_lem]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_prod_eq_lem_112 hM φ k hφ, hE, matrixLinearDef_664]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, polynomial_rings_eq_lem_6452 σ hσ1, polynomial_rings_eq_lem_4934, hσ, polynomialRingsDef_1190]

end Arithmetic2.AbelianHeights
