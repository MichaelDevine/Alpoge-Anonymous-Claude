import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin
import Proofs.PolynomialRings.GCoeffSumMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A MvPolynomial

noncomputable section

abbrev ArtinGaloisNs912 : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def abelianHeightsDef_482 (i : Fin 4) : ArtinGaloisNs912 := X (Sum.inl (Fin.castAdd 4 i))

def abelianHeightsDef_334 (i : Fin 4) : ArtinGaloisNs912 := X (Sum.inl (Fin.natAdd 4 i))

def abelianHeightsDef_106 (j : Fin 9) : ArtinGaloisNs912 := X (Sum.inr j)

def MatrixLinearNs1012 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def IsAbelianHeightsLtPred32 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def abelianHeightsDef_16 (i : Fin 4) : ArtinGaloisNs912 := C 3 * abelianHeightsDef_482 i ^ 2 + C 2 * abelianHeightsDef_106 (MatrixLinearNs1012 i) * abelianHeightsDef_482 i + abelianHeightsDef_106 (IsAbelianHeightsLtPred32 i)

def derivDef_74 (i : Fin 4) : Derivation ℤ ArtinGaloisNs912 ArtinGaloisNs912 :=
  (C 2 * abelianHeightsDef_334 i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + abelianHeightsDef_16 i • pderiv (Sum.inl (Fin.natAdd 4 i))

def sumDef_396 (v : Fin 4 → ℤ) : Derivation ℤ ArtinGaloisNs912 ArtinGaloisNs912 := ∑ i, v i • derivDef_74 i

def polynomial_rings_prop_of_mvpoly_poly_lem_412 {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : ArtinGaloisNs912 →ₐ[ℤ] MatrixLinearNs2040 :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (abelianHeightsDef_556 l1 r j))))

lemma abelian_heights_ne_lem_18 (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma abelian_heights_ne_lem_20 (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => abelian_heights_ne_lem_18 j i h.symm


section Gen

variable {l : ℂ} {Λ : AbelianHeightsNs22 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma poly_deriv_eq_lem_104 : Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 3 = Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 := by simp [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, AbelianHeightsNs22.core_arithmetic_eq_lem_17920]

lemma poly_deriv_eq_lem_122 (H : MatrixLinearNs104 Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (convexMeasureDef_152 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) =
      C 3 * convexMeasureDef_152 i ^ 2 + C 2 * C (ι (abelianHeightsDef_556 l1 r (MatrixLinearNs1012 i))) * convexMeasureDef_152 i + C (ι (abelianHeightsDef_556 l1 r (IsAbelianHeightsLtPred32 i))) := by
  have matrix_linear_le_lem_662 : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 j = AbelianHeightsNs446.f l := by
    intro j hj
    have : Λ.core_arithmetic_eq_lem_17920 j = Λ.L1 := by simp [AbelianHeightsNs22.core_arithmetic_eq_lem_17920, hj]
    simp only [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, this, Λ.logExpDef_12]
  have hf : ∀ j, Polynomial.aeval (convexMeasureDef_152 j) (Polynomial.derivative (AbelianHeightsNs446.f l)) =
      C 3 * convexMeasureDef_152 j ^ 2 + C 2 * C (-(1 + l)) * convexMeasureDef_152 j + C l := by
    intro j
    simp only [AbelianHeightsNs446.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (convexMeasureDef_152 j) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2)) =
      C 3 * convexMeasureDef_152 j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * convexMeasureDef_152 j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, matrix_linear_le_lem_662 0 (by decide), hf]
    simp [MatrixLinearNs1012, IsAbelianHeightsLtPred32, abelianHeightsDef_556, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, matrix_linear_le_lem_662 1 (by decide), hf]
    simp [MatrixLinearNs1012, IsAbelianHeightsLtPred32, abelianHeightsDef_556, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [MatrixLinearNs1012, IsAbelianHeightsLtPred32, abelianHeightsDef_556]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, poly_deriv_eq_lem_104, hg]
    simp [MatrixLinearNs1012, IsAbelianHeightsLtPred32, abelianHeightsDef_556]

end Gen

lemma sum_mem_lem_1734 {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section h_step_hyp_54564

variable {l : ℂ} {Λ : AbelianHeightsNs22 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma deriv_lt_lem_10 (v : Fin 4 → ℤ) (i : Fin 4) : sumDef_396 v (abelianHeightsDef_482 i) = C (v i) * (C 2 * abelianHeightsDef_334 i) := by
  fin_cases i <;> simp [sumDef_396, derivDef_74, abelianHeightsDef_482, sum_mem_lem_1734, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma deriv_eq_zero_lem_82 (v : Fin 4 → ℤ) (i : Fin 4) : sumDef_396 v (abelianHeightsDef_334 i) = C (v i) * abelianHeightsDef_16 i := by
  fin_cases i <;> simp [sumDef_396, derivDef_74, abelianHeightsDef_334, sum_mem_lem_1734, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma deriv_eq_zero_lem_88 (v : Fin 4 → ℤ) (j : Fin 9) : sumDef_396 v (abelianHeightsDef_106 j) = 0 := by
  simp [sumDef_396, derivDef_74, abelianHeightsDef_106, sum_mem_lem_1734, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma poly_deriv_lt_lem_2 (w : Fin 4 → ℂ) (i : Fin 4) : Λ.val_iff_lem_160 w (convexMeasureDef_152 i) = w i • (2 * artinGaloisDef_864 i) := by
  fin_cases i <;> simp [AbelianHeightsNs22.val_iff_lem_160, AbelianHeightsNs22.mvpolyPolyDerivDef_18, convexMeasureDef_152, sum_mem_lem_1734, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma poly_deriv_eq_lem_112 (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.val_iff_lem_160 w (artinGaloisDef_864 i) = w i • Polynomial.aeval (convexMeasureDef_152 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) := by
  fin_cases i <;> simp [AbelianHeightsNs22.val_iff_lem_160, AbelianHeightsNs22.mvpolyPolyDerivDef_18, artinGaloisDef_864, sum_mem_lem_1734, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma mvpoly_poly_eq_zero_lem_136 (w : Fin 4 → ℂ) (c : ℂ) : Λ.val_iff_lem_160 w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end h_step_hyp_54564

section IsPolynomialRingsEqPred1472

variable {l : ℂ} {Λ : AbelianHeightsNs22 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma abelian_heights_eq_lem_634 (a : ℤ) : ((a : MatrixLinearNs2040)) = C (a : ℂ) := (map_intCast (C : ℂ →+* MatrixLinearNs2040) a).symm

omit [NumberField K1] in
lemma abelian_heights_eq_lem_164 (k : Fin 8) : polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (X (Sum.inl k)) = X k := by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]

omit [NumberField K1] in
lemma abelian_heights_exists_lem_172 (j : Fin 9) : polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (X (Sum.inr j)) = C (ι (abelianHeightsDef_556 l1 r j)) := by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]

lemma abelian_heights_lt_lem_130 (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma abelian_heights_eq_lem_3018 (a : ℤ) : polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (C a) = C (a : ℂ) := by
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, aeval_C, eq_intCast, abelian_heights_eq_lem_634]

lemma abelian_heights_eq_lem_396 (H : MatrixLinearNs104 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (sumDef_396 v (X s)) = Λ.val_iff_lem_160 (fun i => (v i : ℂ)) (polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (X s)) := by
  rcases s with k | j
  · rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (sumDef_396 v (abelianHeightsDef_482 i)) = Λ.val_iff_lem_160 _ (polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (abelianHeightsDef_482 i))
      have hx : polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (abelianHeightsDef_482 i) = convexMeasureDef_152 i := by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, abelianHeightsDef_482, convexMeasureDef_152]
      rw [deriv_lt_lem_10, hx, poly_deriv_lt_lem_2]
      simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, abelianHeightsDef_334, artinGaloisDef_864, smul_eq_C_mul, abelian_heights_eq_lem_3018]
    · change polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (sumDef_396 v (abelianHeightsDef_334 i)) = Λ.val_iff_lem_160 _ (polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (abelianHeightsDef_334 i))
      have hy : polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (abelianHeightsDef_334 i) = artinGaloisDef_864 i := by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, abelianHeightsDef_334, artinGaloisDef_864]
      rw [deriv_eq_zero_lem_82, hy, poly_deriv_eq_lem_112, poly_deriv_eq_lem_122 H]
      simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, abelianHeightsDef_16, abelianHeightsDef_482, abelianHeightsDef_106, convexMeasureDef_152, smul_eq_C_mul, abelian_heights_eq_lem_3018, map_ofNat]
      ring
  · change polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (sumDef_396 v (abelianHeightsDef_106 j)) = Λ.val_iff_lem_160 _ (polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (abelianHeightsDef_106 j))
    have hz : polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (abelianHeightsDef_106 j) = C (ι (abelianHeightsDef_556 l1 r j)) := by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, abelianHeightsDef_106]
    rw [deriv_eq_zero_lem_88, map_zero, hz, mvpoly_poly_eq_zero_lem_136]

lemma abelian_heights_eq_lem_2284 (H : MatrixLinearNs104 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : ArtinGaloisNs912) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (sumDef_396 v P) = Λ.val_iff_lem_160 (fun i => (v i : ℂ)) (polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : ArtinGaloisNs912) = algebraMap ℤ ArtinGaloisNs912 a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, abelian_heights_eq_lem_3018, mvpoly_poly_eq_zero_lem_136]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, abelian_heights_eq_lem_396 H v s]

lemma abelian_heights_eq_lem_110 (H : MatrixLinearNs104 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : ArtinGaloisNs912) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r ((⇑(sumDef_396 v))^[k] P) = (⇑(Λ.val_iff_lem_160 (fun i => (v i : ℂ))))^[k] (polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', abelian_heights_eq_lem_2284 H, ih]

def wittSubspaceDef_314 : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma mvpoly_poly_eq_lem_2174 (F : MvPolynomial (Fin 4) ℤ) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r (rename wittSubspaceDef_314 F) = mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [abelian_heights_eq_lem_3018, mvpolyPolyDef_1246]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, wittSubspaceDef_314, abelian_heights_eq_lem_164]
    simp [mvpolyPolyDef_1246]

lemma abelian_heights_eq_lem_3188 (P : ArtinGaloisNs912) :
    aeval Λ.tensorLiouvilleDef_20 (polynomial_rings_prop_of_mvpoly_poly_lem_412 ι l1 r P) = aeval (Sum.elim Λ.tensorLiouvilleDef_20 (fun j => ι (abelianHeightsDef_556 l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [abelian_heights_eq_lem_3018]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [abelian_heights_eq_lem_164, aeval_X, aeval_X]; rfl
    · rw [abelian_heights_exists_lem_172, aeval_C, aeval_X]; rfl

end IsPolynomialRingsEqPred1472

section MatrixLinearNs2836

variable {l : ℂ} {Λ : AbelianHeightsNs22 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma deriv_eq_zero_lem_54 (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma abelian_heights_eq_zero_lem_234 (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (polyDef_8 L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [deriv_eq_zero_lem_54 L w hw] at h
  simp only [polyDef_8, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma abelian_heights_eq_zero_lem_172 (i : Fin 4) : Λ.abelianHeightsDef_634 i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice ∧ Λ.abelianHeightsDef_634 i / 2 ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
  fin_cases i <;>
    simp [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma abelian_heights_eq_zero_lem_8 (i : Fin 4) : Λ.tensorLiouvilleDef_20 (Fin.natAdd 4 i) = 0 := by
  simp only [AbelianHeightsNs22.tensorLiouvilleDef_20, AbelianHeightsNs22.IsSuppAbsLePred, Fin.addCases_right, AbelianHeightsNs22.derivDef_4]
  rw [deriv_eq_zero_lem_54 _ _ (abelian_heights_eq_zero_lem_172 i).1, zero_div]

lemma mvpoly_poly_eq_zero_lem_246 (i : Fin 4) : (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i).eval (Λ.tensorLiouvilleDef_20 (Fin.castAdd 4 i)) = 0 := by
  simp only [AbelianHeightsNs22.tensorLiouvilleDef_20, AbelianHeightsNs22.IsSuppAbsLePred, Fin.addCases_left, AbelianHeightsNs22.abelianHeightsDef_14, AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4]
  exact abelian_heights_eq_zero_lem_234 _ _ _ (abelian_heights_eq_zero_lem_172 i).1 (abelian_heights_eq_zero_lem_172 i).2

def IsMvpolyPolyMvpolyExistsPred18 (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma mvpoly_poly_eq_lem_2322 (H : MatrixLinearNs104 Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, IsMvpolyPolyMvpolyExistsPred18 s ∧ Λ.tensorLiouvilleDef_20 (Fin.castAdd 4 i) = ι (aeval (abelianHeightsDef_556 l1 r) s) := by
  have hr := mvpoly_poly_eq_zero_lem_246 (Λ := Λ) i
  set x := Λ.tensorLiouvilleDef_20 (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i = AbelianHeightsNs446.f l := by
      have : Λ.core_arithmetic_eq_lem_17920 i = Λ.L1 := by simp [AbelianHeightsNs22.core_arithmetic_eq_lem_17920, hi]
      simp only [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, this, Λ.logExpDef_12]
    rw [hf] at hr
    simp only [AbelianHeightsNs446.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, abelianHeightsDef_556]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, abelianHeightsDef_556, H.hl]⟩
  · have hf : Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i = Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 := by
      have h1 : Λ.core_arithmetic_eq_lem_17920 i = Λ.L2 := by simp [AbelianHeightsNs22.core_arithmetic_eq_lem_17920, hi]
      have h2 : Λ.core_arithmetic_eq_lem_17920 2 = Λ.L2 := by simp [AbelianHeightsNs22.core_arithmetic_eq_lem_17920]
      simp only [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, abelianHeightsDef_556]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, abelianHeightsDef_556]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, abelianHeightsDef_556]⟩

end MatrixLinearNs2836

section h_step_hyp_6390

variable {l : ℂ} {Λ : AbelianHeightsNs22 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def coeffDef_70 (Λ : AbelianHeightsNs22 l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma mvpoly_poly_lt_lem_14 (a : ℕ) : Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38 = fun i => ((coeffDef_70 Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [AbelianHeightsNs22.abelianHeightsDef_260, AbelianHeightsNs22.complexAnalyticDef_38, AbelianHeightsNs22.CoreArithmeticNs1466, coeffDef_70]

lemma abelian_heights_eq_of_mvpoly_poly_lem_40 {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem prod_mem_lem_284 (H : MatrixLinearNs104 Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, IsMvpolyPolyMvpolyExistsPred18 (lam s)) ∧
      artinGaloisDef_1432 Λ F a k = ι (aeval (abelianHeightsDef_556 l1 r) (bind₁ lam ((⇑(sumDef_396 (coeffDef_70 Λ a)))^[k] (rename wittSubspaceDef_314 F)))) := by
  choose IsCoreArithmeticExistsPred526 prop_fld_1984 zmodDef_48 using mvpoly_poly_eq_lem_2322 H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases IsCoreArithmeticExistsPred526 (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.tensorLiouvilleDef_20 (fun j => ι (abelianHeightsDef_556 l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (abelianHeightsDef_556 l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [zmodDef_48 i, abelian_heights_eq_of_mvpoly_poly_lem_40]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact abelian_heights_eq_zero_lem_8 i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact prop_fld_1984 i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold artinGaloisDef_1432
    rw [mvpoly_poly_lt_lem_14, ← mvpoly_poly_eq_lem_2174 (ι := ι) (l1 := l1) (r := r), ← abelian_heights_eq_lem_110 H, abelian_heights_eq_lem_3188, abelian_heights_eq_of_mvpoly_poly_lem_40,
      aeval_bind₁]
    have e : Sum.elim Λ.tensorLiouvilleDef_20 (fun j => ι (abelianHeightsDef_556 l1 r j)) =
        fun s => aeval (fun j => ι (abelianHeightsDef_556 l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end h_step_hyp_6390

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs
