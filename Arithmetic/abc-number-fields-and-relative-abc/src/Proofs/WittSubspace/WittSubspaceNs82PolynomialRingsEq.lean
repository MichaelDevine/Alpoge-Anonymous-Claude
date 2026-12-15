import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdealPart3
import Proofs.WittSubspace.FLogNormPart2
import Proofs.CombinatoricsGraph.FNormLe1184Part2

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

namespace PolynomialRingsNs1438

variable {R : Type} [CommRing R]

lemma polynomial_rings_eq_lem_1318 (j : R) : wittSubspaceDef_454 j (X 0) = X 0 - C j * X 1 := by
  simp [wittSubspaceDef_454]

lemma polynomial_rings_eq_lem_2604 (j : R) : wittSubspaceDef_454 j (X 1) = X 1 := by
  simp [wittSubspaceDef_454]

lemma mvpoly_poly_eq_lem_1848 (j a : R) : wittSubspaceDef_454 j (C a) = C a := by
  simp [wittSubspaceDef_454, algebraMap_eq]

lemma mvpoly_poly_eq_lem_1392 (j : R) (p q : MvPolynomial (Fin 2) R) : wittSubspaceDef_454 j (p + q) =
    wittSubspaceDef_454 j p + wittSubspaceDef_454 j q := by
  simp [wittSubspaceDef_454]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1276 (j : R) (p q : MvPolynomial (Fin 2) R) : wittSubspaceDef_454 j (p * q) =
    wittSubspaceDef_454 j p * wittSubspaceDef_454 j q := by
  simp [wittSubspaceDef_454]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_526 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_932 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    coeffSumDef_4 (wittSubspaceDef_454 j G) (x + j * y) y = coeffSumDef_4 G x y := by
  unfold coeffSumDef_4 wittSubspaceDef_454
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_526]
  congr 2
  funext i
  fin_cases i <;> simp

lemma polynomial_rings_eq_of_mvpoly_poly_lem_870 (j : R) (G : MvPolynomial (Fin 2) R) :
    coeffSumDef_4 (wittSubspaceDef_454 j G) 0 1 = coeffSumDef_4 G (-j) 1 := by
  have h := polynomial_rings_eq_of_mvpoly_poly_lem_932 j G (-j) 1
  simpa using h

lemma polynomial_rings_prop_of_mvpoly_poly_lem_832 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (wittSubspaceDef_454 j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold wittSubspaceDef_454
  exact h

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1382 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (wittSubspaceDef_454 j G) = wittSubspaceDef_454 (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvpoly_poly_eq_lem_1848]
  | add p q hp hq => simp [mvpoly_poly_eq_lem_1392, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1276, map_mul, hp, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1276, map_X]
    fin_cases n <;> simp [polynomial_rings_eq_lem_1318, polynomial_rings_eq_lem_2604]

lemma mvpoly_poly_eq_lem_1926 (j : R) : wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j (X 0)) = X 0 := by
  rw [polynomial_rings_eq_lem_1318]
  simp [wittSubspaceDef_454, algebraMap_eq]

lemma mvpoly_poly_abs_eq_lem_32 (j : R) (G : MvPolynomial (Fin 2) R) : wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvpoly_poly_eq_lem_1848]
  | add p q hp hq => simp [mvpoly_poly_eq_lem_1392, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1276, polynomial_rings_eq_of_mvpoly_poly_lem_1276, hp]
    fin_cases n
    · show p * wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j (X 0)) = p * X 0
      rw [mvpoly_poly_eq_lem_1926]
    · simp [polynomial_rings_eq_lem_2604]

end PolynomialRingsNs1438

open PolynomialRingsNs1438 in
theorem polynomial_rings_eq_lem_5218 : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs1438 := by
  intro R _ j G
  exact ⟨polynomial_rings_prop_of_mvpoly_poly_lem_832 j G, polynomial_rings_eq_of_mvpoly_poly_lem_932 j G, polynomial_rings_eq_of_mvpoly_poly_lem_870 j G,
    fun S _ f => polynomial_rings_eq_of_mvpoly_poly_lem_1382 f j G, mvpoly_poly_abs_eq_lem_32 j G⟩

end Arithmetic2.WittSubspaceNs82

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def MvpolyPolyDerivStruct46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → coeffSumDef_4 G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B') →
    ∃ (h_step_hyp_61374 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_hyp_61374 ≠ 0 ∧
      u * polyMvpolyPolyDef_2 G + w * Polynomial.derivative (polyMvpolyPolyDef_2 G) = Polynomial.C h_step_hyp_61374 ∧
      logHeightFinrankDef_2 h_step_hyp_61374 ≤ 8 * q ^ 2 * (B' + 1)

def PolynomialRingsNs418 : Prop := PolynomialRingsNs1514 → MvpolyPolySeparableStruct → PolyDerivSeparableStruct → MvpolyPolyDerivStruct46

end Arithmetic2.WittSubspaceNs82

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace WittSubspaceNs706

theorem coeff_eq_of_mvpoly_poly_lem_312 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : coeffSumDef_4 G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [coeffSumDef_4, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm coeff_ne_zero_of_val_lem
    have IsPolyCoeffNatDegLePred6 : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end WittSubspaceNs706

end Arithmetic2.WittSubspaceNs82

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

namespace PolynomialRingsNs1796

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1276 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    wittSubspaceDef_454 j (a * b) = wittSubspaceDef_454 j a * wittSubspaceDef_454 j b := by
  unfold wittSubspaceDef_454
  exact map_mul _ a b

theorem polynomial_rings_dvd_of_mvpoly_poly_lem_38 {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    wittSubspaceDef_454 j a ∣ wittSubspaceDef_454 j b := by
  unfold wittSubspaceDef_454
  exact map_dvd _ h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_906 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (wittSubspaceDef_454 j a) := by
  unfold wittSubspaceDef_454
  exact h.map _

end PolynomialRingsNs1796

open PolynomialRingsNs1796 in
theorem polynomial_rings_eq_lem_4864 : PolynomialRingsNs1796 := by
  intro hA K _ j G hG x hx
  have hinv : wittSubspaceDef_454 j (wittSubspaceDef_454 (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_step_hyp_16948 : wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j G) = G := (hA K j G).2.2.2.2
  have hd : wittSubspaceDef_454 (-j) x * wittSubspaceDef_454 (-j) x ∣ G := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1276, ← h_step_hyp_16948]
    exact polynomial_rings_dvd_of_mvpoly_poly_lem_38 (-j) hx
  rw [← hinv]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_906 j (hG _ hd)

end Arithmetic2.WittSubspaceNs82

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

namespace PolynomialRingsNs1514

theorem poly_supp_mem_of_mvpoly_lem_18 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    polyMvpolyPolyDef_2 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [polyMvpolyPolyDef_2, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem supp_coeff_mem_of_mvpoly_poly_lem_58 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (polyMvpolyPolyDef_2 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [poly_supp_mem_of_mvpoly_lem_18, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem polynomial_rings_eq_lem_1102 {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_720 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    polyMvpolyPolyDef_2 (map f G) = (polyMvpolyPolyDef_2 G).map f := by
  rw [polyMvpolyPolyDef_2, polyMvpolyPolyDef_2, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end PolynomialRingsNs1514

open PolynomialRingsNs1514 in
theorem supp_mem_lem_28 : PolynomialRingsNs1514 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => polynomial_rings_eq_of_mvpoly_poly_lem_720 f G⟩
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [supp_coeff_mem_of_mvpoly_poly_lem_58]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [polynomial_rings_eq_lem_1102 m (IsPolyCoeffNatDegLePred6 m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := IsPolyCoeffNatDegLePred6 m hm
    simp [show m 1 ≠ i by omega]

end Arithmetic2.WittSubspaceNs82

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

private lemma poly_eq_of_mvpoly_lem_98 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = polyMvpolyPolyDef_2 G := by
  rw [polyMvpolyPolyDef_2, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_536 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have coreArithmeticDef_2274 : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [coreArithmeticDef_2274, rename_id_apply]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_604 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (polyMvpolyPolyDef_2 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (poly_eq_of_mvpoly_lem_98 G)

private lemma coeff_eq_of_poly_lem_2 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ artin_galois_exists_lem_838 coeff_ne_zero_of_val_lem
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem polynomial_rings_eq_lem_6572 : MvpolyPolySeparableStruct := by
  intro K _ _ q G hG hsq matrix_linear_le_lem_662
  have hH := polynomial_rings_eq_of_mvpoly_poly_lem_604 hG
  have hc : (polyMvpolyPolyDef_2 G).coeff q ≠ 0 := by
    rw [← coeff_eq_of_poly_lem_2, hH]
    rw [coeffSumDef_4, ← polynomial_rings_eq_of_mvpoly_poly_lem_536 G, eval_rename] at matrix_linear_le_lem_662
    convert matrix_linear_le_lem_662 using 3
    funext i
    fin_cases i <;> simp
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    simp [coeffSumDef_4] at matrix_linear_le_lem_662
  have hle : (polyMvpolyPolyDef_2 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree h_ne_zero_hyp_1506).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [polyMvpolyPolyDef_2] using h
  have IsPolyCoeffNatDegLePred6 : (polyMvpolyPolyDef_2 G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨IsPolyCoeffNatDegLePred6, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have core_arithmetic_eq_zero_lem_46 : polyMvpolyPolyDef_2 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← IsPolyCoeffNatDegLePred6, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have mvpoly_poly_tot_deg_le_lem_206 : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      polynomial_rings_eq_of_mvpoly_poly_lem_536]
  have hunit := (hsq _ ⟨_, mvpoly_poly_tot_deg_le_lem_206⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_536] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])

end Arithmetic2.WittSubspaceNs82

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace PolynomialRingsNs418

theorem polynomial_rings_eq_of_mvpoly_poly_lem_840 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : coeffSumDef_4 (map f G) 0 1 = f (coeffSumDef_4 G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [coeffSumDef_4, coeffSumDef_4, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem inj_coeff_sum_eq_zero_lem {F : Type} [Field F] [NumberField F] : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, house]

end PolynomialRingsNs418

open PolynomialRingsNs418 in
theorem polynomial_rings_eq_lem_2824 : PolynomialRingsNs418 := by
  intro hAC h_step_hyp_146 h_step_hyp_34740 F _ _ q G B' hq hG hsq matrix_linear_le_lem_662 hB' h_step_hyp_40776
  obtain ⟨h_step_hyp_15770, h_step_hyp_40124⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_step_hyp_50438 : coeffSumDef_4 (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_840]
    exact fun h => matrix_linear_le_lem_662 (hinj (h.trans (map_zero _).symm))
  obtain ⟨IsPolyCoeffNatDegLePred6, hsep⟩ := h_step_hyp_146 F q _ (hG.map _) hsq h_step_hyp_50438
  rw [h_step_hyp_40124] at IsPolyCoeffNatDegLePred6 hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at IsPolyCoeffNatDegLePred6
  refine h_step_hyp_34740 F q (polyMvpolyPolyDef_2 G) B' hq IsPolyCoeffNatDegLePred6 hsep hB' fun i => ?_
  rw [h_step_hyp_15770 i]
  split_ifs
  · exact h_step_hyp_40776 _
  · rw [inj_coeff_sum_eq_zero_lem]; exact hB'

end Arithmetic2.WittSubspaceNs82

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace WittSubspaceNs280

variable {F : Type} [Field F] [NumberField F]

theorem inf_place_log_eq_of_sum_lem_4 (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = logNorm y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem log_eq_of_inf_place_lem_14 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end WittSubspaceNs280

open WittSubspaceNs280 in
theorem witt_subspace_ne_zero_lem_198 : WittSubspaceNs280 := by
  intro h_step_hyp_23480 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [h_step_hyp_23480 F x y hy, ← inf_place_log_eq_of_sum_lem_4 y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, log_eq_of_inf_place_lem_14 w _ _ hy']

end Arithmetic2.WittSubspaceNs82

end
