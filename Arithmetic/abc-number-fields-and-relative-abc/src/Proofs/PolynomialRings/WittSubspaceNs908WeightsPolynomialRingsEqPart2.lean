import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrankPart2
import Proofs.WittSubspace.WittSubspaceNs908LogLe98

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130)

namespace PolynomialRingsWeightsNs

section h_step_hyp_30276
variable {F : Type} [Field F] [NumberField F]

theorem polynomial_rings_eq_zero_lem_74 {x : 𝓞 F} (hx : house (x : F) ≤ 1) : logHeightFinrankDef_2 x = 0 := by
  simp [logHeightFinrankDef_2, max_eq_left hx]

theorem abs_eq_zero_lem_16 {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : logHeightFinrankDef_2 x = 0 := by
  apply polynomial_rings_eq_zero_lem_74
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem log_le_lem_1174 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)

end h_step_hyp_30276

section Weights
variable {ι : Type}

theorem artin_galois_le_lem_42 (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : ackermannBound n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold ackermannBound polynomialRingsDef_772
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem polynomial_rings_le_lem_1596 (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section IsMvpolyPolyLtPred30
variable {ι : Type} {s : ℕ}

def polynomialRingsDef_962 (a : ι →₀ ℕ) (e : ℕ) : PolynomialRingsStruct44 ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) e

theorem polynomial_rings_eq_lem_2340 (a : ι →₀ ℕ) (e : ℕ) (l : ι) : polynomialRingsDef_962 (s := s) a e (Sum.inl l) = a l := by
  simp [polynomialRingsDef_962, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, coreArithmeticDef_1746]

theorem polynomial_rings_prop_lem_1932 (a : ι →₀ ℕ) (e : ℕ) :
    ((polynomialRingsDef_962 (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold polynomialRingsDef_962
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem polynomial_rings_prop_lem_416 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : polynomialRingsDef_962 (s := s) a (E - Finsupp.weight w a) = polynomialRingsDef_962 (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← polynomial_rings_eq_lem_2340 (s := s) a (E - Finsupp.weight w a) l, h, polynomial_rings_eq_lem_2340]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_150 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : PolynomialRingsStruct44 ι Unit s →₀ ℕ) :
    (mvpolyPolySuppDef_24 (s := s) w E U).coeff b = 0 ∨ ∃ a, (mvpolyPolySuppDef_24 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (mvpolyPolySuppDef_24 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if polynomialRingsDef_962 (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold mvpolyPolySuppDef_24
    rw [coeff_sum]
    simp only [coeff_monomial, polynomialRingsDef_962]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, polynomialRingsDef_962 (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ coeff_ne_zero_of_val_lem => by
      rw [ite_eq_right_iff]
      intro h'
      exact (coeff_ne_zero_of_val_lem (polynomial_rings_prop_lem_416 w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem polynomial_rings_prop_of_mvpoly_poly_lem_270 {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (mvpolyPolySuppDef_24 (s := s) w E U).totalDegree ≤ D + E := by
  unfold mvpolyPolySuppDef_24
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((polynomialRingsDef_962 (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [polynomial_rings_prop_lem_1932]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end IsMvpolyPolyLtPred30

section Small
variable {σ R : Type} [CommRing R]

theorem tot_deg_le_lem_42 (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem mvpoly_poly_tot_deg_le_lem_68 (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (tot_deg_le_lem_42 a) (tot_deg_le_lem_42 b))

theorem mvpoly_poly_eq_lem_1004 (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem mvpoly_poly_coeff_eq_zero_lem_78 (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have coeff_ne_zero_of_val_lem : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [mvpoly_poly_eq_lem_1004, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) coeff_ne_zero_of_val_lem
  · simp
  · simp
  · simp

theorem mvpoly_poly_coeff_eq_zero_lem_32 (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [mvpoly_poly_eq_lem_1004, mvpoly_poly_eq_lem_1004, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_9940 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_9940
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans matrix_linear_eq_lem_9940.symm) h1
  · simp
  · exact absurd (e2.trans matrix_linear_eq_lem_9940.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1078 (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        IsMvpolyPolySubmoduleLePred6 K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [abs_eq_zero_lem_16 (hc m), mul_zero]
  exact matrix_eq_zero_lem_168

end Slow

theorem matrix_linear_le_lem_770 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ polynomialRingsDef_150 k := by
  unfold polynomialRingsDef_150
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end PolynomialRingsWeightsNs

open PolynomialRingsWeightsNs in
theorem polynomial_rings_le_lem_1490 : MvpolyPolyStruct380 := by
  intro F _ _ ι κ n s k hn hnk IsAbsExistsPred382 Q' J ρ u τ matrix_eq_zero_lem_168 hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have mvpoly_poly_supp_mem_lem_114 : (1 : ℝ) ≤ (polynomialRingsDef_1130 k : ℝ) := by
    unfold polynomialRingsDef_1130
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (polynomialRingsDef_1130 k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) matrix_eq_zero_lem_168.le
  have hK : 2 ≤ polynomialRingsDef_150 k := by
    unfold polynomialRingsDef_150
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i))
    have hE : suppMvpolyPolyDef n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold suppMvpolyPolyDef
      refine Finset.sup_le fun b hb => ?_
      exact (polynomial_rings_le_lem_1596 _ _ (artin_galois_le_lem_42 n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(polynomial_rings_prop_of_mvpoly_poly_lem_270 _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (matrix_linear_le_lem_770 n k hk hnk)
    · rcases polynomial_rings_prop_of_mvpoly_poly_lem_150 (s := s) (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, abs_eq_zero_lem_16 (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have matrix_linear_eq_lem_12664 : (Q' : ℝ) ≤ IsAbsExistsPred382 := by exact_mod_cast (by omega : Q' ≤ IsAbsExistsPred382)
        calc (Q' : ℝ) * logHeightFinrankDef_2 ((ρ i).coeff c) ≤ IsAbsExistsPred382 * logHeightFinrankDef_2 ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right matrix_linear_eq_lem_12664 (log_le_lem_1174 _)
          _ ≤ J := (hρ i).2 c
          _ ≤ polynomialRingsDef_1130 k * J := le_mul_of_one_le_left matrix_eq_zero_lem_168.le mvpoly_poly_supp_mem_lem_114
  · fin_cases a
    · show IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (X (Sum.inl (u j)) - X (polynomialRingsDef_220 j f 0) * X (polynomialRingsDef_220 j f 1))
      refine polynomial_rings_prop_of_mvpoly_poly_lem_1078 _ _ _ _ hK hJ' ?_
          (mvpoly_poly_coeff_eq_zero_lem_78 _ _ _ (by simp [polynomialRingsDef_220]) (by simp [polynomialRingsDef_220]))
      exact (totalDegree_sub _ _).trans (max_le ((tot_deg_le_lem_42 _).trans (by norm_num))
        (mvpoly_poly_tot_deg_le_lem_68 _ _))
    · show IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1)
      refine polynomial_rings_prop_of_mvpoly_poly_lem_1078 _ _ _ _ hK hJ' ?_
        (mvpoly_poly_coeff_eq_zero_lem_32 _ _ _ _ (by simp [polynomialRingsDef_220]) (by simp [polynomialRingsDef_220]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (mvpoly_poly_tot_deg_le_lem_68 _ _) (mvpoly_poly_tot_deg_le_lem_68 _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

namespace PolynomialRingsHomNs

section Hom
variable {ι : Type} {s : ℕ}

theorem polynomial_rings_eq_lem_4224 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_178 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    mvpolyPolySuppDef_24 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold mvpolyPolySuppDef_24
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_32 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : PolynomialRingsStruct44 ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x coreArithmeticDef_1746 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (mvpolyPolySuppDef_24 (s := s) w E U) = x coreArithmeticDef_1746 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x coreArithmeticDef_1746 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_178, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, polynomial_rings_eq_lem_4224, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_6 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def core_arithmetic_nonempty_lem (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    PolynomialRingsStruct44 ι Unit s → F :=
  fun l => (absAbsDef_16 n k q J z u c l : F) / (q : F) ^ mvpolyPolyDef_1270 n k q J τ z u l

theorem polynomial_rings_prop_lem_94 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    core_arithmetic_nonempty_lem (s := s) n k q J τ z u c coreArithmeticDef_1746 = 1 / (q : F) ^ mvpolyPolyLogDef_4 n k q J := by
  simp [core_arithmetic_nonempty_lem, absAbsDef_16, mvpolyPolyDef_1270, coreArithmeticDef_1746]

theorem polynomial_rings_prop_lem_780 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    core_arithmetic_nonempty_lem (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * core_arithmetic_nonempty_lem (s := s) n k q J τ z u c coreArithmeticDef_1746 ^ ackermannBound n k τ l := by
  rw [polynomial_rings_prop_lem_94, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_312 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (core_arithmetic_nonempty_lem (s := s) n k q J τ z u c)
        (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ suppMvpolyPolyDef n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound n k τ) a) ha
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_32 (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (polynomial_rings_prop_lem_780 n k q J τ z u c) hE,
    polynomial_rings_eq_of_mvpoly_poly_lem_6, hρ i]
  simp

theorem polynomial_rings_prop_lem_1286 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (core_arithmetic_nonempty_lem (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (polynomialRingsDef_220 j () 0) * X (polynomialRingsDef_220 j () 1) :
          MvPolynomial (PolynomialRingsStruct44 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [core_arithmetic_nonempty_lem, absAbsDef_16, mvpolyPolyDef_1270, polynomialRingsDef_220]
  field_simp
  ring

theorem polynomial_rings_prop_lem_1714 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (core_arithmetic_nonempty_lem (s := s) n k q J τ z u c)
      (X (polynomialRingsDef_220 j () 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j () 3) * X (polynomialRingsDef_220 j () 0) - 1 :
          MvPolynomial (PolynomialRingsStruct44 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, polynomial_rings_prop_lem_94]
  simp [core_arithmetic_nonempty_lem, absAbsDef_16, mvpolyPolyDef_1270, polynomialRingsDef_220]
  field_simp
  ring

end Field

end PolynomialRingsHomNs

open PolynomialRingsHomNs in
theorem polynomial_rings_ne_zero_lem_256 : MvpolyPolyPrimeStruct6 := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have polynomial_rings_eq_lem_1442 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (core_arithmetic_nonempty_lem n k q J τ z u c) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_312 hρ i
    · cases f
      fin_cases a
      · exact polynomial_rings_prop_lem_1286 polynomial_rings_eq_lem_1442 j
      · exact polynomial_rings_prop_lem_1714 polynomial_rings_eq_lem_1442 j
  · simp only [mvpolyPolyDef_1218, IsMvpolyPolyLtPred4, hj, ↓reduceDIte]
    rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_772 ackermannBound)

namespace PolynomialRingsNs252

theorem artin_galois_le_lem_42 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    ackermannBound n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound polynomialRingsDef_772
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem polynomial_rings_le_lem_108 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end PolynomialRingsNs252

open PolynomialRingsNs252 in
theorem polynomial_rings_eq_lem_5632 : MvpolyPolySuppStruct12 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ IsPolyCoeffNatDegLePred6 i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (IsPolyCoeffNatDegLePred6 i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (ackermannBound n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          polynomial_rings_le_lem_108 _ _ (artin_galois_le_lem_42 n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (IsPolyCoeffNatDegLePred6 i))
      _ = (n + 1) * k ^ 3 := by ring

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908

theorem core_arithmetic_eq_lem_17460 : PolynomialRingsNs398 := polynomial_rings_le_lem_1806 finrank_lt_lem_84 polynomial_rings_le_lem_182 combinatorics_graph_lt_lem_200

theorem core_arithmetic_eq_lem_21646 : MvpolyPolyPrimeStruct20 := polynomial_rings_eq_lem_1054 polynomial_rings_le_lem_1490 polynomial_rings_ne_zero_lem_256

theorem core_arithmetic_eq_lem_2988 : MvpolyPolyTotDegStruct16 := abs_lt_lem_132 IsTensorLiouvilleEqPred8 polynomial_rings_eq_lem_5632

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
