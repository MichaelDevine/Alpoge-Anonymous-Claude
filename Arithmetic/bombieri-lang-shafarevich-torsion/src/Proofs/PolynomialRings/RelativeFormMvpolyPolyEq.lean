import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace PolynomialRingsNs636

open MvPolynomial

section WittSubspaceWeightsNs4

variable {σ ν : Type}

theorem mvpoly_poly_eq_lem_864 {H : MvPolynomial σ ℂ} {D : ℕ} (hH : H.IsHomogeneous D)
    (t : ℂ) (y : σ → ℂ) : eval (t • y) H = t ^ D * eval y H := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = D := by
    have := hH (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

def mvpoly_poly_finrank_eq_zero_lem : Option ν → Option (Option ν) := fun o => o.elim none fun k => some (some k)

theorem mvpoly_poly_inj_lt_lem_2 : Function.Injective (mvpoly_poly_finrank_eq_zero_lem (ν := ν)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [mvpoly_poly_finrank_eq_zero_lem]

noncomputable def mvpolyPolyDef_462 :
    MvPolynomial (Option (Option ν)) ℂ →ₐ[ℂ] MvPolynomial (Option ν) ℂ :=
  aeval fun o => o.elim (X none) fun o' => o'.elim 1 fun k => X (some k)

noncomputable def mvpolyPolyDef_10 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    MvPolynomial (Option (Option ν)) ℂ :=
  ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename mvpoly_poly_finrank_eq_zero_lem B) * X (some none) ^ (D - j)

theorem polynomial_rings_le_of_poly_lem (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (mvpolyPolyDef_10 D B).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have := (homogeneousComponent_isHomogeneous j (rename mvpoly_poly_finrank_eq_zero_lem B)).mul
    ((isHomogeneous_X ℂ (some none : Option (Option ν))).pow (D - j))
  convert this using 1
  rw [Finset.mem_range] at hj
  omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1158 (B : MvPolynomial (Option ν) ℂ) :
    mvpolyPolyDef_462 (rename mvpoly_poly_finrank_eq_zero_lem B) = B := by
  rw [mvpolyPolyDef_462, aeval_rename]
  convert aeval_X_left_apply B
  funext o
  rcases o with _ | _ <;> rfl

theorem polynomial_rings_eq_of_poly_nat_deg_lem {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) :
    mvpolyPolyDef_462 (mvpolyPolyDef_10 D B) = B := by
  have e : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename mvpoly_poly_finrank_eq_zero_lem B) =
      rename mvpoly_poly_finrank_eq_zero_lem B := by
    conv_rhs => rw [← sum_homogeneousComponent (rename mvpoly_poly_finrank_eq_zero_lem B)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun j _ hj => ?_).symm
    · have := totalDegree_rename_le mvpoly_poly_finrank_eq_zero_lem B
      omega
    · refine homogeneousComponent_eq_zero _ _ ?_
      rw [Finset.mem_range] at hj
      omega
  have one : mvpolyPolyDef_462 (X (some none) : MvPolynomial (Option (Option ν)) ℂ) = 1 := by
    simp [mvpolyPolyDef_462]
  simp only [mvpolyPolyDef_10, map_sum, map_mul, map_pow, one, one_pow, mul_one]
  rw [← map_sum, e, polynomial_rings_eq_of_mvpoly_poly_lem_1158]

theorem deg_le_of_mvpoly_poly_lem_2 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (mvpolyPolyDef_10 D B).degreeOf none ≤ B.degreeOf none := by
  classical
  refine (degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j _ => (degreeOf_mul_le _ _ _).trans ?_)
  have h1 : (homogeneousComponent j (rename mvpoly_poly_finrank_eq_zero_lem B)).degreeOf none ≤ B.degreeOf none := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [← degreeOf_rename_of_injective mvpoly_poly_inj_lt_lem_2 none]
    refine monomial_le_degreeOf _ ?_
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    rw [MvPolynomial.mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  have h2 : (X (some none) ^ (D - j) : MvPolynomial (Option (Option ν)) ℂ).degreeOf none = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
    simp [degreeOf_X]
  omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1034 (y : Option (Option ν) → ℂ) (hy : y (some none) = 1)
    (H : MvPolynomial (Option (Option ν)) ℂ) : eval (y ∘ mvpoly_poly_finrank_eq_zero_lem) (mvpolyPolyDef_462 H) = eval y H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_462]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases o with _ | _ | k <;> simp [mvpolyPolyDef_462, mvpoly_poly_finrank_eq_zero_lem, hy]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_464 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (y : Option (Option ν) → ℂ) (hy : y (some none) ≠ 0) :
    eval y H =
      y (some none) ^ D * eval (fun o => y (mvpoly_poly_finrank_eq_zero_lem o) / y (some none)) (mvpolyPolyDef_462 H) := by
  have e : y = y (some none) • fun o => y o / y (some none) := funext fun o => by
    simp [mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [mvpoly_poly_eq_lem_864 hH]
  congr 1
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_1034 _ (div_self hy) H).symm

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_8 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (h : mvpolyPolyDef_462 H = 0) : H = 0 := by
  have : H * X (some none) = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y (some none) = 0
    · rw [hy, mul_zero]
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_464 hH y hy, h, map_zero, mul_zero, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right (X_ne_zero _)

end WittSubspaceWeightsNs4

section AbelianHeightsNs338

variable {ν A : Type} (q : A → Option (Option ν) → ℂ)

noncomputable def mvpolyPolyDef_382 (a : A) (o : Option ν) : ℂ := q a (mvpoly_poly_finrank_eq_zero_lem o) / q a (some none)

def IsMvpolyPolyNeZeroPred8 (B : MvPolynomial (Option ν) ℂ) : Prop :=
  ∀ a, q a (some none) ≠ 0 → eval (mvpolyPolyDef_382 q a) B = 0

def IsMvpolyPolyDegExistsPred2 (D k : ℕ) : Prop := ∃ Q : MvPolynomial (Option (Option ν)) ℂ,
  Q ≠ 0 ∧ Q.IsHomogeneous D ∧ Q.degreeOf none ≤ k ∧ ∀ a, eval (q a) Q = 0

variable {q}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_12 {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) {a : A}
    (ha : q a (some none) ≠ 0) :
    eval (q a) (mvpolyPolyDef_10 D B) = q a (some none) ^ D * eval (mvpolyPolyDef_382 q a) B := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_464 (polynomial_rings_le_of_poly_lem D B) _ ha, polynomial_rings_eq_of_poly_nat_deg_lem hB]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_348 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) {a : A} (ha : q a (some none) ≠ 0) :
    eval (q a) H = q a (some none) ^ D * eval (mvpolyPolyDef_382 q a) (mvpolyPolyDef_462 H) :=
  polynomial_rings_eq_of_mvpoly_poly_lem_464 hH _ ha

theorem polynomial_rings_prop_of_mvpoly_poly_lem_770 (common : MatrixLinearNs122.MvpolyPolyDerivStruct18 q) {B₁ B₂ : MvPolynomial (Option ν) ℂ}
    (h : IsMvpolyPolyNeZeroPred8 q (B₁ * B₂)) : IsMvpolyPolyNeZeroPred8 q B₁ ∨ IsMvpolyPolyNeZeroPred8 q B₂ := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n₁, n₂⟩ := hn
  simp only [IsMvpolyPolyNeZeroPred8, not_forall, exists_prop] at n₁ n₂
  obtain ⟨a₁, h₁, e₁⟩ := n₁
  obtain ⟨a₂, h₂, e₂⟩ := n₂
  let H : Option Bool → MvPolynomial (Option (Option ν)) ℂ := fun t => t.elim (X (some none))
    fun b => cond b (mvpolyPolyDef_10 B₁.totalDegree B₁) (mvpolyPolyDef_10 B₂.totalDegree B₂)
  obtain ⟨a, ha⟩ := common (Option Bool) H <| by
    rintro (_ | _ | _)
    · exact ⟨⟨1, isHomogeneous_X _ _⟩, a₁, by simpa [H] using h₁⟩
    · refine ⟨⟨_, polynomial_rings_le_of_poly_lem _ _⟩, a₂, ?_⟩
      simp only [H, Option.elim, Bool.cond_false]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_12 le_rfl h₂]
      exact mul_ne_zero (pow_ne_zero _ h₂) e₂
    · refine ⟨⟨_, polynomial_rings_le_of_poly_lem _ _⟩, a₁, ?_⟩
      simp only [H, Option.elim, Bool.cond_true]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_12 le_rfl h₁]
      exact mul_ne_zero (pow_ne_zero _ h₁) e₁
  have h0 : q a (some none) ≠ 0 := by simpa [H] using ha none
  have n1 := ha (some true)
  have polynomial_rings_not_lem_24 := ha (some false)
  simp only [H, Option.elim, Bool.cond_true, Bool.cond_false] at n1 polynomial_rings_not_lem_24
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_12 le_rfl h0] at n1 polynomial_rings_not_lem_24
  have := h a h0
  rw [map_mul] at this
  exact mul_ne_zero (right_ne_zero_of_mul n1) (right_ne_zero_of_mul polynomial_rings_not_lem_24) this

variable (free : ∀ (Q : MvPolynomial (Option ν) ℂ) n, Q.IsHomogeneous n →
  (∀ a, eval (q a ∘ some) Q = 0) → Q = 0)
include free

theorem polynomial_rings_exists_lem_4 : ∃ a, q a (some none) ≠ 0 := by
  by_contra! h
  exact X_ne_zero (R := ℂ) (none : Option ν)
    (free _ 1 (isHomogeneous_X _ _) fun a => by simpa using h a)

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_190 (common : MatrixLinearNs122.MvpolyPolyDerivStruct18 q) {D : ℕ}
    {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) (core_arithmetic_eq_lem_15176 : IsMvpolyPolyNeZeroPred8 q B) (a : A) :
    eval (q a) (mvpolyPolyDef_10 D B) = 0 := by
  by_contra h
  obtain ⟨a', ha'⟩ := common Bool (fun t => cond t (mvpolyPolyDef_10 D B) (X (some none))) <| by
    rintro (_ | _)
    · obtain ⟨a₀, h₀⟩ := polynomial_rings_exists_lem_4 free
      exact ⟨⟨1, isHomogeneous_X _ _⟩, a₀, by simpa using h₀⟩
    · exact ⟨⟨D, polynomial_rings_le_of_poly_lem D B⟩, a, h⟩
  have h0 : q a' (some none) ≠ 0 := by simpa using ha' false
  have := ha' true
  simp only [Bool.cond_true] at this
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_12 hB h0, core_arithmetic_eq_lem_15176 a' h0, mul_zero] at this
  exact this rfl

theorem polynomial_rings_eq_lem_6290 (D : ℕ) : ¬IsMvpolyPolyDegExistsPred2 q D 0 := by
  rintro ⟨Q, CoreArithmeticNs3418, hQ, d0, core_arithmetic_eq_lem_15176⟩
  obtain ⟨R, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _)
    fun o ho => by
      rcases o with _ | o
      · exact absurd (Nat.le_zero.1 d0) (mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 ho))
      · exact ⟨o, rfl⟩
  refine CoreArithmeticNs3418 ?_
  rw [free R D ((IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective _)).1 hQ)
    fun a => by simpa only [eval_rename] using core_arithmetic_eq_lem_15176 a, map_zero]

theorem deg_le_of_mvpoly_poly_lem_18 (common : MatrixLinearNs122.MvpolyPolyDerivStruct18 q) {D k : ℕ}
    (hk : ∀ j < k, ¬IsMvpolyPolyDegExistsPred2 q D j) {B : MvPolynomial (Option ν) ℂ} (constantZero : B ≠ 0)
    (hB : B.totalDegree ≤ D) (core_arithmetic_eq_lem_15176 : IsMvpolyPolyNeZeroPred8 q B) : k ≤ B.degreeOf none := by
  by_contra! h
  exact hk _ h ⟨mvpolyPolyDef_10 D B, fun e => constantZero (by rw [← polynomial_rings_eq_of_poly_nat_deg_lem hB, e, map_zero]),
    polynomial_rings_le_of_poly_lem D B, deg_le_of_mvpoly_poly_lem_2 D B,
    polynomial_rings_eq_zero_of_mvpoly_poly_lem_190 free common hB core_arithmetic_eq_lem_15176⟩

end AbelianHeightsNs338

theorem sum_prod_eq_of_mvpoly_poly_lem_2 {κ : Type} [Fintype κ] (d : ℕ) : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous d →
    ∃ ρ : (Fin d → κ) → ℂ, Q = ∑ m, C (ρ m) * ∏ j, X (m j) ∧
      ∀ m, ρ m ≠ 0 → (∑ j, Finsupp.single (m j) 1) ∈ Q.support := by
  classical
  induction d with
  | zero =>
    intro Q hQ
    obtain ⟨c, rfl⟩ : ∃ c, Q = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ)⟩
    refine ⟨fun _ => c, by simp, fun m hm => ?_⟩
    simpa [MvPolynomial.mem_support_iff] using hm
  | succ d ih =>
    intro Q hQ
    choose ρ hρ hs using fun i => ih (pderiv i Q) hQ.pderiv
    refine ⟨fun m => ((d + 1 : ℕ) : ℂ)⁻¹ * ρ (m 0) (Fin.tail m), ?_, fun m hm => ?_⟩
    · have e : Q = C ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ i, X i * pderiv i Q := by
        rw [hQ.sum_X_mul_pderiv, nsmul_eq_mul, ← mul_assoc,
          ← map_natCast (C : ℂ →+* MvPolynomial κ ℂ), ← C_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), C_1, one_mul]
      rw [e, ← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hρ i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, C_mul]
      change _ = C _ * C (ρ i m) * _
      ring
    · have h := hs (m 0) (Fin.tail m) (right_ne_zero_of_mul hm)
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at h
      rw [MvPolynomial.mem_support_iff]
      convert left_ne_zero_of_mul h using 2
      rw [Fin.sum_univ_succ, add_comm]
      rfl

open Polynomial in
theorem separable_nat_deg_lt_lem {R K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K]
    [CharZero K] [Algebra R K] [IsFractionRing R K] (V : R[X] → Prop) (t : R[X] → ℕ) {D k : ℕ}
    (linear_recurrence_eq_lem_476 : 0 < k) (hV : ∀ A B, V (A * B) → V A ∨ V B)
    (ht : ∀ A B, A ≠ 0 → B ≠ 0 → t (A * B) = t A + t B)
    (least : ∀ A, A ≠ 0 → t A ≤ D → V A → k ≤ A.natDegree) {P : R[X]} (P0 : P ≠ 0)
    (polynomial_rings_iff_lem_474 : t P ≤ D) (IsPrimePrimeLePred : V P) (hk : P.natDegree ≤ k) :
    0 < P.natDegree ∧ (P.map (algebraMap R K)).Separable := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid R)
  have e := P.eq_C_content_mul_primPart
  have c0 : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 P0
  have C0 : Polynomial.C P.content ≠ 0 := Polynomial.C_ne_zero.2 c0
  have p0 := P.primPart_ne_zero
  have prod_eq_of_matrix_sum_lem := ht _ _ C0 p0
  rw [← e] at prod_eq_of_matrix_sum_lem
  have prim := P.isPrimitive_primPart
  have hd := P.natDegree_primPart
  have polynomialRingsDef_192 := least P P0 polynomial_rings_iff_lem_474 IsPrimePrimeLePred
  have h_step_hyp_57396 : V P.primPart := (hV _ _ (e ▸ IsPrimePrimeLePred)).resolve_left fun h => by
    have := least _ C0 (by omega) h
    rw [Polynomial.natDegree_C] at this
    omega
  have complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible P.primPart := by
    refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have PolynomialRingsNs498 : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact p0 hAB
      have constantZero : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact p0 hAB
      have h_eq_hyp_5200 := ht _ _ PolynomialRingsNs498 constantZero
      have h_nat_deg_eq_hyp_22 := natDegree_mul PolynomialRingsNs498 constantZero
      rw [← hAB] at h_eq_hyp_5200 h_nat_deg_eq_hyp_22
      have unit : ∀ E F : R[X], P.primPart = E * F → F.natDegree = 0 → IsUnit F :=
        fun E F h hF => by
          have IsArtinGaloisLtPred82 := Polynomial.eq_C_of_natDegree_eq_zero hF
          rw [IsArtinGaloisLtPred82]
          refine Polynomial.isUnit_C.2 (prim _ ?_)
          rw [h]
          exact dvd_mul_of_dvd_right ⟨1, by rw [mul_one]; exact IsArtinGaloisLtPred82⟩ E
      rcases hV _ _ (hAB ▸ h_step_hyp_57396) with h | h
      · have := least A PolynomialRingsNs498 (by omega) h
        exact Or.inr (unit A B hAB (by omega))
      · have := least B constantZero (by omega) h
        exact Or.inl (unit B A (hAB.trans (mul_comm A B)) (by omega))
  refine ⟨linear_recurrence_eq_lem_476.trans_le polynomialRingsDef_192, ?_⟩
  have sep := ((prim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 complex_analytic_eq_zero_of_mvpoly_poly_lem_12).separable
  rw [e, Polynomial.map_mul, Polynomial.map_C]
  refine sep.of_dvd ((Polynomial.isUnit_C.2 ?_).mul_left_dvd.2 dvd_rfl)
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 c0).isUnit

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {ν R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : ν → S)
    (t : S) (B : MvPolynomial (Option ν) R) :
    (optionEquivLeft R ν B).eval₂ (aeval x).toRingHom t = aeval (fun o => o.elim t x) B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p r hp hr => simp only [map_add, Polynomial.eval₂_add, hp, hr]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

end PolynomialRingsNs636

open PolynomialRingsNs636 MvPolynomial in
theorem polynomial_rings_eq_lem_6204 : IsMvpolyPolyLogHeightExistsPred62 := by
  intro _ G M L _ z hz M₀ hM f i hf δ
  classical
  let e : Option (Option (Fin G)) → MatrixLinearNs1568 (Fin G) 4 := fun o => o.elim i f
  let q : V (Fin G) → Option (Option (Fin G)) → ℂ := fun a => core_arithmetic_nonempty_lem 4 z.Ω a ∘ e
  have even : Even 4 := by decide
  have common : MatrixLinearNs122.MvpolyPolyDerivStruct18 q := MatrixLinearNs122.abelian_heights_eq_lem_124 z.absDef_314 even e
  have free : ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (q a ∘ some) Q = 0) → Q = 0 := hf
  have sum_exists_lem_64 : ∃ k, IsMvpolyPolyDegExistsPred2 q δ k := by
    obtain ⟨Q, CoreArithmeticNs3418, hQ, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs122.sum_exists_lem_64 z.absDef_314 even four_ne_zero e
    exact ⟨δ, Q, CoreArithmeticNs3418, hQ, (degreeOf_le_totalDegree _ _).trans hQ.totalDegree_le, core_arithmetic_eq_lem_15176⟩
  set k := Nat.find sum_exists_lem_64
  obtain ⟨Q₀, h_step_hyp_38454, h_step_hyp_43780, h_step_hyp_30732, h_step_hyp_12956⟩ := Nat.find_spec sum_exists_lem_64
  have linear_recurrence_eq_lem_476 : 0 < k := Nat.pos_of_ne_zero fun h =>
    polynomial_rings_eq_lem_6290 free δ (h ▸ Nat.find_spec sum_exists_lem_64)
  have least : ∀ B : MvPolynomial (Option (Fin G)) ℂ, B ≠ 0 → B.totalDegree ≤ δ →
      IsMvpolyPolyNeZeroPred8 q B → k ≤ B.degreeOf none := fun B constantZero hB core_arithmetic_eq_lem_15176 =>
    deg_le_of_mvpoly_poly_lem_18 free common (fun j hj => Nat.find_min sum_exists_lem_64 hj) constantZero hB core_arithmetic_eq_lem_15176
  obtain ⟨ρ, h_eq_hyp_9594, h_eq_hyp_4360⟩ := sum_prod_eq_of_mvpoly_poly_lem_2 δ Q₀ h_step_hyp_43780
  obtain ⟨y₀, hy₀⟩ : ∃ y, eval y Q₀ ≠ 0 := by
    by_contra! h
    exact h_step_hyp_38454 (MvPolynomial.funext fun y => by simp [h y])
  choose x hx hh using abelian_heights_eq_lem_2260 G 4 M L z M₀ (dvd_trans (dvd_mul_right 4 _) hM)
  let card_le_of_mvpoly_poly_lem_20 : (Fin δ → Option (Option (Fin G))) → ℕ := fun m => ∑ j, Finsupp.single (m j) 1 none
  let r : ((Fin G → ℤ) × (Fin G → ℤ)) ⊕ {m // k < card_le_of_mvpoly_poly_lem_20 m} → (Fin δ → Option (Option (Fin G))) → L :=
    Sum.elim (fun l m => ∏ j, x l (e (m j))) fun m' m => if m = m'.1 then 1 else 0
  have scale : ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ m : Fin δ → Option (Option (Fin G)),
      ∏ j, q (core_arithmetic_eq_lem_118 M l) (m j) = c ^ δ * z.i (∏ j, x l (e (m j))) := fun l => by
    obtain ⟨c, c0, hc⟩ := hx l
    refine ⟨c, c0, fun m => ?_⟩
    simp only [q, Function.comp_apply, hc, Pi.smul_apply, smul_eq_mul, map_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, v1, v2, -, matrix_linear_le_lem_1238⟩ := MatrixLinearNs122.log_height_finrank_exists_of_sum_lem z.i r (h := δ * logHeight z.y)
    (mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (by
      rintro (l | ⟨m', hm'⟩)
      · refine (MatrixLinearNs122.log_height_sum_prod_le_lem_6 fun _ : Fin δ => x l ∘ e).trans ?_
        refine (Finset.sum_le_sum fun _ _ => (logHeight_comp_le e (x l)).trans (hh l)).trans ?_
        simp
      · have matrix_linear_eq_lem_9940 : (r (Sum.inr ⟨m', hm'⟩)) ^ 3 = r (Sum.inr ⟨m', hm'⟩) := funext fun m => by
          simp only [r, Sum.elim_inr, Pi.pow_apply]
          split_ifs <;> norm_num
        have := logHeight_pow (r (Sum.inr ⟨m', hm'⟩)) 3
        rw [matrix_linear_eq_lem_9940, Nat.cast_ofNat] at this
        have : logHeight (r (Sum.inr ⟨m', hm'⟩)) = 0 := by linarith
        rw [this]
        exact mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (fun m => ∏ j, y₀ (m j)) ρ
    (by
      rintro (l | ⟨m', hm'⟩)
      · obtain ⟨c, c0, hc⟩ := scale l
        have h := h_step_hyp_12956 (core_arithmetic_eq_lem_118 M l)
        rw [h_eq_hyp_9594] at h
        simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at h
        simp_rw [hc] at h
        refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero δ c0)
        rw [Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [r, Sum.elim_inl]
        ring
      · simp only [r, Sum.elim_inr, apply_ite z.i, map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_contra hρ
        have := (monomial_le_degreeOf none (h_eq_hyp_4360 m' hρ)).trans h_step_hyp_30732
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at this
        exact absurd this (not_le.2 hm'))
    (by
      rw [h_eq_hyp_9594] at hy₀
      simpa using hy₀)
  have h_lt_hyp_1284 : ∀ m, k < card_le_of_mvpoly_poly_lem_20 m → v m = 0 := fun m hm => by
    simpa [r] using v1 (Sum.inr ⟨m, hm⟩)
  have hzi : ∀ c : L, z.i c = algebraMap AlgebraicNumbers ℂ (c : AlgebraicNumbers) := fun c => by rw [hz]; rfl
  let polyPrimeDef_2 : MvPolynomial (Option (Option (Fin G))) ℂ := ∑ m, C (z.i (v m)) * ∏ j, X (m j)
  have h_eq_hyp_7032 : polyPrimeDef_2.IsHomogeneous δ := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul
    (by simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ (m j)) _
  have h_ne_zero_hyp_1148 : polyPrimeDef_2 ≠ 0 := fun h => v2 (by simpa [polyPrimeDef_2] using congrArg (eval y₀) h)
  have h_step_hyp_33450 : ∀ a, eval (q a) polyPrimeDef_2 = 0 := fun a => by
    have := MatrixLinearNs122.sum_prod_eq_zero_lem_2 witt_subspace_exists_lem_28 z.absDef_314 even M₀ hM e
      (fun m => z.i (v m)) (fun l => by
        obtain ⟨c, c0, hc⟩ := scale l
        have h := congrArg z.i (v1 (Sum.inl l))
        simp only [r, Sum.elim_inl, map_sum, map_mul, map_zero] at h
        have hc' : ∀ m : Fin δ → Option (Option (Fin G)),
            ∏ j, core_arithmetic_nonempty_lem 4 z.Ω (core_arithmetic_eq_lem_118 M l) (e (m j)) = c ^ δ * z.i (∏ j, x l (e (m j))) := hc
        change ∑ m, z.i (v m) * ∏ j, core_arithmetic_nonempty_lem 4 z.Ω (core_arithmetic_eq_lem_118 M l) (e (m j)) = 0
        simp_rw [hc', mul_left_comm _ (c ^ δ), ← Finset.mul_sum, h, mul_zero]) a
    simpa [polyPrimeDef_2, q] using this
  let MatrixLinearOneNs2 : MvPolynomial (Option (Fin G)) AlgebraicNumbers :=
    ∑ m, C (v m : AlgebraicNumbers) * ∏ j, (m j).elim (X none) fun o => o.elim 1 fun k => X (some k)
  have h_step_hyp_38780 : optionEquivLeft AlgebraicNumbers (Fin G) MatrixLinearOneNs2 = mvpolyPolyAbsDef_2 v := by
    simp only [MatrixLinearOneNs2, mvpolyPolyAbsDef_2, map_sum, map_mul, map_prod, optionEquivLeft_C]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  have h_step_hyp_23188 : map (algebraMap AlgebraicNumbers ℂ) MatrixLinearOneNs2 = mvpolyPolyDef_462 polyPrimeDef_2 := by
    simp only [MatrixLinearOneNs2, polyPrimeDef_2, map_sum, map_mul, map_C, map_prod, hzi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mvpolyPolyDef_462, aeval_C]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp
  have h_step_hyp_9754 : IsMvpolyPolyNeZeroPred8 q (map (algebraMap AlgebraicNumbers ℂ) MatrixLinearOneNs2) := fun a ha => by
    have := h_step_hyp_33450 a
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_348 h_eq_hyp_7032 ha, ← h_step_hyp_23188] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha)
  have h_ne_zero_hyp_94 : MatrixLinearOneNs2 ≠ 0 := fun h =>
    h_ne_zero_hyp_1148 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_8 h_eq_hyp_7032 (by rw [← h_step_hyp_23188, h, map_zero]))
  have h_tot_deg_le_hyp_30 : MatrixLinearOneNs2.totalDegree ≤ δ := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j _ => (?_ : _ ≤ 1)).trans (by simp))
    rcases m j with _ | _ | k <;> simp [totalDegree_X]
  have coeffDef_30 : (mvpolyPolyAbsDef_2 v).natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    by_cases hm : v m = 0
    · simp [hm]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun j _ => (?_ : _ ≤ Finsupp.single (m j) 1 none)) ?_
    · rcases m j with _ | _ | k <;> simp
    · exact not_lt.1 (mt (h_lt_hyp_1284 m) hm)
  have inj := (algebraMap AlgebraicNumbers ℂ).injective
  let back := (optionEquivLeft AlgebraicNumbers (Fin G)).symm
  have h_step_hyp_4464 : ∀ A : (MvPolynomial (Fin G) AlgebraicNumbers)[X], A ≠ 0 → (back A).totalDegree ≤ δ →
      IsMvpolyPolyNeZeroPred8 q (map (algebraMap AlgebraicNumbers ℂ) (back A)) → k ≤ A.natDegree := by
    intro A PolynomialRingsNs498 artinGaloisDef_970 core_arithmetic_eq_lem_15176
    have constantZero : map (algebraMap AlgebraicNumbers ℂ) (back A) ≠ 0 := by
      rw [Ne, ← map_zero (map (algebraMap AlgebraicNumbers ℂ)), (map_injective _ inj).eq_iff]
      simpa [back] using PolynomialRingsNs498
    have t : (map (algebraMap AlgebraicNumbers ℂ) (back A)).totalDegree ≤ δ :=
      le_trans (Finset.sup_mono (support_map_subset _ _)) artinGaloisDef_970
    have d : (map (algebraMap AlgebraicNumbers ℂ) (back A)).degreeOf none ≤ (back A).degreeOf none :=
      degreeOf_le_iff.2 fun m hm => monomial_le_degreeOf _ (support_map_subset _ _ hm)
    have := (least _ constantZero t core_arithmetic_eq_lem_15176).trans d
    rwa [← natDegree_optionEquivLeft, AlgEquiv.apply_symm_apply] at this
  have sep := separable_nat_deg_lt_lem (K := FractionRing (MvPolynomial (Fin G) AlgebraicNumbers))
    (fun A => IsMvpolyPolyNeZeroPred8 q (map (algebraMap AlgebraicNumbers ℂ) (back A))) (fun A => (back A).totalDegree) linear_recurrence_eq_lem_476
    (fun A B h => polynomial_rings_prop_of_mvpoly_poly_lem_770 common (by simpa only [map_mul] using h))
    (fun A B PolynomialRingsNs498 constantZero => by
      simp only [map_mul]
      exact totalDegree_mul_of_isDomain (by simpa [back] using PolynomialRingsNs498) (by simpa [back] using constantZero))
    h_step_hyp_4464 (P := mvpolyPolyAbsDef_2 v) (by rw [← h_step_hyp_38780]; simpa using h_ne_zero_hyp_94)
    (by rw [← h_step_hyp_38780, AlgEquiv.symm_apply_apply]; exact h_tot_deg_le_hyp_30)
    (by rw [← h_step_hyp_38780, AlgEquiv.symm_apply_apply]; exact h_step_hyp_9754) coeffDef_30
  refine ⟨v, sep, ?_, fun b hb => ?_⟩
  · refine matrix_linear_le_lem_1238.trans (le_of_eq ?_)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  · rw [← h_step_hyp_38780, polynomial_rings_eq_of_mvpoly_poly_lem_666, aeval_def, eval₂_eq_eval_map]
    convert h_step_hyp_9754 (((4 : ℕ) : ℝ) • b) hb using 2
    congr 1
    funext o
    rcases o with _ | k <;> rfl

end CoreArithmeticNs2522.RelativeForm
