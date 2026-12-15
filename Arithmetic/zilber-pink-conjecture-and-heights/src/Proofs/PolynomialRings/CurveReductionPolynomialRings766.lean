import Proofs.PolynomialRings.CurveReductionOpPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev polynomialRingsDef_766 (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def mvpolyPolyDef_766 {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem mvpoly_poly_mem_lem_118 {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : mvpolyPolyDef_766 T f = MvPolynomial.aeval T f := rfl
theorem polynomial_rings_mem_of_mvpoly_poly_lem_4 {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : mvpolyPolyDef_766 x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem polynomial_rings_eq_lem_784 {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    ArtinGaloisClosureNs (CoreArithmeticNs98 y) (mvpolyPolyDef_766 y') := by
  refine polynomial_rings_prop_of_inj_lem_56 (algebraicIndependent_iff_injective_aeval.1 h) (polynomial_rings_mem_of_mvpoly_poly_lem_4 _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [artin_galois_mem_lem_278 y i, inv_mem (artin_galois_mem_lem_278 y i)]
  · have : y' i ∈ Subfield.closure (Set.range (mvpolyPolyDef_766 y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem mvpoly_poly_ne_zero_lem_138 {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure ZilberPinkHolds (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T), c ≠ 0 → O.valuation c = 1

theorem ZilberPinkHolds.convex_measure_mem_lem_12 (h : ZilberPinkHolds T O) {c : L} (hc : c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem ZilberPinkHolds.eq (h : ZilberPinkHolds T O) {a c c' : L} (hc : c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T)) (hc' : c' ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem mvpoly_poly_le_lem_180 (T : Fin (n + 1) → L) : CoreArithmeticNs98 (polynomialRingsDef_766 T) ≤ CoreArithmeticNs98 T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def linear_recurrence_eq_lem_476 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem mvpoly_poly_eq_zero_lem_124 : linear_recurrence_eq_lem_476 n (MvPolynomial.X 0) = 0 := by simp [linear_recurrence_eq_lem_476]
theorem mvpoly_poly_dvd_lem_28 (i : Fin n) : linear_recurrence_eq_lem_476 n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [linear_recurrence_eq_lem_476]
theorem mvpoly_poly_dvd_lem_2 (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (linear_recurrence_eq_lem_476 n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mvpoly_poly_eq_zero_lem_124]
    · rw [map_mul, mvpoly_poly_dvd_lem_28, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem mvpoly_poly_abs_ne_zero_lem_18 (F : MvPolynomial (Fin n) ℤ) : linear_recurrence_eq_lem_476 n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, mvpoly_poly_dvd_lem_28]
theorem mvpoly_poly_ne_zero_lem_210 {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : linear_recurrence_eq_lem_476 n J ≠ 0 := fun e =>
  h (by simpa [e] using mvpoly_poly_dvd_lem_2 J)
theorem mvpoly_poly_eq_lem_1928 (F : MvPolynomial (Fin n) ℤ) : mvpolyPolyDef_146 (polynomialRingsDef_766 T) F = mvpolyPolyDef_146 T (MvPolynomial.rename Fin.succ F) := by
  rw [artin_galois_iff_of_mvpoly_poly_lem_54, artin_galois_iff_of_mvpoly_poly_lem_54, MvPolynomial.aeval_rename]; rfl
theorem mvpoly_poly_eq_lem_2446 (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (polynomialRingsDef_766 T) := h.comp _ (Fin.succ_injective n)

theorem Over.deriv_coeff_abs_mem_lem (h : AlgebraicIndependent ℚ T) (hO : Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O) : ZilberPinkHolds T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (mvpolyPolyDef_146 (polynomialRingsDef_766 T) F) = 1 := fun F hF => by
    rw [mvpoly_poly_eq_lem_1928]
    refine hO.tensor_liouville_prop_lem_2 fun d => hF ?_
    have := map_dvd (linear_recurrence_eq_lem_476 n) d
    rwa [mvpoly_poly_eq_zero_lem_124, mvpoly_poly_abs_ne_zero_lem_18, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (val_prop_of_mvpoly_poly_lem h hO).lt, fun c hc h0 => ?_⟩
  have hF := mvpoly_poly_val_eq_lem (mvpoly_poly_eq_lem_2446 h)
  obtain ⟨x, y, hy, e⟩ := hF.mvpoly_poly_exists_lem_126 ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.matrix_linear_ne_zero_of_matrix_lem_2 hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.val_lt_of_mvpoly_poly_lem_10 (hO : Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (mvpolyPolyDef_146 T J - mvpolyPolyDef_146 (polynomialRingsDef_766 T) (linear_recurrence_eq_lem_476 n J)) < 1 := by
  rw [mvpoly_poly_eq_lem_1928, ← map_sub]; exact (hO _).2.2 (mvpoly_poly_dvd_lem_2 J)

abbrev polynomialRingsDef_660 (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem polynomial_rings_eq_lem_330 : polynomialRingsDef_660 j s X = s := eval₂_X _ _
theorem polynomial_rings_mem_lem_306 (x : P) : polynomialRingsDef_660 j s (C x) = j x := eval₂_C _ _
theorem polynomial_rings_mem_lem_458 {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    polynomialRingsDef_660 j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem ArtinGaloisClosureNs.k (hκ : ArtinGaloisClosureNs (CoreArithmeticNs98 (polynomialRingsDef_766 T)) j) (x : P) : j x ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem ZilberPinkHolds.over (h : ZilberPinkHolds T O) (hκ : ArtinGaloisClosureNs (CoreArithmeticNs98 (polynomialRingsDef_766 T)) j) (hs : O.valuation s < 1) : Over (polynomialRingsDef_660 j s) X O := by
  have m := polynomial_rings_mem_lem_458 O (fun x => h.convex_measure_mem_lem_12 (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (polynomialRingsDef_660 j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, polynomial_rings_eq_lem_330]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, polynomial_rings_mem_lem_306] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem ZilberPinkHolds.mvpoly_poly_exists_lem_126 (h : ZilberPinkHolds T O) (hκ : ArtinGaloisClosureNs (CoreArithmeticNs98 (polynomialRingsDef_766 T)) j) (hs : O.valuation s < 1) (hK : s ∈ CoreArithmeticNs98 T) {c : P}
    (hc : T 0 = j c * s) : ArtinGaloisClosureNs (CoreArithmeticNs98 T) (polynomialRingsDef_660 j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, polynomialRingsDef_660 j s x ∈ Subfield.closure (Set.range (polynomialRingsDef_660 j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine polynomial_rings_prop_of_inj_lem_56 ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (polynomial_rings_mem_lem_458 _ (fun x => mvpoly_poly_le_lem_180 T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, polynomial_rings_eq_lem_330] at hx
    have := (h.over hκ hs).tensor_liouville_prop_lem_2 ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, polynomial_rings_mem_lem_306, polynomial_rings_eq_lem_330, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.mvpoly_poly_exists_lem_126 ⟨_, artin_galois_mem_lem_278 (polynomialRingsDef_766 T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [polynomial_rings_mem_lem_306, polynomial_rings_mem_lem_306, ← e, mul_div_cancel_right₀ _ (hκ.matrix_linear_ne_zero_of_matrix_lem_2 hy)] at this

theorem ZilberPinkHolds.val_exists_lem_176 (h : ZilberPinkHolds T O) (hκ : ArtinGaloisClosureNs (CoreArithmeticNs98 (polynomialRingsDef_766 T)) j) (b : CoreArithmeticNs98 T) (hb : (b : L) ∈ O) :
    ∃ c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.mvpoly_poly_exists_lem_126 hκ h.lt (artin_galois_mem_lem_278 T 0) (c := 1) (by simp)).zmodZmodDef b
  have sumDef_200 : j (y.coeff 0) ≠ 0 := hκ.matrix_linear_ne_zero_of_matrix_lem_2 fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, polynomial_rings_mem_lem_306] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (polynomialRingsDef_660 j (T 0) x - j (x.coeff 0) - b * (polynomialRingsDef_660 j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) sumDef_200, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem core_arithmetic_eventually_lem_10 (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem ZilberPinkHolds.polynomial_rings_exists_of_val_lem_2 (h : ZilberPinkHolds T O) (hκ : ArtinGaloisClosureNs (CoreArithmeticNs98 (polynomialRingsDef_766 T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (polynomialRingsDef_660 j s).IsIntegralElem b) (hc : c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have IsCoreArithmeticLePred324 : b ∈ O := (artin_galois_iff_lem_806 _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (polynomialRingsDef_660 j s).codRestrict O fun x => (hO x).1
  let ι : CoreArithmeticNs98 (polynomialRingsDef_766 T) →+* O := (algebraMap (CoreArithmeticNs98 (polynomialRingsDef_766 T)) L).codRestrict O fun x => h.convex_measure_mem_lem_12 x.2
  let det_deriv_eq_lem_6 : P →+* CoreArithmeticNs98 (polynomialRingsDef_766 T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (det_deriv_eq_lem_6.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (det_deriv_eq_lem_6 (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, core_arithmetic_eventually_lem_10]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, polynomial_rings_mem_lem_306] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, IsCoreArithmeticLePred324⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, IsCoreArithmeticLePred324⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, core_arithmetic_eventually_lem_10]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, IsCoreArithmeticLePred324⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.matrix_linear_mem_lem_874 (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (det_deriv_eq_lem_6.comp constantCoeff) (algebraMap (CoreArithmeticNs98 (polynomialRingsDef_766 T)) L) _).symm.trans (by rw [h4, map_zero])

theorem ZilberPinkHolds.submodule_mem_lem_284 (ext : IsMatrixExistsPred210) (h : ZilberPinkHolds T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : CoreArithmeticNs1650 T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - mvpolyPolyDef_146 (polynomialRingsDef_766 T) F) < 1) : MatrixLinearNs1270 F D B := by
  intro t r h1 h2
  have hκ := polynomial_rings_eq_lem_784 (y := polynomialRingsDef_766 T) (mvpoly_poly_eq_lem_2446 hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ mvpolyPolyDef_588 T, (polynomialRingsDef_660 (mvpolyPolyDef_766 (polynomialRingsDef_766 T)) (T 0)).IsIntegralElem b := fun b hb => (artin_galois_iff_lem_806 _).2 fun V hV =>
    artin_galois_mem_lem_256.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : mvpolyPolyDef_588 T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((mvpolyPolyDef_588 T).subtype.codRestrict O fun b => (artin_galois_iff_lem_806 _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : mvpolyPolyDef_588 T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (core_arithmetic_eventually_lem_10 _)
  let matrixLinearDef_888 : (MvPolynomial (Fin n) ℚ)[X] →+* mvpolyPolyDef_588 T := (polynomialRingsDef_660 (mvpolyPolyDef_766 (polynomialRingsDef_766 T)) (T 0)).codRestrict _
    (polynomial_rings_mem_lem_458 _ (polynomial_rings_mem_of_mvpoly_poly_lem_4 _ (fun i => artin_galois_mem_lem_198 T _) (mvpoly_poly_mem_lem_24 T)) (artin_galois_mem_lem_198 T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp matrixLinearDef_888) ((mvpolyPolyDef_766 t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q matrixLinearDef_888 (mvpolyPolyDef_588 T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (matrixLinearDef_888 x)).1 hx))
        change mvpolyPolyDef_766 t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (polynomialRingsDef_660 (mvpolyPolyDef_766 (polynomialRingsDef_766 T)) (T 0) x) = mvpolyPolyDef_766 t (x.coeff 0) := fun x =>
    (matrix_linear_eq_lem_10 _ (matrixLinearDef_888 x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (polynomialRingsDef_766 T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : mvpolyPolyDef_146 (polynomialRingsDef_766 T) F ∈ mvpolyPolyDef_588 T := artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun i => artin_galois_mem_lem_198 T _) F
  have e := artin_galois_mem_lem_14 (ψ.comp ρ.rangeRestrict) ha.artin_galois_le_lem_2152 m
  rw [artin_galois_eq_lem_2930 _ (sub_mem ha.artin_galois_le_lem_2152 m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, artin_galois_iff_of_mvpoly_poly_lem_54,
    mvpoly_poly_mem_lem_304 _ fun i => artin_galois_mem_lem_198 T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem polynomial_rings_ne_zero_lem_86 (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem abs_eq_zero_lem_20 (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact polynomial_rings_ne_zero_lem_86 δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem poly_deriv_abs_eq_lem (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (polynomialRingsDef_660 j s x) = polynomialRingsDef_660 j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, polynomial_rings_eq_lem_330, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (CoreArithmeticNs98 T) L]

theorem polynomial_rings_mem_lem_380 {V : ValuationSubring L} (g : L ≃ₐ[CoreArithmeticNs98 T] L) {a : L} (ha : a ∈ CoreArithmeticNs98 T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem ZilberPinkHolds.artin_galois_exists_lem_16 (h : ZilberPinkHolds T O) (hκ : ArtinGaloisClosureNs (CoreArithmeticNs98 (polynomialRingsDef_766 T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ CoreArithmeticNs98 T) (hw₀ : w₀ ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T))
    (polynomial_rings_lt_lem_158 : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → polyDef_4 δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (g (polyDef_4 δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[CoreArithmeticNs98 T] L) (hc : c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T))
    (l : O.valuation (∑ i ∈ B, g i (polyDef_4 δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (h.mvpoly_poly_exists_lem_126 hκ h.lt (artin_galois_mem_lem_278 T 0) (c := 1) (by simp)).matrix_linear_mem_lem_874 (b := ⟨w, hw⟩)
    ((artin_galois_iff_lem_806 _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at matrix_eq_zero_lem_168
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, polynomial_rings_mem_lem_306, matrix_eq_zero_lem_168] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ polynomial_rings_lt_lem_158
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have submoduleMatrixSubmoduleDef : s ∈ CoreArithmeticNs98 T := by
    have := div_mem (artin_galois_mem_lem_278 T 0) (mvpoly_poly_le_lem_180 T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ polynomial_rings_lt_lem_158] at this
  have core_arithmetic_eq_lem_9548 : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have core_arithmetic_eq_lem_10620 : δ s = s := by
    rw [hs, δ.leibniz, abs_eq_zero_lem_20 δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ polynomial_rings_lt_lem_158 d0
  have artin_galois_le_lem_820 := core_arithmetic_eq_lem_9548.trans_lt h.lt
  have hF := h.mvpoly_poly_exists_lem_126 hκ artin_galois_le_lem_820 submoduleMatrixSubmoduleDef (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ artin_galois_le_lem_820
  have sum_eq_lem_1946 := poly_deriv_abs_eq_lem δ (fun x => abs_eq_zero_lem_20 δ d1 (hκ.k x)) core_arithmetic_eq_lem_10620
  have hK := hF.deriv_sum_eq_of_coeff_lem δ fun x => ⟨_, sum_eq_lem_1946 x⟩
  have matrix_linear_mem_lem_1776 : polynomialRingsDef_660 j s (C c₀ * X) = T 0 := by rw [map_mul, polynomial_rings_mem_lem_306, polynomial_rings_eq_lem_330, e0, hs]
  set ArtinGaloisNs2104 : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have primeSpectrumIdealPrimeSpectrumDef_10 : w = w₀ * polynomialRingsDef_660 j s ArtinGaloisNs2104 := by
    have : polynomialRingsDef_660 j s (J.divX.comp (C c₀ * X)) = polynomialRingsDef_660 j (T 0) J.divX := by rw [← matrix_linear_mem_lem_1776]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, polynomial_rings_eq_lem_330, ← matrix_eq_zero_lem_168]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, polynomial_rings_eq_lem_330, polynomial_rings_mem_lem_306, e0]
    linear_combination polynomialRingsDef_660 j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have h_ne_zero_hyp_1398 : ArtinGaloisNs2104 ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have prime_val_lt_lem_8 : ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, g (polyDef_4 δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, core_arithmetic_eq_lem_9548]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (polyDef_4 δ Λ f) / s ^ k) h_ne_zero_hyp_1398 fun π hπ artinGaloisDef_1498 => by
    suffices ∃ V, Over (polynomialRingsDef_660 j s) π V ∧ ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, g (polyDef_4 δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, submoduleMatrixSubmoduleDef⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.convex_measure_eq_lem_18 prime_X hπ dX, prime_val_lt_lem_8⟩
    obtain ⟨V, hV⟩ := artin_galois_eq_lem_2128 _ L (polynomialRingsDef_660 j s) π hF.inj hπ
    refine ⟨V, hV, fun g => val_ne_zero_lem_78 (w := s ^ k) (by
      have := hV.tensor_liouville_prop_lem_2 dX
      rw [polynomial_rings_eq_lem_330] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => polynomial_rings_mem_lem_380 g (mvpoly_poly_le_lem_180 T (hκ.k x)) (by simpa using (hV (C x)).1)
    have log_sum_prod_exists_lem : T 0 ∈ V.comap (g : L →+* L) := polynomial_rings_mem_lem_380 g (artin_galois_mem_lem_278 T 0) (matrix_linear_mem_lem_1776 ▸ (hV _).1)
    by_cases discrDef_14 : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => polynomial_rings_lt_lem_158 (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd discrDef_14 (C_ne_zero.2 c0)
      have ld := (hV.matrix_linear_eq_lem_10600 hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).IsSumLtPred δ
        (hV.log_eq_lem_2 hF hπ δ (fun x => sum_eq_lem_1946 x ▸ (hV _).1) (by rw [sum_eq_lem_1946, derivative_of_natDegree_zero hd]; simp))
      rw [← polynomial_rings_eq_lem_6486 δ g (artin_galois_eq_lem_8300 δ hK g), ← V.valuation_le_one_iff]
      exact (polynomial_rings_le_lem_1176 δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 log_sum_prod_exists_lem)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 log_sum_prod_exists_lem (polynomial_rings_mem_lem_380 g (inv_mem (mul_mem (artin_galois_mem_lem_278 T 0) hw)) ?_))
      have u1 := hV.tensor_liouville_prop_lem_2 discrDef_14
      have core_arithmetic_eq_lem_20322 := hV.tensor_liouville_prop_lem_2 dX
      rw [polynomial_rings_mem_lem_306, e0] at u1; rw [polynomial_rings_eq_lem_330] at core_arithmetic_eq_lem_20322
      rw [← V.valuation_le_one_iff, map_inv₀, primeSpectrumIdealPrimeSpectrumDef_10, hs, map_mul, map_mul, map_mul, u1, core_arithmetic_eq_lem_20322, hV.tensor_liouville_prop_lem_2 artinGaloisDef_1498]; simp
  refine h.polynomial_rings_exists_of_val_lem_2 hκ artin_galois_le_lem_820 hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have coreArithmeticDef_1982 : ∑ i ∈ B, g i (polyDef_4 δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => prime_val_lt_lem_8 _
  have matrix_linear_eq_lem_13958 : ∑ i ∈ B, g i (polyDef_4 δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (polyDef_4 δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ ArtinGaloisNs2104 - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one ArtinGaloisNs2104 m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (polyDef_4 δ Λ f) / s ^ k
  have e : polynomialRingsDef_660 j s ArtinGaloisNs2104 ^ m * a - w₀ ^ k * c = (polynomialRingsDef_660 j s ArtinGaloisNs2104 ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (polyDef_4 δ Λ f) / T 0 ^ k - c) := by
    linear_combination matrix_linear_eq_lem_13958
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 coreArithmeticDef_1982)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end MatrixLinearNs2372.CurveReduction
