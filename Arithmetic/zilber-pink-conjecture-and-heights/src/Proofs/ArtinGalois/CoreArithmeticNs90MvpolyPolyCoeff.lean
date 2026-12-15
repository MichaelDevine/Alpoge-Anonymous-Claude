import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq
import Proofs.SchemesCurves.CoreArithmeticNs90MatrixLinear4

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.CoreArithmeticNs90
open Matrix MvPolynomial CoreArithmeticNs3762 IsLocalRing
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (w : CoreArithmeticNs226 p)

abbrev IsMvpolyPolyCoeffNeZeroPred (y : IsPolynomialRingsEqPred490 D.n ℝ) (i j : Fin (C.r 3)) : ℂ := C.θ 3 y j / C.θ 3 y i
def U (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ i, CoreArithmeticNs812 w C i y ∧ w.V.valuation (aeval (IsMvpolyPolyCoeffNeZeroPred C y i) h) = 1
def ArtinGaloisNs1088 (y : IsPolynomialRingsEqPred490 D.n ℝ) (v : Fin (C.r 3) → ℂ) : Prop := y ∈ D.X ∧ MatrixLinearNs2372.ConvexMeasureNs1122 v (C.θ 3 y)
variable {C w}
theorem abelianHeightsDef_410 (z : w.V) : w.V.valuation z = 1 ↔ residue w.V z ≠ 0 :=
  (w.V.valuation_eq_one_iff z).symm.trans (residue_ne_zero_iff_isUnit z).symm
theorem val_lt_of_mvpoly_poly_lem_10 (z : w.V) : w.V.valuation z < 1 ↔ residue w.V z = 0 :=
  (w.V.valuation_lt_one_iff z).symm.trans (residue_eq_zero_iff z).symm
theorem matrix_eq_lem_2884 : residue w.V p = 0 := (val_lt_of_mvpoly_poly_lem_10 _).1 w.lt
theorem val_iff_of_mvpoly_poly_lem {y : IsPolynomialRingsEqPred490 D.n ℝ} {i : Fin (C.r 3)} (c : CoreArithmeticNs812 w C i y) {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) :
    U C w h y ↔ w.V.valuation (aeval (IsMvpolyPolyCoeffNeZeroPred C y i) h) = 1 := by
  refine ⟨fun ⟨i', c', e⟩ => ?_, fun e => ⟨i, c, e⟩⟩
  have a : IsMvpolyPolyCoeffNeZeroPred C y i = fun j => IsMvpolyPolyCoeffNeZeroPred C y i i' * IsMvpolyPolyCoeffNeZeroPred C y i' j := funext fun j => by
    have := c'.2.1
    simp only [IsMvpolyPolyCoeffNeZeroPred]; field_simp
  have b : w.V.valuation (IsMvpolyPolyCoeffNeZeroPred C y i i') = 1 := (w.V.valuation_eq_one_iff ⟨_, c.2.2.1 i'⟩).1
    (IsUnit.of_mul_eq_one ⟨_, c'.2.2.1 i⟩ (Subtype.ext ((congrFun a i).symm.trans (div_self c.2.1))))
  rw [a, matrix_eq_lem_1402 hh, map_mul, map_pow, b, e, one_pow, one_mul]
theorem tensor_liouville_prop_lem_114 {y : IsPolynomialRingsEqPred490 D.n ℝ} {i : Fin (C.r 3)} (u : U C w (X i) y) : CoreArithmeticNs812 w C i y := by
  obtain ⟨i', ⟨hy, n, m, T, hT, t⟩, e⟩ := u
  rw [aeval_X] at e
  have a : ∀ j, w.V.valuation (IsMvpolyPolyCoeffNeZeroPred C y i j) = w.V.valuation (IsMvpolyPolyCoeffNeZeroPred C y i' j) := fun j => by
    rw [← div_one (w.V.valuation (IsMvpolyPolyCoeffNeZeroPred C y i' j)), ← e, ← map_div₀, div_div_div_cancel_right₀ n]
  refine ⟨hy, fun z => ?_, fun j => ?_, T, hT, fun j hj => (a j).trans (t j hj)⟩
  · simp [IsMvpolyPolyCoeffNeZeroPred, z] at e
  · rw [← w.V.valuation_le_one_iff, a, w.V.valuation_le_one_iff]; exact m j
theorem artin_galois_eq_lem_1126 {y : IsPolynomialRingsEqPred490 D.n ℝ} {i : Fin (C.r 3)} (c : CoreArithmeticNs812 w C i y) : U C w (X i) y := ⟨i, c, by simp [IsMvpolyPolyCoeffNeZeroPred, c.2.1]⟩
theorem artin_galois_ne_zero_lem_312 {y : IsPolynomialRingsEqPred490 D.n ℝ} (c : IsArtinGaloisExistsPred334 w C y) : IsMultiplicativeSpectrumPoint w C 3 0 y y := c.imp fun _ c => ⟨c, c, fun _ _ _ => by simp⟩
theorem ArtinGaloisNs1088.convexMeasureDef_16 {y : IsPolynomialRingsEqPred490 D.n ℝ} {i : Fin (C.r 3)} (h : y ∈ D.X) (n : C.θ 3 y i ≠ 0) : ArtinGaloisNs1088 C y (IsMvpolyPolyCoeffNeZeroPred C y i) :=
  ⟨h, _, n, funext fun _ => (mul_div_cancel₀ _ n).symm⟩
theorem ArtinGaloisNs1088.matrix_linear_le_lem_2338 {y : IsPolynomialRingsEqPred490 D.n ℝ} {v v'} {c : ℂ} (h : ArtinGaloisNs1088 C y v) (e : ∀ j, v j = c * v' j) : ArtinGaloisNs1088 C y v' := by
  obtain ⟨h, t, n, q⟩ := h
  have q' : C.θ 3 y = (t * c) • v' := funext fun j => by simp [q, e, mul_assoc]
  exact ⟨h, t * c, fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y h (by rw [q', z, zero_smul]), q'⟩
theorem ArtinGaloisNs1088.core_arithmetic_eq_of_matrix_lem_476 {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {v} (h : ArtinGaloisNs1088 C y v) (h' : ArtinGaloisNs1088 C y' v) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y := by
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨h', t', n', q'⟩ := h'
  exact ((C.base 3 three_pos dvd_rfl).1.sep y h y' h').1 ⟨t' / t, div_ne_zero n' n, by rw [q, q', smul_smul, div_mul_cancel₀ _ n]⟩
theorem ArtinGaloisNs1088.arithmeticAction {y : IsPolynomialRingsEqPred490 D.n ℝ} {v} (h : ArtinGaloisNs1088 C y v) {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ArtinGaloisNs1088 C (arithmeticAction γ y) v := by
  have m := (C.wf _ _ _ _ ((C.one y h.1 _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)).2.1
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨t', n', q'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h _ m).2 ⟨γ, g, rfl⟩
  exact ⟨m, t' * t, mul_ne_zero n' n, by rw [q', q, smul_smul]⟩
theorem ArtinGaloisNs1088.core_arithmetic_eq_lem_14220 {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {v v'} (h : ArtinGaloisNs1088 C y v) (h' : ArtinGaloisNs1088 C y' v') {τ : ℂ ≃+* ℂ} (z : τ (C.ζ 3) = C.ζ 3)
    (e : ∀ j, τ (v j) = v' j) : ∃ u, C.SchemesCurvesNs244 τ y y' u := by
  obtain ⟨a, b⟩ := C.ex 3 τ three_pos dvd_rfl z
  obtain ⟨y₁, u, m, c⟩ := a y h.1
  obtain ⟨-, h₁, t₁⟩ := b y y₁ u m c
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨γ, g, rfl⟩ := (ArtinGaloisNs1088.matrix_linear_le_lem_2338 (C := C) (c := τ t) ⟨h₁, t₁⟩ fun j => by simp [q, e]).core_arithmetic_eq_of_matrix_lem_476 h'
  exact ⟨_, C.mul _ _ _ _ _ _ _ m ((C.one y₁ h₁ _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)⟩
theorem ArtinGaloisNs1088.core_arithmetic_eq_lem_300 {y : IsPolynomialRingsEqPred490 D.n ℝ} {v} (h : ArtinGaloisNs1088 C y v) (i j) : IsMvpolyPolyCoeffNeZeroPred C y i j = v j / v i := by
  obtain ⟨-, t, n, q⟩ := h
  simp [IsMvpolyPolyCoeffNeZeroPred, q, mul_div_mul_left _ _ n]
variable {s : WittSubspaceNs8} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem artin_galois_ne_zero_lem_762 {g : MatrixDetStruct4 C s K N} {x : g.R →+* ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E} (o : g.ArtinGaloisNs2186 x y E) :
    y ∈ D.X ∧ C.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = IsMvpolyPolyCoeffNeZeroPred C y g.i j := by
  obtain ⟨hy, -, e, -⟩ := g.fr x y E o
  have n : C.θ 3 y g.i ≠ 0 := fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y hy (funext fun j => by
    rw [← e, z, mul_zero]; rfl)
  exact ⟨hy, n, fun j => eq_div_of_mul_eq n (e j)⟩
theorem IdealPrimeStruct50 {g : MatrixDetStruct4 C s K N} {x : g.R →+* ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E} (o : g.ArtinGaloisNs2186 x y E) : ArtinGaloisNs1088 C y fun j => x (g.f j) :=
  (funext (artin_galois_ne_zero_lem_762 o).2.2).symm ▸ ArtinGaloisNs1088.convexMeasureDef_16 (artin_galois_ne_zero_lem_762 o).1 (artin_galois_ne_zero_lem_762 o).2.1
theorem artin_galois_eq_lem_2136 {g : MatrixDetStruct4 C s K N} {x : g.R →+* w.V} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E} (o : g.ArtinGaloisNs2186 (w.V.subtype.comp x) y E) : CoreArithmeticNs812 w C g.i y := by
  obtain ⟨hy, n, e⟩ := artin_galois_ne_zero_lem_762 o
  obtain ⟨T, hT, t⟩ := g.polynomial_rings_prop_of_mvpoly_poly_lem_412
  exact ⟨hy, n, fun j => (congrArg (· ∈ w.V) (e j)).mp (x (g.f j)).2, T, hT, fun j hj =>
    (congrArg w.V.valuation (e j)).symm.trans ((w.V.valuation_eq_one_iff _).1 ((t j hj).map x))⟩
variable [hp : Fact p.Prime]
abbrev core_arithmetic_eq_lem_20068 (p : ℕ) (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _
omit hp in
theorem core_arithmetic_exists_lem_28 {R : Type} [CommRing R] {r : R} : core_arithmetic_eq_lem_20068 p R r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def injDef_100 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) : R ⧸ Ideal.span {(p : R)} →+* S ⧸ Ideal.span {(p : S)} :=
  Ideal.Quotient.lift _ ((core_arithmetic_eq_lem_20068 p S).comp x) fun r hr => core_arithmetic_exists_lem_28.2 (by simpa using map_dvd x (Ideal.mem_span_singleton.1 hr))
theorem val {a : ComplexAnalyticNs64 w C s 3} {i f} (c : SchemesCurvesNs6 a i f) {x y E} (o : a.ArtinGaloisNs2186 x y E) (h : MvPolynomial (Fin (C.r 3)) ℤ) :
    (x (aeval f h) : ℂ) = aeval (IsMvpolyPolyCoeffNeZeroPred C y i) h :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_438 (w.V.subtype.comp x) f h).trans (congrArg (aeval · h) (funext (c x y E o).2))
def ArtinGaloisNs2824 (c a : ComplexAnalyticNs64 w C s 3) (η : a.R →+* c.R) : Prop := ∀ x y E, c.ArtinGaloisNs2186 x y E → ∃ E', a.ArtinGaloisNs2186 (x.comp η) y E'
def ArtinGaloisNs516 (a : ComplexAnalyticNs64 w C s 3) (g : MatrixDetStruct4 C s K N) (j : g.R →+* a.R) : Prop :=
  ∀ x y E, a.ArtinGaloisNs2186 x y E → ∃ E', g.ArtinGaloisNs2186 (w.V.subtype.comp (x.comp j)) y E'
theorem ArtinGaloisNs516.mvpolyPolySuppDef_10 {a : ComplexAnalyticNs64 w C s 3} {g : MatrixDetStruct4 C s K N} {j : g.R →+* a.R} (h : ArtinGaloisNs516 a g j) : SchemesCurvesNs6 a g.i fun l => j (g.f l) :=
  fun x y E o => (h x y E o).elim fun _ o => ⟨artin_galois_eq_lem_2136 o, (artin_galois_ne_zero_lem_762 o).2.2⟩
theorem ArtinGaloisNs2824.mvpolyPolySuppDef_10 {c a : ComplexAnalyticNs64 w C s 3} {η} (h : ArtinGaloisNs2824 c a η) {i f} (k : SchemesCurvesNs6 a i f) : SchemesCurvesNs6 c i fun l => η (f l) :=
  fun x y E o => (h x y E o).elim fun _ o => k _ _ _ o
theorem matrix_linear_exists_lem_198 {a : ComplexAnalyticNs64 w C s 3} {i f} (c : SchemesCurvesNs6 a i f) {x y E} (o : a.ArtinGaloisNs2186 x y E) : ArtinGaloisNs1088 C y fun j => x (f j) :=
  (funext (c x y E o).2).symm ▸ ArtinGaloisNs1088.convexMeasureDef_16 (c x y E o).1.1 (c x y E o).1.2.1
structure ArtinGaloisNs142 (𝒢 : Set (MatrixDetStruct4 C s K N)) (𝔱 : MatrixLinearNs1520 D.n) (𝒜 : Set (ComplexAnalyticNs64 w C s 3)) : Prop where
  all : ∀ a ∈ 𝒜, ∀ x, ∃ y E, a.ArtinGaloisNs2186 x y E
  dom : ∀ a ∈ 𝒜, IsDomain (a.R ⧸ Ideal.span {(p : a.R)})
  mvpolyPolySuppDef_10 : ∀ a ∈ 𝒜, ∃ i f, SchemesCurvesNs6 a i f
  eta : ∀ a ∈ 𝒜, ∀ i f, SchemesCurvesNs6 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => core_arithmetic_eq_lem_20068 p a.R (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => core_arithmetic_eq_lem_20068 p a.R (f j)))).subtype.Etale
  fin : ∃ 𝓕 ⊆ 𝒜, 𝓕.Finite ∧ ∀ y, IsArtinGaloisExistsPred334 w C y → ∃ a ∈ 𝓕, ∃ x E, a.ArtinGaloisNs2186 x y E
  cont_mem_lem_26 : ∀ y, IsArtinGaloisExistsPred334 w C y → ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ j x E, ArtinGaloisNs516 a g j ∧ a.ArtinGaloisNs2186 x y E
  mvpoly_poly_ideal_eq_zero_lem_18 : ∀ k h h', h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y, U C w h y) → (∃ y, U C w h' y) → ∃ y, U C w (h * h') y
  red : ∀ y y' i, CoreArithmeticNs812 w C i y → CoreArithmeticNs812 w C i y' → (∀ j, w.V.valuation (IsMvpolyPolyCoeffNeZeroPred C y i j - IsMvpolyPolyCoeffNeZeroPred C y' i j) < 1) → IsMultiplicativeSpectrumPoint w C 3 0 y y'
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ x x' y E E', a.ArtinGaloisNs2186 x y E → b.ArtinGaloisNs2186 x' y E' → ∃ c ∈ 𝒜, ∃ η η', ArtinGaloisNs2824 c a η ∧ ArtinGaloisNs2824 c b η'
  ord : ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ ι φ δ j, ArtinGaloisNs516 a g ι ∧ Lift a φ ∧ ArtinGaloisNs3002 D D (p ^ j) δ ∧ (∀ t ∈ 𝔱, δ *ᵥ t = t) ∧
    ∀ x y E, a.ArtinGaloisNs2186 x y E → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ E', a.ArtinGaloisNs2186 (x.comp φ) (mvpoly_poly_eq_lem_4 δ (arithmeticAction γ y)) E'
  artin_galois_eq_lem_6632 : ∀ a ∈ 𝒜, ∀ x : a.R →+* ResidueField w.V, ∃ x' : a.R →+* w.V, (residue w.V).comp x' = x
variable {𝒢 : Set (MatrixDetStruct4 C s K N)} {𝔱 : MatrixLinearNs1520 D.n} {𝒜 : Set (ComplexAnalyticNs64 w C s 3)} (A : ArtinGaloisNs142 𝒢 𝔱 𝒜) {a : ComplexAnalyticNs64 w C s 3} (ha : a ∈ 𝒜)
include A ha
theorem ArtinGaloisNs142.core_arithmetic_eq_lem_9302 {r : a.R} (n : ¬ (p : a.R) ∣ r) : ∃ x y E, a.ArtinGaloisNs2186 x y E ∧ w.V.valuation (x r) = 1 := by
  haveI := A.dom a ha
  haveI := sum_eq_lem_12 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), matrix_eq_lem_2884])
  obtain ⟨f, e, -⟩ := a.measurableDef_2
  obtain ⟨ψ, h⟩ := IsConvexMeasureExistsPred2 e (ResidueField w.V) (mt core_arithmetic_exists_lem_28.1 n)
  obtain ⟨x, hx⟩ := A.artin_galois_eq_lem_6632 a ha (ψ.comp (core_arithmetic_eq_lem_20068 p a.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  exact ⟨x, y, E, o, (abelianHeightsDef_410 _).2 (DFunLike.congr_fun hx r ▸ h)⟩
variable {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R} (c : SchemesCurvesNs6 a i f)
include c
theorem ArtinGaloisNs142.mvpoly_poly_eq_lem : core_arithmetic_eq_lem_20068 p a.R (f i) = 1 := by
  rw [← sub_eq_zero, ← map_one (core_arithmetic_eq_lem_20068 p a.R), ← map_sub, core_arithmetic_exists_lem_28]
  by_contra n
  obtain ⟨x, y, E, o, e⟩ := A.core_arithmetic_eq_lem_9302 ha n
  have : x (f i) = 1 := Subtype.ext (((c x y E o).2 i).trans (div_self (c x y E o).1.2.1))
  simp [this] at e
theorem ArtinGaloisNs142.core_arithmetic_prop_lem_12 {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : ¬ ∃ y, U C w h y) : (p : a.R) ∣ aeval f h := by_contra fun m => by
  obtain ⟨x, y, E, o, e⟩ := A.core_arithmetic_eq_lem_9302 ha m
  exact n ⟨y, i, (c x y E o).1, val c o h ▸ e⟩
theorem ArtinGaloisNs142.polyIdealPrimeDef {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) : (p : a.R) ∣ aeval f h ↔ ¬ ∃ y, U C w h y := by
  refine ⟨fun d ⟨y₀, u₀⟩ => ?_, A.core_arithmetic_prop_lem_12 ha c⟩
  obtain ⟨𝓕, artin_galois_le_lem_2234, artin_galois_mem_lem_526, IsNormLePred22⟩ := A.fin
  let J := fun (b : ComplexAnalyticNs64 w C s 3) (h : MvPolynomial (Fin (C.r 3)) ℤ) => ∃ i f, SchemesCurvesNs6 b i f ∧ (p : b.R) ∣ aeval f h
  have key : ∀ b ∈ 𝒜, J b h ∨ ∃ k h, IsHomogeneous h k ∧ J b h ∧ ∃ y, U C w h y := fun b hb => by
    refine or_iff_not_imp_right.2 fun n => ?_
    obtain ⟨i', f', c'⟩ := A.mvpolyPolySuppDef_10 b hb
    haveI := A.dom a ha
    haveI := A.dom b hb
    obtain ⟨_, e, -⟩ := a.measurableDef_2
    obtain ⟨_, e', -⟩ := b.measurableDef_2
    refine ⟨i', f', c', core_arithmetic_exists_lem_28.1 ((polynomial_rings_eq_of_mvpoly_poly_lem_438 _ _ _).trans (dim e e' (matrix_linear_prop_lem_1530 (A.eta a ha i f c)) (A.mvpoly_poly_eq_lem ha c) (fun k P hP z => ?_) hh
      ((polynomial_rings_eq_of_mvpoly_poly_lem_438 _ _ _).symm.trans (core_arithmetic_exists_lem_28.2 d))))⟩
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_438 _ _ _).symm.trans (core_arithmetic_exists_lem_28.2 (A.core_arithmetic_prop_lem_12 ha c fun u => n ⟨k, P, hP, ⟨i', f', c', core_arithmetic_exists_lem_28.1 ((polynomial_rings_eq_of_mvpoly_poly_lem_438 _ _ _).trans z)⟩, u⟩))
  have : ∃ k h, IsHomogeneous h k ∧ (∀ b ∈ 𝓕, J b h) ∧ ∃ y, U C w h y := by
    clear IsNormLePred22
    induction 𝓕, artin_galois_mem_lem_526 using Set.Finite.induction_on with
    | empty => exact ⟨k, h, hh, fun _ => False.elim, y₀, u₀⟩
    | @insert b 𝓕 _ _ ih =>
      obtain ⟨k₁, h₁, a₁, b₁, y₁, i₁, c₁, u₁⟩ := ih ((Set.subset_insert _ _).trans artin_galois_le_lem_2234)
      obtain ⟨k₂, h₂, a₂, b₂, y₂, i₂, c₂, tensorLiouvilleDef_56⟩ := (key b (artin_galois_le_lem_2234 (Set.mem_insert _ _))).elim (fun j => ⟨k, h, hh, j, y₀, u₀⟩) id
      have t₁ := a₁.mul (isHomogeneous_X_pow (R := ℤ) i₁ k₂)
      have t₂ := (isHomogeneous_X_pow (R := ℤ) i₂ k₁).mul a₂
      refine ⟨_, _, t₁.mul t₂, fun b' hb' => ?_, A.mvpoly_poly_ideal_eq_zero_lem_18 _ _ _ t₁ t₂ ⟨y₁, i₁, c₁, by simp [IsMvpolyPolyCoeffNeZeroPred, c₁.2.1, u₁]⟩
        ⟨y₂, i₂, c₂, by simp [IsMvpolyPolyCoeffNeZeroPred, c₂.2.1, tensorLiouvilleDef_56]⟩⟩
      rcases hb' with rfl | hb'
      · obtain ⟨i, f, c, d⟩ := b₂
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_left _).mul_left _⟩
      · obtain ⟨i, f, c, d⟩ := b₁ b' hb'
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_right _).mul_right _⟩
  obtain ⟨k, h, hh, j, y, u⟩ := this
  obtain ⟨b, hb, x, E, o⟩ := IsNormLePred22 y (u.imp fun _ => And.left)
  obtain ⟨i, f, c, r, d⟩ := j b hb
  have := (val_iff_of_mvpoly_poly_lem (c x y E o).1 hh).1 u
  rw [← val c o, abelianHeightsDef_410, d, map_mul, map_natCast, map_mul, matrix_eq_lem_2884, zero_mul] at this
  exact this rfl
theorem ArtinGaloisNs142.polynomial_rings_exists_lem {x y E} (o : a.ArtinGaloisNs2186 x y E) (σ : w.V →+* w.V) (n : ∀ z : w.V, w.V.valuation (z - σ z : ℂ) < 1)
    (e : ∀ j, σ (x (f j)) = x (f j)) : σ.comp x = x := by
  obtain ⟨y', E', o'⟩ := A.all a ha (σ.comp x)
  obtain ⟨γ, g, q⟩ := (matrix_linear_exists_lem_198 c o').core_arithmetic_eq_of_matrix_lem_476 (v := fun j => σ (x (f j))) (by simpa only [e] using matrix_linear_exists_lem_198 c o)
  refine ((a.matrix_linear_eq_lem_10600 x y E o y).1 (artin_galois_ne_zero_lem_312 (a.fr x y E o).1)).unique ⟨⟨E' * γ⁻¹.1.map (Int.castRingHom ℂ),
    ((a.fr _ _ _ o').2.2 _ _).2 ⟨γ, g, q, ?_⟩⟩, fun _ => n _⟩ ⟨⟨E, o⟩, fun _ => by simp⟩
  show E' * γ⁻¹.1.map (Int.castRingHom ℂ) * γ.1.map (Int.castRingHom ℂ) = E'
  rw [Matrix.mul_assoc, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
omit c
theorem ArtinGaloisNs142.abs_dvd_lem_2 (k : ℕ) {r : a.R} (h : ∀ x : a.R →+* w.V, (p : w.V) ^ k ∣ x r) : (p : a.R) ^ k ∣ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih fun x => (pow_dvd_pow _ k.le_succ).trans (h x)
    refine pow_succ (p : a.R) k ▸ mul_dvd_mul_left _ (by_contra fun n => ?_)
    obtain ⟨x, -, -, -, e⟩ := A.core_arithmetic_eq_lem_9302 ha n
    have := h x
    rw [map_mul, map_pow, map_natCast, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at this
    obtain ⟨z, q⟩ := this
    rw [abelianHeightsDef_410, q, map_mul, matrix_eq_lem_2884, zero_mul] at e
    exact e rfl
theorem ArtinGaloisNs142.measurableDef_2 {b : ComplexAnalyticNs64 w C s 3} (hb : b ∈ 𝒜) {η} (h : ArtinGaloisNs2824 b a η) : (injDef_100 p η).Etale := by
  obtain ⟨i, f, c⟩ := A.mvpolyPolySuppDef_10 a ha
  refine schemes_curves_eq_lem_1776 _ (schemes_curves_prop_lem_880 (A.eta a ha i f c)) (schemes_curves_prop_lem_880 (A.eta b hb i _ (h.mvpolyPolySuppDef_10 c))) fun P e => ?_
  obtain ⟨k, Q, hh, t⟩ := hom i P
  rw [← t _ _ (A.mvpoly_poly_eq_lem ha c), ← polynomial_rings_eq_of_mvpoly_poly_lem_438] at e ⊢
  exact core_arithmetic_exists_lem_28.2 ((A.polyIdealPrimeDef ha c hh).2 ((A.polyIdealPrimeDef hb (h.mvpolyPolySuppDef_10 c) hh).1 (polynomial_rings_eq_of_mvpoly_poly_lem_438 η f Q ▸ core_arithmetic_exists_lem_28.1 e)))
theorem ArtinGaloisNs142.polynomialRingsDef_124 {b : ComplexAnalyticNs64 w C s 3} (hb : b ∈ 𝒜) : ∃ c ∈ 𝒜, ∃ η η', ArtinGaloisNs2824 c a η ∧ ArtinGaloisNs2824 c b η' := by
  obtain ⟨i, f, c⟩ := A.mvpolyPolySuppDef_10 a ha
  obtain ⟨i', f', c'⟩ := A.mvpolyPolySuppDef_10 b hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := sum_eq_lem_12 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), matrix_eq_lem_2884])
  let k := AlgebraicClosure (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
  obtain ⟨ψ, mvpolyPolyAbsDef_78⟩ : ∃ ψ : (a.R ⧸ Ideal.span {(p : a.R)}) →+* k, Function.Injective ψ := ⟨(algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).comp
    (algebraMap _ _), fun _ _ h => IsFractionRing.injective (a.R ⧸ Ideal.span {(p : a.R)}) (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
      ((algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).injective h)⟩
  have key : ∀ n (h : MvPolynomial _ ℤ), h.IsHomogeneous n →
      (aeval (fun j => core_arithmetic_eq_lem_20068 p b.R (f' j)) h = 0 ↔ aeval (fun j => ψ (core_arithmetic_eq_lem_20068 p a.R (f j))) h = 0) := fun n h hh => by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_438, ← polynomial_rings_eq_of_mvpoly_poly_lem_438 ψ, ← polynomial_rings_eq_of_mvpoly_poly_lem_438, map_eq_zero_iff _ mvpolyPolyAbsDef_78, core_arithmetic_exists_lem_28, core_arithmetic_exists_lem_28, A.polyIdealPrimeDef ha c hh, A.polyIdealPrimeDef hb c' hh]
  have n : ψ (core_arithmetic_eq_lem_20068 p a.R (f i')) ≠ 0 := by simpa [A.mvpoly_poly_eq_lem hb c'] using key 1 _ (isHomogeneous_X ℤ i')
  obtain ⟨ψ', e⟩ := ext (matrix_linear_prop_lem_1530 (A.eta b hb i' f' c')) (fun j => (ψ (core_arithmetic_eq_lem_20068 p a.R (f i')))⁻¹ * ψ (core_arithmetic_eq_lem_20068 p a.R (f j))) fun P => by
    obtain ⟨k, h, hh, t⟩ := hom i' P
    rw [← t _ _ (A.mvpoly_poly_eq_lem hb c'), ← t _ (fun j => (ψ (core_arithmetic_eq_lem_20068 p a.R (f i')))⁻¹ * ψ (core_arithmetic_eq_lem_20068 p a.R (f j))) (inv_mul_cancel₀ n), matrix_eq_lem_1402 hh,
      key k h hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero n))]
  obtain ⟨_, measurableDef_2, -⟩ := a.measurableDef_2
  obtain ⟨_, et', -⟩ := b.measurableDef_2
  obtain ⟨χ, χ', r⟩ := artin_galois_prop_lem_2418 measurableDef_2 et' ψ ψ' (ResidueField w.V)
  obtain ⟨x, hx⟩ := A.artin_galois_eq_lem_6632 a ha (χ.comp (core_arithmetic_eq_lem_20068 p a.R))
  obtain ⟨x', hx'⟩ := A.artin_galois_eq_lem_6632 b hb (χ'.comp (core_arithmetic_eq_lem_20068 p b.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  obtain ⟨y', E', o'⟩ := A.all b hb x'
  have r' : ∀ l, residue w.V (x (f l)) = residue w.V (x (f i')) * residue w.V (x' (f' l)) := fun l =>
    (DFunLike.congr_fun hx _).trans ((r _ _ _ (by rw [e, mul_inv_cancel_left₀ n])).trans
      (congrArg₂ _ (DFunLike.congr_fun hx _).symm (DFunLike.congr_fun hx' _).symm))
  have n' : residue w.V (x (f i')) ≠ 0 := left_ne_zero_of_mul (r' i ▸ (DFunLike.congr_fun hx (f i)).trans_ne (by
    rw [RingHom.comp_apply, A.mvpoly_poly_eq_lem ha c, map_one]; exact one_ne_zero))
  have ch : CoreArithmeticNs812 w C i' y := tensor_liouville_prop_lem_114 ⟨i, (c x y E o).1, by rw [← val c o, aeval_X]; exact (abelianHeightsDef_410 _).2 n'⟩
  obtain ⟨x'', ⟨⟨E'', h_step_hyp_44458⟩, -⟩, -⟩ := (b.matrix_linear_eq_lem_10600 x' y' E' o' y).1 (A.red y' y i' (c' x' y' E' o').1 ch fun j => by
    have := (val_lt_of_mvpoly_poly_lem_10 (x' (f' j) - ⟨_, ch.2.2.1 j⟩)).2 (by
      rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ n' ?_
      rw [← r', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      have := ch.2.1
      rw [MulMemClass.coe_mul, (c x y E o).2, (c x y E o).2]; field_simp)
    rwa [AddSubgroupClass.coe_sub, (c' x' y' E' o').2] at this)
  exact A.meet a ha b hb x x'' y E E'' o h_step_hyp_44458
theorem ArtinGaloisNs142.matrix_linear_eq_lem_120 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) {b : ComplexAnalyticNs64 w C s 3} (hb : b ∈ 𝒜) {i f i' f'} (c : SchemesCurvesNs6 a i f) (c' : SchemesCurvesNs6 b i' f') {W k : Type}
    [CommRing W] [Field k] [IsAlgClosed k] (mvpolyPolyDef_574 : IsAdicComplete (Ideal.span {(p : W)}) W) (e : (W ⧸ Ideal.span {(p : W)}) ≃+* k)
    (x : a.R →+* W) (mvpolyPolyAbsDef_78 : ∀ r, (p : W) ∣ x r → (p : a.R) ∣ r) :
    ∃ x' : b.R →+* W, (∀ r, (p : W) ∣ x' r → (p : b.R) ∣ r) ∧ ∀ l, x (f l) = x (f i') * x' (f' l) := by
  obtain ⟨d, hd, η, η', v, v'⟩ := A.polynomialRingsDef_124 ha hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := A.dom d hd
  obtain ⟨ψ, q, h_step_hyp_44028⟩ := mvpoly_poly_coeff_eq_lem_76 (A.measurableDef_2 ha hd v) (e.toRingHom.comp (injDef_100 p x)) (e.injective.comp ((injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact core_arithmetic_exists_lem_28.2 (mvpolyPolyAbsDef_78 r (core_arithmetic_exists_lem_28.1 h))))
  have q' : ∀ r, core_arithmetic_eq_lem_20068 p W (x r) = e.symm (ψ (core_arithmetic_eq_lem_20068 p d.R (η r))) := fun r => e.eq_symm_apply.2 (DFunLike.congr_fun q (core_arithmetic_eq_lem_20068 p a.R r)).symm
  obtain ⟨φ, measurableDef_2, scheme_eq_lem_284⟩ := a.measurableDef_2
  obtain ⟨ζ, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, -⟩ := mvpoly_poly_tot_deg_exists_lem_44 p _ d.R (fun i => η (a.t i)) ⟨d.matrix_linear_eq_zero_of_norm_lem_2, d.tendsto_eq_lem_400⟩ ⟨_, ideal_eq_zero_lem_50 measurableDef_2 (A.measurableDef_2 ha hd v), fun i => congrArg _ (scheme_eq_lem_284 i)⟩
    W _ mvpolyPolyDef_574 (Ideal.mem_span_singleton_self _) ((e.symm.toRingHom.comp ψ).comp (core_arithmetic_eq_lem_20068 p d.R)) (fun i => x (a.t i)) fun i => q' _
  obtain rfl : ζ.comp η = x := (mvpoly_poly_tot_deg_exists_lem_44 p _ a.R a.t ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ a.measurableDef_2 W _ mvpolyPolyDef_574 (Ideal.mem_span_singleton_self _) ((core_arithmetic_eq_lem_20068 p W).comp x)
    (fun i => x (a.t i)) fun _ => rfl).unique ⟨RingHom.ext fun r => (DFunLike.congr_fun matrix_linear_mem_lem_1776 (η r)).trans (q' r).symm, matrix_linear_ne_zero_lem_38⟩ ⟨rfl, fun _ => rfl⟩
  refine ⟨ζ.comp η', fun r h => core_arithmetic_exists_lem_28.1 (inj_eq_lem_138 (A.measurableDef_2 hb hd v') (h_step_hyp_44028 (e.symm.injective ?_))), fun l => ?_⟩
  · rw [map_zero, map_zero, map_zero]
    exact (DFunLike.congr_fun matrix_linear_mem_lem_1776 (η' r)).symm.trans (core_arithmetic_exists_lem_28.2 h)
  · refine (congrArg ζ (sub_eq_zero.1 ((val_mem_lem.1 d.tendsto_eq_lem_400).1 _ fun n => A.abs_dvd_lem_2 hd n fun ξ => ?_))).trans (map_mul _ _ _)
    obtain ⟨y, E, o⟩ := A.all d hd ξ
    have := (v'.mvpolyPolySuppDef_10 c' ξ y E o).1.2.1
    rw [sub_zero, map_sub, map_mul, show ξ (η (f l)) = ξ (η (f i')) * ξ (η' (f' l)) from Subtype.ext (by
      rw [MulMemClass.coe_mul, (v.mvpolyPolySuppDef_10 c ξ y E o).2, (v.mvpolyPolySuppDef_10 c ξ y E o).2, (v'.mvpolyPolySuppDef_10 c' ξ y E o).2]; field_simp), sub_self]
    exact dvd_zero _
omit A ha hp in
theorem poly_eq_of_mvpoly_lem_166 (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (D := D) (D' := D) 1 y = y := by
  rw [mvpoly_poly_eq_lem_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
omit A ha in
theorem core_arithmetic_eq_lem_4136 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (e : CoreArithmeticNs1734.ConvexMeasureNs1330 D C p)
    (artin_galois_eq_lem_6632 : ∀ a ∈ e.𝒜 3, ∀ x : a.R →+* ResidueField e.w.V, ∃ x' : a.R →+* e.w.V, (residue e.w.V).comp x' = x) :
    ArtinGaloisNs142 e.𝒢 e.𝔱 (e.𝒜 3) := by
  have matrix_linear_eventually_lem_124 : ∀ {c a : ComplexAnalyticNs64 e.w C e.s 3} {η g}, Over c a η g 1 → ArtinGaloisNs2824 c a η := fun h x y E o =>
    let ⟨_, E', _, o', _⟩ := h.2.2.2 x y E o; ⟨E', poly_eq_of_mvpoly_lem_166 y ▸ o'⟩
  have un : ∀ {h y}, CoreArithmeticNs1252 e.w C (map (algebraMap ℤ _) h) y ↔ U C e.w h y := fun {h y} =>
    exists_congr fun i => and_congr_right fun _ => by rw [aeval_map_algebraMap]
  have ws : ∀ {h}, (∃ y, U C e.w h y) → ∃ y ∈ D.submoduleAbsDef ⊤ D.y₀, CoreArithmeticNs1252 e.w C (map (algebraMap ℤ _) h) y := fun ⟨y, u⟩ =>
    ⟨y, ⟨u.elim fun _ c => c.1.1, (Pi.basisFun ℝ _).sum_repr (y - D.y₀) ▸ sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite]⟩)⟩, un.2 u⟩
  have convexMeasureDef_662 : ∀ y, IsArtinGaloisExistsPred334 e.w C y → ∃ a ∈ e.𝒜 3, ∃ g ∈ e.𝒢, ∃ j x E, ArtinGaloisNs516 a g j ∧ a.ArtinGaloisNs2186 x y E := fun y h => by
    obtain ⟨g, hg, x, E, o, m⟩ := e.tac_step_26.2.2.2.polynomial_rings_iff_lem_290 p hp.out e.fix.1 e.w y h
    obtain ⟨a, ha, j, x', q, -, -, on⟩ := e.val_fld_2590.cont_mem_lem_26 g hg (x.codRestrict e.w.V m) y E o
    exact ⟨a, ha, g, hg, j, x', E, fun x y E o => ⟨E, (on x y E).1 o⟩, (on x' y E).2 (q.symm ▸ o)⟩
  refine ⟨e.val_fld_2590.all, fun a h => (e.val_fld_2590.phi _ a h).1, fun a h => (e.val_fld_2590.fn _ a h).imp fun _ => Exists.imp fun _ => And.left,
    e.val_fld_2590.eta _, e.val_fld_2590.fin 1 (Nat.coprime_one_left p), convexMeasureDef_662, fun k h h' a b c d => ?_,
    fun y y' i a b c => (e.prod_mem_of_submodule_lem_12.red y y').2 ⟨i, a, b, c⟩, fun a ha b hb x x' y E E' o o' => ?_, ?_, artin_galois_eq_lem_6632⟩
  · obtain ⟨_, α, -, -, -, -, u⟩ := e.prod_mem_of_submodule_lem_12.dense.1 k _ _ (a.map _) (b.map _) (ws c) (ws d)
    exact ⟨_, un.1 (by rwa [_root_.map_mul])⟩
  · obtain ⟨c, hc, η, η', _, _, _, v, v', -⟩ := e.val_fld_2590.meet _ a ha b hb x x' y E E' o o'
    exact ⟨c, hc, η, η', matrix_linear_eventually_lem_124 v, matrix_linear_eventually_lem_124 v'⟩
  obtain ⟨k, h, -, ⟨i, ch, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.2
  obtain ⟨a, ha, g, hg, j, x, E, matrixLinearDef_1624, on⟩ := convexMeasureDef_662 D.y₀ ⟨i, ch⟩
  haveI := (e.val_fld_2590.phi _ a ha).1
  haveI : CharP (a.R ⧸ Ideal.span {(p : a.R)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (core_arithmetic_eq_lem_20068 p a.R), core_arithmetic_exists_lem_28])
  obtain ⟨φ, ⟨q, -⟩, -⟩ := mvpoly_poly_tot_deg_exists_lem_44 p _ a.R a.t ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ a.measurableDef_2 a.R _ a.tendsto_eq_lem_400 (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => a.t i ^ p) fun i => by simp [frobenius_def]
  have mvpoly_poly_le_of_submodule_lem : Lift a φ := fun f => Ideal.Quotient.eq.1 (by simpa [frobenius_def] using DFunLike.congr_fun q f)
  have h1 : D.Hom D 1 := ⟨fun x => by simp, fun y hy => (congrArg (· ∈ D.X) (poly_eq_of_mvpoly_lem_166 y)).mpr hy⟩
  have hk : ArtinGaloisNs3002 D D 1 1 := by
    refine ⟨one_pos, h1, 1, h1, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp
  obtain ⟨b, hb, η, c, x', φ', v, -, -, l', fl⟩ := e.val_fld_2590.can _ a ha φ x _ E mvpoly_poly_le_of_submodule_lem on
    (e.val_fld_2590.hs _ a ha φ 1 1 x E mvpoly_poly_le_of_submodule_lem (Nat.coprime_one_left p) hk ((poly_eq_of_mvpoly_lem_166 _).symm ▸ on))
  obtain ⟨⟨n, hn⟩, t, -⟩ := e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274
  refine ⟨b, hb, g, hg, η.comp j, φ', e.δ, n, fun x y E o => (matrix_linear_eventually_lem_124 v x y E o).elim fun _ => matrixLinearDef_1624 _ _ _, l', hn, t, fun x y E o => ?_⟩
  obtain ⟨γ, hγ, -, _, E', -, o', -⟩ := e.val_fld_2590.ord b hb φ' l' fl x y E o
  have : mvpoly_poly_eq_lem_4 (D := D) (D' := D) (e.δ * matrixMatrixDef_106 γ.1) y = mvpoly_poly_eq_lem_4 (D := D) (D' := D) e.δ (arithmeticAction γ y) := by
    rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, arithmeticAction, mulVec_mulVec]
    congr 1
    ext i j
    simp [mul_apply]
  exact ⟨γ, hγ, E', this ▸ o'⟩

end PureShimura.ArtinGaloisNs880.CoreArithmeticNs90
