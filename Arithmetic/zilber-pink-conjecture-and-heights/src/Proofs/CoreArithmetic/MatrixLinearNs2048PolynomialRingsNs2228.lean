import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearNs186
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open Matrix Filter Topology Complex
open MatrixLinearNs826 (CoreArithmeticNs812 IsMatrixLinearEventuallyPred26)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_mem_lem_1202 polynomial_rings_iff_lem_422 cont_deriv_eq_lem_2 core_arithmetic_mem_lem_998 polynomial_rings_mem_lem_578 mvpoly_poly_coeff_le_lem_62)

namespace CoreArithmeticNs830

structure PolynomialRingsNs2228 : Prop where
  it : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred
  val_le_lem_110 : MatrixLinearNs826.IsLogHeightSeparableExistsPred
  artinGaloisDef_132 : MatrixLinearNs826.IsArtinGaloisEqPred1432
  cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred
  mvpolyPolyIdealDef_138 : CombinatoricsGraphNs1064.MatrixLinearNs1270

variable (D : PolynomialRingsNs280)
def matrixLinearDef_666 : (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) where
  toFun f y := f y.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[irreducible] def R : Subalgebra ℂ (D.X → ℂ) := (CoreArithmeticNs3660 D).map (matrixLinearDef_666 D)
theorem artin_galois_iff_lem_136 {F : D.X → ℂ} : F ∈ R D ↔ ∃ f ∈ CoreArithmeticNs3660 D, matrixLinearDef_666 D f = F := by unfold R; exact Subalgebra.mem_map
def witt_subspace_eq_of_mvpoly_poly_lem_484 (p : D.X) : R D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (R D).val
variable {D}
theorem core_arithmetic_eq_lem_11534 (p : D.X) (F : R D) : witt_subspace_eq_of_mvpoly_poly_lem_484 D p F = F.1 p := rfl
def lift (F : R D) : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := ((artin_galois_iff_lem_136 D).1 F.2).choose
theorem ideal_submodule_le_lem (F : R D) : lift F ∈ D.IsNormAbsExistsPred8 := ((artin_galois_iff_lem_136 D).1 F.2).choose_spec.1
theorem combinatorics_graph_iff_lem_4 (F : R D) (p : D.X) : lift F p.1 = F.1 p := congrFun ((artin_galois_iff_lem_136 D).1 F.2).choose_spec.2 p
def mk (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (m : f ∈ D.IsNormAbsExistsPred8) : R D := ⟨matrixLinearDef_666 D f, (artin_galois_iff_lem_136 D).2 ⟨f, m, rfl⟩⟩
theorem core_arithmetic_eq_lem_50 (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (m : f ∈ D.IsNormAbsExistsPred8) (p : D.X) : (mk f m).1 p = f p.1 := rfl
theorem matrix_linear_eq_lem_12806 {F G : R D} (h : ∀ p : D.X, F.1 p = G.1 p) : F = G := Subtype.ext (funext h)

theorem artin_galois_prop_lem_1672 (h : PolynomialRingsNs2228) {F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : F ∈ D.IsNormAbsExistsPred8) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : IsMatrixLinearEventuallyPred26 D F y :=
  (h.it D F).1.1 m.1 y hy
theorem polynomial_rings_exists_lem_332 (h : PolynomialRingsNs2228) {F G : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : F ∈ D.IsNormAbsExistsPred8) (m' : G ∈ D.IsNormAbsExistsPred8) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X)
    (e : F =ᶠ[𝓝[D.X] y] G) : ∀ x ∈ D.X, F x = G x :=
  (h.it D F).2.2 G _ (fun _ h' => ⟨h', self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun _ h' => ⟨artin_galois_prop_lem_1672 h m h', artin_galois_prop_lem_1672 h m' h'⟩) y hy e
theorem abs_mem_lem_8 : (0 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) ∈ D.IsNormAbsExistsPred8 := (CoreArithmeticNs3660 D).zero_mem

theorem core_arithmetic_eq_lem_9670 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    (a + b) * (g * g') = f * g' + f' * g := by rw [← e, ← e']; ring
theorem core_arithmetic_eq_lem_20920 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    a * b * (g * g') = f * f' := by rw [← e, ← e']; ring
theorem core_arithmetic_eq_lem_18874 {K : Type} [Field K] {f g f' g' polynomial_rings_prop_lem_664 dg df' finrank_exists_lem_2 : K} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (c : f' * g = f * g') (supp_coeff_eq_lem_16 : f' * dg + g * df' = f * finrank_exists_lem_2 + g' * polynomial_rings_prop_lem_664) :
    (df' * g' - f' * finrank_exists_lem_2) / g' ^ 2 = (polynomial_rings_prop_lem_664 * g - f * dg) / g ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 hg') (pow_ne_zero 2 hg)]
  linear_combination (g * g') * supp_coeff_eq_lem_16 - (dg * g' + finrank_exists_lem_2 * g) * c
theorem core_arithmetic_eq_lem_8246 {K : Type} [Field K] {f g f' g' polynomial_rings_prop_lem_664 dg df' finrank_exists_lem_2 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * finrank_exists_lem_2 + g' * polynomial_rings_prop_lem_664 + (f' * dg + g * df')) * (g * g') - (f * g' + f' * g) * (g * finrank_exists_lem_2 + g' * dg)) / (g * g') ^ 2 =
      (polynomial_rings_prop_lem_664 * g - f * dg) / g ^ 2 + (df' * g' - f' * finrank_exists_lem_2) / g' ^ 2 := by
  field_simp; ring
theorem core_arithmetic_eq_lem_25060 {K : Type} [Field K] {f g f' g' polynomial_rings_prop_lem_664 dg df' finrank_exists_lem_2 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * df' + f' * polynomial_rings_prop_lem_664) * (g * g') - (f * f') * (g * finrank_exists_lem_2 + g' * dg)) / (g * g') ^ 2 =
      f / g * ((df' * g' - f' * finrank_exists_lem_2) / g' ^ 2) + f' / g' * ((polynomial_rings_prop_lem_664 * g - f * dg) / g ^ 2) := by
  field_simp; ring
theorem core_arithmetic_eq_lem_11990 {L : Type} [Field L] (k f g polynomial_rings_prop_lem_664 dg : L) :
    (k * polynomial_rings_prop_lem_664 * g - k * f * dg) / g ^ 2 = k * ((polynomial_rings_prop_lem_664 * g - f * dg) / g ^ 2) := by ring
theorem core_arithmetic_eq_lem_5882 {K : Type} [Field K] {a g x1 core_arithmetic_le_lem_5742 h_step_hyp_44246 linear_recurrence_eq_zero_lem_92 polynomial_rings_eq_of_mvpoly_poly_lem_1298 polynomial_rings_exists_of_card_lem_8 : K} (hg : g ≠ 0)
    (e1 : a * h_step_hyp_44246 + g * x1 = polynomial_rings_eq_of_mvpoly_poly_lem_1298) (e2 : a * linear_recurrence_eq_zero_lem_92 + g * core_arithmetic_le_lem_5742 = polynomial_rings_exists_of_card_lem_8) (h1 : h_step_hyp_44246 = linear_recurrence_eq_zero_lem_92) (h2 : polynomial_rings_eq_of_mvpoly_poly_lem_1298 = polynomial_rings_exists_of_card_lem_8) : x1 = core_arithmetic_le_lem_5742 := by
  subst h1 h2; exact mul_left_cancel₀ hg (by linear_combination e1 - e2)

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (h : PolynomialRingsNs2228) : IsDomain (R D) := by
  have : Nonempty D.X := ⟨⟨_, mvpoly_poly_coeff_le_lem_62⟩⟩
  have : NoZeroDivisors (R D) := ⟨fun {F G} e => by
    have e' : ∀ x ∈ D.X, lift F x * lift G x = 0 := fun x hx => by
      rw [combinatorics_graph_iff_lem_4 F ⟨x, hx⟩, combinatorics_graph_iff_lem_4 G ⟨x, hx⟩]; exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    have ev : (fun x => lift F x * lift G x) =ᶠ[𝓝[D.X] D.y₀] 0 := eventually_nhdsWithin_of_forall e'
    rcases (h.it D (lift F)).2.1 _ mvpoly_poly_coeff_le_lem_62 (artin_galois_prop_lem_1672 h (ideal_submodule_le_lem F) mvpoly_poly_coeff_le_lem_62) |>.2.2 _ (artin_galois_prop_lem_1672 h (ideal_submodule_le_lem G) mvpoly_poly_coeff_le_lem_62) ev with a | a
    · left; exact matrix_linear_eq_lem_12806 fun p => (combinatorics_graph_iff_lem_4 F p).symm.trans (polynomial_rings_exists_lem_332 h (ideal_submodule_le_lem F) abs_mem_lem_8 mvpoly_poly_coeff_le_lem_62 a _ p.2)
    · right; exact matrix_linear_eq_lem_12806 fun p => (combinatorics_graph_iff_lem_4 G p).symm.trans (polynomial_rings_exists_lem_332 h (ideal_submodule_le_lem G) abs_mem_lem_8 mvpoly_poly_coeff_le_lem_62 a _ p.2)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsDomain (R D)]
variable (D) in
def M : Type := FractionRing (R D)
set_option maxHeartbeats 1000000 in
instance : Field (M D) := inferInstanceAs (Field (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra (R D) (M D) := inferInstanceAs (Algebra (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra ℂ (M D) := inferInstanceAs (Algebra ℂ (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsScalarTower ℂ (R D) (M D) := inferInstanceAs (IsScalarTower ℂ (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsFractionRing (R D) (M D) := inferInstanceAs (IsFractionRing (R D) (FractionRing (R D)))
abbrev ι : R D →+* M D := algebraMap (R D) (M D)
theorem inj_eq_lem_352 : Function.Injective (ι (D := D)) := IsFractionRing.injective (R D) (M D)
theorem core_arithmetic_ne_zero_lem_582 {G : R D} (g : G ≠ 0) : ι G ≠ 0 := fun e => g (inj_eq_lem_352 (e.trans (map_zero _).symm))
theorem core_arithmetic_eq_lem_15288 (c : ℂ) : ι (algebraMap ℂ (R D) c) = algebraMap ℂ (M D) c := (IsScalarTower.algebraMap_apply ℂ (R D) (M D) c).symm

def CoreArithmeticNs42 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : M D) (F G : R D) : Prop := ∃ hy : y ∈ D.X, witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F
open Classical in
def val (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : M D) : ℂ :=
  if h : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧ z * witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ G = witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ F
  then h.choose else 0

theorem tensorLiouvilleDef_8 {a : M D} {F G F' G' : R D} (e : a * ι G = ι F) (e' : a * ι G' = ι F') : F * G' = F' * G :=
  inj_eq_lem_352 (by rw [map_mul, map_mul, ← e, ← e']; exact mul_right_comm _ _ _)

theorem artin_galois_mem_lem_24 {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) :
    val y a * witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, r.1⟩ G = witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, r.1⟩ F := by
  obtain ⟨hy, g, e⟩ := r
  have ex : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧
      z * witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ G = witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ F :=
    ⟨witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ F / witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ G, F, G, hy, g, e, div_mul_cancel₀ _ g⟩
  have core_arithmetic_eq_lem_15176 : val y a = ex.choose := by unfold val; exact dif_pos ex
  obtain ⟨F', G', hy', g', e', z⟩ := ex.choose_spec
  rw [core_arithmetic_eq_lem_15176]
  have c := congrArg (witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩) (tensorLiouvilleDef_8 e e')
  simp only [map_mul] at c
  apply mul_right_cancel₀ g'
  rw [mul_right_comm, z, c]

theorem matrix_linear_eq_lem_226 {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) :
    val y a = witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, r.1⟩ F / witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, r.1⟩ G := eq_div_of_mul_eq r.2.1 (artin_galois_mem_lem_24 r)

theorem core_arithmetic_ne_zero_lem_260 (a : M D) : ∃ F G : R D, G ≠ 0 ∧ a * ι G = ι F := by
  obtain ⟨⟨F, G⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R D)) a
  exact ⟨F, G, nonZeroDivisors.ne_zero G.2, e⟩

theorem artin_galois_eventually_lem_120 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : CoreArithmeticNs42 y (1 : M D) 1 1 := ⟨hy, by simp, by simp⟩
theorem combinatorics_graph_eventually_lem_20 {y : IsPolynomialRingsEqPred490 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : CoreArithmeticNs42 y a F G) (r' : CoreArithmeticNs42 y b F' G') :
    CoreArithmeticNs42 y (a * b) (F * F') (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_mul]; exact core_arithmetic_eq_lem_20920 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem artin_galois_eventually_lem_68 {y : IsPolynomialRingsEqPred490 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : CoreArithmeticNs42 y a F G) (r' : CoreArithmeticNs42 y b F' G') :
    CoreArithmeticNs42 y (a + b) (F * G' + F' * G) (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_add, map_mul, map_mul]; exact core_arithmetic_eq_lem_9670 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem core_arithmetic_mem_lem_250 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (c : ℂ) : CoreArithmeticNs42 y (algebraMap ℂ (M D) c) (algebraMap ℂ (R D) c) 1 :=
  ⟨hy, by simp, by rw [map_one, mul_one, core_arithmetic_eq_lem_15288]⟩
theorem core_arithmetic_eq_lem_24948 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (F : R D) : CoreArithmeticNs42 y (ι F) F 1 := ⟨hy, by simp, by simp⟩

variable (D) in
def CoreArithmeticNs16 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Subalgebra ℂ (M D) where
  carrier := {a | y ∈ D.X → ∃ F G, CoreArithmeticNs42 y a F G}
  mul_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, combinatorics_graph_eventually_lem_20 r r'⟩
  add_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, artin_galois_eventually_lem_68 r r'⟩
  algebraMap_mem' := fun c hy => ⟨_, _, core_arithmetic_mem_lem_250 hy c⟩

theorem core_arithmetic_iff_lem_306 {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) : a ∈ CoreArithmeticNs16 D y := fun _ => ⟨F, G, r⟩

def ε {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : CoreArithmeticNs16 D y →ₐ[ℂ] ℂ where
  toFun a := val y a
  map_one' := by
    have := artin_galois_mem_lem_24 (artin_galois_eventually_lem_120 (D := D) hy); simpa using this
  map_mul' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := artin_galois_mem_lem_24 (combinatorics_graph_eventually_lem_20 r r'); have e1 := artin_galois_mem_lem_24 r; have e2 := artin_galois_mem_lem_24 r'
    simp only [map_mul] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 * b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  map_zero' := by
    have := artin_galois_mem_lem_24 (y := y) (a := (0 : M D)) (F := 0) (G := 1) ⟨hy, by simp, by simp⟩; simpa using this
  map_add' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := artin_galois_mem_lem_24 (artin_galois_eventually_lem_68 r r'); have e1 := artin_galois_mem_lem_24 r; have e2 := artin_galois_mem_lem_24 r'
    simp only [map_mul, map_add] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 + b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  commutes' c := by
    have := artin_galois_mem_lem_24 (core_arithmetic_mem_lem_250 (D := D) hy c); simpa using this
end

section
variable [IsDomain (R D)]
theorem matrix_linear_eq_lem_180 (c : ℂ) (F : R D) : ι (c • F) = algebraMap ℂ (M D) c * ι F := by
  rw [Algebra.smul_def, map_mul, core_arithmetic_eq_lem_15288]

def core_arithmetic_eq_lem_18562 (d : Derivation ℂ (R D) (R D)) (F G : R D) : M D := (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2

theorem core_arithmetic_eq_lem_4150 (d : Derivation ℂ (R D) (R D)) {a : M D} {F G F' G' : R D} (g : G ≠ 0) (g' : G' ≠ 0)
    (e : a * ι G = ι F) (e' : a * ι G' = ι F') : core_arithmetic_eq_lem_18562 d F' G' = core_arithmetic_eq_lem_18562 d F G := by
  have c0 := tensorLiouvilleDef_8 e' e
  have c : ι F' * ι G = ι F * ι G' := by rw [← map_mul, ← map_mul, c0]
  have l : F' * d G + G * d F' = F * d G' + G' * d F :=
    (d.leibniz F' G).symm.trans ((congrArg d c0).trans (d.leibniz F G'))
  have supp_coeff_eq_lem_16 : ι F' * ι (d G) + ι G * ι (d F') = ι F * ι (d G') + ι G' * ι (d F) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, l]
  exact core_arithmetic_eq_lem_18874 (core_arithmetic_ne_zero_lem_582 g) (core_arithmetic_ne_zero_lem_582 g') c supp_coeff_eq_lem_16

def ext (d : Derivation ℂ (R D) (R D)) (a : M D) : M D :=
  core_arithmetic_eq_lem_18562 d (core_arithmetic_ne_zero_lem_260 a).choose (core_arithmetic_ne_zero_lem_260 a).choose_spec.choose

theorem cont_le_lem_6 (d : Derivation ℂ (R D) (R D)) {a : M D} {F G : R D} (g : G ≠ 0) (e : a * ι G = ι F) :
    ext d a = (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2 :=
  core_arithmetic_eq_lem_4150 d g (core_arithmetic_ne_zero_lem_260 a).choose_spec.choose_spec.1 e (core_arithmetic_ne_zero_lem_260 a).choose_spec.choose_spec.2

theorem matrix_linear_eq_lem_8470 (d : Derivation ℂ (R D) (R D)) (F : R D) : ext d (ι F) = ι (d F) := by
  rw [cont_le_lem_6 d (a := ι F) (F := F) (G := 1) one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero]
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

def convexMeasureDef_96 (d : Derivation ℂ (R D) (R D)) : Derivation ℂ (M D) (M D) :=
  Derivation.mk'
    { toFun := ext d
      map_add' := fun a b => by
        obtain ⟨F, G, g, e⟩ := core_arithmetic_ne_zero_lem_260 a; obtain ⟨F', G', g', e'⟩ := core_arithmetic_ne_zero_lem_260 b
        have r : (a + b) * ι (G * G') = ι (F * G' + F' * G) := by
          rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
        rw [cont_le_lem_6 d (mul_ne_zero g g') r, cont_le_lem_6 d g e, cont_le_lem_6 d g' e']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
        exact core_arithmetic_eq_lem_8246 (core_arithmetic_ne_zero_lem_582 g) (core_arithmetic_ne_zero_lem_582 g')
      map_smul' := fun c a => by
        obtain ⟨F, G, g, e⟩ := core_arithmetic_ne_zero_lem_260 a
        have r : (c • a) * ι G = ι (c • F) := by rw [matrix_linear_eq_lem_180, smul_mul_assoc, e, Algebra.smul_def]
        rw [cont_le_lem_6 d g r, cont_le_lem_6 d g e, d.map_smul, matrix_linear_eq_lem_180, matrix_linear_eq_lem_180, RingHom.id_apply, Algebra.smul_def]
        exact core_arithmetic_eq_lem_11990 _ _ _ _ _ }
    fun a b => by
      obtain ⟨F, G, g, e⟩ := core_arithmetic_ne_zero_lem_260 a; obtain ⟨F', G', g', e'⟩ := core_arithmetic_ne_zero_lem_260 b
      have r : a * b * ι (G * G') = ι (F * F') := by
        rw [map_mul, map_mul, ← e, ← e']; ring
      change ext d (a * b) = a * ext d b + b * ext d a
      rw [cont_le_lem_6 d (mul_ne_zero g g') r, cont_le_lem_6 d g e, cont_le_lem_6 d g' e']
      have matrix_linear_eq_lem_13958 : a = ι F / ι G := eq_div_of_mul_eq (core_arithmetic_ne_zero_lem_582 g) e
      have artin_galois_le_lem_2990 : b = ι F' / ι G' := eq_div_of_mul_eq (core_arithmetic_ne_zero_lem_582 g') e'
      rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      exact core_arithmetic_eq_lem_25060 (core_arithmetic_ne_zero_lem_582 g) (core_arithmetic_ne_zero_lem_582 g')

theorem core_arithmetic_eq_lem_5494 (d : Derivation ℂ (R D) (R D)) (F : R D) : convexMeasureDef_96 d (ι F) = ι (d F) := matrix_linear_eq_lem_8470 d F

theorem core_arithmetic_eq_lem_25050 {d1 d2 : Derivation ℂ (M D) (M D)} (h : ∀ F : R D, d1 (ι F) = d2 (ι F)) : d1 = d2 := by
  ext a
  obtain ⟨F, G, g, e⟩ := core_arithmetic_ne_zero_lem_260 a
  have e1 := congrArg d1 e; have e2 := congrArg d2 e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  exact core_arithmetic_eq_lem_5882 (core_arithmetic_ne_zero_lem_582 g) e1 e2 (h G) (h F)
end

section
variable (K : CoreArithmeticNs812 D)
def W (x : IsPolynomialRingsEqPred490 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Fin K.N → ℂ := K.A *ᵥ (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ x)
def IsMatrixLinearExistsPred212 (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : (Fin K.N → ℂ) → ℂ := fun u => f (K.pt u)
variable {K}
theorem core_arithmetic_mem_lem_566 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : K.cd y ∈ K.Ω := (K.bij.2 y hy).1
theorem diff_mem_lem_2 {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : IsMatrixLinearExistsPred212 K f (K.cd y) = f y :=
  congrArg f (K.bij.2 y hy).2.1
theorem diff_prop_lem_14 {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : f ∈ D.IsNormAbsExistsPred8) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    DifferentiableAt ℂ (IsMatrixLinearExistsPred212 K f) (K.cd y) :=
  ((polynomial_rings_iff_lem_422 K.toComplexAnalyticNs30).1 m.1 _ (core_arithmetic_mem_lem_566 hy)).differentiableAt (K.op.1.mem_nhds (core_arithmetic_mem_lem_566 hy))
theorem core_arithmetic_eq_lem_20444 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    IsMatrixLinearExistsPred212 K f =ᶠ[𝓝 (K.cd y)] IsMatrixLinearExistsPred212 K g :=
  Filter.mem_of_superset (K.op.1.mem_nhds (core_arithmetic_mem_lem_566 hy)) fun u hu => e _ (K.bij.1 u hu).1
theorem deriv_eq_of_diff_lem_42 {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : f ∈ D.IsNormAbsExistsPred8) (x : IsPolynomialRingsEqPred490 D.n ℂ) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    K.IsHasSumEqPred 0 x f y = fderiv ℂ (IsMatrixLinearExistsPred212 K f) (K.cd y) (W K x y) := by
  have hd := (diff_prop_lem_14 (K := K) m hy).hasFDerivAt
  have e : (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) = IsMatrixLinearExistsPred212 K f ∘ Prod.snd := by
    funext p; simp [IsMatrixLinearExistsPred212]
  show fderiv ℂ (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) (1, K.cd y) (K.V (0, x) (1, K.cd y)) = _
  rw [e, (HasFDerivAt.comp (1, K.cd y) hd hasFDerivAt_snd).fderiv]
  rfl

variable (K) in
def derivDef_48 (h : PolynomialRingsNs2228) (x : IsPolynomialRingsEqPred490 D.n ℂ) (F : R D) : R D :=
  mk (K.IsHasSumEqPred 0 x (lift F)) ((h.val_le_lem_110 D K).2.2.2.1 0 x _ (ideal_submodule_le_lem F))

theorem deriv_eq_lem_750 (h : PolynomialRingsNs2228) (x : IsPolynomialRingsEqPred490 D.n ℂ) (F : R D) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : f ∈ D.IsNormAbsExistsPred8)
    (e : ∀ p : D.X, f p.1 = F.1 p) (p : D.X) :
    (derivDef_48 K h x F).1 p = fderiv ℂ (IsMatrixLinearExistsPred212 K f) (K.cd p.1) (W K x p.1) := by
  show K.IsHasSumEqPred 0 x (lift F) p.1 = _
  rw [deriv_eq_of_diff_lem_42 (ideal_submodule_le_lem F) x p.2, (core_arithmetic_eq_lem_20444 (K := K) (fun y hy => (combinatorics_graph_iff_lem_4 F ⟨y, hy⟩).trans (e ⟨y, hy⟩).symm) p.2).fderiv_eq]

variable (K) in
def core_arithmetic_lt_lem_528 (h : PolynomialRingsNs2228) (x : IsPolynomialRingsEqPred490 D.n ℂ) : Derivation ℂ (R D) (R D) :=
  Derivation.mk'
    { toFun := derivDef_48 K h x
      map_add' := fun F G => matrix_linear_eq_lem_12806 fun p => by
        have m : lift F + lift G ∈ D.IsNormAbsExistsPred8 := (CoreArithmeticNs3660 D).add_mem (ideal_submodule_le_lem F) (ideal_submodule_le_lem G)
        rw [deriv_eq_lem_750 h x (F + G) m (fun q => show lift F q.1 + lift G q.1 = F.1 q + G.1 q by rw [combinatorics_graph_iff_lem_4, combinatorics_graph_iff_lem_4]) p]
        change _ = (derivDef_48 K h x F).1 p + (derivDef_48 K h x G).1 p
        rw [deriv_eq_lem_750 h x F (ideal_submodule_le_lem F) (combinatorics_graph_iff_lem_4 F) p, deriv_eq_lem_750 h x G (ideal_submodule_le_lem G) (combinatorics_graph_iff_lem_4 G) p]
        show fderiv ℂ (IsMatrixLinearExistsPred212 K (lift F) + IsMatrixLinearExistsPred212 K (lift G)) _ _ = _
        rw [((diff_prop_lem_14 (ideal_submodule_le_lem F) p.2).hasFDerivAt.add (diff_prop_lem_14 (ideal_submodule_le_lem G) p.2).hasFDerivAt).fderiv]; rfl
      map_smul' := fun c F => matrix_linear_eq_lem_12806 fun p => by
        have m : c • lift F ∈ D.IsNormAbsExistsPred8 := (CoreArithmeticNs3660 D).smul_mem (ideal_submodule_le_lem F) c
        rw [deriv_eq_lem_750 h x (c • F) m (fun q => show c • lift F q.1 = c • F.1 q by rw [combinatorics_graph_iff_lem_4]) p]
        change _ = c * (derivDef_48 K h x F).1 p
        rw [deriv_eq_lem_750 h x F (ideal_submodule_le_lem F) (combinatorics_graph_iff_lem_4 F) p]
        show fderiv ℂ (c • IsMatrixLinearExistsPred212 K (lift F)) _ _ = _
        rw [((diff_prop_lem_14 (ideal_submodule_le_lem F) p.2).hasFDerivAt.const_smul c).fderiv]; rfl }
    fun F G => matrix_linear_eq_lem_12806 fun p => by
      have m : lift F * lift G ∈ D.IsNormAbsExistsPred8 := (CoreArithmeticNs3660 D).mul_mem (ideal_submodule_le_lem F) (ideal_submodule_le_lem G)
      change (derivDef_48 K h x (F * G)).1 p = F.1 p * (derivDef_48 K h x G).1 p + G.1 p * (derivDef_48 K h x F).1 p
      rw [deriv_eq_lem_750 h x (F * G) m (fun q => show lift F q.1 * lift G q.1 = F.1 q * G.1 q by rw [combinatorics_graph_iff_lem_4, combinatorics_graph_iff_lem_4]) p,
        deriv_eq_lem_750 h x F (ideal_submodule_le_lem F) (combinatorics_graph_iff_lem_4 F) p, deriv_eq_lem_750 h x G (ideal_submodule_le_lem G) (combinatorics_graph_iff_lem_4 G) p]
      show fderiv ℂ (IsMatrixLinearExistsPred212 K (lift F) * IsMatrixLinearExistsPred212 K (lift G)) _ _ = _
      rw [((diff_prop_lem_14 (ideal_submodule_le_lem F) p.2).hasFDerivAt.mul (diff_prop_lem_14 (ideal_submodule_le_lem G) p.2).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, diff_mem_lem_2 p.2, combinatorics_graph_iff_lem_4]
end

section
variable [IsDomain (R D)] (K : CoreArithmeticNs812 D) (h : PolynomialRingsNs2228)
theorem deriv_eq_lem_114 (x : IsPolynomialRingsEqPred490 D.n ℂ) (F : R D) (p : D.X) :
    (core_arithmetic_lt_lem_528 K h x F).1 p = fderiv ℂ (IsMatrixLinearExistsPred212 K (lift F)) (K.cd p.1) (W K x p.1) := deriv_eq_lem_750 h x F (ideal_submodule_le_lem F) (combinatorics_graph_iff_lem_4 F) p
theorem core_arithmetic_eq_lem_20560 (x z : IsPolynomialRingsEqPred490 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : W K (x + z) y = W K x y + W K z y := by simp only [W, mulVec_add]
theorem core_arithmetic_eq_lem_10958 (c : ℂ) (x : IsPolynomialRingsEqPred490 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : W K (c • x) y = c • W K x y := by simp only [W, mulVec_smul]

def polynomialRingsDef_44 : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Derivation ℂ (M D) (M D) where
  toFun x := convexMeasureDef_96 (core_arithmetic_lt_lem_528 K h x)
  map_add' x z := core_arithmetic_eq_lem_25050 fun F => by
    rw [Derivation.add_apply, core_arithmetic_eq_lem_5494, core_arithmetic_eq_lem_5494, core_arithmetic_eq_lem_5494, ← map_add]
    congr 1
    exact matrix_linear_eq_lem_12806 fun p => by
      change (core_arithmetic_lt_lem_528 K h (x + z) F).1 p = (core_arithmetic_lt_lem_528 K h x F).1 p + (core_arithmetic_lt_lem_528 K h z F).1 p
      rw [deriv_eq_lem_114, deriv_eq_lem_114, deriv_eq_lem_114, core_arithmetic_eq_lem_20560, map_add]
  map_smul' c x := core_arithmetic_eq_lem_25050 fun F => by
    rw [Derivation.smul_apply, core_arithmetic_eq_lem_5494, core_arithmetic_eq_lem_5494, RingHom.id_apply, Algebra.smul_def (A := M D), ← matrix_linear_eq_lem_180]
    congr 1
    exact matrix_linear_eq_lem_12806 fun p => by
      change (core_arithmetic_lt_lem_528 K h (c • x) F).1 p = c * (core_arithmetic_lt_lem_528 K h x F).1 p
      rw [deriv_eq_lem_114, deriv_eq_lem_114, core_arithmetic_eq_lem_10958, map_smul, smul_eq_mul]
theorem core_arithmetic_mem_lem_954 (x : IsPolynomialRingsEqPred490 D.n ℂ) (F : R D) : polynomialRingsDef_44 K h x (ι F) = ι (core_arithmetic_lt_lem_528 K h x F) := core_arithmetic_eq_lem_5494 _ F

theorem core_arithmetic_mem_lem_526 (q : Fin K.N) : (fun y => K.cd y q) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 K.op.2.2.1
  refine ⟨⟨fun z => (K.A *ᵥ z) q, ?_, fun y hy => ?_⟩, C, 0, fun y hy => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin D.n → ℂ => ∑ j, K.A q j * z j) _
    fun_prop
  · show K.cd y q = (K.A *ᵥ D.co D.y₀ y) q
    rw [← (K.bij.2 y hy).2.2, mulVec_mulVec, K.matrixLinearDef_184.1, one_mulVec]
  · simpa using (norm_le_pi_norm (K.cd y) q).trans (hC _ (core_arithmetic_mem_lem_566 hy))
def coreArithmeticDef_2690 (q : Fin K.N) : R D := mk _ (core_arithmetic_mem_lem_526 K q)
end

section
variable [IsDomain (R D)] {K : CoreArithmeticNs812 D} (h : PolynomialRingsNs2228)
theorem core_arithmetic_ne_zero_lem_222 {L : Type} [Field L] {u g : L} (hg : g ≠ 0) : u / g ^ 2 * (g * g) = u := by
  rw [← sq]; exact div_mul_cancel₀ u (pow_ne_zero 2 hg)
theorem polynomial_rings_exists_of_mvpoly_poly_lem_62 {y : IsPolynomialRingsEqPred490 D.n ℝ} {hy : y ∈ D.X} {G : R D} (g : witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, hy⟩ G ≠ 0) : G ≠ 0 := by
  rintro rfl; exact g (map_zero _)

theorem core_arithmetic_exists_lem_944 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (q : Fin K.N) : ι (coreArithmeticDef_2690 K q) ∈ CoreArithmeticNs16 D y ∧ val y (ι (coreArithmeticDef_2690 K q)) = K.cd y q := by
  refine ⟨core_arithmetic_iff_lem_306 (core_arithmetic_eq_lem_24948 hy _), ?_⟩
  rw [matrix_linear_eq_lem_226 (core_arithmetic_eq_lem_24948 hy _), map_one, div_one]; rfl

theorem core_arithmetic_exists_lem_866 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (a : M D) : ∃ b ∈ CoreArithmeticNs16 D y, b ≠ 0 ∧ b * a ∈ CoreArithmeticNs16 D y := by
  obtain ⟨F, G, g, e⟩ := core_arithmetic_ne_zero_lem_260 a
  exact ⟨ι G, core_arithmetic_iff_lem_306 (core_arithmetic_eq_lem_24948 hy G), core_arithmetic_ne_zero_lem_582 g, by rw [mul_comm, e]; exact core_arithmetic_iff_lem_306 (core_arithmetic_eq_lem_24948 hy F)⟩

theorem core_arithmetic_eq_of_det_lem_16 {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) (n : val y a ≠ 0) : a⁻¹ ∈ CoreArithmeticNs16 D y := by
  rw [matrix_linear_eq_lem_226 r] at n
  have linear_recurrence_eq_lem_96 : witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨y, r.1⟩ F ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at n)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := r.2.2
    rw [zero_mul] at this
    exact polynomial_rings_exists_of_mvpoly_poly_lem_62 linear_recurrence_eq_lem_96 (inj_eq_lem_352 (this.symm.trans (map_zero _).symm))
  exact core_arithmetic_iff_lem_306 ⟨r.1, linear_recurrence_eq_lem_96, (congrArg (a⁻¹ * ·) r.2.2).symm.trans (inv_mul_cancel_left₀ a0 _)⟩

theorem core_arithmetic_prop_lem_3656 (x : IsPolynomialRingsEqPred490 D.n ℂ) {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) :
    CoreArithmeticNs42 y (polynomialRingsDef_44 K h x a) (core_arithmetic_lt_lem_528 K h x F * G - F * core_arithmetic_lt_lem_528 K h x G) (G * G) := by
  refine ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r.2.1, ?_⟩
  change ext (core_arithmetic_lt_lem_528 K h x) a * ι (G * G) = _
  rw [cont_le_lem_6 _ (polynomial_rings_exists_of_mvpoly_poly_lem_62 r.2.1) r.2.2, map_mul, map_sub, map_mul, map_mul]
  exact core_arithmetic_ne_zero_lem_222 (core_arithmetic_ne_zero_lem_582 (polynomial_rings_exists_of_mvpoly_poly_lem_62 r.2.1))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1266 (K : CoreArithmeticNs812 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ hx : x ∈ D.X, CoreArithmeticNs42 x a F G ∧ val x a = lift F x / lift G x := by
  have c := (cont_deriv_eq_lem_2 K.toComplexAnalyticNs30 (ideal_submodule_le_lem G).1 y r.1).eventually_ne (by rw [combinatorics_graph_iff_lem_4 G ⟨y, r.1⟩]; exact r.2.1)
  filter_upwards [c, self_mem_nhdsWithin] with x hx m
  have convexMeasureDef_866 : CoreArithmeticNs42 x a F G := ⟨m, by rw [core_arithmetic_eq_lem_11534, ← combinatorics_graph_iff_lem_4 G ⟨x, m⟩]; exact hx, r.2.2⟩
  exact ⟨m, convexMeasureDef_866, by rw [matrix_linear_eq_lem_226 convexMeasureDef_866, core_arithmetic_eq_lem_11534, core_arithmetic_eq_lem_11534, ← combinatorics_graph_iff_lem_4 F ⟨x, m⟩, ← combinatorics_graph_iff_lem_4 G ⟨x, m⟩]⟩

theorem core_arithmetic_eq_lem_406 (h : PolynomialRingsNs2228) (K : CoreArithmeticNs812 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) : IsMatrixLinearEventuallyPred26 D (val · a) y := by
  obtain ⟨φ, matrix_linear_eq_lem_6810, ev⟩ := artin_galois_prop_lem_1672 h (ideal_submodule_le_lem F) r.1
  obtain ⟨ψ, h_eq_hyp_7766, matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ := artin_galois_prop_lem_1672 h (ideal_submodule_le_lem G) r.1
  have matrixLinearDef_936 : ψ (D.co D.y₀ y) ≠ 0 := by
    rw [← matrix_linear_ne_zero_of_mvpoly_poly_lem_16.self_of_nhdsWithin r.1, combinatorics_graph_iff_lem_4 G ⟨y, r.1⟩]; exact r.2.1
  refine ⟨fun z => φ z / ψ z, matrix_linear_eq_lem_6810.div h_eq_hyp_7766 matrixLinearDef_936, ?_⟩
  filter_upwards [polynomial_rings_eq_of_mvpoly_poly_lem_1266 K r, ev, matrix_linear_ne_zero_of_mvpoly_poly_lem_16] with x ⟨_, _, e⟩ e1 e2
  rw [e, e1, e2]

theorem abs_eq_zero_lem (h : PolynomialRingsNs2228) (K : CoreArithmeticNs812 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G)
    (z : (val · a) =ᶠ[𝓝[D.X] y] 0) : a = 0 := by
  have e : lift F =ᶠ[𝓝[D.X] y] 0 := by
    filter_upwards [polynomial_rings_eq_of_mvpoly_poly_lem_1266 K r, z] with x ⟨m, convexMeasureDef_866, e⟩ e'
    have g := convexMeasureDef_866.2.1
    rw [core_arithmetic_eq_lem_11534, ← combinatorics_graph_iff_lem_4 G ⟨x, m⟩] at g
    rw [e'] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right g
  have artinGaloisDef_144 : F = 0 := matrix_linear_eq_lem_12806 fun p => (combinatorics_graph_iff_lem_4 F p).symm.trans (polynomial_rings_exists_lem_332 h (ideal_submodule_le_lem F) abs_mem_lem_8 r.1 e _ p.2)
  have := r.2.2
  rw [artinGaloisDef_144, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (core_arithmetic_ne_zero_lem_582 (polynomial_rings_exists_of_mvpoly_poly_lem_62 r.2.1))
end

section
variable [IsDomain (R D)]
theorem core_arithmetic_ne_zero_lem_812 (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (supp_coeff_eq_lem_2 : f ∈ D.IsNormAbsExistsPred8) (coreArithmeticDef_2634 : g ∈ D.IsNormAbsExistsPred8) :
    ∃ a : M D, ∀ y ∈ D.X, g y ≠ 0 → a ∈ CoreArithmeticNs16 D y ∧ val y a * g y = f y := by
  by_cases matrixLinearDef_936 : mk g coreArithmeticDef_2634 = 0
  · refine ⟨0, fun y hy n => absurd ?_ n⟩
    have := congrArg (fun F : R D => F.1 ⟨y, hy⟩) matrixLinearDef_936
    exact this
  · refine ⟨ι (mk f supp_coeff_eq_lem_2) / ι (mk g coreArithmeticDef_2634), fun y hy n => ?_⟩
    have r : CoreArithmeticNs42 y (ι (mk f supp_coeff_eq_lem_2) / ι (mk g coreArithmeticDef_2634)) (mk f supp_coeff_eq_lem_2) (mk g coreArithmeticDef_2634) := ⟨hy, n, div_mul_cancel₀ _ (core_arithmetic_ne_zero_lem_582 matrixLinearDef_936)⟩
    exact ⟨core_arithmetic_iff_lem_306 r, artin_galois_mem_lem_24 r⟩
end

section
variable {K : CoreArithmeticNs812 D}
theorem core_arithmetic_eq_lem_6670 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (supp_coeff_eq_lem_2 : f ∈ D.IsNormAbsExistsPred8) (coreArithmeticDef_2634 : g ∈ D.IsNormAbsExistsPred8) (e : ∀ x ∈ D.X, f x = g x)
    (x : IsPolynomialRingsEqPred490 D.n ℂ) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : K.IsHasSumEqPred 0 x f y = K.IsHasSumEqPred 0 x g y := by
  rw [deriv_eq_of_diff_lem_42 supp_coeff_eq_lem_2 x hy, deriv_eq_of_diff_lem_42 coreArithmeticDef_2634 x hy, (core_arithmetic_eq_lem_20444 e hy).fderiv_eq]

theorem core_arithmetic_eq_lem_5550 (h : PolynomialRingsNs2228) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : f ∈ D.IsNormAbsExistsPred8) (x z : IsPolynomialRingsEqPred490 D.n ℂ) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    K.IsHasSumEqPred 0 x (K.IsHasSumEqPred 0 z f) y - K.IsHasSumEqPred 0 z (K.IsHasSumEqPred 0 x f) y = -K.IsHasSumEqPred 0 (ad D.L ℂ x *ᵥ z) f y := by
  obtain ⟨-, hs⟩ := (h.val_le_lem_110 D K).2.2.2.2 y hy
  obtain ⟨matrix_linear_eq_lem_6810, ev⟩ := (hs 1).2 0 f
  have H := artin_galois_prop_lem_1672 h m hy
  have a := (matrix_linear_eq_lem_6810 one_ne_zero).1 H
  have e1 := ev H (0, z); have e2 := ev H (0, x)
  have matrix_linear_le_of_matrix_lem_2 := (h.val_le_lem_110 D K).2.2.1 (0, x) (0, z) (1, K.cd y) (K.hat 0 f) a
  dsimp only at e1 e2 matrix_linear_le_of_matrix_lem_2
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add] at e1 e2
  have linear_recurrence_eq_lem_486 : MatrixLinearNs826.val_iff_lem_160 K.V (0, x) (MatrixLinearNs826.val_iff_lem_160 K.V (0, z) (K.hat 0 f)) (1, K.cd y) =
      MatrixLinearNs826.val_iff_lem_160 K.V (0, x) (K.hat 0 (K.IsHasSumEqPred 0 z f)) (1, K.cd y) := by
    show fderiv ℂ (MatrixLinearNs826.val_iff_lem_160 K.V (0, z) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.IsHasSumEqPred 0 z f)) _ _
    rw [e1.fderiv_eq]
  have linear_recurrence_eq_lem_500 : MatrixLinearNs826.val_iff_lem_160 K.V (0, z) (MatrixLinearNs826.val_iff_lem_160 K.V (0, x) (K.hat 0 f)) (1, K.cd y) =
      MatrixLinearNs826.val_iff_lem_160 K.V (0, z) (K.hat 0 (K.IsHasSumEqPred 0 x f)) (1, K.cd y) := by
    show fderiv ℂ (MatrixLinearNs826.val_iff_lem_160 K.V (0, x) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.IsHasSumEqPred 0 x f)) _ _
    rw [e2.fderiv_eq]
  rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500] at matrix_linear_le_of_matrix_lem_2
  exact matrix_linear_le_of_matrix_lem_2

variable [IsDomain (R D)]
theorem core_arithmetic_eq_lem_23634 (h : PolynomialRingsNs2228) (x z : IsPolynomialRingsEqPred490 D.n ℂ) (F : R D) :
    core_arithmetic_lt_lem_528 K h x (core_arithmetic_lt_lem_528 K h z F) - core_arithmetic_lt_lem_528 K h z (core_arithmetic_lt_lem_528 K h x F) = -core_arithmetic_lt_lem_528 K h (ad D.L ℂ x *ᵥ z) F := matrix_linear_eq_lem_12806 fun p => by
  have witt_subspace_eq_lem_2366 : K.IsHasSumEqPred 0 z (lift F) ∈ D.IsNormAbsExistsPred8 := (h.val_le_lem_110 D K).2.2.2.1 0 z _ (ideal_submodule_le_lem F)
  have IsMatrixLinearLePred76 : K.IsHasSumEqPred 0 x (lift F) ∈ D.IsNormAbsExistsPred8 := (h.val_le_lem_110 D K).2.2.2.1 0 x _ (ideal_submodule_le_lem F)
  change K.IsHasSumEqPred 0 x (lift (core_arithmetic_lt_lem_528 K h z F)) p.1 - K.IsHasSumEqPred 0 z (lift (core_arithmetic_lt_lem_528 K h x F)) p.1 = -K.IsHasSumEqPred 0 (ad D.L ℂ x *ᵥ z) (lift F) p.1
  rw [core_arithmetic_eq_lem_6670 (ideal_submodule_le_lem _) witt_subspace_eq_lem_2366 (fun q hq => combinatorics_graph_iff_lem_4 (core_arithmetic_lt_lem_528 K h z F) ⟨q, hq⟩) x p.2,
    core_arithmetic_eq_lem_6670 (ideal_submodule_le_lem _) IsMatrixLinearLePred76 (fun q hq => combinatorics_graph_iff_lem_4 (core_arithmetic_lt_lem_528 K h x F) ⟨q, hq⟩) z p.2]
  exact core_arithmetic_eq_lem_5550 h (ideal_submodule_le_lem F) x z p.2

theorem core_arithmetic_eq_lem_3546 (h : PolynomialRingsNs2228) (x z : IsPolynomialRingsEqPred490 D.n ℂ) (a : M D) :
    polynomialRingsDef_44 K h x (polynomialRingsDef_44 K h z a) - polynomialRingsDef_44 K h z (polynomialRingsDef_44 K h x a) = -polynomialRingsDef_44 K h (ad D.L ℂ x *ᵥ z) a := by
  have : ⁅polynomialRingsDef_44 K h x, polynomialRingsDef_44 K h z⁆ = -polynomialRingsDef_44 K h (ad D.L ℂ x *ᵥ z) := core_arithmetic_eq_lem_25050 fun F => by
    rw [Derivation.commutator_apply, core_arithmetic_mem_lem_954, core_arithmetic_mem_lem_954, core_arithmetic_mem_lem_954, core_arithmetic_mem_lem_954, Derivation.neg_apply, core_arithmetic_mem_lem_954, ← map_sub, ← map_neg, core_arithmetic_eq_lem_23634]
  have := congrArg (· a) this
  simpa only [Derivation.commutator_apply, Derivation.neg_apply] using this
end
end CoreArithmeticNs830
end PureShimura.MatrixLinearNs2048
