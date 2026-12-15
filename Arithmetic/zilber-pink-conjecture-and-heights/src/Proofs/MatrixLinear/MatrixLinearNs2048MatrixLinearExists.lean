import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearNs186
import Proofs.MatrixLinear.PCoreArithmeticEq
import Proofs.LinearRecurrence.MatrixLinearNs2048LinearRecurrenceIff
import Proofs.CoreArithmetic.ArtinGaloisNs2390Sum
import Proofs.CoreArithmetic.CoreArithmeticNs3976ArtinGaloisMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open Matrix Filter Topology
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is AlgebraicNumbers)

theorem matrix_linear_exists_lem_430 {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {C : D.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} (h : Is o 1 C 3 m) :
    ∀ γ ∈ m.Γ, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, o.mat γ = submoduleDef_162 β := by
  intro γ hγ
  obtain ⟨β, hβ, e⟩ := (h.core_arithmetic_eq_of_matrix_lem_476 γ).1 hγ
  exact ⟨β, hβ, by rw [one_mul, mul_one] at e; rw [e]; rfl⟩

section
variable {D : PolynomialRingsNs280} {K : MatrixLinearNs826.CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K)
def MatrixLinearNs2722 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
variable {μ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem MatrixLinearNs2722.add (h : MatrixLinearNs2722 μ y a z) (h' : MatrixLinearNs2722 μ y a' z') : MatrixLinearNs2722 μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem MatrixLinearNs2722.mul (h : MatrixLinearNs2722 μ y a z) (h' : MatrixLinearNs2722 μ y a' z') : MatrixLinearNs2722 μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem MatrixLinearNs2722.const (z : ℂ) : MatrixLinearNs2722 μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem MatrixLinearNs2722.mvpoly_poly_eq_lem_20 : MatrixLinearNs2722 μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ MatrixLinearNs2722.const hy 0
theorem MatrixLinearNs2722.mvpoly_poly_eq_lem : MatrixLinearNs2722 μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ MatrixLinearNs2722.const hy 1
theorem MatrixLinearNs2722.smul (s : ℂ) (h : MatrixLinearNs2722 μ y a z) : MatrixLinearNs2722 μ y (s • a) (s * z) :=
  Algebra.smul_def s a ▸ (MatrixLinearNs2722.const hy s).mul hy h
theorem MatrixLinearNs2722.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs2722 μ y a z) : MatrixLinearNs2722 μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem MatrixLinearNs2722.matrix_linear_ne_zero_of_matrix_lem_2 (h : MatrixLinearNs2722 μ y a z) (hz : z ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hz (h.2.symm.trans (MatrixLinearNs2722.mvpoly_poly_eq_lem_20 hy).2)
theorem MatrixLinearNs2722.core_arithmetic_eq_lem_90 (h : MatrixLinearNs2722 μ y a z) (hz : z ≠ 0) : MatrixLinearNs2722 μ y a⁻¹ z⁻¹ := by
  have m : a⁻¹ ∈ μ.O y := ((μ.hom y hy).2.2.2 a h.1).1 (h.2.symm ▸ hz)
  have p := h.mul hy (⟨m, rfl⟩ : MatrixLinearNs2722 μ y a⁻¹ (μ.val y a⁻¹))
  rw [mul_inv_cancel₀ (h.matrix_linear_ne_zero_of_matrix_lem_2 hy hz)] at p
  refine ⟨m, ?_⟩
  have q : z * μ.val y a⁻¹ = 1 := p.2.symm.trans (MatrixLinearNs2722.mvpoly_poly_eq_lem hy).2
  exact eq_inv_of_mul_eq_one_right q
theorem MatrixLinearNs2722.core_arithmetic_prop_lem_8 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, MatrixLinearNs2722 μ y (a i) (z i)) (s : Finset ι) :
    MatrixLinearNs2722 μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using MatrixLinearNs2722.mvpoly_poly_eq_lem_20 hy
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add hy ih
theorem matrix_linear_eventually_lem_92 (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, MatrixLinearNs2722 μ x a z ∧ MatrixLinearNs2722 μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, MatrixLinearNs2722 μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.mvpoly_poly_eq_lem_14 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
end

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D)
def matrixLinearDef_550 (F : T.R) : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := fun y => T.ev (o.sec y) F
theorem matrix_linear_eq_lem_898 (F G : T.R) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_550 o (F * G) y = matrixLinearDef_550 o F y * matrixLinearDef_550 o G y := map_mul _ _ _
theorem matrix_linear_eq_lem_4804 (F G : T.R) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_550 o (F + G) y = matrixLinearDef_550 o F y + matrixLinearDef_550 o G y := map_add _ _ _
theorem matrix_linear_mem_lem_1494 (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_550 o 1 y = 1 := map_one _
theorem matrix_linear_mem_lem_2644 {j : ℕ} {F : T.R} (hF : T.PolynomialRingsNs64 j F) : matrixLinearDef_550 o F ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨A, hA, hf⟩ := T.val_lt_lem_294 F
  obtain ⟨M, hM, hM'⟩ := (o.op A).1 hA
  exact ((o.polynomial_rings_iff_lem_218 M j (matrixLinearDef_550 o F) hM).2 ⟨1, fun _ => 1, fun _ => F,
    fun _ => ⟨hF, fun a γ hγ e => hf a (hM' a γ hγ e)⟩, fun y _ => by simp [matrixLinearDef_550]⟩).1
theorem matrix_linear_exists_lem_1194 (x : T.X) : o.pr x ∈ D.X := by rw [← o.im.1]; exact Set.mem_range_self x
theorem matrix_linear_exists_lem_1510 (x : T.X) : ∃ s : ℂˣ, o.sec (o.pr x) = s • x :=
  (o.im.2 x (o.sec (o.pr x))).1 (o.sc _ (matrix_linear_exists_lem_1194 o x)).1.symm
theorem matrix_linear_eq_lem_10234 (x : T.X) : ∃ s : ℂˣ, ∀ {j'} {F' : T.R}, T.PolynomialRingsNs64 j' F' →
    matrixLinearDef_550 o F' (o.pr x) = s.1 ^ j' * T.ev x F' := by
  obtain ⟨s, e⟩ := matrix_linear_exists_lem_1510 o x
  exact ⟨s, fun {j'} {F'} h => by rw [matrixLinearDef_550, e]; exact h s x⟩
theorem matrix_linear_eq_lem_7712 : T.PolynomialRingsNs64 0 (1 : T.R) := fun s x => by simp
theorem matrix_linear_eq_lem_2264 (j : ℕ) : T.PolynomialRingsNs64 j (0 : T.R) := fun s x => by simp
theorem matrix_linear_eq_lem_8798 {j j' : ℕ} {F G : T.R} (hF : T.PolynomialRingsNs64 j F) (hG : T.PolynomialRingsNs64 j' G) : T.PolynomialRingsNs64 (j + j') (F * G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_mul, map_mul, a, b, pow_add]; ring
theorem matrix_linear_eq_lem_8092 {j : ℕ} {F G : T.R} (hF : T.PolynomialRingsNs64 j F) (hG : T.PolynomialRingsNs64 j G) : T.PolynomialRingsNs64 j (F + G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_add, map_add, a, b]; ring
theorem matrix_linear_exists_lem_166 {F : T.R} (h : F ≠ 0) : ∃ x, T.ev x F ≠ 0 := by
  by_contra hc
  push Not at hc
  have li := T.ind {F} ((linearIndepOn_singleton_iff AlgebraicNumbers).2 h)
  exact (linearIndepOn_singleton_iff ℂ).1 li (funext hc)
end

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) {K : MatrixLinearNs826.CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K)
def IsMatrixLinearEventuallyPred8 (f g : T.R) (b : μ.M) : Prop := ∀ y ∈ D.X, matrixLinearDef_550 o g y ≠ 0 → MatrixLinearNs2722 μ y b (matrixLinearDef_550 o f y / matrixLinearDef_550 o g y)
variable {o μ}
theorem matrix_linear_eventually_lem_178 (μ : MatrixLinearNs186 K) {j : ℕ} {G : T.R} (hG : T.PolynomialRingsNs64 j G) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (h : matrixLinearDef_550 o G y ≠ 0) :
    ∀ᶠ x in 𝓝[D.X] y, matrixLinearDef_550 o G x ≠ 0 := by
  obtain ⟨c, hc⟩ := μ.mvpoly_poly_ne_zero_lem_320 _ (matrix_linear_mem_lem_2644 o hG) _ (matrix_linear_mem_lem_2644 o matrix_linear_eq_lem_7712)
  have ev : ∀ x ∈ D.X, MatrixLinearNs2722 μ x c (matrixLinearDef_550 o G x) := fun x hx => by
    have := hc x hx (by rw [matrix_linear_mem_lem_1494]; exact one_ne_zero)
    exact ⟨this.1, by simpa [matrix_linear_mem_lem_1494] using this.2⟩
  have m := (ev y hy).core_arithmetic_eq_lem_90 hy h
  filter_upwards [((μ.hom y hy).2.2.2 _ m.1).2.2.1, self_mem_nhdsWithin] with x hx hX
  intro z
  have p := (ev x hX).mul hX (⟨hx, rfl⟩ : MatrixLinearNs2722 μ x c⁻¹ (μ.val x c⁻¹))
  rw [z, zero_mul, mul_inv_cancel₀ ((ev y hy).matrix_linear_ne_zero_of_matrix_lem_2 hy h)] at p
  exact one_ne_zero (p.2.symm.trans (MatrixLinearNs2722.mvpoly_poly_eq_lem hX).2).symm
theorem matrix_linear_exists_lem_940 {j : ℕ} {G : T.R} (hG : T.PolynomialRingsNs64 j G) (h : G ≠ 0) : ∃ y ∈ D.X, matrixLinearDef_550 o G y ≠ 0 := by
  obtain ⟨x, hx⟩ := matrix_linear_exists_lem_166 h
  obtain ⟨s, hs⟩ := matrix_linear_eq_lem_10234 o x
  exact ⟨o.pr x, matrix_linear_exists_lem_1194 o x, by rw [hs hG]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx⟩
theorem matrix_linear_eq_lem_12820 {j j' : ℕ} {f g f' g' : T.R} (hg : T.PolynomialRingsNs64 j g) (hg' : T.PolynomialRingsNs64 j' g') (matrixLinearDef_936 : g * g' ≠ 0)
    (e : f * g' = f' * g) {b b' : μ.M} (hb : IsMatrixLinearEventuallyPred8 o μ f g b) (hb' : IsMatrixLinearEventuallyPred8 o μ f' g' b') : b = b' := by
  obtain ⟨y, hy, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_940 (matrix_linear_eq_lem_8798 hg hg') matrixLinearDef_936
  refine matrix_linear_eventually_lem_92 hy ?_
  filter_upwards [matrix_linear_eventually_lem_178 μ (matrix_linear_eq_lem_8798 hg hg') hy coeff_ne_zero_of_val_lem, self_mem_nhdsWithin] with x hx hX
  rw [matrix_linear_eq_lem_898] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  refine ⟨_, hb x hX h1, ?_⟩
  have := hb' x hX h2
  have v : matrixLinearDef_550 o f' x / matrixLinearDef_550 o g' x = matrixLinearDef_550 o f x / matrixLinearDef_550 o g x := by
    rw [div_eq_div_iff h2 h1, ← matrix_linear_eq_lem_898, ← matrix_linear_eq_lem_898, e]
  rwa [v] at this
theorem matrix_linear_exists_lem_48 {j j' : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 j f) (hg : T.PolynomialRingsNs64 j' g) : ∃ b, IsMatrixLinearEventuallyPred8 o μ f g b := by
  obtain ⟨b, hb⟩ := μ.mvpoly_poly_ne_zero_lem_320 _ (matrix_linear_mem_lem_2644 o hf) _ (matrix_linear_mem_lem_2644 o hg)
  exact ⟨b, fun y hy h => ⟨(hb y hy h).1, eq_div_of_mul_eq h (hb y hy h).2⟩⟩
end

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) {K : MatrixLinearNs826.CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K)
def IsMatrixLinearNeZeroPred22 (a : T.F) (j : ℕ) (f g : T.R) : Prop := T.PolynomialRingsNs64 j f ∧ T.PolynomialRingsNs64 j g ∧ g ≠ 0 ∧ T.φ a = T.ι f / T.ι g
theorem matrix_linear_exists_lem_562 {g : T.R} (h : g ≠ 0) : T.ι g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h
theorem matrix_linear_exists_lem_698 (a : T.F) : ∃ j f g, IsMatrixLinearNeZeroPred22 a j f g := by
  obtain ⟨j, f, g, hf, hg, e⟩ := (T.matrix_linear_iff_lem_150 _).1 (RingHom.mem_range_self _ a)
  by_cases matrixLinearDef_936 : g = 0
  · refine ⟨0, 0, 1, matrix_linear_eq_lem_2264 0, matrix_linear_eq_lem_7712, one_ne_zero, ?_⟩
    rw [e, matrixLinearDef_936]; simp
  · exact ⟨j, f, g, hf, hg, matrixLinearDef_936, e⟩
theorem matrix_linear_eq_lem_2716 {a : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : IsMatrixLinearNeZeroPred22 a j f g) (r' : IsMatrixLinearNeZeroPred22 a j' f' g') :
    f * g' = f' * g := by
  have := r.2.2.2.symm.trans r'.2.2.2
  rw [div_eq_div_iff (matrix_linear_exists_lem_562 r.2.2.1) (matrix_linear_exists_lem_562 r'.2.2.1), ← map_mul, ← map_mul] at this
  exact IsFractionRing.injective T.R T.Ω this
theorem matrix_linear_eq_lem_1658 : IsMatrixLinearNeZeroPred22 (1 : T.F) 0 1 1 := ⟨matrix_linear_eq_lem_7712, matrix_linear_eq_lem_7712, one_ne_zero, by simp⟩
theorem matrix_linear_eq_lem_7924 : IsMatrixLinearNeZeroPred22 (0 : T.F) 0 0 1 := ⟨matrix_linear_eq_lem_2264 0, matrix_linear_eq_lem_7712, one_ne_zero, by simp⟩
theorem matrix_linear_prop_lem_1396 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : IsMatrixLinearNeZeroPred22 a j f g) (r' : IsMatrixLinearNeZeroPred22 a' j' f' g') :
    IsMatrixLinearNeZeroPred22 (a * a') (j + j') (f * f') (g * g') :=
  ⟨matrix_linear_eq_lem_8798 r.1 r'.1, matrix_linear_eq_lem_8798 r.2.1 r'.2.1, mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_mul, r.2.2.2, r'.2.2.2, map_mul, map_mul, div_mul_div_comm]⟩
theorem matrix_linear_prop_lem_904 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : IsMatrixLinearNeZeroPred22 a j f g) (r' : IsMatrixLinearNeZeroPred22 a' j' f' g') :
    IsMatrixLinearNeZeroPred22 (a + a') (j + j') (f * g' + f' * g) (g * g') :=
  ⟨matrix_linear_eq_lem_8092 (matrix_linear_eq_lem_8798 r.1 r'.2.1) (add_comm j' j ▸ matrix_linear_eq_lem_8798 r'.1 r.2.1), matrix_linear_eq_lem_8798 r.2.1 r'.2.1,
    mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_add, r.2.2.2, r'.2.2.2, div_add_div _ _ (matrix_linear_exists_lem_562 r.2.2.1) (matrix_linear_exists_lem_562 r'.2.2.1), map_add, map_mul, map_mul,
      map_mul]; ring⟩
variable {o μ}
theorem matrix_linear_prop_lem_2392 {f g f' g' : T.R} {b b' : μ.M} (hb : IsMatrixLinearEventuallyPred8 o μ f g b) (hb' : IsMatrixLinearEventuallyPred8 o μ f' g' b') :
    IsMatrixLinearEventuallyPred8 o μ (f * f') (g * g') (b * b') := fun y hy h => by
  rw [matrix_linear_eq_lem_898] at h
  have := (hb y hy (left_ne_zero_of_mul h)).mul hy (hb' y hy (right_ne_zero_of_mul h))
  rwa [div_mul_div_comm, ← matrix_linear_eq_lem_898, ← matrix_linear_eq_lem_898] at this
theorem matrix_linear_prop_lem_1080 {f g f' g' : T.R} {b b' : μ.M} (hb : IsMatrixLinearEventuallyPred8 o μ f g b) (hb' : IsMatrixLinearEventuallyPred8 o μ f' g' b') :
    IsMatrixLinearEventuallyPred8 o μ (f * g' + f' * g) (g * g') (b + b') := fun y hy h => by
  rw [matrix_linear_eq_lem_898] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have := (hb y hy h1).add hy (hb' y hy h2)
  rw [div_add_div _ _ h1 h2] at this
  rw [matrix_linear_eq_lem_4804, matrix_linear_eq_lem_898, matrix_linear_eq_lem_898, matrix_linear_eq_lem_898]
  convert this using 2 <;> ring
theorem matrix_linear_eq_lem_12030 : IsMatrixLinearEventuallyPred8 o μ 1 1 1 := fun y hy _ => by rw [matrix_linear_mem_lem_1494, div_one]; exact MatrixLinearNs2722.mvpoly_poly_eq_lem hy
theorem matrix_linear_exists_lem_78 : IsMatrixLinearEventuallyPred8 o μ 0 1 0 := fun y hy _ => by
  rw [matrix_linear_mem_lem_1494, div_one, show matrixLinearDef_550 o 0 y = 0 from map_zero _]; exact MatrixLinearNs2722.mvpoly_poly_eq_lem_20 hy
variable (o μ)
theorem matrix_linear_eq_lem_6700 (a : T.F) : ∃ b : μ.M, ∀ j f g, IsMatrixLinearNeZeroPred22 a j f g → IsMatrixLinearEventuallyPred8 o μ f g b := by
  obtain ⟨j, f, g, r⟩ := matrix_linear_exists_lem_698 a
  obtain ⟨b, hb⟩ := matrix_linear_exists_lem_48 (o := o) (μ := μ) r.1 r.2.1
  refine ⟨b, fun j' f' g' r' => ?_⟩
  obtain ⟨b', hb'⟩ := matrix_linear_exists_lem_48 (o := o) (μ := μ) r'.1 r'.2.1
  rwa [matrix_linear_eq_lem_12820 r.2.1 r'.2.1 (mul_ne_zero r.2.2.1 r'.2.2.1) (matrix_linear_eq_lem_2716 r r') hb hb']
def matrixLinearDef_1604 (a : T.F) : μ.M := (matrix_linear_eq_lem_6700 o μ a).choose
theorem matrix_linear_eq_lem_1440 (a : T.F) {j : ℕ} {f g : T.R} (r : IsMatrixLinearNeZeroPred22 a j f g) : IsMatrixLinearEventuallyPred8 o μ f g (matrixLinearDef_1604 o μ a) :=
  (matrix_linear_eq_lem_6700 o μ a).choose_spec j f g r
def matrixLinearDef_1346 : T.F →+* μ.M where
  toFun := matrixLinearDef_1604 o μ
  map_one' := matrix_linear_eq_lem_12820 matrix_linear_eq_lem_7712 matrix_linear_eq_lem_7712 (by simp) rfl (matrix_linear_eq_lem_1440 o μ 1 matrix_linear_eq_lem_1658) matrix_linear_eq_lem_12030
  map_zero' := matrix_linear_eq_lem_12820 matrix_linear_eq_lem_7712 matrix_linear_eq_lem_7712 (by simp) rfl (matrix_linear_eq_lem_1440 o μ 0 matrix_linear_eq_lem_7924) matrix_linear_exists_lem_78
  map_mul' a a' := by
    obtain ⟨j, f, g, r⟩ := matrix_linear_exists_lem_698 a
    obtain ⟨j', f', g', r'⟩ := matrix_linear_exists_lem_698 a'
    have r2 := matrix_linear_prop_lem_1396 r r'
    exact matrix_linear_eq_lem_12820 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (matrix_linear_eq_lem_1440 o μ _ r2)
      (matrix_linear_prop_lem_2392 (matrix_linear_eq_lem_1440 o μ a r) (matrix_linear_eq_lem_1440 o μ a' r'))
  map_add' a a' := by
    obtain ⟨j, f, g, r⟩ := matrix_linear_exists_lem_698 a
    obtain ⟨j', f', g', r'⟩ := matrix_linear_exists_lem_698 a'
    have r2 := matrix_linear_prop_lem_904 r r'
    exact matrix_linear_eq_lem_12820 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (matrix_linear_eq_lem_1440 o μ _ r2)
      (matrix_linear_prop_lem_1080 (matrix_linear_eq_lem_1440 o μ a r) (matrix_linear_eq_lem_1440 o μ a' r'))
theorem matrix_linear_eq_lem_12354 (a : T.F) {j : ℕ} {f g : T.R} (r : IsMatrixLinearNeZeroPred22 a j f g) : IsMatrixLinearEventuallyPred8 o μ f g (matrixLinearDef_1346 o μ a) :=
  matrix_linear_eq_lem_1440 o μ a r
theorem matrix_linear_eq_lem_1670 {x : T.X} {a : T.F} {z : ℂ} (h : Val ⊥ x a z) : MatrixLinearNs2722 μ (o.pr x) (matrixLinearDef_1346 o μ a) z := by
  obtain ⟨j, f, -, g, -, hf, hg, hx, e1, e2⟩ := h
  have matrixLinearDef_936 : g ≠ 0 := fun h => hx (by rw [h, map_zero])
  have r : IsMatrixLinearNeZeroPred22 a j f g := ⟨hf, hg, matrixLinearDef_936, eq_div_of_mul_eq (matrix_linear_exists_lem_562 matrixLinearDef_936) e1⟩
  obtain ⟨s, hs⟩ := matrix_linear_eq_lem_10234 o x
  have hgy : matrixLinearDef_550 o g (o.pr x) ≠ 0 := by rw [hs hg]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx
  have := matrix_linear_eq_lem_12354 o μ a r _ (matrix_linear_exists_lem_1194 o x) hgy
  rw [hs hf, hs hg, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)] at this
  rwa [← eq_div_of_mul_eq hx e2] at this
end

section
variable {T : CombinatoricsGraphNs618}
theorem sum_prod_mem_lem_196 {ι : Type} (s : Finset ι) {j : ι → ℕ} {g : ι → T.R} (h : ∀ i, T.PolynomialRingsNs64 (j i) (g i)) :
    T.PolynomialRingsNs64 (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using matrix_linear_eq_lem_7712
  | cons i s m ih => rw [Finset.sum_cons, Finset.prod_cons]; exact matrix_linear_eq_lem_8798 (h i) ih
theorem matrix_linear_eq_zero_of_lin_indep_sum_lem_14 {ι : Type} [Fintype ι] (z : ι → ℂ) (li : LinearIndependent AlgebraicNumbers z) (F : ι → T.R)
    (h : ∀ x, ∑ i, z i * T.ev x (F i) = 0) : ∀ i, F i = 0 := by
  classical
  set V := Submodule.span AlgebraicNumbers (Set.range F)
  haveI : FiniteDimensional AlgebraicNumbers V := FiniteDimensional.span_of_finite AlgebraicNumbers (Set.finite_range F)
  let b := Module.finBasis AlgebraicNumbers V
  let e : Fin (Module.finrank AlgebraicNumbers V) → T.R := fun k => (b k : T.R)
  have h_inj_hyp_170 : Function.Injective e := Subtype.val_injective.comp b.injective
  have h_lin_indep_hyp_142 : LinearIndependent AlgebraicNumbers e := b.linearIndependent.map' V.subtype V.ker_subtype
  have h_lin_indep_hyp_128 : LinearIndependent ℂ ((fun (f : T.R) (x : T.X) => T.ev x f) ∘ e) :=
    (linearIndepOn_range_iff h_inj_hyp_170 (fun (f : T.R) (x : T.X) => T.ev x f)).1
      (T.ind (Set.range e) ((linearIndepOn_id_range_iff h_inj_hyp_170).2 h_lin_indep_hyp_142))
  have mF : ∀ i, F i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hc : ∀ i, F i = ∑ k, (b.repr ⟨F i, mF i⟩ k) • e k := fun i => by
    have := congrArg Subtype.val (b.sum_repr ⟨F i, mF i⟩)
    rw [Submodule.coe_sum] at this
    simpa [e] using this.symm
  have key : ∀ k, ∑ i, b.repr ⟨F i, mF i⟩ k • z i = 0 := by
    refine Fintype.linearIndependent_iff.1 h_lin_indep_hyp_128 (fun k => ∑ i, b.repr ⟨F i, mF i⟩ k • z i) (funext fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    rw [← h x]
    conv_rhs => enter [2, i]; rw [hc i, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  intro i
  rw [hc i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.linearIndependent_iff.1 li _ (key k) i, zero_smul]
end

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) {K : MatrixLinearNs826.CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K)
theorem matrix_linear_eq_zero_of_lin_indep_sum_lem_10 (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F) (li : LinearIndependent AlgebraicNumbers z)
    (h0 : ∑ i, z i • matrixLinearDef_1346 o μ (a i) = 0) : a = 0 := by
  classical
  choose j f g r using fun i => matrix_linear_exists_lem_698 (a i)
  set G := ∏ i, g i with h_step_hyp_17858
  set F := fun i => f i * ∏ k ∈ Finset.univ.erase i, g k with h_step_hyp_33128
  have P0 : ∀ i, ∏ k ∈ Finset.univ.erase i, g k ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hG : T.PolynomialRingsNs64 (∑ k, j k) G := sum_prod_mem_lem_196 _ fun k => (r k).2.1
  have MatrixLinearNs1222 : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have prod_eq_of_mvpoly_poly_lem_28 : ∀ i, IsMatrixLinearNeZeroPred22 (a i) (∑ k, j k) (F i) G := fun i =>
    ⟨(Finset.add_sum_erase _ j (Finset.mem_univ i)) ▸ matrix_linear_eq_lem_8798 (r i).1 (sum_prod_mem_lem_196 _ fun k => (r k).2.1), hG, MatrixLinearNs1222, by
      rw [h_step_hyp_17858, ← Finset.mul_prod_erase _ g (Finset.mem_univ i), map_mul, map_mul,
        mul_div_mul_right _ _ (matrix_linear_exists_lem_562 (P0 i)), (r i).2.2.2]⟩
  choose e he using fun i => matrix_linear_exists_lem_48 (o := o) (μ := μ) (prod_eq_of_mvpoly_poly_lem_28 i).1 matrix_linear_eq_lem_7712
  have hE : ∀ y ∈ D.X, MatrixLinearNs2722 μ y (∑ i, z i • e i) (∑ i, z i * matrixLinearDef_550 o (F i) y) := fun y hy => by
    have := MatrixLinearNs2722.core_arithmetic_prop_lem_8 hy (fun i => (he i y hy (by rw [matrix_linear_mem_lem_1494]; exact one_ne_zero)).smul hy (z i)) Finset.univ
    simpa [matrix_linear_mem_lem_1494] using this
  obtain ⟨sumDef_200, hy0, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_940 hG MatrixLinearNs1222
  have PolynomialRingsNs1206 : ∑ i, z i • e i = 0 := by
    refine ((μ.hom sumDef_200 hy0).2.2.2 _ (hE sumDef_200 hy0).1).2.2.2.2.1 ?_
    filter_upwards [matrix_linear_eventually_lem_178 μ hG hy0 coeff_ne_zero_of_val_lem, self_mem_nhdsWithin] with y hy hY
    show μ.val y _ = 0
    rw [(hE y hY).2]
    have q := MatrixLinearNs2722.core_arithmetic_prop_lem_8 hY (fun i => (matrix_linear_eq_lem_12354 o μ (a i) (prod_eq_of_mvpoly_poly_lem_28 i) y hY hy).smul hY (z i)) Finset.univ
    rw [h0] at q
    have q0 : ∑ i, z i * (matrixLinearDef_550 o (F i) y / matrixLinearDef_550 o G y) = 0 := q.2.symm.trans (MatrixLinearNs2722.mvpoly_poly_eq_lem_20 hY).2
    have : ∑ i, z i * matrixLinearDef_550 o (F i) y = matrixLinearDef_550 o G y * ∑ i, z i * (matrixLinearDef_550 o (F i) y / matrixLinearDef_550 o G y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, q0, mul_zero]
  have core_arithmetic_eq_lem_7230 : ∀ x : T.X, ∑ i, z i * T.ev x (F i) = 0 := fun x => by
    obtain ⟨s, hs⟩ := matrix_linear_eq_lem_10234 o x
    have hX := matrix_linear_exists_lem_1194 o x
    have v := (MatrixLinearNs2722.mvpoly_poly_eq_lem_20 hX).2.symm.trans ((PolynomialRingsNs1206 ▸ hE _ hX).2)
    have e1 : ∑ i, z i * matrixLinearDef_550 o (F i) (o.pr x) = s.1 ^ (∑ k, j k) * ∑ i, z i * T.ev x (F i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs (prod_eq_of_mvpoly_poly_lem_28 i).1]; ring
    rw [e1] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ s.ne_zero)
  have artinGaloisDef_144 := matrix_linear_eq_zero_of_lin_indep_sum_lem_14 z li F core_arithmetic_eq_lem_7230
  funext i
  have linear_recurrence_eq_lem_96 : f i = 0 := (mul_eq_zero.1 (artinGaloisDef_144 i)).resolve_right (P0 i)
  have := (r i).2.2.2
  rw [linear_recurrence_eq_lem_96, map_zero, zero_div] at this
  exact T.φ.injective (this.trans (map_zero _).symm)
end

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) {K : MatrixLinearNs826.CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K)
theorem matrix_linear_eq_lem_5740 (g : T.G) : D.MatrixLinearNs62 D (o.mat g) := by
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat g)).1 (Set.mem_range_self g)
  obtain ⟨-, hom, β, -, e1, -, -⟩ := hd
  have u : IsUnit (o.mat g) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse e1)
  exact ⟨by simpa using Matrix.rank_of_isUnit _ u, rfl, hom⟩
theorem matrix_linear_prop_lem_466 (g : T.G) {π' : μ.M ≃ₐ[ℂ] μ.M} (hp : μ.MatrixLinearNs760 (o.mat g) π') {j : ℕ} {f G : T.R} (hf : T.PolynomialRingsNs64 j f)
    (hG : T.PolynomialRingsNs64 j G) {b : μ.M} (hb : IsMatrixLinearEventuallyPred8 o μ f G b) : IsMatrixLinearEventuallyPred8 o μ (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) (π' b) := by
  intro y hy h
  have hy' : submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y ∈ D.X := (P.mvpoly_poly_tot_deg_exists_lem_18 (matrix_linear_eq_lem_5740 o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.PolynomialRingsNs64 j' F → matrixLinearDef_550 o (T.ρ g⁻¹ F) y * s.1 ^ j' = matrixLinearDef_550 o F (submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : matrixLinearDef_550 o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [matrixLinearDef_550]; have := T.matrix_linear_eq_lem_3452 g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, matrixLinearDef_550]
    change _ = T.ev (o.sec (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : matrixLinearDef_550 o G (submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key hG]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := hb _ hy' hG'
  have m : π' b ∈ μ.O y := ((hp b).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key hf, ← key hG, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
theorem matrix_linear_exists_lem_248 (g : T.G) (π : T.F →+* T.F) (hπ : PolynomialRingsNs1260 g π) :
    ∃ π', μ.MatrixLinearNs760 (o.mat g) π' ∧ ∀ a, matrixLinearDef_1346 o μ (π a) = π' (matrixLinearDef_1346 o μ a) := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.mvpoly_poly_tot_deg_exists_lem_18 (matrix_linear_eq_lem_5740 o g))
  have pull : μ.MatrixLinearNs760 (o.mat g) π' := fun a => ⟨fun x => by rw [(hp a).1, P.core_arithmetic_eq_lem_24296], (hp a).2⟩
  refine ⟨π', pull, fun a => ?_⟩
  obtain ⟨j, f, G, r⟩ := matrix_linear_exists_lem_698 a
  have can := o.can.1 g⁻¹
  have r' : IsMatrixLinearNeZeroPred22 (π a) j (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) := ⟨can.2.1 j f r.1, can.2.1 j G r.2.1,
    (map_ne_zero_iff _ (AlgEquiv.injective _)).2 r.2.2.1, by
      rw [hπ a, r.2.2.2, map_div₀]; simp only [CombinatoricsGraphNs618.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl⟩
  refine matrix_linear_eq_lem_12820 r'.2.1 r'.2.1 (mul_ne_zero r'.2.2.1 r'.2.2.1) rfl (matrix_linear_eq_lem_12354 o μ _ r') ?_
  intro y hy h
  have hy' : submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y ∈ D.X := (P.mvpoly_poly_tot_deg_exists_lem_18 (matrix_linear_eq_lem_5740 o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.PolynomialRingsNs64 j' F → matrixLinearDef_550 o (T.ρ g⁻¹ F) y * s.1 ^ j' = matrixLinearDef_550 o F (submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : matrixLinearDef_550 o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [matrixLinearDef_550]; have := T.matrix_linear_eq_lem_3452 g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, matrixLinearDef_550]
    change _ = T.ev (o.sec (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : matrixLinearDef_550 o G (submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key r.2.1]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := matrix_linear_eq_lem_12354 o μ a r _ hy' hG'
  have m : π' (matrixLinearDef_1346 o μ a) ∈ μ.O y := ((hp _).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key r.1, ← key r.2.1, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
end

section
variable {D : PolynomialRingsNs280}
theorem matrix_linear_eq_lem_10368 (γ δ : matrixLinearDef_768 D.n) (J : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (γ * δ) J = arithmeticAction γ (arithmeticAction δ J) := by
  have : (γ.1 * δ.1).map (Int.cast : ℤ → ℝ) = γ.1.map (Int.cast : ℤ → ℝ) * δ.1.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (L := γ.1) (M := δ.1) (f := Int.castRingHom ℝ)
  simp only [arithmeticAction, Units.val_mul, this, mulVec_mulVec]
theorem matrix_linear_eq_lem_11372 (J : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (1 : matrixLinearDef_768 D.n) J = J := by
  simp [arithmeticAction]
def matrixLinearDef_1334 (D : PolynomialRingsNs280) : Subgroup (matrixLinearDef_768 D.n) where
  carrier := {γ | IsMatrixLinearEqPred634 D.L D.y₀ γ}
  one_mem' := ⟨fun x => by simp, by ext J; simp [matrix_linear_eq_lem_11372]⟩
  mul_mem' := by
    intro γ δ hγ hδ
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, mul_assoc, hδ.1 x, ← mul_assoc, hγ.1, mul_assoc, mulVec_mulVec]
    · have : arithmeticAction (γ * δ) = arithmeticAction γ ∘ arithmeticAction δ := funext fun J => matrix_linear_eq_lem_10368 γ δ J
      rw [this, Set.image_comp, hδ.2, hγ.2]
  inv_mem' := by
    intro γ hγ
    have e1 : ∀ J, arithmeticAction γ⁻¹ (arithmeticAction γ J) = J := fun J => by rw [← matrix_linear_eq_lem_10368, inv_mul_cancel, matrix_linear_eq_lem_11372]
    refine ⟨fun x => ?_, ?_⟩
    · have h := hγ.1 (γ⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
      calc γ⁻¹.1 * ad D.L ℤ x = γ⁻¹.1 * (ad D.L ℤ x * γ.1) * γ⁻¹.1 := by
            rw [mul_assoc _ _ γ⁻¹.1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ad D.L ℤ (γ⁻¹.1 *ᵥ x) * γ⁻¹.1 := by
            rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · conv_lhs => rw [← hγ.2]
      rw [← Set.image_comp]
      exact (congrArg (· '' matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀) (funext e1)).trans (Set.image_id _)
theorem abs_le_lem_1020 {M : ℕ} : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ matrixLinearDef_1334 D := Subgroup.closure_le _ |>.2 fun _ h => h.1
theorem matrix_eq_lem_2156 (v : IsPolynomialRingsEqPred490 D.n ℤ) : (ad D.L ℤ v).map (Int.cast : ℤ → ℚ) = ad D.L ℚ (fun i => (v i : ℚ)) := by
  ext i j
  simp only [ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]
theorem matrix_eq_lem_680 (A B : CoreArithmeticNs1920 D.n ℤ) : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)
theorem matrix_linear_eq_lem_7230 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : D.Hom D (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hi : ∀ i, CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 * (D.L.c i).map (Int.cast : ℤ → ℚ) =
        ad D.L ℚ (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 *ᵥ Pi.single i 1) * CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 := fun i => by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (h.1 (Pi.single i 1))
      simp only [matrix_eq_lem_680, matrix_eq_lem_2156] at this
      have e1 : (fun k => ((Pi.single i (1 : ℤ) : IsPolynomialRingsEqPred490 D.n ℤ) k : ℚ)) = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have e2 : (fun k => ((γ.1 *ᵥ Pi.single i 1) k : ℚ)) = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 *ᵥ Pi.single i 1 := by
        ext k; simp [CoreArithmeticNs3762.matrixMatrixDef_106, mulVec, dotProduct, Pi.single_apply]
      have matrix_linear_eq_lem_9940 : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map Int.cast := by
        simp [ad, Pi.single_apply]
      rw [e1, e2, matrix_linear_eq_lem_9940] at this
      exact this
    have ex : ad D.L ℚ x = ∑ i, x i • (D.L.c i).map (Int.cast : ℤ → ℚ) := rfl
    have matrixDef_140 : ∀ w : IsPolynomialRingsEqPred490 D.n ℚ, ad D.L ℚ w = ∑ i, w i • (D.L.c i).map (Int.cast : ℤ → ℚ) := fun _ => rfl
    rw [ex, Matrix.mul_sum, matrixDef_140, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, hi, matrixDef_140, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_assoc, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  · have e : (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1).map (Rat.cast : ℚ → ℝ) *ᵥ y = arithmeticAction γ y := by
      simp only [arithmeticAction]; congr 1 <;> ext i k <;> simp [CoreArithmeticNs3762.matrixMatrixDef_106]
    rw [e]
    have : arithmeticAction γ y ∈ arithmeticAction γ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀ := ⟨y, hy, rfl⟩
    rwa [h.2] at this
end

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) {K : MatrixLinearNs826.CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K)
theorem matrix_linear_exists_lem_1168 (g : T.G) : ∃ π, μ.MatrixLinearNs760 (o.mat g) π := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.mvpoly_poly_tot_deg_exists_lem_18 (matrix_linear_eq_lem_5740 o g))
  exact ⟨π', fun a => ⟨fun x => by rw [(hp a).1, P.core_arithmetic_eq_lem_24296], (hp a).2⟩⟩
theorem matrix_linear_exists_lem_1456 {C : D.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} (hm : Is o 1 C 3 m) {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) :
    ∃ g ∈ m.Γ, o.mat g = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 := by
  have ha : γ ∈ matrixLinearDef_1334 D := abs_le_lem_1020 hγ
  have hb : γ⁻¹ ∈ matrixLinearDef_1334 D := (matrixLinearDef_1334 D).inv_mem ha
  have hk : CoreArithmeticNs3762.ArtinGaloisNs3002 D D 1 (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) := by
    refine ⟨one_pos, matrix_linear_eq_lem_7230 ha, CoreArithmeticNs3762.matrixMatrixDef_106 γ⁻¹.1, matrix_linear_eq_lem_7230 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [CoreArithmeticNs3762.matrixMatrixDef_106, CoreArithmeticNs3762.matrixMatrixDef_106, ← matrix_eq_lem_680, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [CoreArithmeticNs3762.matrixMatrixDef_106, CoreArithmeticNs3762.matrixMatrixDef_106, ← matrix_eq_lem_680, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [CoreArithmeticNs3762.matrixMatrixDef_106]
    · simp [CoreArithmeticNs3762.matrixMatrixDef_106]
  obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨1, hk⟩
  exact ⟨g, (hm.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩, hg⟩
theorem submodule_abs_exists_lem_80 {d : ℕ} {f : T.R} (h : T.PolynomialRingsNs64 d f) (j : ℕ) : T.PolynomialRingsNs64 (d * j) (f ^ j) := by
  induction j with
  | zero => simpa using matrix_linear_eq_lem_7712
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact matrix_linear_eq_lem_8798 ih h
theorem submodule_abs_exists_lem_86 {C : D.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} (hm : Is o 1 C 3 m) (x : T.X) (a : μ.M) (ha : a ∈ μ.O (o.pr x))
    (hinv : ∀ γ ∈ m.Γ, ∀ π, μ.MatrixLinearNs760 (o.mat γ) π → π a = a) :
    ∃ g ∈ Submodule.span ℂ (matrixLinearDef_1346 o μ '' {f | ∃ z, Val m.Γ x f z}), μ.val (o.pr x) g ≠ 0 ∧
      a * g ∈ Submodule.span ℂ (matrixLinearDef_1346 o μ '' {f | ∃ z, Val m.Γ x f z}) := by
  classical
  have hy := matrix_linear_exists_lem_1194 o x
  have hfix : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x' ∈ D.X, a ∈ μ.O x' → a ∈ μ.O (arithmeticAction γ x') →
      μ.val (arithmeticAction γ x') a = μ.val x' a := by
    intro γ hγ x' hx' h1 h2
    obtain ⟨g, hg, h_eq_hyp_8270⟩ := matrix_linear_exists_lem_1456 o hm hγ
    obtain ⟨π, hp⟩ := matrix_linear_exists_lem_1168 o μ g
    have e : submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ x' = arithmeticAction γ x' := by
      rw [h_eq_hyp_8270]; simp only [arithmeticAction]; congr 1 <;> ext i k <;> simp [submoduleMatrixMatrixDef_2, CoreArithmeticNs3762.matrixMatrixDef_106]
    have fa := hinv g hg π hp
    have m1 : π a ∈ μ.O x' := ((hp a).2 x' hx').1.2 (e ▸ h2)
    rw [← e, ← ((hp a).2 x' hx').2 m1, fa]
  obtain ⟨j, f, g, hf, hg, gy, zmodDef_48⟩ := μ.matrixLinearDef_1116 3 T.k (by norm_num) (by norm_num) T.kpos _ hy a ha hfix
  obtain ⟨l, c, F, hF, h_mem_hyp_1680⟩ := (o.polynomial_rings_iff_lem_218 3 j f (by norm_num)).1 hf
  obtain ⟨l', c', G, hG, h_le_hyp_13138⟩ := (o.polynomial_rings_iff_lem_218 3 j g (by norm_num)).1 hg
  have artin_galois_mem_lem_1212 : ∀ {H : T.R}, (∀ a', ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, o.mat a' = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 → T.ρ a' H = H) → H ∈ T.polynomial_rings_exists_lem m.Γ :=
    fun h g' hg' => by
      obtain ⟨γ, hγ, e⟩ := (hm.core_arithmetic_eq_of_matrix_lem_476 g').1 hg'
      exact h g' γ hγ (by rw [one_mul, mul_one] at e; exact e)
  obtain ⟨h_ne_zero_hyp_520, h_le_hyp_5262⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.matrix_linear_nonempty_lem_12 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have h_le_hyp_2986 : c0 ≠ 0 := by
      rintro rfl
      have := m.deg_lt_fld_2.2 0 hc0
      simp at this
      exact (ne_of_lt m.deg_lt_fld_2.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h_le_hyp_2986
    exact ⟨i, hsupp i hi⟩
  have IsConvexMeasureExistsPred82 : T.PolynomialRingsNs64 j (m.z h_ne_zero_hyp_520 ^ j) := by simpa using submodule_abs_exists_lem_80 (m.matrix_linear_mem_lem_1776 h_ne_zero_hyp_520) j
  have h_mem_hyp_3506 : m.z h_ne_zero_hyp_520 ∈ T.polynomial_rings_exists_lem m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨h_ne_zero_hyp_520, rfl⟩)
  have h_mem_hyp_3020 : m.z h_ne_zero_hyp_520 ^ j ∈ T.polynomial_rings_exists_lem m.Γ := fun g' hg' => by rw [map_pow, h_mem_hyp_3506 g' hg']
  have IsArtinGaloisExistsPred224 : T.ev x (m.z h_ne_zero_hyp_520 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_le_hyp_5262
  have CoreArithmeticNs3124 : m.z h_ne_zero_hyp_520 ^ j ≠ 0 := fun h => IsArtinGaloisExistsPred224 (by rw [h, map_zero])
  have h_eq_hyp_5640 : ∀ H, T.PolynomialRingsNs64 j H → H ∈ T.polynomial_rings_exists_lem m.Γ → ∃ b : T.F,
      Val m.Γ x b (T.ev x H / T.ev x (m.z h_ne_zero_hyp_520 ^ j)) ∧ IsMatrixLinearNeZeroPred22 b j H (m.z h_ne_zero_hyp_520 ^ j) := fun H hH h_eq_hyp_2402 => by
    obtain ⟨b, hb⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨j, H, m.z h_ne_zero_hyp_520 ^ j, hH, IsConvexMeasureExistsPred82, rfl⟩
    exact ⟨b, ⟨j, H, h_eq_hyp_2402, m.z h_ne_zero_hyp_520 ^ j, h_mem_hyp_3020, hH, IsConvexMeasureExistsPred82, IsArtinGaloisExistsPred224, by rw [hb]; exact div_mul_cancel₀ _ (matrix_linear_exists_lem_562 CoreArithmeticNs3124),
      div_mul_cancel₀ _ IsArtinGaloisExistsPred224⟩, hH, IsConvexMeasureExistsPred82, CoreArithmeticNs3124, hb⟩
  choose polynomial_rings_eq_lem_4016 hbF using fun i => h_eq_hyp_5640 (F i) (hF i).1 (artin_galois_mem_lem_1212 (hF i).2)
  choose bG hbG using fun i => h_eq_hyp_5640 (G i) (hG i).1 (artin_galois_mem_lem_1212 (hG i).2)
  have h_iff_hyp_16 : ∀ b, (∃ z, Val m.Γ x b z) →
      matrixLinearDef_1346 o μ b ∈ Submodule.span ℂ (matrixLinearDef_1346 o μ '' {f | ∃ z, Val m.Γ x f z}) :=
    fun b h => Submodule.subset_span ⟨b, h, rfl⟩
  have matrix_linear_mem_lem_962 := Submodule.sum_mem (Submodule.span ℂ (matrixLinearDef_1346 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c' i • matrixLinearDef_1346 o μ (bG i)) fun i _ => Submodule.smul_mem _ _ (h_iff_hyp_16 _ ⟨_, (hbG i).1⟩)
  have IsCoreArithmeticEqPred1338 := Submodule.sum_mem (Submodule.span ℂ (matrixLinearDef_1346 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c i • matrixLinearDef_1346 o μ (polynomial_rings_eq_lem_4016 i)) fun i _ => Submodule.smul_mem _ _ (h_iff_hyp_16 _ ⟨_, (hbF i).1⟩)
  have matrixLinearDef_252 : ∀ x' ∈ D.X, matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x' ≠ 0 →
      MatrixLinearNs2722 μ x' (∑ i, c' i • matrixLinearDef_1346 o μ (bG i)) (g x' / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x') := fun x' hx' hz => by
    have := MatrixLinearNs2722.core_arithmetic_prop_lem_8 hx' (fun i => (matrix_linear_eq_lem_12354 o μ _ (hbG i).2 x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_le_hyp_13138 x' hx', Finset.sum_div]
    have e : ∑ i, c' i * T.ev (o.sec x') (G i) / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x' =
        ∑ i, c' i * (matrixLinearDef_550 o (G i) x' / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have matrix_linear_prop_lem_1060 : ∀ x' ∈ D.X, matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x' ≠ 0 →
      MatrixLinearNs2722 μ x' (∑ i, c i • matrixLinearDef_1346 o μ (polynomial_rings_eq_lem_4016 i)) (f x' / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x') := fun x' hx' hz => by
    have := MatrixLinearNs2722.core_arithmetic_prop_lem_8 hx' (fun i => (matrix_linear_eq_lem_12354 o μ _ (hbF i).2 x' hx' hz).smul hx' (c i)) Finset.univ
    rw [h_mem_hyp_1680 x' hx', Finset.sum_div]
    have e : ∑ i, c i * T.ev (o.sec x') (F i) / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x' =
        ∑ i, c i * (matrixLinearDef_550 o (F i) x' / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have abelianHeightsDef_334 : matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) (o.pr x) ≠ 0 := by
    obtain ⟨s, hs⟩ := matrix_linear_eq_lem_10234 o x
    rw [hs IsConvexMeasureExistsPred82]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) IsArtinGaloisExistsPred224
  have e : a * ∑ i, c' i • matrixLinearDef_1346 o μ (bG i) = ∑ i, c i • matrixLinearDef_1346 o μ (polynomial_rings_eq_lem_4016 i) := by
    refine matrix_linear_eventually_lem_92 hy ?_
    filter_upwards [matrix_linear_eventually_lem_178 μ IsConvexMeasureExistsPred82 hy abelianHeightsDef_334, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 a ha).2.2.1] with x' hz hX h_lt_hyp_2120
    refine ⟨_, MatrixLinearNs2722.mul hX (⟨h_lt_hyp_2120, rfl⟩ : MatrixLinearNs2722 μ x' a (μ.val x' a)) (matrixLinearDef_252 x' hX hz), ?_⟩
    convert matrix_linear_prop_lem_1060 x' hX hz using 1
    rw [← zmodDef_48 x' hX h_lt_hyp_2120, mul_div_assoc]
  exact ⟨_, matrix_linear_mem_lem_962, by rw [(matrixLinearDef_252 _ hy abelianHeightsDef_334).2]; exact div_ne_zero gy abelianHeightsDef_334, e ▸ IsCoreArithmeticEqPred1338⟩
end

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) {K : MatrixLinearNs826.CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K)
theorem matrix_linear_exists_lem_850 {γ : matrixLinearDef_768 D.n} (ha : γ ∈ matrixLinearDef_1334 D) : ∃ g, o.mat g = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 := by
  have hb : γ⁻¹ ∈ matrixLinearDef_1334 D := (matrixLinearDef_1334 D).inv_mem ha
  have hk : CoreArithmeticNs3762.ArtinGaloisNs3002 D D 1 (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) := by
    refine ⟨one_pos, matrix_linear_eq_lem_7230 ha, CoreArithmeticNs3762.matrixMatrixDef_106 γ⁻¹.1, matrix_linear_eq_lem_7230 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [CoreArithmeticNs3762.matrixMatrixDef_106, CoreArithmeticNs3762.matrixMatrixDef_106, ← matrix_eq_lem_680, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [CoreArithmeticNs3762.matrixMatrixDef_106, CoreArithmeticNs3762.matrixMatrixDef_106, ← matrix_eq_lem_680, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [CoreArithmeticNs3762.matrixMatrixDef_106]
    · simp [CoreArithmeticNs3762.matrixMatrixDef_106]
  exact (o.inj.2 _).2 ⟨1, hk⟩
theorem matrix_linear_eq_lem_10558 (q : AlgebraicNumbers) : ∃ e : T.F, IsMatrixLinearNeZeroPred22 e 0 (algebraMap AlgebraicNumbers T.R q) 1 ∧ matrixLinearDef_1346 o μ e = algebraMap ℂ μ.M (q : ℂ) := by
  have hq : T.PolynomialRingsNs64 0 (algebraMap AlgebraicNumbers T.R q) := fun s x => by simp
  obtain ⟨e, he⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨0, algebraMap AlgebraicNumbers T.R q, 1, hq, matrix_linear_eq_lem_7712, rfl⟩
  have r : IsMatrixLinearNeZeroPred22 e 0 (algebraMap AlgebraicNumbers T.R q) 1 := ⟨hq, matrix_linear_eq_lem_7712, one_ne_zero, he⟩
  refine ⟨e, r, matrix_linear_eq_lem_12820 matrix_linear_eq_lem_7712 matrix_linear_eq_lem_7712 (by simp) rfl (matrix_linear_eq_lem_12354 o μ e r) fun y hy _ => ?_⟩
  rw [matrix_linear_mem_lem_1494, div_one]
  have : matrixLinearDef_550 o (algebraMap AlgebraicNumbers T.R q) y = (q : ℂ) := by simp [matrixLinearDef_550]
  rw [this]; exact MatrixLinearNs2722.const hy _
theorem matrix_linear_exists_lem_1486 (a : T.F) : ∃ N, 0 < N ∧ 3 ∣ N ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∀ x' ∈ D.X, matrixLinearDef_1346 o μ a ∈ μ.O x' →
    matrixLinearDef_1346 o μ a ∈ μ.O (arithmeticAction γ x') → μ.val (arithmeticAction γ x') (matrixLinearDef_1346 o μ a) = μ.val x' (matrixLinearDef_1346 o μ a) := by
  obtain ⟨j, F, G, r⟩ := matrix_linear_exists_lem_698 a
  obtain ⟨A1, hA1, h1⟩ := T.val_lt_lem_294 F
  obtain ⟨A2, hA2, h2⟩ := T.val_lt_lem_294 G
  obtain ⟨M, hM, hM'⟩ := (o.op _).1 ((T.up A1 hA1).2.1 A2 hA2)
  refine ⟨3 * M, by omega, dvd_mul_right 3 M, fun γ hγ x' hx' h_eq_hyp_8490 _ => ?_⟩
  have h_mem_hyp_114 : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := by
    unfold PolynomialRingsNs280.core_arithmetic_eq_of_matrix_lem_476 at hγ ⊢
    refine Subgroup.closure_mono ?_ hγ
    rintro δ ⟨h1, h2⟩
    exact ⟨h1, fun i k => dvd_trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)) (h2 i k)⟩
  obtain ⟨g, hg⟩ := matrix_linear_exists_lem_850 o (abs_le_lem_1020 hγ)
  have cont_mem_lem_4 : g ∈ A1 ⊓ A2 := hM' g γ h_mem_hyp_114 hg
  have h_mem_hyp_3350 : g⁻¹ ∈ A1 ⊓ A2 := inv_mem cont_mem_lem_4
  obtain ⟨π', hp⟩ := matrix_linear_exists_lem_1168 o μ g
  have q := matrix_linear_prop_lem_466 o μ g hp r.1 r.2.1 (matrix_linear_eq_lem_12354 o μ a r)
  rw [h1 _ h_mem_hyp_3350.1, h2 _ h_mem_hyp_3350.2] at q
  have fix : π' (matrixLinearDef_1346 o μ a) = matrixLinearDef_1346 o μ a :=
    matrix_linear_eq_lem_12820 r.2.1 r.2.1 (mul_ne_zero r.2.2.1 r.2.2.1) rfl q (matrix_linear_eq_lem_12354 o μ a r)
  have e : submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ x' = arithmeticAction γ x' := by
    rw [hg]; simp only [arithmeticAction]; congr 1 <;> ext i k <;> simp [submoduleMatrixMatrixDef_2, CoreArithmeticNs3762.matrixMatrixDef_106]
  have m1 : π' (matrixLinearDef_1346 o μ a) ∈ μ.O x' := fix.symm ▸ h_eq_hyp_8490
  rw [← e, ← ((hp _).2 x' hx').2 m1, fix]
theorem lin_indep_sum_exists_lem_8 {ι : Type} [Fintype ι] (u : ι → ℂ) : ∃ (r : ℕ) (w : Fin r → ℂ) (cf : ι → Fin r → AlgebraicNumbers),
    LinearIndependent AlgebraicNumbers w ∧ ∀ i, u i = ∑ k, (cf i k : ℂ) * w k := by
  classical
  set V := Submodule.span AlgebraicNumbers (Set.range u)
  haveI : FiniteDimensional AlgebraicNumbers V := FiniteDimensional.span_of_finite AlgebraicNumbers (Set.finite_range u)
  let b := Module.finBasis AlgebraicNumbers V
  refine ⟨_, fun k => (b k : ℂ), fun i k => b.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ k,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply] at this
  exact this.symm
theorem sum_eq_lem_762 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (W : κ → R) (AbelianHeightsNs490 : ι → κ → R) (B : ι → R) (P : R) :
    ∑ k, W k * (P * ∑ i, AbelianHeightsNs490 i k * B i) = P * ∑ i, (∑ k, AbelianHeightsNs490 i k * W k) * B i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
theorem abs_sum_mem_lem_30 {ι : Type} (s : Finset ι) {j : ℕ} {h : ι → T.R} (hh : ∀ i, T.PolynomialRingsNs64 j (h i)) : T.PolynomialRingsNs64 j (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using matrix_linear_eq_lem_2264 j
  | cons i s m ih => rw [Finset.sum_cons]; exact matrix_linear_eq_lem_8092 (hh i) ih
theorem sum_eq_lem_330 {ι : Type} [Fintype ι] {F : Type} [Field F] (u v : ι → F) (Z : F) :
    ∑ i, u i * (v i / Z) = (∑ i, u i * v i) / Z := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
theorem matrix_linear_prop_lem_2070 {C : D.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} (hm : Is o 1 C 3 m) {x : T.X} {a : T.F} {z : ℂ}
    (h : MatrixLinearNs2722 μ (o.pr x) (matrixLinearDef_1346 o μ a) z) : Val ⊥ x a z := by
  classical
  have hy := matrix_linear_exists_lem_1194 o x
  obtain ⟨N, hN, h3, hfix⟩ := matrix_linear_exists_lem_1486 o μ a
  obtain ⟨j, f, g, hf, hg, gy, zmodDef_48⟩ := μ.matrixLinearDef_1116 N T.k hN h3 T.kpos _ hy _ h.1 hfix
  obtain ⟨l, c, F, hF, h_mem_hyp_1680⟩ := (o.polynomial_rings_iff_lem_218 N j f hN).1 hf
  obtain ⟨l', c', G, hG, h_le_hyp_13138⟩ := (o.polynomial_rings_iff_lem_218 N j g hN).1 hg
  obtain ⟨h_ne_zero_hyp_520, h_le_hyp_5262⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.matrix_linear_nonempty_lem_12 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have h_le_hyp_2986 : c0 ≠ 0 := by
      rintro rfl
      have := m.deg_lt_fld_2.2 0 hc0
      simp at this
      exact (ne_of_lt m.deg_lt_fld_2.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h_le_hyp_2986
    exact ⟨i, hsupp i hi⟩
  have IsConvexMeasureExistsPred82 : T.PolynomialRingsNs64 j (m.z h_ne_zero_hyp_520 ^ j) := by simpa using submodule_abs_exists_lem_80 (m.matrix_linear_mem_lem_1776 h_ne_zero_hyp_520) j
  have IsArtinGaloisExistsPred224 : T.ev x (m.z h_ne_zero_hyp_520 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_le_hyp_5262
  have CoreArithmeticNs3124 : m.z h_ne_zero_hyp_520 ^ j ≠ 0 := fun h => IsArtinGaloisExistsPred224 (by rw [h, map_zero])
  have h_eq_hyp_5640 : ∀ H, T.PolynomialRingsNs64 j H → ∃ b : T.F, IsMatrixLinearNeZeroPred22 b j H (m.z h_ne_zero_hyp_520 ^ j) := fun H hH => by
    obtain ⟨b, hb⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨j, H, m.z h_ne_zero_hyp_520 ^ j, hH, IsConvexMeasureExistsPred82, rfl⟩
    exact ⟨b, hH, IsConvexMeasureExistsPred82, CoreArithmeticNs3124, hb⟩
  choose polynomial_rings_eq_lem_4016 hbF using fun i => h_eq_hyp_5640 (F i) (hF i).1
  choose bG hbG using fun i => h_eq_hyp_5640 (G i) (hG i).1
  have matrixLinearDef_252 : ∀ x' ∈ D.X, matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x' ≠ 0 →
      MatrixLinearNs2722 μ x' (∑ i, c' i • matrixLinearDef_1346 o μ (bG i)) (g x' / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x') := fun x' hx' hz => by
    have := MatrixLinearNs2722.core_arithmetic_prop_lem_8 hx' (fun i => (matrix_linear_eq_lem_12354 o μ _ (hbG i) x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_le_hyp_13138 x' hx', ← sum_eq_lem_330]; exact this
  have matrix_linear_prop_lem_1060 : ∀ x' ∈ D.X, matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x' ≠ 0 →
      MatrixLinearNs2722 μ x' (∑ i, c i • matrixLinearDef_1346 o μ (polynomial_rings_eq_lem_4016 i)) (f x' / matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) x') := fun x' hx' hz => by
    have := MatrixLinearNs2722.core_arithmetic_prop_lem_8 hx' (fun i => (matrix_linear_eq_lem_12354 o μ _ (hbF i) x' hx' hz).smul hx' (c i)) Finset.univ
    rw [h_mem_hyp_1680 x' hx', ← sum_eq_lem_330]; exact this
  obtain ⟨s, hs⟩ := matrix_linear_eq_lem_10234 o x
  have abelianHeightsDef_334 : matrixLinearDef_550 o (m.z h_ne_zero_hyp_520 ^ j) (o.pr x) ≠ 0 := by
    rw [hs IsConvexMeasureExistsPred82]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) IsArtinGaloisExistsPred224
  have polynomial_rings_eq_lem_5142 : matrixLinearDef_1346 o μ a * ∑ i, c' i • matrixLinearDef_1346 o μ (bG i) = ∑ i, c i • matrixLinearDef_1346 o μ (polynomial_rings_eq_lem_4016 i) := by
    refine matrix_linear_eventually_lem_92 hy ?_
    filter_upwards [matrix_linear_eventually_lem_178 μ IsConvexMeasureExistsPred82 hy abelianHeightsDef_334, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 _ h.1).2.2.1] with x' hz hX h_lt_hyp_2120
    refine ⟨_, MatrixLinearNs2722.mul hX (⟨h_lt_hyp_2120, rfl⟩ : MatrixLinearNs2722 μ x' (matrixLinearDef_1346 o μ a) (μ.val x' (matrixLinearDef_1346 o μ a))) (matrixLinearDef_252 x' hX hz), ?_⟩
    convert matrix_linear_prop_lem_1060 x' hX hz using 1
    rw [← zmodDef_48 x' hX h_lt_hyp_2120, mul_div_assoc]
  obtain ⟨r, w, cf, h_step_hyp_5582, hu⟩ := lin_indep_sum_exists_lem_8 (Sum.elim c c')
  choose mvpoly_poly_eq_lem_1066 artin_galois_eq_lem_7246 using fun q : AlgebraicNumbers => matrix_linear_eq_lem_10558 o μ q
  have h_sum_hyp_330 : ∀ k, a * ∑ i, mvpoly_poly_eq_lem_1066 (cf (Sum.inr i) k) * bG i - ∑ i, mvpoly_poly_eq_lem_1066 (cf (Sum.inl i) k) * polynomial_rings_eq_lem_4016 i = 0 := by
    have := matrix_linear_eq_zero_of_lin_indep_sum_lem_10 o μ (Fin r) w (fun k => a * ∑ i, mvpoly_poly_eq_lem_1066 (cf (Sum.inr i) k) * bG i - ∑ i, mvpoly_poly_eq_lem_1066 (cf (Sum.inl i) k) * polynomial_rings_eq_lem_4016 i)
      h_step_hyp_5582 ?_
    · exact fun k => congrFun this k
    · simp only [Algebra.smul_def, map_sub, map_mul, map_sum, fun q => (artin_galois_eq_lem_7246 q).2, mul_sub, Finset.sum_sub_distrib] at polynomial_rings_eq_lem_5142 ⊢
      have s1 := sum_eq_lem_762 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ))
        (fun i => matrixLinearDef_1346 o μ (bG i)) (matrixLinearDef_1346 o μ a)
      have s2 := sum_eq_lem_762 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ))
        (fun i => matrixLinearDef_1346 o μ (polynomial_rings_eq_lem_4016 i)) 1
      simp only [one_mul] at s2
      rw [s1, s2, sub_eq_zero]
      have hc' : ∀ i, algebraMap ℂ μ.M (c' i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c' i = (Sum.elim c c') (Sum.inr i) from rfl, hu (Sum.inr i), map_sum]
        simp only [map_mul]
      have hc : ∀ i, algebraMap ℂ μ.M (c i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c i = (Sum.elim c c') (Sum.inl i) from rfl, hu (Sum.inl i), map_sum]
        simp only [map_mul]
      simp only [hc, hc'] at polynomial_rings_eq_lem_5142
      exact polynomial_rings_eq_lem_5142
  have h_sum_exists_hyp : ∃ k, ∑ i, (cf (Sum.inr i) k : ℂ) * matrixLinearDef_550 o (G i) (o.pr x) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply gy
    rw [h_le_hyp_13138 _ hy]
    have e : ∀ i, c' i = ∑ k, (cf (Sum.inr i) k : ℂ) * w k := fun i => hu (Sum.inr i)
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i, (cf (Sum.inr i) k : ℂ) * w k * T.ev (o.sec (o.pr x)) (G i)
        = w k * ∑ i, (cf (Sum.inr i) k : ℂ) * matrixLinearDef_550 o (G i) (o.pr x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [matrixLinearDef_550]; ring
      _ = 0 := by rw [hc k, mul_zero]
  obtain ⟨k, hk⟩ := h_sum_exists_hyp
  have supp_coeff_eq_lem_16 : ∀ q : AlgebraicNumbers, T.PolynomialRingsNs64 0 (algebraMap AlgebraicNumbers T.R q) := fun q s x => by simp
  have hg' : T.PolynomialRingsNs64 j (∑ i, algebraMap AlgebraicNumbers T.R (cf (Sum.inr i) k) * G i) :=
    abs_sum_mem_lem_30 _ fun i => zero_add j ▸ matrix_linear_eq_lem_8798 (supp_coeff_eq_lem_16 _) (hG i).1
  have hf' : T.PolynomialRingsNs64 j (∑ i, algebraMap AlgebraicNumbers T.R (cf (Sum.inl i) k) * F i) :=
    abs_sum_mem_lem_30 _ fun i => zero_add j ▸ matrix_linear_eq_lem_8798 (supp_coeff_eq_lem_16 _) (hF i).1
  have h_step_hyp_47516 : ∀ {ι' : Type} [Fintype ι'] (q : ι' → AlgebraicNumbers) (H : ι' → T.R) (y' : IsPolynomialRingsEqPred490 D.n ℝ),
      matrixLinearDef_550 o (∑ i, algebraMap AlgebraicNumbers T.R (q i) * H i) y' = ∑ i, (q i : ℂ) * matrixLinearDef_550 o (H i) y' := by
    intro ι' _ q H y'; simp [matrixLinearDef_550, map_sum, map_mul]
  have HE : ∀ q, T.φ (mvpoly_poly_eq_lem_1066 q) = T.ι (algebraMap AlgebraicNumbers T.R q) := fun q => by rw [(artin_galois_eq_lem_7246 q).1.2.2.2, map_one, div_one]
  have polynomial_rings_eq_lem_3886 : IsMatrixLinearNeZeroPred22 (∑ i, mvpoly_poly_eq_lem_1066 (cf (Sum.inr i) k) * bG i) j (∑ i, algebraMap AlgebraicNumbers T.R (cf (Sum.inr i) k) * G i) (m.z h_ne_zero_hyp_520 ^ j) :=
    ⟨hg', IsConvexMeasureExistsPred82, CoreArithmeticNs3124, by simp only [map_sum, map_mul, HE, fun i => (hbG i).2.2.2]; rw [sum_eq_lem_330]⟩
  have norm_le_lem_972 : IsMatrixLinearNeZeroPred22 (∑ i, mvpoly_poly_eq_lem_1066 (cf (Sum.inl i) k) * polynomial_rings_eq_lem_4016 i) j (∑ i, algebraMap AlgebraicNumbers T.R (cf (Sum.inl i) k) * F i) (m.z h_ne_zero_hyp_520 ^ j) :=
    ⟨hf', IsConvexMeasureExistsPred82, CoreArithmeticNs3124, by simp only [map_sum, map_mul, HE, fun i => (hbF i).2.2.2]; rw [sum_eq_lem_330]⟩
  have h_eq_hyp_9142 := sub_eq_zero.1 (h_sum_hyp_330 k)
  have convexMeasureDef_464 : T.ev x (∑ i, algebraMap AlgebraicNumbers T.R (cf (Sum.inr i) k) * G i) ≠ 0 := fun h0 => hk (by
    rw [← h_step_hyp_47516, hs hg', h0, mul_zero])
  have matrix_linear_eq_lem_13958 := congrArg T.φ h_eq_hyp_9142
  rw [map_mul, norm_le_lem_972.2.2.2, polynomial_rings_eq_lem_3886.2.2.2] at matrix_linear_eq_lem_13958
  have h_step_hyp_39454 := matrix_linear_exists_lem_562 CoreArithmeticNs3124
  have v1 := matrix_linear_eq_lem_12354 o μ _ polynomial_rings_eq_lem_3886 _ hy abelianHeightsDef_334
  have v2 := matrix_linear_eq_lem_12354 o μ _ norm_le_lem_972 _ hy abelianHeightsDef_334
  rw [← h_eq_hyp_9142, map_mul] at v2
  have v3 := (h.mul hy v1).2.symm.trans v2.2
  rw [hs hg', hs hf', hs IsConvexMeasureExistsPred82, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero),
    mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero), ← mul_div_assoc, div_left_inj' (by simpa using IsArtinGaloisExistsPred224)] at v3
  refine ⟨j, _, fun g' h_step_hyp_62804 => ?_, _, fun g' h_step_hyp_62804 => ?_, hf', hg', convexMeasureDef_464, ?_, v3⟩
  · rw [Subgroup.mem_bot] at h_step_hyp_62804; subst h_step_hyp_62804; simp
  · rw [Subgroup.mem_bot] at h_step_hyp_62804; subst h_step_hyp_62804; simp
  · rw [← mul_div_assoc, div_left_inj' h_step_hyp_39454] at matrix_linear_eq_lem_13958
    exact matrix_linear_eq_lem_13958
end

theorem matrix_linear_prop_lem_328
    (co : ∀ {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (C : D.LinearRecurrenceNs6) (m : T.MatrixLinearNs1644), Is o 1 C 3 m → ∀ (K : MatrixLinearNs826.CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K)
      (ψ : T.F →+* μ.M), (∀ x a z, Val ⊥ x a z → ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z) → ∀ n (a : MatrixLinearNs1998 m n),
        ∃ c : MatrixLinearNs44 μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.ArtinGaloisNs846 x → c.MatrixLinearNs2330 (o.pr x))
    (cm : ∀ {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (C : D.LinearRecurrenceNs6) (m : T.MatrixLinearNs1644), Is o 1 C 3 m → ∀ x, D.CombinatoricsGraphNs366 (o.pr x) → WittSubspaceNs1056 x) :
    IsPolynomialRingsEqPred850 := by
  intro T D o C m hm K μ
  exact ⟨matrixLinearDef_1346 o μ, ⟨fun x a z => ⟨fun h => matrix_linear_eq_lem_1670 o μ h, fun h => matrix_linear_prop_lem_2070 o μ hm h⟩,
    fun ι _ z a li h0 => matrix_linear_eq_zero_of_lin_indep_sum_lem_10 o μ ι z a li h0, fun g π hπ => matrix_linear_exists_lem_248 o μ g π hπ,
    fun x a ha hinv => submodule_abs_exists_lem_86 o μ hm x a ha hinv, fun n a => co o C m hm K μ _ (fun x a z h => matrix_linear_eq_lem_1670 o μ h) n a,
    fun x h => cm o C m hm x h, matrix_linear_exists_lem_430 hm⟩⟩

theorem matrix_linear_eq_lem_9702 (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) : IsPolynomialRingsEqPred850 :=
  matrix_linear_prop_lem_328 (fun _ _ _ hm _ _ _ polynomial_rings_eq_lem_1228 n a => ArtinGaloisNs2390.co hm polynomial_rings_eq_lem_1228 core_arithmetic_eq_lem_16654 wz n a)
    (fun _ _ _ hm x h => CoreArithmeticNs3976.sum_iff_lem artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 (by norm_num) (by norm_num) hm x h)

end PureShimura.MatrixLinearNs2048
