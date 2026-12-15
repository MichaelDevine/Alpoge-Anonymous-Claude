import Proofs.CoreArithmetic.LinearRecurrenceNs94NormLeMatrix
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214
import Proofs.MatrixLinear.ArtinGaloisNs2422Matrix478
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.MatrixLinearNs1944
open Matrix Set PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
variable {D : PolynomialRingsNs280} {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) {y : IsPolynomialRingsEqPred490 D.n ℝ} {f : T.R} {j : ℕ}

theorem matrix_linear_ne_zero_lem_240 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (1 : CoreArithmeticNs1920 D.n ℚ) y = y := (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
theorem diff_prop_of_deriv_lem (h : T.PolynomialRingsNs64 j f) : D.ComplexAnalyticNs154 fun y => T.ev (o.sec y) f := by
  obtain ⟨A, a, b⟩ := T.val_lt_lem_294 f
  obtain ⟨M, m, c⟩ := (o.op A).1 a
  exact ((o.polynomial_rings_iff_lem_218 M j _ m).2 ⟨1, 1, fun _ => f, fun _ => ⟨h, fun g γ u e => b g (c g γ u e)⟩, fun y _ => by simp⟩).1.1
theorem matrix_linear_le_lem_12 (h : T.PolynomialRingsNs64 j f) (s : ℂˣ) (x) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem matrix_linear_mem_lem_2062 (x) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem matrix_linear_eq_lem_4934 (s : ℂˣ) (x) : o.pr (s • x) = o.pr x := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm
theorem matrix_linear_eq_lem_2972 (x) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (matrix_linear_mem_lem_2062 o x)).1
theorem artin_galois_ne_zero_lem_200 (m : T.MatrixLinearNs1644) {x} {s : ℂ} {w : m.κ → ℂ} (h : ∀ i, T.ev x (m.z i) = s * w i) : s ≠ 0 := fun z =>
  (m.core_arithmetic_eq_lem_19028 x).choose_spec.1 (by rw [map_mul, h, z, zero_mul, zero_mul])

section
variable {R : Type} [Field R] {x : IsPolynomialRingsEqPred490 D.n R}
variable (D) in
def CombinatoricsGraphNs194 (x : IsPolynomialRingsEqPred490 D.n R) : CoreArithmeticNs1920 D.n R := (1 - ad D.L R x)⁻¹ * (1 + ad D.L R x)
variable (D) in
def towerBound (R : Type) [Field R] : Set (IsPolynomialRingsEqPred490 D.n R) := {x | (1 - ad D.L R x).det * (1 + ad D.L R x).det ≠ 0}
theorem matrix_linear_mem_lem_2162 (h : x ∈ towerBound D R) : -x ∈ towerBound D R := by
  rwa [towerBound, mem_setOf, matrix_linear_eq_lem_11984, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
theorem matrix_linear_eq_lem_7736 (h : x ∈ towerBound D R) {w : CoreArithmeticNs1920 D.n R} (c : Commute (ad D.L R x) w) : Commute (1 - ad D.L R x)⁻¹ w := by
  have u := (left_ne_zero_of_mul h).isUnit
  have := congrArg (fun M => (1 - ad D.L R x)⁻¹ * M * (1 - ad D.L R x)⁻¹) ((Commute.one_left w).sub_left c).eq
  simp only [← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  rw [mul_assoc, mul_nonsing_inv _ u, mul_one] at this
  exact this.symm
theorem matrix_linear_mem_lem_2154 (h : x ∈ towerBound D R) : CombinatoricsGraphNs194 D x * CombinatoricsGraphNs194 D (-x) = 1 := by
  rw [CombinatoricsGraphNs194, CombinatoricsGraphNs194, matrix_linear_eq_lem_11984, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, mul_nonsing_inv_cancel_left _ _ (right_ne_zero_of_mul h).isUnit,
    nonsing_inv_mul _ (left_ne_zero_of_mul h).isUnit]
theorem matrix_linear_eq_lem_3184 {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) (φ : R →+* ℂ) (h : x ∈ towerBound D R) : L.MatrixLinearNs2814 D.L (CombinatoricsGraphNs194 D x) := fun u => ext_iff_mulVec.2 fun v => by
  have n := (left_ne_zero_of_mul h).isUnit
  have e : ∀ w, CombinatoricsGraphNs194 D x *ᵥ (1 - ad D.L R x) *ᵥ w = (1 + ad D.L R x) *ᵥ w := fun w => by
    rw [CombinatoricsGraphNs194, (matrix_linear_eq_lem_7736 h ((Commute.one_right _).add_right (.refl _))).eq, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ n]
  have s : ∀ w, ∃ w', (1 - ad D.L R x) *ᵥ w' = w := fun w => ⟨_⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ n, one_mulVec]⟩
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (s u) (s v)
  have z : ad D.L R x *ᵥ ad D.L R (ad D.L R x *ᵥ u) *ᵥ ad D.L R x *ᵥ v = 0 := funext fun i => (map_eq_zero φ).1 (by
    have := LinearRecurrenceNs94.log_norm_eventually_lem_2 (e := ρ.e) ρ.wt (φ ∘ x) (φ ∘ u) (φ ∘ v)
    simp only [ArtinGaloisNs2422.matrix_linear_eq_lem_8840] at this
    exact congrFun this i)
  have t : (1 + ad D.L R x) *ᵥ ad D.L R ((1 - ad D.L R x) *ᵥ u) *ᵥ (1 - ad D.L R x) *ᵥ v =
      (1 - ad D.L R x) *ᵥ ad D.L R ((1 + ad D.L R x) *ᵥ u) *ᵥ (1 + ad D.L R x) *ᵥ v := by
    simp only [add_mulVec, sub_mulVec, one_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7996, mulVec_add, mulVec_sub, z, matrix_linear_eq_lem_128 (L := D.L) x u v]
    abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, CombinatoricsGraphNs194, ← mulVec_mulVec, t, mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec]
end
theorem matrix_mem_lem_54 {x : IsPolynomialRingsEqPred490 D.n ℚ} (h : matrix_linear_prop_of_prime_lem_26 x ∈ towerBound D ℝ) : x ∈ towerBound D ℚ ∧ submoduleMatrixMatrixDef_2 (CombinatoricsGraphNs194 D x) = CombinatoricsGraphNs194 D (matrix_linear_prop_of_prime_lem_26 x) := by
  have a : 1 - ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) = (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x) := by rw [map_sub, map_one, matrix_eq_lem_2154]; rfl
  have b : 1 + ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) = (Rat.castHom ℝ).mapMatrix (1 + ad D.L ℚ x) := by rw [map_add, map_one, matrix_eq_lem_2154]; rfl
  have c : x ∈ towerBound D ℚ := fun z => h (by rw [a, b, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, z, map_zero])
  refine ⟨c, ?_⟩
  rw [CombinatoricsGraphNs194, CombinatoricsGraphNs194, a, b, inv_eq_left_inv ((map_mul (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x)⁻¹ _).symm.trans (by
    rw [nonsing_inv_mul _ (left_ne_zero_of_mul c).isUnit, map_one])), ← map_mul]
  rfl
theorem cont_det_mem_lem : Continuous (ad D.L ℝ) := (ArtinGaloisNs2422.matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
theorem cont_matrix_det_mem_lem (y : IsPolynomialRingsEqPred490 D.n ℝ) : ContinuousOn (fun x => CombinatoricsGraphNs194 D x *ᵥ y) (towerBound D ℝ) := by
  simp only [CombinatoricsGraphNs194, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_mulVec]
  exact ((continuous_const.sub cont_det_mem_lem).matrix_det.continuousOn.inv₀ fun x h => left_ne_zero_of_mul h).smul
    (((continuous_const.sub cont_det_mem_lem).matrix_adjugate.matrix_mul (continuous_const.add cont_det_mem_lem)).matrix_mulVec
      continuous_const).continuousOn
theorem matrix_linear_eq_zero_lem_1406 : (0 : IsPolynomialRingsEqPred490 D.n ℝ) ∈ connectedComponentIn (towerBound D ℝ) 0 := mem_connectedComponentIn (by simp [towerBound, sum_eq_zero_lem_176])
theorem matrix_linear_mem_lem_2374 {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) (h : y ∈ D.X) {x} (a : x ∈ connectedComponentIn (towerBound D ℝ) 0) : CombinatoricsGraphNs194 D x *ᵥ y ∈ D.X :=
  have s := connectedComponentIn_subset (towerBound D ℝ) 0
  (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image _ ((cont_matrix_det_mem_lem y).mono s)).subset_connectedComponentIn
    (F := matrix_linear_nonempty_lem_12 D.L) ⟨0, matrix_linear_eq_zero_lem_1406, by simp [CombinatoricsGraphNs194, sum_eq_zero_lem_176]⟩ (image_subset_iff.2 fun x b => MatrixLinearNs2814.matrix_linear_nonempty_lem_12 (matrix_linear_eq_lem_3184 ρ Complex.ofRealHom (s b)) (matrix_linear_mem_lem_2154 (s b))
      (connectedComponentIn_subset _ _ h)) ⟨x, a, rfl⟩)
theorem matrix_linear_mem_lem_2578 {x} (a : x ∈ connectedComponentIn (towerBound D ℝ) 0) : -x ∈ connectedComponentIn (towerBound D ℝ) 0 :=
  (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn (F := towerBound D ℝ)
    ⟨0, matrix_linear_eq_zero_lem_1406, neg_zero⟩ (image_subset_iff.2 fun _ b => matrix_linear_mem_lem_2162 (connectedComponentIn_subset _ _ b)) ⟨_, a, rfl⟩
theorem matrix_linear_exists_lem_1184 {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) {x} (a : matrix_linear_prop_of_prime_lem_26 x ∈ connectedComponentIn (towerBound D ℝ) 0) : ∃ d, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d (CombinatoricsGraphNs194 D x) := by
  have s := connectedComponentIn_subset (towerBound D ℝ) 0
  have h : ∀ x, matrix_linear_prop_of_prime_lem_26 x ∈ connectedComponentIn (towerBound D ℝ) 0 → D.Hom D (CombinatoricsGraphNs194 D x) := fun x a =>
    ⟨matrix_linear_eq_lem_3184 ρ (Rat.castHom ℂ) (matrix_mem_lem_54 (s a)).1, fun y b => (congrArg (· *ᵥ y ∈ D.X) (matrix_mem_lem_54 (s a)).2).mpr (matrix_linear_mem_lem_2374 ρ b a)⟩
  have i := matrix_linear_mem_lem_2154 (matrix_mem_lem_54 (s a)).1
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (CombinatoricsGraphNs194 D x q.1 q.2).den * (CombinatoricsGraphNs194 D (-x) q.2 q.1).den, Finset.prod_pos fun q _ =>
    mul_pos (Rat.den_pos _) (Rat.den_pos _), h x a, _, h (-x) (mem_of_eq_of_mem (funext fun _ => Rat.cast_neg _) (matrix_linear_mem_lem_2578 a)),
      mul_eq_one_comm.1 i, i, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (CombinatoricsGraphNs194 D x q.1 q.2).den * (CombinatoricsGraphNs194 D (-x) q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩

theorem polynomial_rings_prop_of_submodule_sum_lem (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (hc : Lie.IsFinrankClosedConvexExistsPred) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) : IsArtinGaloisExistsPred582 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 LinearRecurrenceNs110 is => by
  have sumDef_200 := b.1.1
  have mt : D.submoduleDef_14 D.y₀ ≤ 𝔱 := sInf_le b.1.2
  obtain ⟨a, e, v, -⟩ := is.prodDef_104
  obtain ⟨s, v⟩ := v (o.sec D.y₀)
  rw [matrix_linear_ne_zero_lem_240, (o.sc _ sumDef_200).1] at v
  obtain ⟨k, linear_recurrence_eq_lem_476 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 ((C.base M M0 LinearRecurrenceNs110).1.model.ne _ sumDef_200)
  have p := (matrix_linear_eq_lem_4934 o (Units.mk0 _ (mul_ne_zero (artin_galois_ne_zero_lem_200 m v) (pow_ne_zero (a + 1) linear_recurrence_eq_lem_476)))⁻¹ _).trans (o.sc _ sumDef_200).1
  refine ⟨_, p, fun i => ?_, fun d f polynomial_rings_prop_lem_664 h => by_contra fun linear_recurrence_eq_lem_96 => ?_⟩
  · refine (congrArg (· ∈ AlgebraicNumbers) ?_).mp (prod_mem (t := Finset.univ) fun j _ => MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 a2 abs_subset_lem matrix_linear_eq_lem_12148 C M0 LinearRecurrenceNs110
      ⟨sumDef_200, Submodule.span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (b.2.1 u).1 (mt d) w (mt f))⟩ (e i j) k)
    have := artin_galois_ne_zero_lem_200 m v
    rw [matrix_linear_le_lem_12 (m.matrix_linear_mem_lem_1776 i), v, Finset.prod_div_distrib]
    simp
    field_simp
  generalize (_ : ℂˣ) • o.sec D.y₀ = x at p h
  have artin_galois_le_lem_2234 := connectedComponentIn_subset (towerBound D ℝ) 0
  have z := EqOn.of_subset_closure (f := fun u => T.ev (o.sec (CombinatoricsGraphNs194 D u *ᵥ D.y₀)) f) (g := fun _ => 0)
    (s := connectedComponentIn (towerBound D ℝ) 0 ∩ range matrix_linear_prop_of_prime_lem_26) (by
    rintro _ ⟨u, w, rfl⟩
    obtain ⟨g, q⟩ := (o.inj.2 _).2 (matrix_linear_exists_lem_1184 ρ u)
    have c : Commute (ad D.L ℚ w) (CoreArithmeticNs3762.matrixMatrixDef_106 ρ.ω) := Commute.sum_left _ _ _ fun i _ => Commute.smul_left (by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.cen.2.1 (Pi.single i 1))
      rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by simp [ad, Pi.single_apply]; rfl] at this
      exact this.symm) _
    have := h g (q ▸ (matrix_linear_eq_lem_7736 (matrix_mem_lem_54 (artin_galois_le_lem_2234 u)).1 c).mul_left ((Commute.one_left _).add_left c))
    obtain ⟨r, t⟩ := matrix_linear_eq_lem_2972 o (g • x)
    rw [t, matrix_linear_le_lem_12 polynomial_rings_prop_lem_664, o.eqv, p, q, show CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (CombinatoricsGraphNs194 D w) D.y₀ = _ from congrArg (· *ᵥ D.y₀) (matrix_mem_lem_54 (artin_galois_le_lem_2234 u)).2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ r.ne_zero))
    ((((ho D).2.1 _ (diff_prop_of_deriv_lem o polynomial_rings_prop_lem_664)).1).comp ((cont_matrix_det_mem_lem _).mono artin_galois_le_lem_2234) fun u => matrix_linear_mem_lem_2374 ρ sumDef_200) continuousOn_const inter_subset_left
    (Dense.open_subset_closure_inter (s := range matrix_linear_prop_of_prime_lem_26) (DenseRange.piMap fun _ => Rat.denseRange_cast) (IsOpen.connectedComponentIn (F := towerBound D ℝ)
      (isOpen_ne_fun ((continuous_const.sub cont_det_mem_lem).matrix_det.mul (continuous_const.add cont_det_mem_lem).matrix_det) continuous_const)))
  refine (T.ind {f} (LinearIndepOn.singleton linear_recurrence_eq_lem_96)).ne_zero (mem_singleton f) (funext fun x => ?_)
  obtain ⟨h1, h2, -⟩ := hc _ _ _ D.mem
  obtain ⟨r, t⟩ := matrix_linear_eq_lem_2972 o x
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := h1.surjOn (matrix_linear_mem_lem_2062 o x)
  show T.ev x f = 0
  rw [t, matrix_linear_le_lem_12 polynomial_rings_prop_lem_664, ← core_arithmetic_eq_lem_20322]
  refine mul_eq_zero_of_right _ (z (h2.isPreconnected.subset_connectedComponentIn ⟨zero_mem _, ?_⟩ (fun w q => ?_) u1))
  · rw [sum_eq_zero_lem_176, sq, mul_zero, sub_zero, mul_one]; exact D.mem.2
  · have := q.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ w ^ 2 = (1 - ad D.L ℝ w) * (1 + ad D.L ℝ w) by noncomm_ring, det_mul, det_mul] at this
    exact right_ne_zero_of_mul this
end PureShimura.SchemesCurvesNs.MatrixLinearNs1944
