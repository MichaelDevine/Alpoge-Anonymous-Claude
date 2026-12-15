import Proofs.MatrixLinear.MatrixLinearNs1352WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearNs1250
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352
open MvPowerSeries Finsupp

variable {σ A B : Type} [CommRing A] [CommRing B] {p : ℕ}

theorem core_arithmetic_mem_of_ideal_prime_lem (hp : p.Prime) {I : Ideal B} (h : (p : B) ∈ I) (a b : B) : (a + b) ^ p - (a ^ p + b ^ p) ∈ I := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
  rw [e, add_sub_cancel_left, mul_assoc, mul_assoc]
  exact I.mul_mem_right _ h

theorem IsWittSubspaceLtPred2 (h : MatrixLinearNs1720 p A) : MatrixLinearNs1720 p (MvPowerSeries σ A) := by
  rw [MatrixLinearNs1720, ← map_natCast (C : A →+* MvPowerSeries σ A)]
  exact ⟨ideal_coeff_eq_lem h.1, ideal_prop_lem_102 h.2⟩

theorem core_arithmetic_dvd_lem_164 {f : MvPowerSeries σ A} : (p : MvPowerSeries σ A) ∣ f ↔ ∀ d, (p : A) ∣ coeff d f := by
  rw [← map_natCast (C : A →+* MvPowerSeries σ A), coeff_iff_lem_80]

def matrix_linear_exists_lem (hp : p ≠ 0) (φ₀ : A →+* A) : MvPowerSeries σ A →+* MvPowerSeries σ A :=
  (expand p hp).toRingHom.comp (MvPowerSeries.map φ₀)
theorem core_arithmetic_ne_zero_lem_166 (hp : p ≠ 0) (φ₀ : A →+* A) (i : σ) : matrix_linear_exists_lem hp φ₀ (X i) = X i ^ p := by
  show expand p hp (MvPowerSeries.map φ₀ (X i)) = _
  rw [map_X, expand_X]
theorem artin_galois_eq_lem_1708 (hp : p ≠ 0) (φ₀ : A →+* A) (c : A) : matrix_linear_exists_lem hp φ₀ (C c : MvPowerSeries σ A) = C (φ₀ c) := by
  show expand p hp (MvPowerSeries.map φ₀ (C c)) = _
  rw [map_C, expand_C]

variable [Fintype σ] {φ₀ : A →+* A} {φ : MvPowerSeries σ A →+* MvPowerSeries σ A}

theorem lift (hp : p.Prime) (h : Lift p φ₀) (h1 : ∀ i, φ (X i) = X i ^ p) (h2 : ∀ c, φ (C c) = C (φ₀ c)) : Lift p φ := by
  let π := MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  have hπ : ∀ f, π f = 0 ↔ f ∈ Ideal.span {(p : MvPowerSeries σ A)} := fun f => by
    simp only [π, Ideal.mem_span_singleton, core_arithmetic_dvd_lem_164, MvPowerSeries.ext_iff, coeff_map, map_zero,
      Ideal.Quotient.eq_zero_iff_mem]
  refine fun f => (hπ _).1 (matrix_det_eq_lem_252 (I := IsIdealCoeffSumIffPred σ _) inferInstance (AddMonoidHom.mk' (fun f => π (φ f - f ^ p)) fun a b => ?_)
    (fun i => X i ^ p) (fun i => Ideal.pow_mem_of_mem _ (mvpoly_poly_mem_lem_184 i) _ hp.pos) (fun c => (hπ _).2 ?_) (fun i g => ?_) f)
  · have := (hπ _).2 (core_arithmetic_mem_of_ideal_prime_lem hp (Ideal.mem_span_singleton_self _) a b)
    simp only [map_sub, map_add] at this ⊢
    linear_combination -this
  · rw [h2, ← map_pow, ← map_sub, ← map_natCast (C : A →+* MvPowerSeries σ A), Ideal.mem_span_singleton]
    exact map_dvd _ (Ideal.mem_span_singleton.1 (h c))
  · show π _ = _ * π _
    rw [map_mul φ, h1, mul_pow, ← mul_sub, map_mul, map_pow, map_X]

theorem zmodZmodDef (hp : p.Prime) (h : Lift p φ₀) (r : IsCoreArithmeticDvdPred p A) : IsCoreArithmeticDvdPred p (MvPowerSeries σ A) := fun f hf =>
  core_arithmetic_dvd_lem_164.2 fun d => r _ (by
    have a := (dvd_sub_left hf).1 (Ideal.mem_span_singleton.1 (lift hp h (core_arithmetic_ne_zero_lem_166 hp.ne_zero φ₀) (artin_galois_eq_lem_1708 hp.ne_zero φ₀) f))
    have b : (p : A) ∣ φ₀ (coeff d f) := (core_arithmetic_dvd_lem_164.1 a (p • d)).trans (coeff_expand_smul p hp.ne_zero _ d).dvd
    exact (dvd_sub_right b).1 (Ideal.mem_span_singleton.1 (h _)))

theorem core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12 := fun p m A _ φ₀ hp h1 h2 => by
  refine ⟨⟨matrix_linear_exists_lem hp.ne_zero φ₀, ⟨h1, h2, core_arithmetic_ne_zero_lem_166 _ _, artin_galois_eq_lem_1708 _ _⟩, fun φ h => inj_eq_of_mvpoly_poly_lem (I := IsIdealCoeffSumIffPred _ A) inferInstance
      (fun i => h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (mvpoly_poly_mem_lem_184 i) _ hp.pos) (fun c => by rw [h.2.2.2, artin_galois_eq_lem_1708])
      fun i => by rw [h.2.2.1, core_arithmetic_ne_zero_lem_166]⟩, fun φ h => lift hp h2 h.2.2.1 h.2.2.2, IsWittSubspaceLtPred2 h1, zmodZmodDef hp h2,
    fun B _ I hI j τ hτ => ?_, inferInstance, ?_, IsWittSubspaceLtPred2 (σ := Unit) h1, matrix_linear_exists_lem (σ := Unit) hp.ne_zero φ₀,
    lift hp h2 (core_arithmetic_ne_zero_lem_166 _ _) (artin_galois_eq_lem_1708 _ _), core_arithmetic_ne_zero_lem_166 _ _ (), artin_galois_eq_lem_1708 _ _⟩
  · obtain ⟨f, a, b⟩ := convex_measure_exists_of_measurable_lem_2 hI j τ hτ
    exact ⟨f, ⟨RingHom.ext a, b⟩, fun g h => inj_eq_of_mvpoly_poly_lem hI (fun i => h.2 i ▸ hτ i)
      (fun c => (RingHom.congr_fun h.1 c).trans (a c).symm) fun i => (h.2 i).trans (b i).symm⟩
  · have := matrix_linear_prop_of_ideal_lem_24 (σ := Fin m) h1.2
    rwa [Ideal.map_span, Set.image_singleton, map_natCast, ← Ideal.span_insert] at this

theorem measurableDef_2 (hp : p.Prime) (h : Lift p φ₀) (hs : Function.Surjective φ₀) {I : Ideal B} (hI : IsAdicComplete I B)
    (hpI : (p : B) ∈ I) (x : MvPowerSeries σ A →+* B) (τ : σ → B) (hτ : ∀ i, τ i - x (X i) ∈ I) :
    ∃! x' : MvPowerSeries σ A →+* B, TensorLiouvilleNs16 I x x' ∧ ∀ i, x' (X i) = τ i := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun y y' a b => RingHom.ext fun f => sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 hI fun k => ?_)
  · obtain ⟨T, a, b⟩ := convex_measure_exists_of_measurable_lem_2 (matrix_linear_prop_of_ideal_lem_24 (σ := σ) (P := IsIdealCoeffSumIffPred σ A) inferInstance) (C.comp C) (fun i : σ => C (X i) + X i)
      fun i => add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mvpoly_poly_mem_lem_184 i))) (Ideal.mem_sup_right (mvpoly_poly_mem_lem_184 i))
    obtain ⟨E, c, d⟩ := convex_measure_exists_of_measurable_lem_2 hI x _ hτ
    have e : constantCoeff.comp T = RingHom.id _ :=
      (inj_eq_of_mvpoly_poly_lem (I := IsIdealCoeffSumIffPred σ A) inferInstance mvpoly_poly_mem_lem_184 (fun c => by simp [a]) fun i => by simp [b]).symm
    refine ⟨E.comp T, fun f => ?_, fun i => by simp [b, c, d]⟩
    obtain ⟨g, e', -⟩ := matrix_linear_exists_lem_22 (T f)
    rw [RingHom.comp_apply, e', map_add, c, show constantCoeff (T f) = f from RingHom.congr_fun e f, add_sub_cancel_left, map_sum]
    exact sum_mem fun i _ => by rw [map_mul, d]; exact I.mul_mem_right _ (hτ i)
  refine Ideal.pow_le_pow_right k.le_succ ?_
  induction k generalizing f with
  | zero => simpa using sub_mem (a.1 f) (b.1 f)
  | succ k ih =>
    obtain ⟨g, rfl⟩ := sum_prod_eq_lem_74 hp.ne_zero f
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun e _ => ?_
    simp only [map_mul, map_prod, map_pow, a.2, b.2, ← mul_sub]
    refine Ideal.mul_mem_left _ _ ?_
    choose u' hu using fun d => hs (coeff d (g e))
    obtain ⟨u, hu'⟩ := ideal_coeff_iff_lem_6 u'
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (lift hp h (core_arithmetic_ne_zero_lem_166 hp.ne_zero φ₀) (artin_galois_eq_lem_1708 hp.ne_zero φ₀) u)
    rw [← show MvPowerSeries.map φ₀ u = g e from MvPowerSeries.ext fun d => by rw [coeff_map, hu', hu],
      show expand p _ _ = _ from eq_add_of_sub_eq hr]
    obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp (y u - y' u) (y' u)
    rw [sub_add_cancel] at hs
    have c : (y u - y' u) ^ p ∈ I ^ (k + 1 + 1) := by
      have := Ideal.pow_mem_pow (ih u) p
      rw [← pow_mul] at this
      exact Ideal.pow_le_pow_right (by nlinarith [hp.two_le]) this
    convert add_mem (add_mem (matrix_linear_mem_lem_1880 hpI (ih r)) c) (Ideal.mul_mem_right (y' u * s) _ (matrix_linear_mem_lem_1880 hpI (ih u))) using 1
    simp only [map_add, map_mul, map_pow, map_natCast]
    linear_combination hs

end PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352
