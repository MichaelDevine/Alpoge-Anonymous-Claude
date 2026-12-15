module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.ArtinGaloisNs2254ArtinGaloisEq


@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2254
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_242 (a q : ℕ) {b : ℕ} (e : convexMeasureDef_696 D a) (h : convexMeasureDef_696 D b) : convexMeasureDef_696 D q :=
  fun k => (((e k).val + a * (h k).val : ℕ) : ZMod q)

def polynomialRingsDef_412 (q : ℕ) {s : ℕ} (w : convexMeasureDef_696 D s) : convexMeasureDef_696 D q := fun k => (((w k).val : ℕ) : ZMod q)

theorem artin_galois_lt_of_zmod_lem {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ hy

theorem artin_galois_prop_lem_2548 {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q) (e : convexMeasureDef_696 D a) (h : convexMeasureDef_696 D b) (k : D) :
    (zmodDef_242 (D := D) a q e h k).val = (e k).val + a * (h k).val := by
  unfold zmodDef_242
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← hab]
  exact artin_galois_lt_of_zmod_lem (ZMod.val_lt _) (ZMod.val_lt _)

theorem inj_eq_lem_394 {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) :
    Function.Injective (fun p : convexMeasureDef_696 D a × convexMeasureDef_696 D b => zmodDef_242 (D := D) a q p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ h_zmod_eq_hyp_14
  have core_arithmetic_eq_lem_15176 : ∀ k, (e k).val + a * (h k).val = (e' k).val + a * (h' k).val := fun k => by
    rw [← artin_galois_prop_lem_2548 hab, ← artin_galois_prop_lem_2548 hab]
    exact congrArg (fun f => (f k).val) h_zmod_eq_hyp_14
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 : ∀ k, (e k).val = (e' k).val := fun k => by
    have := congrArg (· % a) (core_arithmetic_eq_lem_15176 k)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have h2 : ∀ k, (h k).val = (h' k).val := fun k => by
    have := congrArg (· / a) (core_arithmetic_eq_lem_15176 k)
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  simp only [Prod.mk.injEq]
  exact ⟨funext fun k => ZMod.val_injective _ (h1 k), funext fun k => ZMod.val_injective _ (h2 k)⟩

def bijCardZmodDef {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) : convexMeasureDef_696 D a × convexMeasureDef_696 D b ≃ convexMeasureDef_696 D q :=
  Equiv.ofBijective (fun p => zmodDef_242 a q p.1 p.2) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨inj_eq_lem_394 hab, by simp [Fintype.card_prod, ZMod.card, ← mul_pow, hab]⟩)

theorem artin_galois_eq_lem_760 (bs : Module.Basis D ℤ O) {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q)
    (e : convexMeasureDef_696 D a) (h : convexMeasureDef_696 D b) : AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (zmodDef_242 a q e h) = AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs e + (a : O) * AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs h := by
  simp only [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, artin_galois_prop_lem_2548 hab, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_smul, mul_smul]
  simp only [zsmul_eq_mul, Int.cast_natCast]

variable {q s a b : ℕ} [NeZero q] [NeZero s] [NeZero a] [NeZero b]

def artinGaloisDef_248 (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) (d : convexMeasureDef_696 D q) (w : convexMeasureDef_696 D s) : convexMeasureDef_696 D a :=
  fun k => ZMod.castHom haq (ZMod a) (d k) + ZMod.castHom convex_measure_prop_lem_1812 (ZMod a) (w k)

theorem zmod_eq_lem_852 {n : ℕ} [NeZero n] (h : a ∣ n) (y : ZMod n) :
    ZMod.castHom h (ZMod a) y = ((y.val : ℕ) : ZMod a) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def linear_recurrence_eq_lem_6 (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) :
    (convexMeasureDef_696 D q × convexMeasureDef_696 D s × convexMeasureDef_696 D b × convexMeasureDef_696 D b) →+ (convexMeasureDef_696 D a × convexMeasureDef_696 D b × convexMeasureDef_696 D b × (Unit → convexMeasureDef_696 D q)) :=
  AddMonoidHom.mk' (fun x => (artinGaloisDef_248 haq convex_measure_prop_lem_1812 x.1 x.2.1, x.2.2.1, x.2.2.2, fun _ => x.1)) (by
    intro x y
    ext <;> simp [artinGaloisDef_248, map_add] <;> abel)

theorem surj_zmod_eq_lem (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) : Function.Surjective (linear_recurrence_eq_lem_6 (D := D) (b := b) haq convex_measure_prop_lem_1812) := by
  rintro ⟨e, h1, h2, d⟩
  refine ⟨(d (), fun k => Classical.choose (ZMod.castHom_surjective convex_measure_prop_lem_1812 (e k - ZMod.castHom haq _ (d () k))),
    h1, h2), ?_⟩
  show (artinGaloisDef_248 haq convex_measure_prop_lem_1812 (d ()) _, h1, h2, fun _ => d ()) = (e, h1, h2, d)
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext rfl rfl))
  simp only [artinGaloisDef_248]
  rw [Classical.choose_spec (ZMod.castHom_surjective convex_measure_prop_lem_1812 (e k - ZMod.castHom haq _ (d () k)))]
  abel

def linear_recurrence_eq_lem_10 (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) (π : convexMeasureDef_696 D b × convexMeasureDef_696 D b →+ convexMeasureDef_696 D b) :
    (convexMeasureDef_696 D q × convexMeasureDef_696 D s × convexMeasureDef_696 D b × convexMeasureDef_696 D b) →+ (convexMeasureDef_696 D s × convexMeasureDef_696 D a × convexMeasureDef_696 D b) :=
  AddMonoidHom.mk' (fun x => (x.2.1, artinGaloisDef_248 haq convex_measure_prop_lem_1812 x.1 x.2.1, π x.2.2)) (by
    intro x y
    ext <;> simp [artinGaloisDef_248, map_add] <;> abel)

theorem surj_prop_lem_30 (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) (π : convexMeasureDef_696 D b × convexMeasureDef_696 D b →+ convexMeasureDef_696 D b)
    (hπ : Function.Surjective π) : Function.Surjective (linear_recurrence_eq_lem_10 (D := D) haq convex_measure_prop_lem_1812 π) := by
  rintro ⟨w, e, h⟩
  obtain ⟨hh, rfl⟩ := hπ h
  refine ⟨(fun k => Classical.choose (ZMod.castHom_surjective haq (e k - ZMod.castHom convex_measure_prop_lem_1812 _ (w k))), w, hh), ?_⟩
  show (w, artinGaloisDef_248 haq convex_measure_prop_lem_1812 _ w, π hh) = (w, e, π hh)
  simp only [Prod.mk.injEq, and_true, true_and]
  funext k
  simp only [artinGaloisDef_248]
  rw [Classical.choose_spec (ZMod.castHom_surjective haq (e k - ZMod.castHom convex_measure_prop_lem_1812 _ (w k)))]
  abel

def linear_recurrence_eq_lem_228 : (convexMeasureDef_696 D q × convexMeasureDef_696 D s × convexMeasureDef_696 D b × convexMeasureDef_696 D b) →+ (convexMeasureDef_696 D s × convexMeasureDef_696 D q) :=
  AddMonoidHom.mk' (fun x => (x.2.1, x.1)) (by intro x y; rfl)

theorem surj_dvd_lem : Function.Surjective (linear_recurrence_eq_lem_228 (D := D) (q := q) (s := s) (b := b)) := by
  rintro ⟨w, d⟩
  exact ⟨(d, w, 0, 0), rfl⟩

def artin_galois_eq_lem_8148 (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) (U : towerBound → convexMeasureDef_696 D q × convexMeasureDef_696 D s × convexMeasureDef_696 D b × convexMeasureDef_696 D b) : towerBound → convexMeasureDef_696 D a :=
  fun ω => artinGaloisDef_248 haq convex_measure_prop_lem_1812 (U ω).1 (U ω).2.1

def core_arithmetic_eq_lem_8390 (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) (π : convexMeasureDef_696 D b × convexMeasureDef_696 D b →+ convexMeasureDef_696 D b)
    (U : towerBound → convexMeasureDef_696 D q × convexMeasureDef_696 D s × convexMeasureDef_696 D b × convexMeasureDef_696 D b) : towerBound → convexMeasureDef_696 D q :=
  fun ω => zmodDef_242 a q (artin_galois_eq_lem_8148 haq convex_measure_prop_lem_1812 U ω) (π (U ω).2.2)

def artinGaloisDef_1498 (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) (π : convexMeasureDef_696 D b × convexMeasureDef_696 D b →+ convexMeasureDef_696 D b)
    (U : towerBound → convexMeasureDef_696 D q × convexMeasureDef_696 D s × convexMeasureDef_696 D b × convexMeasureDef_696 D b) : towerBound → convexMeasureDef_696 D q :=
  fun ω => core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U ω - polynomialRingsDef_412 q (U ω).2.1

theorem artin_galois_eq_lem_34 (bs : Module.Basis D ℤ O) (haq : a ∣ q) (convex_measure_prop_lem_1812 : a ∣ s) (hab : a * b = q)
    {U : towerBound → convexMeasureDef_696 D q × convexMeasureDef_696 D s × convexMeasureDef_696 D b × convexMeasureDef_696 D b} (hU : MatrixLinearNs1134 U)
    (π : convexMeasureDef_696 D b × convexMeasureDef_696 D b →+ convexMeasureDef_696 D b) (hπ : Function.Surjective π) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (U ω).2.1) (core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U)) ∧
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (U ω).2.1) (artinGaloisDef_1498 haq convex_measure_prop_lem_1812 π U)) ∧
    (∀ ω, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U ω) = AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (artin_galois_eq_lem_8148 haq convex_measure_prop_lem_1812 U ω) + (a : O) * AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (π (U ω).2.2)) ∧
    (∀ ω, zmodDef_370 bs a (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (U ω).1) = zmodDef_370 bs a (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (artinGaloisDef_1498 haq convex_measure_prop_lem_1812 π U ω))) ∧
    card_abs_prod_le_lem (fun ω => AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U ω) ≠ AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (U ω).2.1 + 1 * AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (artinGaloisDef_1498 haq convex_measure_prop_lem_1812 π U ω)) ≤
      Fintype.card D * s / q := by
  have h0 : MatrixLinearNs1134 (fun ω => ((U ω).2.1, artin_galois_eq_lem_8148 haq convex_measure_prop_lem_1812 U ω, π (U ω).2.2)) :=
    MatrixLinearNs1134.comp hU (convex_measure_prop_of_surj_lem_8 (linear_recurrence_eq_lem_10 haq convex_measure_prop_lem_1812 π) (surj_prop_lem_30 haq convex_measure_prop_lem_1812 π hπ))
  have hi : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (U ω).2.1) (core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U)) :=
    convex_measure_eq_lem_4042 h0 ((Equiv.refl _).prodCongr (bijCardZmodDef hab))
  have hii : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (U ω).2.1) (artinGaloisDef_1498 haq convex_measure_prop_lem_1812 π U)) :=
    convex_measure_eq_lem_4042 hi (Equiv.prodShear (Equiv.refl _) fun w => Equiv.subRight (polynomialRingsDef_412 q w))
  refine ⟨hi, hii, fun ω => artin_galois_eq_lem_760 bs hab _ _, fun ω => ?_, ?_⟩
  · rw [zmod_eq_lem_198, zmod_eq_lem_198]
    funext k
    rw [← zmod_eq_lem_852 haq, ← zmod_eq_lem_852 haq]
    have e1 : ZMod.castHom haq (ZMod a) (artinGaloisDef_1498 haq convex_measure_prop_lem_1812 π U ω k) =
        ZMod.castHom haq (ZMod a) (core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U ω k) - ZMod.castHom convex_measure_prop_lem_1812 (ZMod a) ((U ω).2.1 k) := by
      show ZMod.castHom haq (ZMod a) (core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U ω k - polynomialRingsDef_412 q (U ω).2.1 k) = _
      rw [map_sub, zmod_eq_lem_852 convex_measure_prop_lem_1812]
      congr 1
      exact map_natCast _ _
    have e2 : ZMod.castHom haq (ZMod a) (core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U ω k) = artin_galois_eq_lem_8148 haq convex_measure_prop_lem_1812 U ω k := by
      show ZMod.castHom haq (ZMod a)
        ((((artin_galois_eq_lem_8148 haq convex_measure_prop_lem_1812 U ω k).val + a * ((π (U ω).2.2) k).val : ℕ) : ZMod q)) = _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [e1, e2]
    simp only [artin_galois_eq_lem_8148, artinGaloisDef_248]
    abel
  · obtain ⟨-, h_step_hyp_36800, hind⟩ := convex_measure_iff_lem_102.1 hii
    have key := AnalyticZeroFree.Field.card_ne_lem_10 bs h_step_hyp_36800 (t := fun ω => AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (U ω).2.1)
      (hind.symm.mono (fun ω ω' h => h) (fun ω ω' h => congrArg (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs) h))
      (B := s) (fun ω => zmod_le_lem_8 bs _)
    refine le_trans (le_of_eq ?_) key
    refine convex_measure_eq_zero_lem_322 fun ω => ?_
    have h_coeff_eq_hyp_48 : coreArithmeticDef_818 bs (artinGaloisDef_1498 haq convex_measure_prop_lem_1812 π U ω) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (U ω).2.1) = core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 π U ω := by
      funext k
      simp only [coreArithmeticDef_818, zmod_eq_lem_198, Pi.add_apply, artinGaloisDef_1498, Pi.sub_apply, polynomialRingsDef_412, sub_add_cancel]
    rw [h_coeff_eq_hyp_48, one_mul, add_comm (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs (U ω).2.1)]

end ArtinGaloisNs2254

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
theorem matrixDef_10 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.SchemesCurvesNs40 m r E.top →
      ∃ (D D₁ D₂ A₁ A₂ : towerBound → convexMeasureDef_696 E.w.D E.top) (W : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 E.υ))
        (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H₁ H₂ : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
        MatrixLinearNs1134 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun _ : Unit => D ω)) ∧ MatrixLinearNs1134 A₁ ∧ MatrixLinearNs1134 A₂ ∧
        card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A₁ ω ≠ E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H₁ ω) ≤ E.sc.τ / 4 ∧
        card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A₂ ω ≠ E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H₂ ω) ≤ E.sc.τ / 4 ∧
        MatrixLinearNs1134 D ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W D) ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W D₁) ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W D₂) ∧
        card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r D ω ≠ E.tensor_liouville_le_lem_2 r D₁ ω) ≤ E.sc.τ / 8 ∧
        card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r D ω ≠ E.tensor_liouville_le_lem_2 r D₂ ω) ≤ E.sc.τ / 8 ∧
        card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A₁ ω ≠ E.w.artinGaloisDef_1058 1 W ω + 1 * E.w.artinGaloisDef_1058 1 D₁ ω) ≤ E.sc.τ / 8 ∧
        card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A₂ ω ≠ E.w.artinGaloisDef_1058 1 W ω + 1 * E.w.artinGaloisDef_1058 1 D₂ ω) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, ?_⟩
  intro E hE m r a _ _ _ _ _ hS
  have hP1 : 1 < E.P := lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742
  have matrix_linear_eq_lem_5150 : r + E.υ * 2 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : E.P ^ r * E.Υ ^ 2 ≤ E.top := hS.2.1
    simp only [SchemesCurvesNs564.Υ, SchemesCurvesNs564.top] at h
    rw [← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hP1).1 h
  have haq : E.P ^ r ∣ E.top := pow_dvd_pow _ (by omega)
  have convex_measure_prop_lem_1812 : E.P ^ r ∣ E.artinGaloisDef_740 E.υ := pow_dvd_pow _ (by omega)
  have hab : E.P ^ r * E.artinGaloisDef_740 r = E.top := by
    simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top]
    rw [← pow_add]
    congr 1
    omega
  have h_step_hyp_22162 : E.artinGaloisDef_740 E.υ * E.Υ = E.top := by
    simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top, SchemesCurvesNs564.Υ]
    rw [← pow_add]
    congr 1
    omega
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨U, -, -, hU, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62
    (convexMeasureDef_696 E.w.D E.top × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 E.υ) × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) ∅
  obtain ⟨hA1, hD1, h_step_hyp_30022, h_step_hyp_54514, hw1⟩ :=
    ArtinGaloisNs2254.artin_galois_eq_lem_34 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) haq convex_measure_prop_lem_1812 hab hU (AddMonoidHom.fst _ _) Prod.fst_surjective
  obtain ⟨hA2, val_fld_5152, h_step_hyp_1994, h_step_hyp_29408, core_arithmetic_exists_lem_718⟩ :=
    ArtinGaloisNs2254.artin_galois_eq_lem_34 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) haq convex_measure_prop_lem_1812 hab hU (AddMonoidHom.snd _ _) Prod.snd_surjective
  have h_le_hyp_4372 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (U ω).2.1) (fun ω => (U ω).1)) :=
    MatrixLinearNs1134.comp hU (convex_measure_prop_of_surj_lem_8 ArtinGaloisNs2254.linear_recurrence_eq_lem_228 ArtinGaloisNs2254.surj_dvd_lem)
  have hτ := E.sc.core_arithmetic_lt_lem_244
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, h_le_hyp_10306, -⟩, -⟩ := E.exp_eventually_lem_18
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hβ : E.sc.T ≤ E.g.β :=
    le_trans (by simpa using pow_le_pow_right₀ val_fld_5822 hE.1) h_step_hyp_55652
  have h_le_hyp_5008 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (by simpa using pow_le_pow_right₀ h_le_hyp_5008 hE.1) h_le_hyp_10306
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_pow_self hP1).le
  have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
  have h_step_hyp_60940 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by linarith [E.pow_le]
  have h_step_hyp_38728 : 1 ≤ E.sc.τ * E.g.β := by
    have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
    have := mul_le_mul_of_nonneg_right h_mem_hyp_2884 h_ne_zero_hyp_1696.le
    rwa [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'] at this
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    simpa [SchemesCurvesNs564.Υ] using this
  have h_dvd_hyp_98 : 8 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    have h_le_hyp_13430 : 8 ≤ E.sc.lo := by nlinarith
    have h1 : E.sc.T ≤ E.sc.τ * (E.g.β * E.sc.T) := by nlinarith
    have h2 : E.sc.T * E.sc.lo ≤ E.sc.τ * E.sc.lo ^ 2 := by nlinarith
    nlinarith
  have hbound : (Fintype.card E.w.D : ℝ) * (E.artinGaloisDef_740 E.υ : ℕ) / (E.top : ℕ) ≤ E.sc.τ / 8 := by
    have hs0 : (0 : ℝ) < (E.artinGaloisDef_740 E.υ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq : ((E.top : ℕ) : ℝ) = (E.artinGaloisDef_740 E.υ : ℕ) * (E.Υ : ℕ) := by rw [← h_step_hyp_22162]; push_cast; ring
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (E.top : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442, hq]
    nlinarith [mul_le_mul_of_nonneg_left h_dvd_hyp_98 hs0.le]
  refine ⟨fun ω => (U ω).1, ArtinGaloisNs2254.artinGaloisDef_1498 haq convex_measure_prop_lem_1812 (AddMonoidHom.fst _ _) U,
    ArtinGaloisNs2254.artinGaloisDef_1498 haq convex_measure_prop_lem_1812 (AddMonoidHom.snd _ _) U, ArtinGaloisNs2254.core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 (AddMonoidHom.fst _ _) U,
    ArtinGaloisNs2254.core_arithmetic_eq_lem_8390 haq convex_measure_prop_lem_1812 (AddMonoidHom.snd _ _) U, fun ω => (U ω).2.1, ArtinGaloisNs2254.artin_galois_eq_lem_8148 haq convex_measure_prop_lem_1812 U,
    fun ω => (U ω).2.2.1, fun ω => (U ω).2.2.2,
    MatrixLinearNs1134.comp hU (convex_measure_prop_of_surj_lem_8 (ArtinGaloisNs2254.linear_recurrence_eq_lem_6 haq convex_measure_prop_lem_1812) (ArtinGaloisNs2254.surj_zmod_eq_lem haq convex_measure_prop_lem_1812)),
    convex_measure_eq_lem_7358 hA1, convex_measure_eq_lem_7358 hA2, ?_, ?_, convex_measure_eq_lem_7358 h_le_hyp_4372, h_le_hyp_4372, hD1, val_fld_5152, ?_, ?_,
    hw1.trans hbound, core_arithmetic_exists_lem_718.trans hbound⟩
  · rw [convex_measure_eq_zero_lem_50 fun ω h => h (h_step_hyp_30022 ω)]; positivity
  · rw [convex_measure_eq_zero_lem_50 fun ω h => h (h_step_hyp_1994 ω)]; positivity
  · rw [convex_measure_eq_zero_lem_50 fun ω h => h (h_step_hyp_54514 ω)]; positivity
  · rw [convex_measure_eq_zero_lem_50 fun ω h => h (h_step_hyp_29408 ω)]; positivity

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072

end
