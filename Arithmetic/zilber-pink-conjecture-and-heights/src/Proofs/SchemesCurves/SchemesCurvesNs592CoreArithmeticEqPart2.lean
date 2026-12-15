import Proofs.CoreArithmetic.SchemesCurvesNs592MatrixLinearEq
import Proofs.SchemesCurves.SchemesCurvesNs592CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : CoreArithmeticNs1920 n A}
variable {T : Type} [CommRing T] {i : A →+* B} {φ : A →+* A} {ψ : B →+* B} {χ : T →+* T}

theorem pm (f : A →+* B) : polynomial_rings_eq_lem_4420 p A ≤ (polynomial_rings_eq_lem_4420 p B).comap f := (Ideal.span_singleton_le_iff_mem _).2 (by
  rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem core_arithmetic_eq_zero_lem_70 (z : (p : B) = 0) (f : A →+* B) : ∀ a ∈ polynomial_rings_eq_lem_4420 p A, f a = 0 := fun a g => by simpa [polynomial_rings_eq_lem_4420, z] using pm f g
theorem schemes_curves_eq_lem_3090 : SchemesCurvesNs418 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem schemes_curves_eq_lem_3998 {i' : B →+* T} (h : SchemesCurvesNs418 p i) (h' : SchemesCurvesNs418 p i') : SchemesCurvesNs418 p (i'.comp i) :=
  let ⟨f, a, b⟩ := h; let ⟨f', a', b'⟩ := h'
  ⟨f'.comp f, RingHom.Etale.stableUnderComposition f f' a a', by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, b', RingHom.comp_assoc]⟩
theorem artin_galois_eq_lem_64 (l : Lift p φ) (i : A →+* B) (x) : mk (polynomial_rings_eq_lem_4420 p B) (i (φ x)) = mk _ (i x) ^ p := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]; exact pm i (l x)
theorem schemes_curves_eq_of_prime_lem_2 (el : IsIdealExistsPred70) (hp : p.Prime) (P : MatrixLinearNs1720 p B) (e : SchemesCurvesNs418 p i) (Q : MatrixLinearNs1720 p T) {z z' : B →+* T} (h : z.comp i = z'.comp i)
    (h' : (mk (polynomial_rings_eq_lem_4420 p T)).comp z = (mk _).comp z') : z = z' :=
  (el p _ _ T i hp P e _ Q.2 (Ideal.mem_span_singleton_self _) (z'.comp i) ((mk _).comp z') rfl).unique ⟨h', h⟩ ⟨rfl, rfl⟩
theorem schemes_curves_eq_of_prime_lem_4 (el : IsIdealExistsPred70) (hp : p.Prime) (P : MatrixLinearNs1720 p B) (e : SchemesCurvesNs418 p i) (Q : MatrixLinearNs1720 p T) (l : Lift p ψ) (l' : Lift p χ)
    (c : ψ.comp i = i.comp φ) {z : B →+* T} (c' : χ.comp (z.comp i) = (z.comp i).comp φ) : χ.comp z = z.comp ψ :=
  schemes_curves_eq_of_prime_lem_2 el hp P e Q (c'.trans (congrArg z.comp c).symm)
    (RingHom.ext fun x => (artin_galois_eq_lem_64 l' (RingHom.id T) (z x)).trans (artin_galois_eq_lem_64 l z x).symm)
theorem schemes_curves_exists_of_prime_lem_2 (el : IsIdealExistsPred70) (hp : p.Prime) (P : MatrixLinearNs1720 p B) (e : SchemesCurvesNs418 p i) (l : Lift p φ) : ∃ ψ, Lift p ψ ∧ ψ.comp i = i.comp φ :=
  let ⟨ψ, ⟨a, b⟩, _⟩ := el p _ _ B i hp P e _ P.2 (Ideal.mem_span_singleton_self _) (i.comp φ) ((core_arithmetic_eq_lem_3584 hp mvpoly_poly_ideal_eq_zero_lem_12).comp (mk _))
    (RingHom.ext fun x => (artin_galois_eq_lem_64 l i x).symm)
  ⟨ψ, fun x => Ideal.Quotient.eq.1 ((DFunLike.congr_fun a x).trans (map_pow (mk _) x p).symm), b⟩
theorem up (ex : IsArtinGaloisExistsPred496) (P : MatrixLinearNs1720 p A) {f : A ⧸ polynomial_rings_eq_lem_4420 p A →+* T} (e : f.Etale) (artin_galois_mem_lem_526 : f.Finite) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (q : B →+* T) (r : T →+* B ⧸ polynomial_rings_eq_lem_4420 p B), MatrixLinearNs1720 p B ∧ SchemesCurvesNs418 p i ∧ i.Finite ∧ Function.Surjective q ∧ q.comp i = f.comp (mk _) ∧
      r.comp q = mk _ := by
  obtain ⟨B, _, i, q, Q, s, k, c⟩ := ex p A T f P.1 e
  let E : (B ⧸ polynomial_rings_eq_lem_4420 p B) ≃+* T := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  have coreArithmeticDef_224 : E.symm.toRingHom.comp q = mk _ := RingHom.ext fun x => E.symm_apply_apply (mk _ x)
  have t : (E.symm.toRingHom.comp f).comp (mk _) = (mk _).comp i := by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, coreArithmeticDef_224]
  exact ⟨B, _, i, q, _, Q, ⟨_, RingHom.Etale.stableUnderComposition _ _ e (.of_bijective E.symm.bijective), t⟩, schemes_curves_finite_lem_6 i P.2 Q.2
    (t ▸ ((RingHom.Finite.of_surjective _ E.symm.surjective).comp artin_galois_mem_lem_526).comp (.of_surjective _ Ideal.Quotient.mk_surjective)), s, c, coreArithmeticDef_224⟩

structure CoreArithmeticNs1946 (p : ℕ) (H : ArtinGaloisNs1828 n l) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) (φ : A →+* A) (u : CoreArithmeticNs1920 n A) (j k : ℕ) (i : A →+* B) (ψ : B →+* B) (h : CoreArithmeticNs1920 n B) :
    Prop where
  pad : MatrixLinearNs1720 p B
  measurableDef_2 : SchemesCurvesNs418 p i
  fin : i.Finite
  mvpoly_poly_le_of_submodule_lem : Lift p ψ
  polynomialRingsDef_124 : ψ.comp i = i.comp φ
  aut : IsArtinGaloisNeZeroPred6 H Λ h
  one : LinearRecurrenceNatNs8 p j h 1
  eq : LinearRecurrenceNatNs8 p k (h.map ψ * u.map i) h
  artin_galois_eq_of_matrix_lem : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 →
    ∃ f' : B →+* F, f'.comp i = f ∧ h.map f' ∈ G H ⊤ (⊤ : Subring F)
  un : ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε, MatrixLinearNs1720 p T → Lift p χ → χ.comp y = y.comp φ → IsArtinGaloisNeZeroPred6 H Λ ε → LinearRecurrenceNatNs8 p j ε 1 →
    LinearRecurrenceNatNs8 p k (ε.map χ * u.map y) ε → ∃! z : B →+* T, z.comp i = y ∧ LinearRecurrenceNatNs8 p k (h.map z) ε
theorem matrix_prime_eq_lem_4 (f : A →+* B) : (1 : CoreArithmeticNs1920 n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem CoreArithmeticNs1946.comp (el : IsIdealExistsPred70) (hp : p.Prime) {u h u' h'} {i' : B →+* T} (a : CoreArithmeticNs1946 p H Λ φ u 0 k i ψ h) (b : CoreArithmeticNs1946 p H Λ ψ u' k (k + 1) i' χ h')
    (e : u' * h = h.map ψ * u.map i) : CoreArithmeticNs1946 p H Λ φ u 0 (k + 1) (i'.comp i) χ (h' * h.map i') := by
  have t : ∀ {S : Type} [CommRing S] {χ : S →+* S} {z : B →+* S} (ε : CoreArithmeticNs1920 n S), χ.comp z = z.comp ψ →
      (ε * h.map z).map χ * u.map (z.comp i) = ε.map χ * u'.map z * h.map z := fun {S} _ χ z ε c => by
    have : (h.map z).map χ = (h.map ψ).map z := Matrix.ext fun _ _ => DFunLike.congr_fun c _
    rw [Matrix.map_mul, mul_assoc, mul_assoc, ← Matrix.map_mul (f := z), e, Matrix.map_mul, this]; rfl
  refine ⟨b.pad, schemes_curves_eq_lem_3998 a.measurableDef_2 b.measurableDef_2, b.fin.comp a.fin, b.mvpoly_poly_le_of_submodule_lem, (congrArg (·.comp i) b.polynomialRingsDef_124).trans (congrArg i'.comp a.polynomialRingsDef_124),
    linear_recurrence_eq_lem_954 b.aut (polynomial_rings_prop_lem_392 a.aut _), ideal_det_eq_lem_4, t h' b.polynomialRingsDef_124 ▸ matrix_linear_eq_lem_13306 b.eq core_arithmetic_eq_lem_17228, fun F _ _ f z => ?_, fun S _ χ y ε P l c v _ w => ?_⟩
  · obtain ⟨f, rfl, x⟩ := a.artin_galois_eq_of_matrix_lem F f z
    obtain ⟨f, rfl, x'⟩ := b.artin_galois_eq_of_matrix_lem F f z
    exact ⟨f, rfl, by rw [Matrix.map_mul]; exact mul_mem x' x⟩
  obtain ⟨z, ⟨rfl, matrix_linear_ne_zero_lem_38⟩, mvpolyPolyDef_1280⟩ := a.un S χ y ε P l c v ideal_det_eq_lem_4 (ideal_eq_lem_292 k.le_succ w)
  have c' := schemes_curves_eq_of_prime_lem_4 el hp a.pad a.measurableDef_2 P a.mvpoly_poly_le_of_submodule_lem l a.polynomialRingsDef_124 c
  have az := polynomial_rings_prop_lem_392 a.aut z
  obtain ⟨ε, v', rfl⟩ : ∃ ε', IsArtinGaloisNeZeroPred6 H Λ ε' ∧ ε' * h.map z = ε := ⟨_, linear_recurrence_eq_lem_954 v (linear_recurrence_eq_lem_872 az), nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 az)⟩
  rw [t ε c'] at w
  obtain ⟨z', ⟨core_arithmetic_le_lem_1694, y2⟩, log_eventually_fld⟩ := b.un S χ z ε P l c' v' (core_arithmetic_eq_of_det_lem_2 (det_eq_of_matrix_lem_126 az) (by rw [one_mul]; exact polynomial_rings_eq_lem_6320 matrix_linear_ne_zero_lem_38)) (core_arithmetic_eq_of_det_lem_2 (det_eq_of_matrix_lem_126 az) w)
  refine ⟨z', ⟨congrArg (·.comp i) core_arithmetic_le_lem_1694, by rw [Matrix.map_mul]; exact matrix_linear_eq_lem_13306 y2 (core_arithmetic_le_lem_1694 ▸ core_arithmetic_eq_lem_17228)⟩, fun h_step_hyp_54474 ⟨x1, core_arithmetic_le_lem_5742⟩ => ?_⟩
  rw [Matrix.map_mul] at core_arithmetic_le_lem_5742
  have o := matrix_linear_eq_lem_13306 (sum_eq_of_matrix_lem_222 b.one h_step_hyp_54474) (core_arithmetic_eq_lem_17228 (g := (h.map i').map h_step_hyp_54474))
  rw [matrix_prime_eq_lem_4, one_mul] at o
  obtain rfl : h_step_hyp_54474.comp i' = z := mvpolyPolyDef_1280 _ ⟨x1, polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6320 o) (ideal_eq_lem_292 k.le_succ core_arithmetic_le_lem_5742)⟩
  exact log_eventually_fld _ ⟨rfl, core_arithmetic_eq_of_det_lem_2 (det_eq_of_matrix_lem_126 az) core_arithmetic_le_lem_5742⟩

def IsMatrixSumEqPred2 (p k c : ℕ) (v : CoreArithmeticNs1920 n A) : CoreArithmeticNs1920 n A := (c : A) • 1 + (p : A) ^ k • v
theorem matrix_iff_lem_104 (v : CoreArithmeticNs1920 n A) (f : A →+* B) : (IsMatrixSumEqPred2 p k c v).map f = IsMatrixSumEqPred2 p k c (v.map f) := Matrix.ext fun a b => by
  simp [IsMatrixSumEqPred2, one_apply, apply_ite f]
theorem ideal_matrix_prime_iff_lem (r : IsRegular (p : A)) : LinearRecurrenceNatNs8 p (k + 1) (IsMatrixSumEqPred2 p k c g) (IsMatrixSumEqPred2 p k c g') ↔ g.map (mk (polynomial_rings_eq_lem_4420 p A)) = g'.map (mk _) := by
  refine (forall₂_congr fun a b => ?_).trans Matrix.ext_iff
  rw [IsMatrixSumEqPred2, IsMatrixSumEqPred2, add_sub_add_left_eq_sub, ← smul_sub]
  exact (ideal_matrix_iff_lem_2 r).trans Ideal.Quotient.eq.symm
theorem rel (ex : IsArtinGaloisExistsPred496) (el : IsIdealExistsPred70) (hp : p.Prime) (γ : MatrixLinearNs2206 H A) (P : MatrixLinearNs1720 p A) (l : Lift p φ) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], CoreArithmeticNs1920 n T → ι → CoreArithmeticNs1920 n T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u₀ u₁ w : CoreArithmeticNs1920 n A} (sumDef_606 : u₀ * u₁ = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (p : T) = 0 → (∀ s, e T v s = 0) → ∀ s, e T (v * u₀.map y + w.map y) s = 0)
    (ms : ∀ (T : Type) [CommRing T] (y : A →+* T) v, LinearRecurrenceNatNs8 p (k + 1) (IsMatrixSumEqPred2 p k c v * u.map y) (IsMatrixSumEqPred2 p k c (v * u₀.map y + w.map y)))
    (xa : ∀ (T : Type) [CommRing T] (v : CoreArithmeticNs1920 n T), MatrixLinearNs2206 H T → MatrixLinearNs1720 p T →
      (IsArtinGaloisNeZeroPred6 H Λ ((IsMatrixSumEqPred2 p k c v).map (mk (span {(p : T) ^ (k + 1)}))) ↔ ∀ s, e _ (v.map (mk (polynomial_rings_eq_lem_4420 p T))) s = 0))
    (one : ∀ (T : Type) [CommRing T], LinearRecurrenceNatNs8 p k 1 ((c : T) • (1 : CoreArithmeticNs1920 n T)))
    (artin_galois_eq_of_matrix_lem : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 → ∃ v, (∀ s, e F v s = 0) ∧
      v.map (· ^ p) * u₀.map f + w.map f = v ∧ IsMatrixSumEqPred2 p k c v ∈ G H ⊤ (⊤ : Subring F)) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : CoreArithmeticNs1920 n B), CoreArithmeticNs1946 p H Λ φ u k (k + 1) i ψ h := by
  obtain ⟨B₀, _, f, h₀, measurableDef_2, artin_galois_mem_lem_526, x0, e0, un⟩ := matrix_linear_exists_of_mvpoly_poly_lem_46 hp mvpoly_poly_ideal_eq_zero_lem_12 e nat (u := u₀.map (mk _)) (u' := u₁.map (mk _)) (w := w.map (mk _))
    (by rw [← Matrix.map_mul, sumDef_606, matrix_prime_eq_lem_4]) fun T _ y v => st T (y.comp (mk _)) v (schemes_curves_eq_zero_lem_156 mvpoly_poly_ideal_eq_zero_lem_12 y)
  obtain ⟨B, _, i, q, r, Q, et', h_submodule_eq_hyp_18, sq, sumDef_142, coreArithmeticDef_224⟩ := up ex P measurableDef_2 artin_galois_mem_lem_526
  obtain ⟨ψ, h_eq_hyp_9542, h_step_hyp_31174⟩ := schemes_curves_exists_of_prime_lem_2 el hp Q et' l
  obtain ⟨v, rfl⟩ : ∃ v : CoreArithmeticNs1920 n B, v.map q = h₀ := by
    choose t ht using fun a b => sq (h₀ a b)
    exact ⟨of t, Matrix.ext ht⟩
  have polynomialRingsDef_1212 : v.map (mk (polynomial_rings_eq_lem_4420 p B)) = (v.map q).map r := by rw [← coreArithmeticDef_224]; rfl
  obtain ⟨h, absSumDef_22, hh⟩ := core_arithmetic_exists_lem_868 (γ.map i) Q ((xa B v (γ.map i) Q).2 fun s => by rw [polynomialRingsDef_1212, nat, x0, Matrix.map_zero _ (map_zero _)])
  have IsCoreArithmeticLePred110 : ∀ {T : Type} [CommRing T] {χ : T →+* T} (y : A →+* T) {ε x : CoreArithmeticNs1920 n T}, MatrixLinearNs1720 p T → Lift p χ → LinearRecurrenceNatNs8 p (k + 1) ε (IsMatrixSumEqPred2 p k c x) →
      (LinearRecurrenceNatNs8 p (k + 1) (ε.map χ * u.map y) ε ↔ (x.map (mk (polynomial_rings_eq_lem_4420 p T))).map (· ^ p) * u₀.map ((mk _).comp y) + w.map ((mk _).comp y) =
        x.map (mk _)) := fun {T} _ χ y ε x P l a => by
    have b := polynomial_rings_eq_lem_6474 (matrix_linear_eq_lem_13306 (matrix_iff_lem_104 x χ ▸ sum_eq_of_matrix_lem_222 a χ) core_arithmetic_eq_lem_17228) (ms T y _)
    have : (x.map χ).map (mk (polynomial_rings_eq_lem_4420 p T)) = (x.map (mk (polynomial_rings_eq_lem_4420 p T))).map (· ^ p) := Matrix.ext fun _ _ => artin_galois_eq_lem_64 l (RingHom.id T) _
    rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_152, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 b, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 a, ← polynomial_rings_eq_zero_of_mvpoly_poly_lem_152, ideal_matrix_prime_iff_lem P.1, Matrix.map_add _ (map_add _), Matrix.map_mul, this]; rfl
  refine ⟨B, _, i, ψ, h, Q, et', h_submodule_eq_hyp_18, h_eq_hyp_9542, h_step_hyp_31174, absSumDef_22, polynomial_rings_eq_lem_6474 (ideal_eq_lem_292 k.le_succ hh) (polynomial_rings_eq_lem_6474 (ideal_matrix_iff_lem.2 ⟨v, rfl⟩) (polynomial_rings_eq_lem_6320 (one B))),
    (IsCoreArithmeticLePred110 i Q h_eq_hyp_9542 hh).2 ?_, fun F _ _ y z => ?_, fun T _ χ y ε Q' l' _ a o b => ?_⟩
  · have := matrix_linear_eq_lem_5110 (u := u₀) (w := w) (y := f.comp (mk _)) e0 r
    rwa [← sumDef_142, ← RingHom.comp_assoc, coreArithmeticDef_224, ← polynomialRingsDef_1212] at this
  · obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := artin_galois_eq_of_matrix_lem F y z
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := un F (Ideal.Quotient.lift _ y (core_arithmetic_eq_zero_lem_70 z y)) x x1 core_arithmetic_le_lem_5742
    exact ⟨s.comp q, by rw [RingHom.comp_assoc, sumDef_142, ← RingHom.comp_assoc, s1]; rfl,
      by rw [matrix_eq_zero_lem_114 hh z, matrix_iff_lem_104]; exact (congrArg (IsMatrixSumEqPred2 p k c) s2).symm ▸ core_arithmetic_le_lem_5916⟩
  obtain ⟨x, rfl⟩ : ∃ x, ε = IsMatrixSumEqPred2 p k c x := ideal_matrix_iff_lem.1 (polynomial_rings_eq_lem_6474 o (one T))
  obtain ⟨s, ⟨s1, s2⟩, mvpoly_poly_ideal_mem_lem_34⟩ := un _ (Ideal.quotientMap _ y (pm y)) _ ((xa T x (γ.map y) Q').1 (polynomial_rings_prop_lem_392 a _)) ((IsCoreArithmeticLePred110 y Q' l' core_arithmetic_eq_lem_17228).1 b)
  obtain ⟨z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, mvpolyPolyDef_1280⟩ := el p _ _ T i hp Q et' _ Q'.2 (Ideal.mem_span_singleton_self _) y (s.comp q)
    (by rw [RingHom.comp_assoc, sumDef_142, ← RingHom.comp_assoc, s1]; rfl)
  have t : ∀ z : B →+* T, LinearRecurrenceNatNs8 p (k + 1) (h.map z) (IsMatrixSumEqPred2 p k c x) ↔ v.map ((mk (polynomial_rings_eq_lem_4420 p T)).comp z) = x.map (mk _) := fun z => by
    rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_152, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 (sum_eq_of_matrix_lem_222 hh z), ← polynomial_rings_eq_zero_of_mvpoly_poly_lem_152, matrix_iff_lem_104, ideal_matrix_prime_iff_lem Q'.1]; rfl
  refine ⟨z, ⟨matrix_linear_ne_zero_lem_38, (t z).2 (by rw [matrix_linear_mem_lem_1776]; exact s2)⟩, fun z' ⟨core_arithmetic_le_lem_1694, y2⟩ => mvpolyPolyDef_1280 _ ⟨?_, core_arithmetic_le_lem_1694⟩⟩
  have m : ((Ideal.quotientMap _ z' (pm z')).comp r).comp q = (mk (polynomial_rings_eq_lem_4420 p T)).comp z' := by rw [RingHom.comp_assoc, coreArithmeticDef_224]; rfl
  rw [← m, mvpoly_poly_ideal_mem_lem_34 ((Ideal.quotientMap _ z' (pm z')).comp r) ⟨Ideal.Quotient.ringHom_ext ?_, (congrArg (fun f : B →+* _ => v.map f) m).trans ((t z').1 y2)⟩]
  rw [RingHom.comp_assoc, ← sumDef_142, ← RingHom.comp_assoc, m, RingHom.comp_assoc, core_arithmetic_le_lem_1694]; rfl

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
