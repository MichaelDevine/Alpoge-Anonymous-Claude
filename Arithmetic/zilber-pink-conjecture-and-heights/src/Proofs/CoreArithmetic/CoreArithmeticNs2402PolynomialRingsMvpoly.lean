import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticIdealPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p N M : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : CoreArithmeticNs1920 n A} {Z : IsPolynomialRingsEqPred490 n A} {φ : A →+* A}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_702 {I J : Ideal A} (h : ∀ a ∈ I, (p : A) * φ a ∈ J) (P : CoreArithmeticNs1920 n A) {v v' : IsPolynomialRingsEqPred490 n A} (e : ∀ i, v i - v' i ∈ I) :
    Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v)) = Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v')) := funext fun i =>
  Ideal.Quotient.eq.2 (by
    have := h _ (sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (P i j) (e j))
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub] at this
    exact this)

namespace ArtinGaloisNs636
variable (E : ArtinGaloisNs636 H μ A)
include E
theorem core_arithmetic_eq_lem_14526 (a : coreArithmeticDef_382 p H μ Λ G) : CoreArithmeticNs3786 p H Λ 1 G := by
  obtain ⟨g, a, rfl⟩ := a
  exact schemes_curves_eq_lem_1120 (N := 1) ⟨fun x => (pow_one (p : A)).symm ▸ E.matrix_linear_eq_lem_6780 x, ⟨_, E.matrix_linear_eq_lem_506⟩, linear_recurrence_eq_lem_772 (H := H) (S := Λ) Λ.zero_mem _⟩ (core_arithmetic_eq_lem_7518 a)
theorem abs_eq_lem_758 (a : coreArithmeticDef_382 p H μ Λ G) (N : ℕ) : CoreArithmeticNs3786 p H Λ N (IsAbsPropPred12 φ G N) := by
  induction N with
  | zero => exact core_arithmetic_eq_lem_7518 linear_recurrence_eq_lem_854
  | succ N ih => exact schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_1586 ih φ) (E.core_arithmetic_eq_lem_14526 a)
theorem core_arithmetic_eq_lem_3572 (a : Pair p H μ Λ φ N G G' Γ) : Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (abelianHeightsDef_598 φ G Γ N) :=
  ⟨⟨a.wn.1, prime_eventually_lem_4 a.wn.2 _⟩, two_mul N ▸ schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_1586 a.up _) (E.abs_eq_lem_758 a.wn.1 N),
    matrix_det_eq_zero_lem_2 (G' := G.map (φ ^ N : A →+* A)) (matrix_abs_eq_lem_30 N).symm (wittSubspaceDef_846 a.polynomialRingsDef_124 _ ((pow_succ' φ N).symm.trans (pow_succ φ N)))⟩
theorem core_arithmetic_eq_lem_24080 (r : IsRegular (p : A)) (a : CoreArithmeticNs3786 p H Λ N Γ) (b : CoreArithmeticNs3732 H (-μ) Γ) : AbelianHeightsNs112 H μ Λ (Γ *ᵥ E.h - (p : A) ^ N • E.h) := by
  have s : LinearRecurrenceNs128 H Λ E.h := fun i h => by rw [show H.wt i = 0 from E.linear_recurrence_eq_lem_362 i h]; exact Λ.zero_mem
  have := E.schemesCurvesDef_666 (S := {s | s ⬝ᵥ μ < 0}) ((matrix_linear_iff_of_matrix_lem_60.1 b).witt_subspace_prop_lem_2 _ (det_eq_lem_190 r a) (k := ad H.L A (Γ *ᵥ E.h - (p : A) ^ N • E.h))
    (fun i j z => by
      rw [L.matrix_linear_eq_lem_7996, L.matrix_linear_eq_zero_lem_1314, sub_mul, ← a.1, E.linear_recurrence_eq_lem_392, smul_mul_assoc, ← smul_sub, PolynomialRingsNs1498, Matrix.smul_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul] at z
      have h1 : H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ := fun e => z (by rw [e, mul_comm, sub_self, smul_zero])
      have h2 := mt (b i j) fun e => z (by simp [e])
      simp only [Set.mem_setOf, sub_dotProduct, dotProduct_neg] at h2 ⊢
      omega) fun s a t (b : 0 ≤ t ⬝ᵥ (-μ)) => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega)
  refine fun i z => ⟨?_, (sub_eq_add_neg (Γ *ᵥ E.h) _ ▸ (IsMultiplicativeSpectrumPoint.matrix_linear_eq_lem_120 (H := H) (S := Λ) a.2.2 s fun _ s _ t => Λ.add_mem s t).add
    (s.smul _).mvpoly_poly_eq_lem_14 :) i z⟩
  have : H.wt i ⬝ᵥ μ < 0 := this i z
  have := abs_le.1 (E.w i)
  omega
theorem core_arithmetic_le_lem_1584 (a : IsArtinGaloisNeZeroPred6 H Λ g) (b : CoreArithmeticNs3732 H (-μ) g) (z : AbelianHeightsNs112 H μ Λ Z) : AbelianHeightsNs112 H μ Λ (g *ᵥ Z) := fun i e => by
  have : H.wt i ⬝ᵥ μ ≤ -1 := (matrix_linear_iff_of_matrix_lem_60.1 b).matrix_linear_eq_lem_120 (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ ≤ -1}) (fun i e => (z i e).1)
    (fun s (a : 0 ≤ s ⬝ᵥ (-μ)) t b => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega) i e
  have := abs_le.1 (E.w i)
  exact ⟨by omega, IsMultiplicativeSpectrumPoint.matrix_linear_eq_lem_120 (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 (fun i e => (z i e).2) (fun _ s _ t => Λ.add_mem s t) i e⟩
theorem matrix_linear_eq_lem_192 (r : IsRegular (p : A)) (a : IsArtinGaloisNeZeroPred6 H Λ g) (b : CoreArithmeticNs3732 H (-μ) g) : ∃ Y, AbelianHeightsNs112 H μ Λ Y ∧ ∀ (c : A) Z, AbelianHeightsNs112 H μ Λ Z →
    (coeffDef_30 p H μ A * g) *ᵥ (c • E.h + Z) = (c * p) • E.h + (p : A) ^ 2 • (c • Y + g *ᵥ Z) := by
  have y := E.core_arithmetic_eq_lem_24080 r (core_arithmetic_eq_lem_7518 a) b
  have d : ∀ (s : ℤ) (x : IsPolynomialRingsEqPred490 n A), LinearRecurrenceNs128 H {v | v ⬝ᵥ μ = s} x → coeffDef_30 p H μ A *ᵥ x = (p : A) ^ (1 - s).toNat • x := fun s x h =>
    funext fun i => by
      by_cases z : x i = 0
      · simp [coeffDef_30, mulVec_diagonal, z]
      · rw [coeffDef_30, mulVec_diagonal, show H.wt i ⬝ᵥ μ = s from h i z]; rfl
  rw [pow_zero, one_smul] at y
  refine ⟨_, y, fun c Z z => ?_⟩
  have e1 : coeffDef_30 p H μ A *ᵥ E.h = (p : A) ^ 1 • E.h := d 0 _ fun i e => (congrArg (· ⬝ᵥ μ) (E.linear_recurrence_eq_lem_362 i e)).trans (zero_dotProduct μ)
  have e2 : coeffDef_30 p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (y i e).1
  have matrix_linear_eq_lem_9940 : coeffDef_30 p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (E.core_arithmetic_le_lem_1584 a b z i e).1
  rw [mulVec_sub, e1] at e2
  rw [← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, matrix_linear_eq_lem_9940, eq_add_of_sub_eq e2]
  module
theorem expDef_2 (P : MatrixLinearNs1720 p A) (φ : A →+* A) (a : coreArithmeticDef_382 p H μ Λ G) (u : IsUnit (artin_galois_exists_of_poly_lem H μ G)) : ∃ k g, IsArtinGaloisNeZeroPred6 H Λ k ∧ CoreArithmeticNs3732 H μ k ∧
    IsArtinGaloisNeZeroPred6 H Λ g ∧ CoreArithmeticNs3732 H (-μ) g ∧ ConvexMeasureCellNs6 φ G (coeffDef_30 p H μ A * g) k := by
  classical
  obtain ⟨g, a, rfl⟩ := a
  have := P.2
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ Q : CoreArithmeticNs1920 n A, (∀ v, AbelianHeightsNs112 H (-μ) Λ (Q *ᵥ v)) ∧ ∀ v, AbelianHeightsNs112 H (-μ) Λ v → Q *ᵥ v = v :=
    ⟨diagonal fun i => if H.wt i ⬝ᵥ (-μ) = -1 ∧ H.wt i ∈ Λ then 1 else 0, fun v i e => by_contra fun c => e (by
      rw [mulVec_diagonal, ite_eq_right c, zero_mul]), fun v h => funext fun i => by
      by_cases z : v i = 0
      · rw [mulVec_diagonal, z, mul_zero]
      · rw [mulVec_diagonal, ite_eq_left (h i z), one_mul]⟩
  have lo : ∀ v, AbelianHeightsNs112 H (-μ) Λ (φ ∘ (Q *ᵥ v)) := fun v => LinearRecurrenceNs128.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (witt_subspace_eq_lem_336 v) φ
  have artinGaloisDef_260 : ∀ v, IsArtinGaloisNeZeroPred6 H Λ (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g) := fun v =>
    linear_recurrence_eq_lem_954 (E.mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 (LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (lo v) _)) a
  have un : ∀ v, IsUnit (computable_eq_lem_48 H (-μ) (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g)) := fun v =>
    E.mvpoly_poly_eq_lem_14.matrix_det_eq_of_ideal_lem (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (by
      rw [Matrix.map_mul, E.linear_recurrence_eq_lem_504, show Ideal.Quotient.mk _ ∘ ((p : A) • φ ∘ (Q *ᵥ v)) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), torus_fourier_ne_zero_lem, one_mul, ← sum_eq_of_matrix_lem_222]
      exact ((isUnit_iff_isUnit_det _).2 (matrix_det_eq_lem_372 (g := g) ▸ u)).map (RingHom.mapMatrix _))
  choose T hT using fun v => (E.mvpoly_poly_eq_lem_14.matrix_linear_mem_of_mvpoly_poly_lem_134 (artinGaloisDef_260 v) (un v)).exists
  obtain ⟨v, e, -⟩ := polynomial_rings_exists_lem (Ideal.span {(p : A)}) (fun v => -T v) fun k v v' h i => by
    have m := fun v => And.intro (LinearRecurrenceNs128.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
      (IsCoreArithmeticEqPred1214 (hT v).2 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
    have b := (E.mvpoly_poly_eq_lem_14.map (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1)))).matrix_linear_mem_of_mvpoly_poly_lem_134 (polynomial_rings_prop_lem_392 (artinGaloisDef_260 v') _)
      (ideal_matrix_le_lem (un v') (Ideal.Quotient.mk _))
    simp only [Matrix.map_mul, E.linear_recurrence_eq_lem_504] at m b
    have m1 := m v
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_702 (fun a h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (by simpa using map_dvd φ h)) Q h] at m1
    exact neg_sub_neg (T v i) (T v' i) ▸ Ideal.Quotient.eq.1 (congrFun (b.unique (m v') m1) i)
  have z : AbelianHeightsNs112 H (-μ) Λ v := e ▸ LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1
  have t := hT v
  have artinGaloisDef_260 := artinGaloisDef_260 v
  have lo := lo v
  rw [neg_eq_iff_eq_neg.1 e] at t
  rw [core_arithmetic_exists_lem_182 v z] at t artinGaloisDef_260 lo
  have s : IsMultiplicativeSpectrumPoint H (nat_deg_exists_lem_2 μ) (ad H.L A v) := LinearRecurrenceNs128.ad fun i e => show 0 ≤ _ ⬝ᵥ μ by
    have := (z i e).1
    rw [dotProduct_neg] at this; omega
  refine ⟨ex H v, _, E.mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 z, matrix_linear_iff_of_matrix_lem_60.2 (((linear_recurrence_eq_lem_772 (nat_deg_exists_lem_2 μ).zero_mem _).add s).add (IsMultiplicativeSpectrumPoint.smul (sq (ad H.L A v) ▸
    s.mul s fun _ s _ t => (nat_deg_exists_lem_2 μ).add_mem s t) _)), linear_recurrence_eq_lem_954 artinGaloisDef_260 (E.mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 t.1), t.2, ?_⟩
  rw [ConvexMeasureCellNs6, mul_assoc, mul_assoc, E.mvpoly_poly_eq_lem_14.core_arithmetic_eq_lem_22888 z, mul_one, E.linear_recurrence_eq_lem_504, ← mul_assoc, ← mul_assoc, E.matrix_linear_eq_lem_6806 lo]
theorem sum_le_lem_4 (P : MatrixLinearNs1720 p A) (a : IsArtinGaloisNeZeroPred6 H Λ g') (b : CoreArithmeticNs3732 H (-μ) g) (b' : CoreArithmeticNs3732 H (-μ) g')
    (c : ConvexMeasureCellNs6 φ (coeffDef_30 p H μ A * g) (coeffDef_30 p H μ A * g') Γ) (u : IsUnit g.det) : CoreArithmeticNs3732 H (-μ) Γ := by
  have := P.2
  have e : coeffDef_30 p H μ A * (g' * Γ * g⁻¹) = Γ.map φ * coeffDef_30 p H μ A := by
    rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
  have k : ∀ k i j, H.wt i ⬝ᵥ (-μ) < H.wt j ⬝ᵥ (-μ) → (p : A) ^ k ∣ Γ i j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : CoreArithmeticNs3732 H (-μ) ((g' * Γ * g⁻¹).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ (k + 1)}))) := fun i j h => by
        have e := congrFun₂ e i j
        have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
        obtain ⟨w, hw⟩ := ih i j h
        rw [dotProduct_neg, dotProduct_neg] at h
        obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + (d + 1) :=
          ⟨(H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ - 1).toNat, by omega⟩
        rw [coeffDef_30, diagonal_mul, mul_diagonal, hd, pow_add, mul_left_comm, map_apply, hw, map_mul, map_pow, map_natCast] at e
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ w * p ^ d, ((P.1.pow _).left e).trans (by ring)⟩)
      have := matrix_linear_le_lem_816 (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 (det_eq_lem b' (det_eq_of_matrix_lem_126 a)) (Ideal.Quotient.mk _)) this) (IsCoreArithmeticEqPred1214 b (Ideal.Quotient.mk _))
      rw [← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
        nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 a)] at this
      exact fun i j h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (this i j h))
  exact fun i j h => IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance _ fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact k m i j h
theorem left {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : IsArtinGaloisNeZeroPred6 H Λ k) (b : CoreArithmeticNs3732 H μ k) (z : AbelianHeightsNs112 H μ Λ Z)
    (h : CoreArithmeticNs3732 H μ (ex H (π • Z) * (k * Γ))) : ∃ Y, AbelianHeightsNs112 H μ Λ Y ∧ CoreArithmeticNs3732 H μ (ex H (π • Y) * Γ) := by
  have x := linear_recurrence_eq_lem_954 (E.linear_recurrence_eq_lem_116 (LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)) a
  obtain ⟨Y, ⟨y, e⟩, -⟩ := E.matrix_linear_exists_of_ideal_lem_2 r j x fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.linear_recurrence_eq_lem_504, show Ideal.Quotient.mk _ ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), torus_fourier_ne_zero_lem, one_mul]
    exact IsCoreArithmeticEqPred1214 b _ : CoreArithmeticNs3732 H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  have y' := LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y π
  refine ⟨-Y, LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y, ?_⟩
  have := matrix_linear_le_lem_816 (det_eq_lem e (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 x (E.linear_recurrence_eq_lem_116 y')))) h
  rwa [Matrix.mul_inv_rev, ← mul_assoc (ex H _) k, mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 x),
    inv_eq_left_inv (E.core_arithmetic_eq_lem_22888 y'), ← smul_neg] at this
end ArtinGaloisNs636

theorem IsMvpolyPolyIdealExistsPred70 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) : IsCoreArithmeticIffPred100 := core_arithmetic_prop_of_ideal_prime_lem_6 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.core_arithmetic_eq_lem_3572 a, fun k _ h => ⟨linear_recurrence_eq_of_det_lem_2 h (det_eq_lem_190 P.1 a.up), (matrix_linear_le_lem_816 · h)⟩, ?_⟩
  rintro m ψ _ val_fld_2232 _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, matrix_linear_eq_lem_9940, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, matrix_linear_le_lem_2040⟩, ⟨a2, polynomial_rings_le_lem_1078⟩, ⟨a3, core_arithmetic_le_lem_1400⟩, polynomial_rings_le_lem_1128, core_arithmetic_le_lem_2942⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := matrix_eq_lem_2368 P.1 e
  have o : ∀ M : CoreArithmeticNs1920 n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : MatrixLinearNs1250 m A →+* A) = M := fun M => rfl
  have matrix_linear_eq_lem_662 := wittSubspaceDef_846 a.polynomialRingsDef_124 MvPowerSeries.C (RingHom.ext w.2.2.2)
  have matrix_linear_eq_lem_8308 := congrArg (·.map ψ) e2
  have core_arithmetic_eq_lem_18972 := congrArg (·.map MvPowerSeries.constantCoeff) matrix_linear_eq_lem_9940
  simp only [ConvexMeasureCellNs6, Matrix.map_mul, linear_recurrence_eq_lem_474, o, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_2942, mul_one] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972
  refine ⟨⟨⟨⟨_, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 a3 ψ)) (polynomial_rings_prop_lem_392 b _)) a1, rfl⟩, _, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 b' MvPowerSeries.C) a2) (linear_recurrence_eq_lem_872 polynomial_rings_le_lem_1128), ?_⟩,
    by simpa using schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_7518 (p := p) polynomial_rings_le_lem_1128) (core_arithmetic_eq_lem_1586 a.up _), ?_⟩, ?_, core_arithmetic_eq_lem_18972, by rw [Matrix.map_mul, core_arithmetic_le_lem_2942, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_9940, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 polynomial_rings_le_lem_1128)]
  · rw [ConvexMeasureCellNs6, ← mul_assoc, matrix_linear_eq_lem_9940, mul_assoc, e1, ← mul_assoc, matrix_linear_eq_lem_662, Matrix.map_mul, ← mul_assoc _ (coeffDef_30 p H μ _) (_ * α), mul_assoc (β'.map ψ),
      matrix_linear_eq_lem_8308, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← core_arithmetic_le_lem_1400]
      exact Matrix.ext fun i j => DFunLike.congr_fun (core_arithmetic_eq_lem_1262 mvpolyPolyIdealDef_138 hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, linear_recurrence_eq_lem_474, sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a3 ψ)), this, inv_one, one_mul, o, matrix_linear_le_lem_2040, mul_one]
theorem nat_deg_exists_lem : IsCoreArithmeticExistsPred464 := core_arithmetic_prop_of_ideal_prime_lem_6 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, g1, g2, c⟩ := E.expDef_2 P φ a.wn.1 u
  obtain ⟨k', g', k1', matrix_linear_eq_lem_1882, matrix_linear_exists_lem_712, h_eq_hyp_9582, c'⟩ := E.expDef_2 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', matrix_linear_exists_lem_712, rfl⟩, core_arithmetic_eq_lem_4844 k1' a.up (linear_recurrence_eq_lem_872 linear_recurrence_eq_lem_486),
    matrix_det_eq_zero_lem_2 (matrix_eq_lem_2070 c (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486)) (matrix_det_eq_zero_lem_2 a.polynomialRingsDef_124 c')⟩
  have e0 : abelianHeightsDef_598 φ (coeffDef_30 p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * abelianHeightsDef_598 φ G Γ N := by
    rw [abelianHeightsDef_598, abelianHeightsDef_598, mul_assoc, matrix_abs_eq_lem_48 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, AbelianHeightsNs112 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.core_arithmetic_eq_lem_24080 P.1 b.up (E.sum_le_lem_4 P matrix_linear_exists_lem_712 g2 h_eq_hyp_9582 b.polynomialRingsDef_124 (det_eq_of_matrix_lem_126 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.matrix_linear_eq_lem_192 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.matrix_linear_eq_lem_192 P.1 matrix_linear_exists_lem_712 h_eq_hyp_9582
  have e := congrArg (· *ᵥ E.h) b.polynomialRingsDef_124
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.abs_eq_zero_lem_232 φ E, linear_recurrence_eq_lem_50, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => zmodZmodDef l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, AbelianHeightsNs112 H μ Λ X ∧ IsAbsPropPred12 φ (coeffDef_30 p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [IsAbsPropPred12, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, core_arithmetic_le_lem_1694, y⟩ := E.matrix_linear_eq_lem_192 P.1 (polynomial_rings_prop_lem_392 matrix_linear_exists_lem_712 (φ ^ j)) (IsCoreArithmeticEqPred1214 h_eq_hyp_9582 _)
      refine ⟨_, LinearRecurrenceNs128.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) core_arithmetic_le_lem_1694 ((p : B) ^ d)) (E.core_arithmetic_le_lem_1584 (polynomial_rings_prop_lem_392 matrix_linear_exists_lem_712 (φ ^ j)) (IsCoreArithmeticEqPred1214 h_eq_hyp_9582 _) x), ?_⟩
      rw [matrix_abs_eq_lem_30, ← mulVec_mulVec, e, Matrix.map_mul, linear_recurrence_eq_lem_474, y _ _ (LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := LinearRecurrenceNs128.smul x' (p : B)
  rw [mulVec_mulVec, matrix_abs_eq_lem_48 b.polynomialRingsDef_124, ← abelianHeightsDef_598] at e
  have U := (schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_7518 (E.linear_recurrence_eq_lem_116 x'')) (E.core_arithmetic_eq_lem_3572 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.linear_recurrence_eq_lem_610 x'', E.combinatorics_graph_eq_lem_158 x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, E.linear_recurrence_eq_lem_392] at U
  refine E.left P.1 (matrix_linear_eq_lem_128 P) (polynomial_rings_prop_lem_392 k1' (φ ^ N)) (IsCoreArithmeticEqPred1214 matrix_linear_eq_lem_1882 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine matrix_linear_le_lem_816 (fun i j h => ?_) linear_recurrence_eq_lem_500
  have := congrFun₂ (matrix_eq_lem_2352 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := abs_le.1 (E.w j)
  rw [PolynomialRingsNs1498, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * abelianHeightsDef_598 φ _ Δ N : CoreArithmeticNs1920 n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.IsCoreArithmeticEqPred2
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
