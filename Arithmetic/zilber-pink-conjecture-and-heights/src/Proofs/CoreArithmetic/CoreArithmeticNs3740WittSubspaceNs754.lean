import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsMvpoly
import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticNs2678
import Proofs.MatrixLinear.MatrixLinearNs2CoreArithmeticNs654

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PureShimura.SchemesCurvesNs588 (CoreArithmeticNs2678 matrix_linear_eq_lem_3778 core_arithmetic_prop_of_ideal_lem_10 combinatorics_graph_eq_lem_798 ideal_le_lem_62 matrix_linear_le_lem core_arithmetic_eq_of_prime_lem_26 core_arithmetic_eq_lem_6920 SchemesCurvesNs856 ideal_exists_lem_74)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : CoreArithmeticNs1920 n A}
  {Z Z' : IsPolynomialRingsEqPred490 n A}

variable (p H μ) in
structure WittSubspaceNs754 : Prop where
  hp : p.Prime
  o : p ≠ 2
  tac_step_4 : ∀ {A : Type} [CommRing A], MatrixLinearNs1720 p A → ArtinGaloisNs636 H μ A
  matrixLinearDef_1292 : ∀ {A : Type} [CommRing A] {Λ} {g : CoreArithmeticNs1920 n A}, MatrixLinearNs1720 p A → g ∈ MatrixLinearNs1452.G H Λ ⊤ → IsArtinGaloisNeZeroPred6 H Λ g
  wn : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : CoreArithmeticNs812 n m R} {φ : A →+* A} {x G}, a.ConvexMeasureSitesNs2 p H μ Λ → MatrixLinearNs1720 p A → Lift p φ →
    CoreArithmeticNs2796 p H a φ x G → coreArithmeticDef_382 p H μ Λ G ∧ ∀ d, IsSumEqPred30 H a a d x (φ.comp x) G
  artinGaloisDef_1108 : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : CoreArithmeticNs812 n m R} {Z}, a.ConvexMeasureSitesNs2 p H μ Λ → MatrixLinearNs1720 p A → AbelianHeightsNs112 H μ Λ Z → ∀ x : R →+* A,
    ∃! x', TensorLiouvilleNs16 (polynomial_rings_eq_lem_4420 p A) x x' ∧ ∃ Y, SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x x' Y ∧ CoreArithmeticNs3732 H μ (Y * ex H ((p : A) • Z))
theorem mvpolyPolyDef_32 (s : MatrixLinearNs1452.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → WittSubspaceNs754 p H μ := by
  obtain ⟨c, c0, h⟩ := IsMatrixLinearPropPred s
  obtain ⟨c1, -, h1⟩ := PureShimura.SchemesCurvesNs588.matrix_norm_sum_eq_lem _ _ H s
  obtain ⟨c2, -, h2⟩ := PureShimura.SchemesCurvesNs588.artinGaloisDef_1108 _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P mvpoly_poly_le_of_submodule_lem f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P mvpoly_poly_le_of_submodule_lem).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (core_arithmetic_eq_of_prime_lem_26 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have complex_analytic_ne_zero_lem_6 : IsUnit (2 * 3 : A) := by convert E.complex_analytic_ne_zero_lem_6 using 1; norm_num
  have γ : MatrixLinearNs1452.ArtinGaloisNs636 H A := ⟨isUnit_of_mul_isUnit_left complex_analytic_ne_zero_lem_6, isUnit_of_mul_isUnit_right complex_analytic_ne_zero_lem_6, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.convexMeasureDef_696 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10 i] at this
    rw [MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10]; exact this⟩
  obtain ⟨g', -, e⟩ := MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_162 γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_466 γ h⟩, fun i j z => by_contra fun c =>
    z (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_1222 h i j c)⟩
theorem core_arithmetic_prop_lem_2186 {Q : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop}
    (h : ∀ p n l (H : ArtinGaloisNs1828 n l) μ Λ c, WittSubspaceNs754 p H μ → Q p H μ Λ c) : MatrixLinearStruct116 Q :=
  fun n l H s => (mvpolyPolyDef_32 s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩

theorem core_arithmetic_eq_lem_666 (h : CoreArithmeticNs2796 p H a φ x G) (τ : A →+* B) {ψ : B →+* B} (e : ψ.comp τ = τ.comp φ) : CoreArithmeticNs2796 p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  refine ⟨Y.map τ, ?_, Matrix.map_mul⟩
  rw [← RingHom.comp_assoc x τ ψ, e]; exact core_arithmetic_prop_of_ideal_lem_10 τ (matrix_linear_le_lem τ) t
theorem artin_galois_le_lem_1080 (d : MatrixLinearRingNs4 A) : (1 : CoreArithmeticNs1920 n A).map d = 0 := by
  ext i j; simp [one_apply, apply_ite d]
theorem schemes_curves_eq_lem_1126 {d : MatrixLinearRingNs4 A} {y : R' →+* A} (h : IsSumEqPred30 H a b d x y g) (e : g' * g = 1) : IsSumEqPred30 H b a d y x g' := by
  have z := PureShimura.SchemesCurvesNs588.ArtinGaloisNs2926.matrix_eq_zero_lem_228 d g' g
  rw [e, artin_galois_le_lem_1080] at z
  rw [IsSumEqPred30, ← mul_one (_ + _), ← mul_eq_one_comm.1 e, ← mul_assoc, add_mul, mul_assoc g', ← h, mul_add, ← add_assoc, ← z, zero_add,
    ← mul_assoc, e, one_mul]
theorem det_prop_of_matrix_lem_26 {c : A} (r : IsRegular c) (e : g * g' = c • 1) : IsRegular g.det :=
  (isRegular_mul_iff.1 (by rw [← det_mul, e, det_smul, det_one, mul_one]; exact r.pow _)).1
theorem det_eq_lem_66 {c : A} (r : IsRegular c) (e : g * g' = c • 1) (h : G * g = G' * g) : G = G' :=
  matrix_eq_lem_2352 r (by rw [← mul_one G, ← mul_one G', ← mul_smul_comm, ← mul_smul_comm, ← e, ← mul_assoc, h, mul_assoc])
theorem core_arithmetic_mem_of_ideal_lem_12 {I : Ideal A} [IsHausdorff I A] (u : (p : A) ∈ I) (s : ∀ w : R, ∃ a, (p : R) ∣ w - a ^ p) (h : TensorLiouvilleNs16 I x x') : x' = x := by
  have : ∀ k w, x' w - x w ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      intro w
      obtain ⟨a, b, e⟩ := s w
      obtain ⟨r, f⟩ := Polynomial.powAddExpansion (x a) (x' a - x a) p
      have : x' w - x w = (x' b - x b) * p + (x' a - x a) * (p * x a ^ (p - 1) + r * (x' a - x a)) := by
        rw [add_sub_cancel] at f
        rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination f
      rw [this, pow_succ]
      exact add_mem (Ideal.mul_mem_mul (ih b) u) (Ideal.mul_mem_mul (ih a) (add_mem (I.mul_mem_right _ u) (I.mul_mem_left _ (h a))))
  exact RingHom.ext fun w => sub_eq_zero.1 (ideal_exists_lem_74 (I := I) fun k => Ideal.pow_le_pow_right k.le_succ (this k w))
theorem core_arithmetic_exists_lem_1356 (w : SchemesCurvesNs410 p W) (c : W) : ∃ a, (p : W) ∣ c - a ^ p := by
  have := Ideal.Quotient.nontrivial_iff.2 w.2.2.1.ne_top
  have := (Ideal.Quotient.mk (polynomial_rings_eq_lem_4420 p W)).domain_nontrivial
  obtain ⟨a, e⟩ := w.2.2.2 _ (Polynomial.monic_X_pow_sub_C c w.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C w.1.pos]; exact_mod_cast w.1.pos)
  exact ⟨a, dvd_sub_comm.1 (by simpa using e)⟩
theorem polynomial_rings_exists_lem_10 (h : Lie.MatrixLinearNs34 H.L g) : IsArtinGaloisNeZeroPred6 H ⊤ g := ⟨h, fun _ _ _ => trivial⟩
theorem core_arithmetic_eq_of_matrix_lem_476 : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g ↔ IsArtinGaloisNeZeroPred6 H ⊤ g ∧ CoreArithmeticNs3732 H μ g ∧ CoreArithmeticNs3732 H (-μ) g := by
  have z : ∀ i j, H.wt i - H.wt j ∈ MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ ↔ H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := fun i j => by
    simp [MatrixLinearNs1452.polynomial_rings_eq_lem_776, sub_eq_zero]
  simp only [IsArtinGaloisNeZeroPred6, CoreArithmeticNs3732, z, dotProduct_neg]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ _ => trivial⟩, fun i j c => by_contra fun e => c.ne (h.2 i j e), fun i j c =>
    by_contra fun e => c.ne (by rw [h.2 i j e])⟩, fun h => ⟨h.1.1, fun i j e => by
      have := mt (h.2.1 i j) e; have := mt (h.2.2 i j) e; omega⟩⟩
theorem core_arithmetic_eq_zero_lem_584 (h : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) : g * coeffDef_30 p H μ A = coeffDef_30 p H μ A * g := by
  ext i j
  rw [coeffDef_30, mul_diagonal, diagonal_mul, mul_comm]
  by_cases e : g i j = 0
  · rw [e, mul_zero, mul_zero]
  · have := mt ((core_arithmetic_eq_of_matrix_lem_476.1 h).2.1 i j) e
    have := mt ((core_arithmetic_eq_of_matrix_lem_476.1 h).2.2 i j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    rw [show H.wt j ⬝ᵥ μ = H.wt i ⬝ᵥ μ by omega]
theorem schemes_curves_eq_lem_3642 (d : Fin n → A) : CoreArithmeticNs3732 H μ (diagonal d) := matrix_linear_iff_of_matrix_lem_60.2 (linear_recurrence_eq_lem_772 (nat_deg_exists_lem_2 μ).zero_mem d)
theorem core_arithmetic_eq_lem_24082 (h : g * ad H.L A Z = ad H.L A Z' * g) : g * ex H Z = ex H Z' * g := by
  rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, sq, ← mul_assoc, h,
    mul_assoc, h, mul_assoc]

namespace WittSubspaceNs754
variable (K : WittSubspaceNs754 p H μ) (ok : a.ConvexMeasureSitesNs2 p H μ Λ) (P : MatrixLinearNs1720 p A)
include K ok P
theorem core_arithmetic_exists_lem_932 (h : TensorLiouvilleNs16 (polynomial_rings_eq_lem_4420 p A) x x') : ∃! Y, SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x x' Y := (matrix_linear_eq_lem_3778 ok).core_arithmetic_exists_lem_932 K.hp (core_arithmetic_eq_of_prime_lem_26 K.hp K.o P) h
theorem IsAbsPropPred42 {x'' Y'} (t : SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x x' Y) (t' : SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x' x'' Y') : SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x x'' (Y' * Y) :=
  (matrix_linear_eq_lem_3778 ok).core_arithmetic_eq_lem_24610 K.hp (core_arithmetic_eq_of_prime_lem_26 K.hp K.o P) t.1 t t'.1 t'
theorem core_arithmetic_dvd_lem_104 (t : SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x x' Y) : IsArtinGaloisNeZeroPred6 H Λ Y ∧ ∀ i j, (p : A) ∣ (Y - 1) i j :=
  (matrix_linear_eq_lem_3778 ok).core_arithmetic_dvd_lem_104 K.hp (core_arithmetic_eq_of_prime_lem_26 K.hp K.o P) t.1 t
theorem core_arithmetic_eq_lem_2826 (x : R →+* A) : SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x x 1 := by
  obtain ⟨Y, t, u⟩ := K.core_arithmetic_exists_lem_932 ok P (x := x) fun f => (sub_self (x f)).symm ▸ zero_mem _
  exact (K.core_arithmetic_dvd_lem_104 ok P t).1.1.1.mul_eq_left.1 (u _ (K.IsAbsPropPred42 ok P t t)) ▸ t
theorem core_arithmetic_exists_lem_128 (mvpoly_poly_le_of_submodule_lem : Lift p φ) (x : R →+* A) : ∃! G, CoreArithmeticNs2796 p H a φ x G := by
  obtain ⟨Y, t, u⟩ := K.core_arithmetic_exists_lem_932 ok P (ideal_le_lem_62 (x := x) mvpoly_poly_le_of_submodule_lem ok.pad.2)
  exact ⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => u Y' t' ▸ e⟩
theorem core_arithmetic_eq_lem_25810 (e : φ.comp x = x.comp a.φ) : CoreArithmeticNs2796 p H a φ x (a.G.map x) := ⟨1, e ▸ K.core_arithmetic_eq_lem_2826 ok P _, (one_mul _).symm⟩
theorem core_arithmetic_prop_lem_2650 (h_eq_hyp_5822 : b.ConvexMeasureSitesNs2 p H μ Λ') {η : R' →+* R} {Γ G₀ : CoreArithmeticNs1920 n R} (fl : ∀ i, IsSumEqPred30 H a b (a.d i) (.id R) η Γ)
    (f : CoreArithmeticNs2796 p H b a.φ η G₀) (c : ConvexMeasureCellNs6 a.φ a.G G₀ Γ) (f1 : CoreArithmeticNs2796 p H a φ x G) (f2 : CoreArithmeticNs2796 p H b φ (x.comp η) G') :
    ConvexMeasureCellNs6 φ G G' (Γ.map x) := by
  obtain ⟨IsPolynomialRingsExistsPred146, t0, rfl⟩ := f
  obtain ⟨MatrixLinearNs1718, t1, rfl⟩ := f1
  obtain ⟨WittSubspaceNs1126, t2, rfl⟩ := f2
  obtain ⟨Y, t, -⟩ := K.core_arithmetic_exists_lem_932 h_eq_hyp_5822 P (x := (x.comp a.φ).comp η) (x' := (φ.comp x).comp η) fun f => t1.1 (η f)
  have matrix_linear_eq_lem_9940 : IsPolynomialRingsExistsPred146.map x * b.G.map (x.comp η) * Γ.map x = Γ.map (x.comp a.φ) * a.G.map x := by
    have := congrArg (·.map x) c
    simp only [Matrix.map_mul] at this
    exact this
  rw [ConvexMeasureCellNs6, (K.core_arithmetic_exists_lem_932 h_eq_hyp_5822 P t2.1).unique t2 (K.IsAbsPropPred42 h_eq_hyp_5822 P (core_arithmetic_prop_of_ideal_lem_10 x (matrix_linear_le_lem x) t0) t), mul_assoc Y, mul_assoc Y, matrix_linear_eq_lem_9940, ← mul_assoc,
    (matrix_linear_eq_lem_3778 ok).core_arithmetic_eq_lem_21182 K.hp (core_arithmetic_eq_of_prime_lem_26 K.hp K.o P) t1.1 t1 (matrix_linear_eq_lem_3778 h_eq_hyp_5822) fl t, mul_assoc]
  rfl
end WittSubspaceNs754
theorem core_arithmetic_prop_lem_2650 : IsSchemesCurvesEqPred224 := core_arithmetic_prop_lem_2186 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_eq_hyp_5822 fl f c _ _ _ _ P _ => K.core_arithmetic_prop_lem_2650 ok P h_eq_hyp_5822 fl f c

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
