import Proofs.SchemesCurves.SchemesCurvesNs744SurjSurjStruct
import Proofs.LinearRecurrence.CoreArithmeticNs2402MultiplicativeSpectrumPoint

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 Filter
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m m' p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : CoreArithmeticNs812 n m R} {a' : CoreArithmeticNs812 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : CoreArithmeticNs1920 n A} {π : A}

theorem witt_subspace_eq_lem_886 (x : R →+* A) : TensorLiouvilleNs16 I x x := fun _ => (sub_self (x _)).symm ▸ I.zero_mem
theorem witt_subspace_eq_lem_3536 (h : TensorLiouvilleNs16 I x x') : TensorLiouvilleNs16 I x' x := fun f => neg_sub (x' f) _ ▸ I.neg_mem (h f)
theorem matrixDerivCoeffDef_2 (h : TensorLiouvilleNs16 I x x') (k : TensorLiouvilleNs16 I x' x'') : TensorLiouvilleNs16 I x x'' := fun f => sub_add_sub_cancel (x'' f) (x' f) _ ▸ I.add_mem (k f) (h f)
theorem ideal_le_lem_8 (h : SchemesCurvesNs588 H a I x x' Y) (m : TensorLiouvilleNs16 J x x') {k : ℕ} (e : I ^ k ≤ J) : SchemesCurvesNs588 H a J x x' Y :=
  ⟨m, h.2.imp fun _ c => ⟨c.1, fun j => (c.2 (k * j)).mono fun _ c i i' => Ideal.pow_right_mono e j (pow_mul I k j ▸ c i i')⟩⟩
theorem witt_subspace_eq_of_ideal_lem_12 {J : Ideal B} (τ : A →+* B) (h : SchemesCurvesNs588 H a I x x' Y) (e : I.map τ ≤ J) : SchemesCurvesNs588 H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, c, d⟩ := h
  refine ⟨fun f => e (map_sub τ (x' f) _ ▸ Ideal.mem_map_of_mem τ (h f) :), τ ∘ q, fun K => by simpa using congrArg τ (c K),
    fun k => (d k).mono fun N c i j => ?_⟩
  have := Ideal.pow_right_mono e k (Ideal.map_pow τ I k ▸ Ideal.mem_map_of_mem τ (c i j))
  simpa [Matrix.sum_apply] using this
theorem ideal_le_lem_10 (τ : A →+* B) : (Ideal.span {(p : A)}).map τ ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem witt_subspace_eq_lem_2896 (h : SchemesCurvesNs588 H a I x x' Y) (φ G) : SchemesCurvesNs588 H ⟨a.t, a.d, a.A, φ, G⟩ I x x' Y := by
  have : mvpoly_poly_ideal_eq_zero_lem_10 H ⟨a.t, a.d, a.A, φ, G⟩ = mvpoly_poly_ideal_eq_zero_lem_10 H a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [mvpoly_poly_ideal_eq_zero_lem_10, ih]
  unfold SchemesCurvesNs588
  rw [this]
  exact h
theorem witt_subspace_le_lem_1314 (h : IsAdicComplete J A) (l : J ≤ I) {k : ℕ} (e : I ^ k ≤ J) : IsAdicComplete I A := by
  have e' : ∀ j, I ^ ((k + 1) * j) ≤ J ^ j := fun j => pow_mul I _ j ▸ Ideal.pow_right_mono
    ((Ideal.pow_le_pow_right k.le_succ).trans e) j
  have : IsHausdorff I A := ⟨fun x c => h.haus x fun j => (c _).mono (Submodule.smul_mono_left (e' j))⟩
  have : IsPrecomplete I A := ⟨fun f c => (h.prec (f := fun j => f ((k + 1) * j)) fun u =>
    (c (Nat.mul_le_mul_left _ u)).mono (Submodule.smul_mono_left (e' _))).imp fun L u j =>
      (c (Nat.le_mul_of_pos_left j k.succ_pos)).trans ((u j).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l j)))⟩
  constructor
theorem witt_subspace_eq_zero_lem_8 (h : IsAdicComplete I A) {z : A} (e : ∀ k, z ∈ I ^ k) : z = 0 := h.haus z fun k => by simpa [SModEq.zero] using e k
theorem matrix_det_le_lem_18 (h : IsAdicComplete I A) {z : A} (e : z - 1 ∈ I) : IsUnit z := by
  simpa using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
theorem witt_subspace_prop_of_prime_lem_68 (hp : p.Prime) (r : IsRegular (p : A)) (r' : IsRegular π) (h : IsAdicComplete I A) (m : (p : A) ∈ I) (m' : π ∈ I)
    (e : ∀ j v, (p - 1) * v ≤ j → ∃ c ∈ I ^ ((j + 1) / 2), π ^ j = p ^ v * c) : MatrixLinearNs1610 p I π := by
  have : ∀ j, ∃ q ∈ I ^ ((j + 1) / 2), (j + 1).factorial • q = π ^ j := fun j => by
    have := Fact.mk hp
    obtain ⟨c, c1, c2⟩ := e j _ (Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero))
    obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero (j + 1)))).intCast (R := A)
    obtain ⟨u, hu⟩ := (isUnit_of_mul_isUnit_right (matrix_det_le_lem_18 h (z := t * _) (by
      rw [← st, sub_add_cancel_right, Int.cast_natCast]; exact I.neg_mem (I.mul_mem_left s m)))).exists_right_inv
    refine ⟨u * c, Ideal.mul_mem_left _ u c1, ?_⟩
    rw [c2, nsmul_eq_mul, ← Nat.factorization_def _ hp]
    nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self (j + 1).factorial p]
    rw [Int.cast_natCast] at hu
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc _ u, hu, one_mul]
  choose q h1 h2 using this
  exact ⟨r, r', h, m, m', q, h2, fun j => Ideal.pow_le_self (by omega) (h1 _), fun k => eventually_atTop.2 ⟨2 * k, fun j e =>
    Ideal.pow_le_pow_right (by omega) (h1 j)⟩⟩
theorem ideal_eq_of_prime_lem_26 (hp : p.Prime) (h3 : 3 < p) (h : MatrixLinearNs1720 p A) : MatrixLinearNs1610 p (Ideal.span {(p : A)}) p :=
  have m := Ideal.mem_span_singleton_self (p : A)
  witt_subspace_prop_of_prime_lem_68 hp h.1 h.1 h.2 m m fun j v e => have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (j - v), Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _), by rw [← pow_add, Nat.add_sub_cancel' (by omega)]⟩
theorem ideal_eq_lem_466 {φ : R →+* R} {ψ : A →+* A} (h : Lift p φ) (k : Lift p ψ) : TensorLiouvilleNs16 (Ideal.span {(p : A)}) (x.comp φ) (ψ.comp x) := fun f => by
  have := sub_mem (k (x f)) (ideal_le_lem_10 x (Ideal.mem_map_of_mem x (h f)))
  rwa [map_sub, map_pow, sub_sub_sub_cancel_right] at this
theorem polynomial_rings_eq_lem_4466 (o : a.ConvexMeasureSitesNs2 p H μ Λ) (m : (p : A) ∈ I) (h : TensorLiouvilleNs16 I x x') {k : ℕ} (e : I ^ k ≤ Ideal.span {π ^ 2})
    (d : ∀ i, π ∣ x' (a.t i) - x (a.t i)) (f : R) : π ^ 2 ∣ x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ 2})
  let y : R →+* A ⧸ Ideal.span {π ^ 2} :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
        convert sq π ▸ mul_dvd_mul (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i f)))
          (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i g))) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring))).symm }
  have c : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.measurableDef_2 _ (I.map q) (witt_subspace_le_lem_1314 (J := ⊥) (k := k)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (e.trans Ideal.mk_ker.ge)))
    (map_natCast q p ▸ c _ m) (q.comp x) (fun i => q (x' (a.t i))) fun i => c _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => c _ (h f), fun _ => rfl⟩ ⟨fun f => c (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f))

variable (p H μ Λ) in
structure WittSubspaceNs754 : Prop where
  hp : p.Prime ∧ 3 < p
  tac_step_4 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → ArtinGaloisNs636 H μ A
  ty : ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 n m R), a.ConvexMeasureSitesNs2 p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x x', MatrixLinearNs1610 p I π →
    TensorLiouvilleNs16 (Ideal.span {π}) x x' → (∃! Y, SchemesCurvesNs588 H a I x x' Y) ∧ ∀ Y, SchemesCurvesNs588 H a I x x' Y → IsArtinGaloisNeZeroPred6 H Λ Y ∧ MatrixLinearNs1452.IsIdealMemPred4 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', IsArtinGaloisNeZeroPred6 H Λ Y' ∧ Y * coeffDef_30 p H μ A = coeffDef_30 p H μ A * Y') ∧
    ∀ x'' Y', TensorLiouvilleNs16 (Ideal.span {π}) x' x'' → SchemesCurvesNs588 H a I x' x'' Y' → SchemesCurvesNs588 H a I x x'' (Y' * Y)
  nat : ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 n m R), a.ConvexMeasureSitesNs2 p H μ Λ → ∀ (A : Type) [CommRing A] m' (R' : Type) [CommRing R']
    (a' : CoreArithmeticNs812 _ m' R') Λ' (η : R' →+* R) Γ, a'.ConvexMeasureSitesNs2 p H μ Λ' → (∀ i, IsSumEqPred30 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y',
    MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) x x' → SchemesCurvesNs588 H a I x x' Y → SchemesCurvesNs588 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
  artinGaloisDef_1108 : ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 n m R), a.ConvexMeasureSitesNs2 p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x, MatrixLinearNs1610 p I π →
    (∀ Z, AbelianHeightsNs112 H μ Λ Z → ∃! x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ ∃ Y, SchemesCurvesNs588 H a I x x' Y ∧ CoreArithmeticNs3732 H μ (Y * ex H (π • Z))) ∧
    ∀ g : CoreArithmeticNs1920 _ A, IsArtinGaloisNeZeroPred6 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) → ∃! Z, AbelianHeightsNs112 H μ Λ Z ∧ CoreArithmeticNs3732 H μ (g * ex H (π • Z))
theorem mvpolyPolyDef_32 (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) : MatrixLinearStruct116 fun p _ _ H μ Λ _ => WittSubspaceNs754 p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := IsMatrixLinearPropPred s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := artinGaloisDef_1108 n l H s
  exact ⟨c0 + c1 + c2 + matrix_linear_eq_lem_12938, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩

theorem witt_subspace_eq_lem_3268 : CoreArithmeticNs3732 H μ (1 : CoreArithmeticNs1920 n A) := fun _ _ h => one_apply_ne fun e => h.ne (by rw [e])
variable (K : WittSubspaceNs754 p H μ Λ) (o : a.ConvexMeasureSitesNs2 p H μ Λ) (d : MatrixLinearNs1610 p I π)
include K o d
theorem WittSubspaceNs754.mvpoly_poly_eq_lem (x : R →+* A) : SchemesCurvesNs588 H a I x x 1 := by
  obtain ⟨⟨Y, h, u⟩, c⟩ := K.ty _ _ a o A I π x x d (witt_subspace_eq_lem_886 x)
  rwa [(c Y h).1.1.1.mul_right_cancel ((u _ ((c Y h).2.2.2 x Y (witt_subspace_eq_lem_886 x) h)).trans (one_mul Y).symm)] at h
theorem WittSubspaceNs754.core_arithmetic_eq_lem_5498 (m : TensorLiouvilleNs16 (Ideal.span {π}) x x') (h : SchemesCurvesNs588 H a I x x' Y) (f : CoreArithmeticNs3732 H μ Y) : x = x' := by
  have := (K.artinGaloisDef_1108 _ _ a o A I π x d).1 0 fun i e => (e rfl).elim
  rw [smul_zero, show ex H (0 : IsPolynomialRingsEqPred490 n A) = 1 by simp [ex, L.sum_eq_zero_lem_176]] at this
  simp only [mul_one] at this
  exact this.unique ⟨witt_subspace_eq_lem_886 x, 1, K.mvpoly_poly_eq_lem o d x, witt_subspace_eq_lem_3268⟩ ⟨m, Y, h, f⟩
theorem WittSubspaceNs754.artin_galois_prop_lem_1510 {η : R' →+* R} {Γ : CoreArithmeticNs1920 n R} (o' : a'.ConvexMeasureSitesNs2 p H μ Λ) (u : IsArtinGaloisNeZeroPred6 H Λ Γ) (f : CoreArithmeticNs3732 H μ Γ)
    (fl : ∀ i, IsSumEqPred30 H a a' (a.d i) (RingHom.id R) η Γ) (x : R →+* A) (y : R' →+* A) (m : TensorLiouvilleNs16 (Ideal.span {π}) (x.comp η) y) :
    ∃ x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ x'.comp η = y := by
  obtain ⟨⟨Y, h, -⟩, c⟩ := K.ty _ _ a' o' A I π _ y d m
  obtain ⟨c1, c2, -, matrix_linear_eq_lem_12938⟩ := c Y h
  have u' := linear_recurrence_eq_lem_954 c1 (polynomial_rings_prop_lem_392 u x)
  obtain ⟨Z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, -⟩ := (K.artinGaloisDef_1108 _ _ a o A I π x d).2 _ u' fun i j e => by
    rw [← sub_add_cancel Y 1, add_mul, one_mul, Matrix.add_apply, IsCoreArithmeticEqPred1214 f x i j e, add_zero, mul_apply]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 (c2 i k)).mul_right _
  obtain ⟨x', ⟨m', Y₁, h₁, f₁⟩, -⟩ := (K.artinGaloisDef_1108 _ _ a o A I π x d).1 Z matrix_linear_mem_lem_1776
  have log_sum_prod_exists_lem : TensorLiouvilleNs16 _ y (x'.comp η) := matrixDerivCoeffDef_2 (witt_subspace_eq_lem_3536 m) fun f => m' (η f)
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ a' o' A I π _ _ d log_sum_prod_exists_lem
  refine ⟨x', m', (K.core_arithmetic_eq_lem_5498 o' d log_sum_prod_exists_lem t (linear_recurrence_eq_of_det_lem_2 matrix_linear_ne_zero_lem_38 (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 u' ((K.tac_step_4 A I d.2.2.1 d.2.2.2.1).linear_recurrence_eq_lem_116 fun i e =>
    matrix_linear_mem_lem_1776 i (right_ne_zero_of_mul e)))).isRegular ?_)).symm⟩
  rw [← mul_assoc, ← mul_assoc, K.nat _ _ a o A _ _ a' Λ η Γ o' fl I π x x' _ _ d m' h₁ (matrix_linear_eq_lem_12938 _ T log_sum_prod_exists_lem t), mul_assoc]
  exact matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 f x') f₁
omit K o d in
theorem artin_galois_prop_lem_1510 : IsSchemesCurvesEqPred104 := fun _ _ ty nat artinGaloisDef_1108 n l H s => (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 n l H s).imp fun _ h => ⟨h.1,
  fun Λ p μ hp c w _ _ _ _ o _ _ _ _ _ _ _ _ o' u f fl _ _ x y d => (h.2 Λ p μ hp c w).artin_galois_prop_lem_1510 o d o' u f fl x y⟩

omit K o d
theorem core_arithmetic_le_lem_4040 (s : PolynomialRingsNs1658) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem witt_subspace_prop_of_abs_lem_2 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) {g : CoreArithmeticNs1920 n A}
    (h : ∀ v, (p : A) • (coeffDef_30 p H μ A * g * ad H.L A v) = ad H.L A ((coeffDef_30 p H μ A * g) *ᵥ v) * (coeffDef_30 p H μ A * g)) : L.MatrixLinearNs2814 H.L g := fun v => by
  refine matrix_eq_lem_2368 (H := H) (μ := μ) r (matrix_eq_lem_2352 r ?_)
  rw [← mul_assoc, h, ← mulVec_mulVec, ← mul_assoc, coeffDef_30, ← convexMeasureDef_422 (μ := μ) (fun i => (p : A) * p ^ (1 - H.wt i ⬝ᵥ μ).toNat) _ _ fun q i j e => by
    have := abs_le.1 (w q); have := abs_le.1 (w i); have := abs_le.1 (w j)
    rw [← pow_succ', ← pow_add]; congr 1; omega, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← diagonal_smul]
  rfl
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) {M : ℕ} {c : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M}
theorem witt_subspace_eq_lem_834 (h : c ∈ e.𝒜 M) {φ} (f : CoreArithmeticNs3762.Lift c φ) : (e.complex_analytic_eq_lem_4 c φ).ConvexMeasureSitesNs2 p e.H e.μ ⊤ := by
  obtain ⟨f1, f2, g, linear_recurrence_eq_lem_228⟩ := (e.val_fld_2590.phi M c h).2.2 φ f
  have w := e.hH.2.2
  replace linear_recurrence_eq_lem_228 : e.Φ c φ = coeffDef_30 p e.H e.μ c.R * g := linear_recurrence_eq_lem_228.trans (congrArg (diagonal · * _) (funext fun i => congrArg _ (by
    have := w i; omega)))
  refine ⟨⟨⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩, f⟩, fun B _ I artinGaloisDef_324 m x τ t => (existsUnique_congr fun y => and_congr_left' (show
    (Ideal.Quotient.mk I).comp y = _ ↔ TensorLiouvilleNs16 I x y from DFunLike.ext_iff.trans (forall_congr' fun r => Ideal.Quotient.eq))).1 (SchemesCurvesNs744.mvpoly_poly_tot_deg_exists_lem_44 p _ _ c.t ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ c.measurableDef_2 B I artinGaloisDef_324 m ((Ideal.Quotient.mk I).comp x) τ
      fun i => Ideal.Quotient.eq.2 (t i)), c.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ c.polynomial_rings_eq_of_inj_lem_26,
    ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => ?_), c.sumDef_80⟩, e.hH.2.1 ▸ f1, g, ⟨⟨g.isUnit, witt_subspace_prop_of_abs_lem_2 (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) c.matrix_linear_eq_zero_of_norm_lem_2 ?_⟩,
      fun _ _ _ => trivial⟩, linear_recurrence_eq_lem_228⟩
  · have := w i
    rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
    change _ = 0 ↔ _
    omega
  · rw [← linear_recurrence_eq_lem_228, e.hH.2.1]
    exact f2
theorem witt_subspace_exists_lem_64 (h : c ∈ e.𝒜 M) : ∃ φ, CoreArithmeticNs3762.Lift c φ := by
  have := (e.val_fld_2590.phi M c h).1
  have m := Ideal.mem_span_singleton_self (p : c.R)
  have : CharP (c.R ⧸ Ideal.span {(p : c.R)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (SchemesCurvesNs744.mvpoly_poly_tot_deg_exists_lem_44 p _ _ c.t ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ c.measurableDef_2 _ _ c.tendsto_eq_lem_400 m ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => c.t i ^ p)
    fun i => rfl).exists.imp fun φ h f => Ideal.Quotient.eq.1 (DFunLike.congr_fun h.1 f)
theorem witt_subspace_prop_lem_278 (K : WittSubspaceNs754 p e.H e.μ ⊤) (h : c ∈ e.𝒜 M) {φ φ'} (f : CoreArithmeticNs3762.Lift c φ) (f' : CoreArithmeticNs3762.Lift c φ') {ψ : A →+* A} {x G} (d : MatrixLinearNs1720 p A)
    (k : Lift p ψ) (b : CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 c φ) ψ x G) : CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 c φ') ψ x G := by
  obtain ⟨Y, y, rfl⟩ := b
  have o := witt_subspace_eq_lem_834 e h f
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ _ o _ _ _ φ φ' (ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 o.pad.1) fun r =>
    sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (f' r) (f r)
  have j : mvpoly_poly_ideal_eq_zero_lem_10 e.H (e.complex_analytic_eq_lem_4 c φ) = CoreArithmeticNs3762.mvpoly_poly_ideal_eq_zero_lem_10 c := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [mvpoly_poly_ideal_eq_zero_lem_10, ih, e.hH.2.1]; rfl
  have z' : e.Φ c φ' = Z * e.Φ c φ := sub_eq_zero.1 (Matrix.ext fun i i' => witt_subspace_eq_zero_lem_8 c.tendsto_eq_lem_400 fun k => by
    obtain ⟨-, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := z
    obtain ⟨N, ⟨Q, n1⟩, polynomial_rings_not_lem_24⟩ := ((e.val_fld_2590.sumDef_528 M c h φ φ' f f' q witt_subspace_eq_lem_336 k).and (core_arithmetic_exists_lem_182 k)).exists
    rw [j] at polynomial_rings_not_lem_24
    rw [← sub_sub_sub_cancel_right _ _ (_ * e.Φ c φ), n1, ← sub_mul, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      mul_apply]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k))
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (polynomial_rings_not_lem_24 i l)))
  have d' := ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 d
  have m := ideal_eq_lem_466 (x := x) f' k
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d' m
  have polynomial_rings_eq_lem_4492 := witt_subspace_eq_of_ideal_lem_12 x z (ideal_le_lem_10 x)
  exact ⟨T, witt_subspace_eq_lem_2896 t _ _, by
    rw [(K.ty _ _ _ o _ _ _ _ _ d' y.1).1.unique y (((K.ty _ _ _ o _ _ _ _ _ d' polynomial_rings_eq_lem_4492.1).2 _ polynomial_rings_eq_lem_4492).2.2.2 _ T m t), mul_assoc,
      ← Matrix.map_mul]
    exact congrArg (T * Matrix.map · x) z'.symm⟩
omit e in
theorem witt_subspace_eq_lem_800 (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) : IsCoreArithmeticExistsPred112 := fun D C g _ => (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 _ _ g.H g.hH.1).imp fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨witt_subspace_exists_lem_64 e m, fun φ f => ⟨witt_subspace_eq_lem_834 e m f, fun φ' f' A _ ψ x G => witt_subspace_prop_lem_278 e (h.2 ⊤ p _ Fact.out c (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)) m f f'⟩⟩⟩

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
