import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs1734IdealExistsPred74
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix CoreArithmeticNs2402 CoreArithmeticNs3984 MvPowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m m' p N : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : CoreArithmeticNs812 n m R} {a' : CoreArithmeticNs812 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A} {Y Y' g k k' G G' Γ : CoreArithmeticNs1920 n A}
  {φ : A →+* A} {ψ : B →+* B} {S : Subring A}
theorem polynomialRingsDef_1002 (h2 : IsUnit (2 : A)) (τ : A →+* B) {S' : Subring B} (hA : ∀ a ∈ S, τ a ∈ S') (le : Λ ≤ Λ') (h : g ∈ MatrixLinearNs1452.G H Λ S) :
    g.map τ ∈ MatrixLinearNs1452.G H Λ' S' :=
  (sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν u a b => Submonoid.mem_comap.2 ((MatrixLinearNs1452.convex_measure_eq_of_matrix_lem_154 τ ν u).symm ▸ MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν (hA _ a) (hA _ b))))
    (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i a b x c => Submonoid.mem_comap.2 ((MatrixLinearNs1452.matrix_eq_lem_446 τ h2 i x).symm ▸ MatrixLinearNs1452.matrix_linear_le_lem_2054 a (le b) (hA _ c))) :
    MatrixLinearNs1452.T H S ⊔ MatrixLinearNs1452.U H S Λ ≤ (MatrixLinearNs1452.G H Λ' S').comap (τ.mapMatrix : CoreArithmeticNs1920 n A →+* CoreArithmeticNs1920 n B)) h
theorem core_arithmetic_eq_lem_23054 (h : g ∈ MatrixLinearNs1452.G H Λ S) : IsMultiplicativeSpectrumPoint H Λ g := by
  have one : IsMultiplicativeSpectrumPoint H Λ (1 : CoreArithmeticNs1920 n A) := linear_recurrence_eq_lem_772 Λ.zero_mem _
  let M : Submonoid (CoreArithmeticNs1920 n A) := ⟨⟨{g | IsMultiplicativeSpectrumPoint H Λ g}, fun a b => IsMultiplicativeSpectrumPoint.mul a b fun _ s _ t => Λ.add_mem s t⟩, one⟩
  refine (sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν u _ _ => linear_recurrence_eq_lem_772 Λ.zero_mem _) (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i _ b x _ => ?_) : _ ≤ M) h
  have s : IsMultiplicativeSpectrumPoint H Λ (ad H.L A (Pi.single i 1)) := LinearRecurrenceNs128.ad fun j e => by
    by_cases c : j = i
    · exact c ▸ b
    · exact (e (Pi.single_eq_of_ne c _)).elim
  exact (one.add (s.smul _)).add (IsMultiplicativeSpectrumPoint.smul (M.pow_mem s 2) _)
theorem polynomial_rings_eq_lem_7404 (h : IsArtinGaloisNeZeroPred6 H Λ g) : IsArtinGaloisNeZeroPred6 H ⊤ g := ⟨h.1, fun _ _ _ => trivial⟩
theorem core_arithmetic_eq_lem_2152 (h : coreArithmeticDef_382 p H μ Λ G) : coreArithmeticDef_382 p H μ ⊤ G := let ⟨g, a, b⟩ := h; ⟨g, polynomial_rings_eq_lem_7404 a, b⟩
theorem core_arithmetic_eq_lem_18060 (h : CoreArithmeticNs3786 p H Λ N Γ) : CoreArithmeticNs3786 p H ⊤ N Γ := ⟨h.1, h.2.1, fun _ _ _ => trivial⟩
theorem coreArithmeticDef_72 (h : IsArtinGaloisNeZeroPred6 H Λ g) : g * g⁻¹ = 1 := mul_nonsing_inv _ (det_eq_of_matrix_lem_126 h)
theorem polynomial_rings_exists_lem_10 (h : IsArtinGaloisNeZeroPred6 H Λ g) : g⁻¹ * g = 1 := nonsing_inv_mul _ (det_eq_of_matrix_lem_126 h)
theorem complexAnalyticDef_6 (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) (g : CoreArithmeticNs1920 n A) : (g.map τ).map ψ = (g.map φ).map τ :=
  Matrix.ext fun i j => RingHom.congr_fun e (g i j)
theorem wittSubspaceDef_846 (h : ConvexMeasureCellNs6 φ G G' k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : ConvexMeasureCellNs6 ψ (G.map τ) (G'.map τ) (k.map τ) := by
  rw [ConvexMeasureCellNs6, complexAnalyticDef_6 τ e, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem prime_eventually_lem_4 (h : coreArithmeticDef_382 p H μ Λ G) (τ : A →+* B) : coreArithmeticDef_382 p H μ Λ (G.map τ) :=
  let ⟨_, a, b⟩ := h; ⟨_, polynomial_rings_prop_lem_392 a τ, by rw [b, Matrix.map_mul, linear_recurrence_eq_lem_474]⟩
theorem matrix_eq_lem_392 (τ : A →+* B) (c : A) (g : CoreArithmeticNs1920 n A) : (c • g).map τ = τ c • g.map τ := Matrix.ext fun _ _ => map_mul τ _ _
theorem prod_eq_lem_6 (τ : A →+* B) : (1 : CoreArithmeticNs1920 n A).map τ = 1 := map_one τ.mapMatrix
theorem core_arithmetic_eq_lem_1586 (h : CoreArithmeticNs3786 p H Λ N Γ) (τ : A →+* B) : CoreArithmeticNs3786 p H Λ N (Γ.map τ) :=
  ⟨fun v => by simpa using linear_recurrence_eq_lem_36 τ h.1 v, let ⟨_, e⟩ := h.2.1; ⟨_, by rw [← Matrix.map_mul, e, matrix_eq_lem_392, prod_eq_lem_6, map_pow, map_natCast]⟩,
    IsMultiplicativeSpectrumPoint.map (H := H) (S := Λ) h.2.2 τ⟩
theorem det_eq_lem_190 (r : IsRegular (p : A)) (h : CoreArithmeticNs3786 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨Γ', e⟩ := h.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem core_arithmetic_eq_lem_13326 (h : CoreArithmeticNs2796 p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : CoreArithmeticNs2796 p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc x τ ψ, e]; exact witt_subspace_eq_of_ideal_lem_12 τ t (ideal_le_lem_10 τ), Matrix.map_mul⟩
theorem core_arithmetic_eq_lem_11632 (h : ConvexMeasureNs1988 p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : ConvexMeasureNs1988 p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  let ⟨a, b, _, c, d⟩ := h; ⟨polynomial_rings_prop_lem_392 a τ, IsCoreArithmeticEqPred1214 b τ, _, core_arithmetic_eq_lem_13326 c τ e, wittSubspaceDef_846 d τ e⟩
theorem abs_eq_lem_1032 {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) : (ψ ^ N : B →+* B).comp τ = τ.comp (φ ^ N : A →+* A) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih]; rfl
theorem core_arithmetic_eq_lem_22916 {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) : (abelianHeightsDef_598 φ G Γ N).map τ = abelianHeightsDef_598 ψ (G.map τ) (Γ.map τ) N := by
  have : ∀ N, (IsAbsPropPred12 φ G N).map τ = IsAbsPropPred12 ψ (G.map τ) N := fun N => by
    induction N with
    | zero => exact prod_eq_lem_6 τ
    | succ N ih => rw [IsAbsPropPred12, IsAbsPropPred12, Matrix.map_mul, ← ih, complexAnalyticDef_6 τ e]
  rw [abelianHeightsDef_598, abelianHeightsDef_598, Matrix.map_mul, this, complexAnalyticDef_6 τ (abs_eq_lem_1032 e N)]
theorem matrix_det_deriv_eq_lem_10 {J : Ideal B} (τ : A →+* B) (h : TensorLiouvilleNs16 (Ideal.span {π}) x x') (e : τ π ∈ J) : TensorLiouvilleNs16 J (τ.comp x) (τ.comp x') := fun f => by
  obtain ⟨c, u⟩ := Ideal.mem_span_singleton'.1 (h f)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← u, map_mul]
  exact J.mul_mem_left _ e
theorem mvpoly_poly_eq_lem_10 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (hp : p.Prime) {ψ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A} (w : IsCoreArithmeticEqPred306 p φ ψ) : φ.comp constantCoeff = constantCoeff.comp ψ :=
  ((mvpolyPolyIdealDef_138 p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique ⟨rfl, fun i => by simp⟩
    ⟨RingHom.ext fun a => congrArg constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
theorem core_arithmetic_le_lem (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (hp : p.Prime) {ψ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A} (w : IsCoreArithmeticEqPred306 p φ ψ) :
    ψ.comp (MvPowerSeries.map φ) = (MvPowerSeries.map φ).comp ψ :=
  have z := (mvpolyPolyIdealDef_138 p m A φ hp w.1 w.2.1).2.2.2.2
  (z.1 _ _ z.2.1 (C.comp (φ.comp φ)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
    ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩ ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩
theorem sum_ne_zero_of_abs_lem (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (hp : p.Prime) (P : MatrixLinearNs1720 p A) (l : Lift p φ) {J : Ideal B} {u v : MatrixLinearNs1250 m A →+* B} (c : u.comp C = v.comp C)
    (hu : ∀ i, u (X i) ∈ J) (core_arithmetic_eq_lem_15176 : ∀ i, v (X i) ∈ J) : TensorLiouvilleNs16 J u v := fun f => Ideal.Quotient.eq.1 (RingHom.congr_fun
  (((mvpolyPolyIdealDef_138 p m A φ hp P l).2.2.2.2.1 _ ⊥ inferInstance ((Ideal.Quotient.mk J).comp (v.comp C)) 0 fun _ => zero_mem _).unique
    (y₁ := (Ideal.Quotient.mk J).comp v) (y₂ := (Ideal.Quotient.mk J).comp u) ⟨rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (core_arithmetic_eq_lem_15176 i)⟩
    ⟨c ▸ rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hu i)⟩) f)
section
variable (hp : p.Prime) {σ : R →+* R} (mvpoly_poly_le_of_submodule_lem : Lift p σ) (s : Function.Surjective σ)
include mvpoly_poly_le_of_submodule_lem s
theorem abs_eq_lem_542 (c : R) : ∃ u v, c = u ^ p + p * v := by
  obtain ⟨u, rfl⟩ := s c
  obtain ⟨v, e⟩ := Ideal.mem_span_singleton.1 (mvpoly_poly_le_of_submodule_lem u)
  exact ⟨u, v, by rw [← e, add_sub_cancel]⟩
theorem artin_galois_eq_zero_lem_220 (P : MatrixLinearNs1720 p A) (d : Derivation ℤ A A) (j : R →+* A) (c : R) : d (j c) = 0 := witt_subspace_eq_zero_lem_8 P.2 fun k => by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, v, rfl⟩ := abs_eq_lem_542 mvpoly_poly_le_of_submodule_lem s c
    have m := Ideal.mem_span_singleton_self (p : A)
    rw [map_add, map_pow, map_mul, map_natCast, map_add, d.leibniz_pow, d.leibniz, d.map_natCast, smul_zero, add_zero, pow_succ',
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul m (Ideal.mul_mem_left _ _ (ih u))) (Ideal.mul_mem_mul m (ih v))
include hp in
theorem integral_eq_of_cont_lem_12 (hs : ∀ z, (∀ k, π ^ k ∣ z) → z = 0) (q : π ∣ p) (h : TensorLiouvilleNs16 (Ideal.span {π}) x x') : x' = x :=
  RingHom.ext fun c => sub_eq_zero.1 (hs _ fun k => by
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, v, rfl⟩ := abs_eq_lem_542 mvpoly_poly_le_of_submodule_lem s c
      have e : x' (u ^ p + p * v) - x (u ^ p + p * v) =
          (∑ i ∈ Finset.range p, x' u ^ i * x u ^ (p - 1 - i)) * (x' u - x u) + p * (x' v - x v) := by
        rw [(Commute.all _ _).geom_sum₂_mul]; simp only [map_add, map_pow, map_mul, map_natCast]; ring
      rw [e, pow_succ']
      exact dvd_add (mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (Ideal.mem_span_singleton.1 (h u))).2 (q.mul_right _)) (ih u))
        (mul_dvd_mul q (ih v)))
end
variable (K : WittSubspaceNs754 p H μ Λ) (o : a.ConvexMeasureSitesNs2 p H μ Λ)
include K o
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (d : MatrixLinearNs1610 p I π) (m : TensorLiouvilleNs16 (Ideal.span {π}) x x') (m' : TensorLiouvilleNs16 (Ideal.span {π}) x x'') (t : SchemesCurvesNs588 H a I x x' Y)
    (t' : SchemesCurvesNs588 H a I x x'' Y') (f : CoreArithmeticNs3732 H μ (Y * Γ)) (f' : CoreArithmeticNs3732 H μ (Y' * Γ)) (r : IsRegular Γ.det) : x' = x'' ∧ Y = Y' := by
  have m₃ := matrixDerivCoeffDef_2 (witt_subspace_eq_lem_3536 m) m'
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ a o A I π _ _ d m₃
  obtain ⟨u, c⟩ := K.ty _ _ a o A I π _ _ d m
  obtain rfl := (K.ty _ _ a o A I π _ _ d m').1.unique t' ((c Y t).2.2.2 _ _ m₃ z)
  obtain rfl := K.core_arithmetic_eq_lem_5498 o d m₃ z (linear_recurrence_eq_of_det_lem_2 f (det_mul Y Γ ▸ (det_eq_of_matrix_lem_126 (c Y t).1).isRegular.mul r) (Matrix.mul_assoc Z Y Γ ▸ f'))
  exact ⟨rfl, u.unique t t'⟩
theorem ideal_exists_lem_8 (d : MatrixLinearNs1610 p I π) (x : R →+* A) {Z} (u : IsArtinGaloisNeZeroPred6 H Λ k) (f : CoreArithmeticNs3732 H μ k) (z : AbelianHeightsNs112 H μ Λ Z) (h : CoreArithmeticNs3732 H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ SchemesCurvesNs588 H a I x x' Y ∧ CoreArithmeticNs3732 H μ (Y * k⁻¹ * Γ) := by
  have E := K.tac_step_4 A I d.2.2.1 d.2.2.2.1
  have lo : ∀ {Z}, AbelianHeightsNs112 H μ Λ Z → IsArtinGaloisNeZeroPred6 H Λ (ex H (π • Z)) := fun z => E.linear_recurrence_eq_lem_116 fun i e => z i (right_ne_zero_of_mul e)
  obtain ⟨g1, g2⟩ := K.artinGaloisDef_1108 _ _ a o A I π x d
  obtain ⟨Z₁, ⟨matrix_linear_mem_lem_1776, f1⟩, -⟩ := g2 _ (linear_recurrence_eq_lem_954 (lo z) u) fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.linear_recurrence_eq_lem_504, show Ideal.Quotient.mk (Ideal.span {π}) ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)),
      show ex H (0 : IsPolynomialRingsEqPred490 n (A ⧸ Ideal.span {π})) = 1 by simp [ex, L.sum_eq_zero_lem_176], Matrix.one_mul]
    exact IsCoreArithmeticEqPred1214 f _ : CoreArithmeticNs3732 H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  obtain ⟨x', ⟨m, Y, t, f2⟩, -⟩ := g1 Z₁ matrix_linear_mem_lem_1776
  refine ⟨x', Y, m, t, ?_⟩
  have := matrix_linear_le_lem_816 (matrix_linear_le_lem_816 f2 (det_eq_lem f1 (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (lo z) u) (lo matrix_linear_mem_lem_1776))))) h
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y, coreArithmeticDef_72 (lo matrix_linear_mem_lem_1776), Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y * k⁻¹), polynomial_rings_exists_lem_10 (lo z), Matrix.mul_one] at this
variable (K' : WittSubspaceNs754 p H μ Λ') (o' : a'.ConvexMeasureSitesNs2 p H μ Λ') {η : R' →+* R} {k₀ : CoreArithmeticNs1920 n R} (u : IsArtinGaloisNeZeroPred6 H Λ' k₀)
  (fl : ∀ i, IsSumEqPred30 H a a' (a.d i) (.id R) η k₀⁻¹)
include K' o' u fl
theorem pull (d : MatrixLinearNs1610 p I π) (m : TensorLiouvilleNs16 (Ideal.span {π}) x x') (t : SchemesCurvesNs588 H a I x x' Y) :
    SchemesCurvesNs588 H a' I (x.comp η) (x'.comp η) ((k₀.map x')⁻¹ * Y * k₀.map x) := by
  obtain ⟨⟨Y', t', -⟩, -⟩ := K'.ty _ _ a' o' A I π (x.comp η) (x'.comp η) d fun f => m (η f)
  rwa [← sum_iff_lem_76 (det_eq_of_matrix_lem_126 u), ← K.nat _ _ a o A _ _ a' Λ' η _ o' fl I π x x' Y Y' d m t t', Matrix.mul_assoc, ← Matrix.map_mul, polynomial_rings_exists_lem_10 u,
    prod_eq_lem_6, Matrix.mul_one]
theorem core_arithmetic_prop_lem_1152 {G₀} (f : CoreArithmeticNs3732 H μ k₀) (b : CoreArithmeticNs2796 p H a' a.φ η G₀) (c : ConvexMeasureCellNs6 a.φ G₀ a.G k₀) (le : Λ ≤ Λ') (P : MatrixLinearNs1720 p A) (l : Lift p φ)
    (h : ConvexMeasureNs1988 p H μ Λ a φ G x k) : ConvexMeasureNs1988 p H μ Λ' a' φ G (x.comp η) (k * k₀.map x) := by
  obtain ⟨h1, h2, _, ⟨Y, t, rfl⟩, h3⟩ := h
  obtain ⟨Y₀, t₀, rfl⟩ := b
  have d := ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 P
  have s₀ := witt_subspace_eq_of_ideal_lem_12 x t₀ (ideal_le_lem_10 x)
  have s := pull K o K' o' u fl d t.1 t
  refine ⟨linear_recurrence_eq_lem_954 ⟨h1.1, fun i j e => le (h1.2 i j e)⟩ (polynomial_rings_prop_lem_392 u x), matrix_linear_le_lem_816 h2 (IsCoreArithmeticEqPred1214 f x), _,
    ⟨_, ((K'.ty _ _ a' o' A _ _ _ _ d s₀.1).2 _ s₀).2.2.2 _ _ s.1 s, rfl⟩, ?_⟩
  have e : a.G.map x * k₀.map x = k₀.map (x.comp a.φ) * (Y₀.map x * a'.G.map (x.comp η)) := by
    rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [ConvexMeasureCellNs6, ← Matrix.mul_assoc, h3, Matrix.map_mul, show (k₀.map x).map φ = k₀.map (φ.comp x) from rfl]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 u _)), e]

end PureShimura.CoreArithmeticNs1734.Y
