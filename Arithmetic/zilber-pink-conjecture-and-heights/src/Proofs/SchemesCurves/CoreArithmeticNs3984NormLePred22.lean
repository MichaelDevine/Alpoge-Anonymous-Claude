import Proofs.CoreArithmetic.CoreArithmeticNs3984PolynomialRingsEq
import Proofs.SchemesCurves.ACoprimeEq38

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 K A
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d M M' M'' : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q : ArtinGaloisNs1088 e} {α : CoreArithmeticNs1920 D.n ℚ} {η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
  {a : ComplexAnalyticNs64 e.w C e.s M} {b : ComplexAnalyticNs64 e.w C e.s M'} {c c' : ComplexAnalyticNs64 e.w C e.s 3} {h h' : CoreArithmeticNs1920 e.s.N ℂ} {φ : b.R →+* a.R} {Γ : CoreArithmeticNs1920 e.s.N a.R}

variable (e) in
abbrev IsNormLePred22 : CoreArithmeticNs1920 e.s.N e.w.V →+* CoreArithmeticNs1920 e.s.N ℂ := e.w.V.subtype.mapMatrix
variable (a) in
def complex_analytic_eq_lem_4 : CoreArithmeticNs812 e.s.N e.s.m a.R := e.complex_analytic_eq_lem_4 a (Classical.epsilon (CoreArithmeticNs3762.Lift a))
theorem mvpoly_poly_le_of_submodule_lem (m : a ∈ e.𝒜 M) : CoreArithmeticNs3762.Lift a (Classical.epsilon (CoreArithmeticNs3762.Lift a)) := Classical.epsilon_spec (witt_subspace_exists_lem_64 e m)
theorem IsAnalyticLtPred (m : a ∈ e.𝒜 M) : (complex_analytic_eq_lem_4 a).ConvexMeasureSitesNs2 p e.H e.μ ⊤ := witt_subspace_eq_lem_834 e m (mvpoly_poly_le_of_submodule_lem m)
variable (e) in
structure SchemesCurvesNs264 : Prop where
  K : ∀ Λ, WittSubspaceNs754 p e.H e.μ Λ
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ x, (∃! G, CoreArithmeticNs2796 p e.H (complex_analytic_eq_lem_4 a) e.artinGaloisDef_1360 x G) ∧ ∀ G, CoreArithmeticNs2796 p e.H (complex_analytic_eq_lem_4 a) e.artinGaloisDef_1360 x G → coreArithmeticDef_382 p e.H e.μ ⊤ G ∧
    ∀ x' G' Y, CoreArithmeticNs2796 p e.H (complex_analytic_eq_lem_4 a) e.artinGaloisDef_1360 x' G' → SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 a) (Ideal.span {(p : e.W)}) x x' Y → ConvexMeasureCellNs6 e.artinGaloisDef_1360 G G' Y
  G : ∃ c, IsPolynomialRingsEqPred380 e.H c ∧ IsUnit (c.factorial : e.W)
  coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22
  hk : ∀ (P : ArtinGaloisNs1088 e) c x h, ArtinGaloisNs1958 P c x h → ∀ η ∈ e.IsAbsExistsPred234, (∃ c' x' h', ArtinGaloisNs1958 (P.core_arithmetic_eq_lem_134 η) c' x' h') ∧
    ∀ c' x' h', ArtinGaloisNs1958 (P.core_arithmetic_eq_lem_134 η) c' x' h' → ∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.w.V.toSubring, CoreArithmeticNs3732 e.H e.μ k ∧ h = h' * k
  matrixLinearDef_284 : ∀ P Q : ArtinGaloisNs1088 e, PolynomialRingsNs6 P Q → ∀ η ∈ MatrixLinearNs806 D p, PolynomialRingsNs6 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η)
theorem mvpolyPolyDef_862 (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : IsArtinGaloisExistsPred504) : IsPrimePrimeExistsPred fun e _ => SchemesCurvesNs264 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvpolyPolyDef_32 ty nat artinGaloisDef_1108 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_260 g.hH.1
  obtain ⟨combinatoricsGraphDef_634, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658), fun M a m x => (h2 ⊤ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ _ (IsAnalyticLtPred m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨matrix_linear_eq_lem_12938, h3, core_arithmetic_eq_of_prime_lem_60 combinatorics_graph_prop_lem_2 (by omega) w.2.1⟩, coeff_nat_deg_sum_iff_lem,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (a b φ Γ) in
structure ArtinGaloisNs2824 (α : CoreArithmeticNs1920 D.n ℚ) : Prop where
  aut : IsArtinGaloisNeZeroPred6 e.H ⊤ Γ
  sum_le_lem_288 : cont_eq_lem_28 e.toLoc (complex_analytic_eq_lem_4 a) (complex_analytic_eq_lem_4 b) φ Γ
  ul : ArtinGaloisLocNs p φ
  fb : ∀ x G G', CoreArithmeticNs2796 p e.H (complex_analytic_eq_lem_4 a) e.artinGaloisDef_1360 x G → CoreArithmeticNs2796 p e.H (complex_analytic_eq_lem_4 b) e.artinGaloisDef_1360 (x.comp φ) G' → ConvexMeasureCellNs6 e.artinGaloisDef_1360 G G' (Γ.map x)
  on : ∀ x y E, a.ArtinGaloisNs2186 x y E → ∃ E', b.ArtinGaloisNs2186 (x.comp φ) (mvpoly_poly_eq_lem_4 α y) E' ∧ E' * coeff_deg_sum_mem_lem α = IsNormLePred22 e (Γ.map x) * E
theorem witt_eq_of_prime_lem_20 {x x' y E E'} (u : a.ArtinGaloisNs2186 x y E) (v : a.ArtinGaloisNs2186 x' y E') (n : MatrixLinearNs814 x x') : x = x' :=
  ((a.matrix_linear_eq_lem_10600 x y E u y).1 (matrix_linear_eq_lem_13062 (matrix_linear_eq_lem_3546 u))).unique ⟨⟨E, u⟩, MatrixLinearNs814.core_arithmetic_eq_lem_114⟩ ⟨⟨E', v⟩, n⟩
theorem artin_galois_prop_of_abs_lem {x x' : a.R →+* e.w.V} (n : MatrixLinearNs814 x x') : ∃ π : e.w.V, e.v.ν π < 1 ∧ π ∣ p ∧ TensorLiouvilleNs16 (Ideal.span {π}) x x' := by
  obtain ⟨f, hf, ht⟩ := a.measurableDef_2
  letI := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin e.s.m) (ZMod p)) (a.R ⧸ Ideal.span {(p : a.R)}) := hf
  obtain ⟨k, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := MvPolynomial (Fin e.s.m) (ZMod p))
    (S := a.R ⧸ Ideal.span {(p : a.R)})).1 inferInstance
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (.X i))
  obtain ⟨π, c, d, d'⟩ := IsMatrixLinearLePred76 (e := e.toLoc) p fun i => x' (Sum.elim a.t r i) - x (Sum.elim a.t r i)
  have z : ∀ y : a.R →+* e.w.V, ∀ s ∈ Ideal.span {(p : a.R)}, (Ideal.Quotient.mk (Ideal.span {π})).comp y s = 0 := fun y s m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_singleton_le_span_singleton.2 d (ideal_le_lem_10 y (Ideal.mem_map_of_mem y m)))
  have q : ∀ i, Ideal.Quotient.lift _ _ (z x') (Ideal.Quotient.mk _ (Sum.elim a.t r i)) =
      Ideal.Quotient.lift _ _ (z x) (Ideal.Quotient.mk _ (Sum.elim a.t r i)) := fun i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d' i))
  have : Ideal.Quotient.lift _ _ (z x') = Ideal.Quotient.lift _ _ (z x) := (RingHom.cancel_right (f := g.toRingHom) hg).1
    (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (RingHom.ext_zmod _ _) fun i => by
      have := q (.inl i)
      rwa [Sum.elim_inl, ← ht, show f (.X i) = g (.C (.X i)) from (g.commutes _).symm] at this) fun i => by
      have := q (.inr i)
      rwa [Sum.elim_inr, hr] at this)
  exact ⟨π, c.elim (fun u => by rw [u, val_le_of_mvpoly_poly_lem]; exact submoduleAbsDef_2 (e := e.toLoc)) fun ⟨i, u⟩ => u ▸ schemes_curves_iff_lem_26.2 n _, d, fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))⟩
theorem schemes_curves_mem_lem_272 (P : ArtinGaloisNs1088 e) : P.core_arithmetic_eq_lem_134 1 = P := congrArg (ArtinGaloisNs1088.mk P.y · P.E) (mul_one _)
theorem matrix_mem_lem_256 : 1 ∈ e.IsAbsExistsPred234 := ⟨1, 1, 1, core_arithmetic_mem_lem_1244, complex_analytic_ne_zero_lem_18, by rw [convex_measure_eq_lem_3208, mul_one], fun _ _ _ _ _ _ =>
  ⟨1, one_mem _, by rw [matrix_mem_lem_142, Matrix.mul_one, Matrix.one_mul]⟩⟩
theorem schemes_curves_lt_lem_22 (m : η ∈ e.IsAbsExistsPred234) : η ∈ MatrixLinearNs806 D p := let ⟨_, _, _, k, u, v, _⟩ := m; v ▸ core_arithmetic_mem_lem_1212 (prime_mem_lem_40 u) k.1
theorem schemes_curves_mem_lem_178 (h3 : 3 < p) (u : ArtinGaloisNs3002 D D d α) (k : η ∈ matrix_linear_exists_lem_1216 D p (3 * (d * d))) : matrix_linear_prop_lem_860 p α * (η * matrix_linear_prop_lem_860 p α⁻¹) ∈ matrix_linear_exists_lem_1216 D p 3 := by
  have s : ∀ κ ∈ matrix_linear_exists_lem_1216 D p (3 * (d * d)), IsNormLePred52 3 (matrix_linear_prop_lem_860 p α * (κ * matrix_linear_prop_lem_860 p α⁻¹)) 1 := fun κ k => by
    have := matrix_linear_prop_of_norm_lem_2 u.1 u.1 (fun _ => norm_eq_lem_102 u) (fun _ => norm_eq_lem_102 (core_arithmetic_eq_lem_25606 u)) k.2.1
    rwa [one_mul, core_arithmetic_eq_lem_19198 u] at this
  refine ⟨core_arithmetic_mem_lem_1212 (prime_mem_lem_40 u) (core_arithmetic_mem_lem_1212 k.1 (prime_mem_lem_40 (core_arithmetic_eq_lem_25606 u))), s _ k, core_arithmetic_iff_lem_468.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, norm_lt_lem_98 u, inv_eq_right_inv (core_arithmetic_eq_lem_19636 u), mul_assoc]
  exact (norm_le_lem_270.1 (s _ (coprime_exists_lem_14 h3 k)) q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 3) matrix_linear_mem_lem_1998

variable (E : SchemesCurvesNs264 e)
include E
theorem SchemesCurvesNs264.core_arithmetic_eq_lem_106 : 3 < p := (E.K ⊤).hp.2
theorem SchemesCurvesNs264.v : MatrixLinearNs1720 p e.w.V := (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.1
theorem SchemesCurvesNs264.convexMeasureDef_8 : MatrixLinearNs1720 p e.W := (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.1
theorem SchemesCurvesNs264.matrix_eq_lem_36 : MatrixLinearNs1610 p (Ideal.span {(p : e.W)}) p := ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 E.convexMeasureDef_8
theorem SchemesCurvesNs264.IsMatrixLinearLePred76 : IsLocalRing.maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, h⟩ := (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).1.2; h.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem SchemesCurvesNs264.computable_eq_lem_4 {R : Type} [CommRing R] {x x' : R →+* e.W} (n : MatrixLinearNs814 (e.ι.comp x) (e.ι.comp x')) : TensorLiouvilleNs16 (Ideal.span {(p : e.W)}) x x' :=
  fun f => E.IsMatrixLinearLePred76 ▸ fun u => (schemes_curves_iff_lem_26.2 n f).not_ge ((map_one e.v.ν).ge.trans (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 ((map_sub e.ι _ _ ▸ u.map e.ι :).dvd (a := 1))))
theorem SchemesCurvesNs264.t {R : Type} [CommRing R] {m : ℕ} {a : CoreArithmeticNs812 e.s.N m R} {x x' : R →+* e.W} {Y} (y : SchemesCurvesNs588 e.H a (Ideal.span {(p : e.W)}) x x' Y) :
    T e.toLoc a (e.ι.comp x) (e.ι.comp x') (Y.map e.ι) := ⟨p, core_arithmetic_eq_lem_21396 E.core_arithmetic_eq_lem_106, witt_subspace_eq_of_ideal_lem_12 _ y (ideal_le_lem_10 _)⟩
theorem SchemesCurvesNs264.propIndicator (m : a ∈ e.𝒜 M) {ψ} (f : CoreArithmeticNs3762.Lift a ψ) {x G} : CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a ψ) e.artinGaloisDef_1360 x G ↔ CoreArithmeticNs2796 p e.H (complex_analytic_eq_lem_4 a) e.artinGaloisDef_1360 x G :=
  have l := (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.1
  ⟨witt_subspace_prop_lem_278 e (E.K ⊤) m f (mvpoly_poly_le_of_submodule_lem m) E.convexMeasureDef_8 l, witt_subspace_prop_lem_278 e (E.K ⊤) m (mvpoly_poly_le_of_submodule_lem m) f E.convexMeasureDef_8 l⟩
theorem SchemesCurvesNs264.matrix_linear_eventually_lem_124 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (l : 3 ∣ M) {g} (c : d.Coprime p) (u : ArtinGaloisNs3002 D D d α) (o : CoreArithmeticNs3762.Over a b φ g α) :
    ArtinGaloisNs2824 a b φ g.1 α := by
  have artinGaloisDef_260 : IsArtinGaloisNeZeroPred6 e.H ⊤ g.1 := ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩
  have fl : ∀ i, IsSumEqPred30 e.H (complex_analytic_eq_lem_4 a) (complex_analytic_eq_lem_4 b) (a.d i) (RingHom.id _) φ g.1 := fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q
  have sum_le_lem_288 : cont_eq_lem_28 e.toLoc (complex_analytic_eq_lem_4 a) (complex_analytic_eq_lem_4 b) φ g.1 := fun A _ => (E.K ⊤).nat _ _ _ (IsAnalyticLtPred m) A _ _ _ ⊤ φ _ (IsAnalyticLtPred m') fl
  refine ⟨artinGaloisDef_260, sum_le_lem_288, fun A _ I π x y d => (E.K ⊤).artin_galois_prop_lem_1510 (IsAnalyticLtPred m) d (IsAnalyticLtPred m') artinGaloisDef_260 (fun i j t => o.2.1 i j (by
    have := e.hH.2.2 i; have := e.hH.2.2 j; rw [Fin.lt_def]; omega)) fl x y, fun x G G' f f' => ?_, fun x y F k => ?_⟩
  · obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := e.val_fld_2590.nat M M' a m b m' φ g α d c u o _ (mvpoly_poly_le_of_submodule_lem m')
    obtain ⟨Y, y, rfl⟩ := (E.propIndicator m p1).2 f
    obtain ⟨Y', y', rfl⟩ := f'
    have := sum_le_lem_288 _ _ _ (x.comp ψ) (e.artinGaloisDef_1360.comp x) Y Y' E.matrix_eq_lem_36 y.1 (witt_subspace_eq_lem_2896 y _ _) (by
      rw [show (x.comp ψ).comp φ = _ from congrArg x.comp p2]; exact y')
    refine (mul_assoc _ _ _).trans ((congrArg (Y' * ·) ((map_mul x.mapMatrix _ _).symm.trans ((congrArg x.mapMatrix core_arithmetic_ne_zero_lem_70).trans
      (map_mul _ _ _)))).trans ?_)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) this).trans (mul_assoc _ _ _))
  · obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y F k
    rw [matrix_linear_eq_lem_11686 E.core_arithmetic_eq_lem_106 l u k, Nat.cast_one, one_smul] at w
    exact ⟨F', u', w⟩
theorem SchemesCurvesNs264.comp {c : ComplexAnalyticNs64 e.w C e.s M''} {φ' Γ'} (m : b ∈ e.𝒜 M') (o : ArtinGaloisNs2824 a b φ Γ 1) (o' : ArtinGaloisNs2824 b c φ' Γ' α) :
    ArtinGaloisNs2824 a c (φ.comp φ') (Γ'.map φ * Γ) α := by
  have q : ∀ {A : Type} [CommRing A] (x : a.R →+* A), (Γ'.map φ * Γ).map x = Γ'.map (x.comp φ) * Γ.map x := fun _ => Matrix.map_mul
  refine ⟨linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 o'.aut φ) o.aut, fun A _ I π x x' Y Y' d n y y' => ?_, fun A _ I π x y d n => ?_, fun x G G' f f' => ?_,
    fun x y F k => ?_⟩
  · obtain ⟨Z, z, -⟩ := ((E.K ⊤).ty _ _ _ (IsAnalyticLtPred m) A I π (x.comp φ) (x'.comp φ) d fun f => n (φ f)).1
    rw [q, q, ← mul_assoc, o'.sum_le_lem_288 A I π _ _ Z Y' d (fun f => n (φ f)) z y', mul_assoc, o.sum_le_lem_288 A I π x x' Y Z d n y z, mul_assoc]
  · obtain ⟨z, matrix_linear_mem_lem_1776, rfl⟩ := o'.ul A I π (x.comp φ) y d n
    obtain ⟨w, abelianHeightsDef_260, rfl⟩ := o.ul A I π x z d matrix_linear_mem_lem_1776
    exact ⟨w, abelianHeightsDef_260, rfl⟩
  · obtain ⟨Z, z, -⟩ := (E.fb _ b m (x.comp φ)).1
    rw [ConvexMeasureCellNs6, q, ← mul_assoc, o'.fb _ Z G' z f', mul_assoc, o.fb x G Z f z, Matrix.map_mul, mul_assoc]
  · obtain ⟨F', u, w⟩ := o.on x y F k
    rw [matrix_linear_ne_zero_lem_240] at u
    obtain ⟨F'', u', w'⟩ := o'.on _ y F' u
    exact ⟨F'', u', by rw [w', q, map_mul, Matrix.mul_assoc, ← w, matrix_mem_lem_142, Matrix.mul_one]⟩
theorem SchemesCurvesNs264.inj (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : ArtinGaloisNs2824 a b φ Γ α) {x x' : a.R →+* e.w.V} (n : MatrixLinearNs814 x x')
    (z : x.comp φ = x'.comp φ) : x = x' :=
  let ⟨_, u, v, w⟩ := artin_galois_prop_of_abs_lem n; CoreArithmeticNs3984.inj E.v (E.K ⊤) (IsAnalyticLtPred m) (IsAnalyticLtPred m') o.ul u v w z
theorem SchemesCurvesNs264.schemes_curves_exists_lem_116 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : ArtinGaloisNs2824 a b φ Γ α) {z : a.R →+* e.w.V} {x} (u : z.comp φ = e.ι.comp x) :
    ∃ w, z = e.ι.comp w ∧ w.comp φ = x := by
  obtain ⟨y, n⟩ := schemes_curves_prop_of_mvpoly_poly_lem_52 E.coeff_nat_deg_sum_iff_lem SchemesCurvesNs744.mvpoly_poly_tot_deg_exists_lem_44 e.toLoc a.t ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ a.measurableDef_2 z
  obtain ⟨w, abelianHeightsDef_260, rfl⟩ := o.ul _ _ _ y x E.matrix_eq_lem_36 (witt_subspace_eq_lem_3536 (E.computable_eq_lem_4 (u ▸ fun f => n (φ f))))
  exact ⟨w, E.inj m m' o ((n.euclidDef MatrixLinearNs814.core_arithmetic_eq_lem_114).euclidDef (schemes_curves_iff_lem_26.1 (ideal_lt_lem (core_arithmetic_eq_lem_21396 E.core_arithmetic_eq_lem_106).core_arithmetic_le_lem_36 fun f =>
    ideal_le_lem_10 e.ι (map_sub e.ι _ _ ▸ Ideal.mem_map_of_mem e.ι (abelianHeightsDef_260 f) :)))) u, rfl⟩
theorem SchemesCurvesNs264.matrix_linear_iff_lem_538 {x x'} (u : ArtinGaloisNs1958 P c x h) (v : ArtinGaloisNs1958 P c x' h') (n : MatrixLinearNs814 x x') : x = x' ∧ h = h' := by
  obtain ⟨y, a, F, w, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', a', F', w', k', o'⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨d, cd, α, hk, t1, t2, matrix_linear_le_lem_2088⟩ := schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 w) w'
  obtain ⟨γ, g, rfl⟩ := artin_galois_le_lem_2804 hk cd three_pos (matrix_linear_eq_lem_12938 E.core_arithmetic_eq_lem_106) (matrix_linear_mem_lem_1602 E.core_arithmetic_eq_lem_106 k ((show a' = _ from t2) ▸ k'))
  have polynomial_rings_le_lem_1078 := matrix_mem_lem_166 g (show c.ArtinGaloisNs2186 x' (arithmeticAction γ y) F' from core_arithmetic_eq_lem_4192 γ y ▸ (show y' = _ from t1) ▸ o')
  obtain rfl := witt_eq_of_prime_lem_20 o polynomial_rings_le_lem_1078 n
  exact ⟨rfl, matrix_linear_mem_lem_1272 o (by
    rw [← show h' * (F' * coeff_deg_sum_mem_lem (submoduleDef_162 γ)) = h * F from (Matrix.mul_assoc _ _ _).symm.trans matrix_linear_le_lem_2088, ← matrix_linear_eq_lem_11686 E.core_arithmetic_eq_lem_106 dvd_rfl o polynomial_rings_le_lem_1078])⟩
theorem SchemesCurvesNs264.matrix_linear_le_of_matrix_lem_2 {x x'} (u : ArtinGaloisNs1958 P c x h) (u' : ArtinGaloisNs1958 (P.core_arithmetic_eq_lem_134 η) c' x' h') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z φ φ' Γ Γ' α, ArtinGaloisNs2824 a c φ Γ 1 ∧
    ArtinGaloisNs2824 a c' φ' Γ' α ∧ RingHom.comp z φ = x ∧ RingHom.comp z φ' = x' ∧ h * IsNormLePred22 e (Γ.map z) = h' * IsNormLePred22 e (Γ'.map z) ∧ ∀ Q z' k k', PolynomialRingsNs6 Q P →
      MatrixLinearNs814 z z' → ArtinGaloisNs1958 Q c (z'.comp φ) k → k * IsNormLePred22 e (Γ.map z') = k' * IsNormLePred22 e (Γ'.map z') → ArtinGaloisNs1958 (Q.core_arithmetic_eq_lem_134 η) c' (z'.comp φ') k' := by
  have h3 := E.core_arithmetic_eq_lem_106
  obtain ⟨y, a₀, F, w, linear_recurrence_eq_lem_476, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', a', F', w', linear_recurrence_eq_lem_486, o'⟩ := schemes_curves_exists_lem_172 u'
  obtain ⟨d, cd, β, hk, (rfl : y' = mvpoly_poly_eq_lem_4 β y), (rfl : a' = matrix_linear_prop_lem_860 p β * (a₀ * η)), (t : h' * F' * coeff_deg_sum_mem_lem β = h * F)⟩ :=
    schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 (schemes_curves_eq_lem_1472 w η)) w'
  have X := matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o)
  have c1 := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  obtain ⟨a, matrix_eq_lem_2602, ξ, φ, g, ⟨G, s⟩, rfl, v⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 d β y c' u'.1 x' F' c1 cd hk X o'
  obtain ⟨b, coreArithmeticDef_2492, val_fld_48, φ', g', ⟨G', s'⟩, rfl, v'⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 d 1 y c u.1 x F c1 cd (matrix_iff_lem_14 hk.1) X ((matrix_linear_ne_zero_lem_240 y).symm ▸ o)
  obtain ⟨f, supp_coeff_eq_lem_2, ψ, ψ', j, j', z, r, r', rfl, rfl, G'', s''⟩ := e.val_fld_2590.meet _ a matrix_eq_lem_2602 b coreArithmeticDef_2492 ξ val_fld_48 y G G' s s'
  have matrix_linear_le_lem_2040 := E.comp coreArithmeticDef_2492 (E.matrix_linear_eventually_lem_124 supp_coeff_eq_lem_2 coreArithmeticDef_2492 l c1 complex_analytic_ne_zero_lem_18 r') (E.matrix_linear_eventually_lem_124 coreArithmeticDef_2492 u.1 l c1 complex_analytic_ne_zero_lem_18 v')
  have polynomial_rings_le_lem_1078 := E.comp matrix_eq_lem_2602 (E.matrix_linear_eventually_lem_124 supp_coeff_eq_lem_2 matrix_eq_lem_2602 l c1 complex_analytic_ne_zero_lem_18 r) (E.matrix_linear_eventually_lem_124 matrix_eq_lem_2602 u'.1 l cd hk v)
  refine ⟨_, f, supp_coeff_eq_lem_2, z, _, _, _, _, β, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, rfl, rfl, ?_, fun Q z' k k' R n q t' => ?_⟩
  · obtain ⟨PolynomialRingsNs1186, p1, witt_subspace_eq_lem_336⟩ := matrix_linear_le_lem_2040.on z y _ s''
    obtain ⟨MatrixLinearNs1124, p2, core_arithmetic_exists_lem_182⟩ := polynomial_rings_le_lem_1078.on z y _ s''
    rw [matrix_linear_ne_zero_lem_240] at p1
    refine matrix_linear_mem_lem_1272 s'' ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← witt_subspace_eq_lem_336, ← core_arithmetic_exists_lem_182, matrix_mem_lem_142, Matrix.mul_one, matrix_linear_eq_lem_11686 h3 dvd_rfl p1 o, matrix_linear_eq_lem_11686 h3 dvd_rfl p2 o',
      ← Matrix.mul_assoc, t]
  obtain ⟨y₁, a₁, F₁, w₁, k₁, o₁⟩ := schemes_curves_exists_lem_172 q
  obtain ⟨γ, g, sp, cg⟩ := schemes_curves_prop_lem_1164 h3 R (coprime_eq_lem_38 w₁) (coprime_eq_lem_38 w) k₁ linear_recurrence_eq_lem_476 (d ^ 2) (pow_pos hk.1 2) (cd.pow_left 2)
  obtain ⟨h_step_hyp_54474, G₁, s₁, n'⟩ := matrix_linear_exists_lem_104 s'' (matrix_linear_eq_lem_13726 sp)
  obtain ⟨PolynomialRingsNs1186, p1, witt_subspace_eq_lem_336⟩ := matrix_linear_le_lem_2040.on h_step_hyp_54474 _ _ s₁
  obtain ⟨MatrixLinearNs1124, p2, core_arithmetic_exists_lem_182⟩ := polynomial_rings_le_lem_1078.on h_step_hyp_54474 _ _ s₁
  rw [matrix_linear_ne_zero_lem_240] at p1
  obtain rfl := E.inj supp_coeff_eq_lem_2 u.1 matrix_linear_le_lem_2040 (n'.euclidDef n) (witt_eq_of_prime_lem_20 p1 (matrix_linear_eq_lem_11594 g o₁) fun f => n'.euclidDef n _)
  have κ := matrix_mem_lem_130 (matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g)) k₁) (coprime_exists_lem_14 h3 linear_recurrence_eq_lem_476)
  refine matrix_linear_exists_lem_586 u'.1 (schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1472 w₁ η) ⟨_, cd.mul_left c1, _, complex_analytic_prop_lem_10 hk (matrix_linear_mem_lem_924 g), by rw [core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192]; rfl, ?_, ?_⟩)
    (matrix_mem_lem_130 (schemes_curves_mem_lem_178 h3 hk ⟨κ.1, sq d ▸ core_arithmetic_mem_lem_406 h3 linear_recurrence_eq_lem_476.1 ▸ matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 linear_recurrence_eq_lem_476.2.2) cg, κ.2.2⟩) linear_recurrence_eq_lem_486) p2
  · change _ * _ = _ * (a₁ * η)
    simp only [matrix_eq_lem_1392, mul_assoc]
    rw [← mul_assoc _ (matrix_linear_prop_lem_860 p β), core_arithmetic_eq_lem_19636 hk, one_mul, ← mul_assoc _ a₀, core_arithmetic_mem_lem_1310 h3 linear_recurrence_eq_lem_476.1, one_mul]
  · change k' * MatrixLinearNs1124 * _ = k * F₁
    rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, Matrix.mul_assoc k', core_arithmetic_exists_lem_182, ← Matrix.mul_assoc k', ← t', Matrix.mul_assoc k, ← witt_subspace_eq_lem_336, matrix_mem_lem_142, Matrix.mul_one,
      matrix_linear_eq_lem_11686 h3 dvd_rfl p1 (matrix_linear_eq_lem_11594 g o₁), Matrix.mul_assoc, Matrix.mul_assoc, ← core_arithmetic_eq_lem_376, matrix_eq_lem_1966 (matrix_linear_mem_lem_924 g), Matrix.mul_one]

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
