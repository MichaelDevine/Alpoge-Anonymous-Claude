import Proofs.SchemesCurves.CoreArithmeticNs3984NormLePred22
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 K A MvPowerSeries
open CoreArithmeticNs3762 (ComplexAnalyticNs64)
section
variable {n l p : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : CoreArithmeticNs1920 n A}
theorem matrix_eq_lem_252 (h : ConvexMeasureCellNs6 φ G G' k) (h' : ConvexMeasureCellNs6 φ G' G'' k') : ConvexMeasureCellNs6 φ G G'' (k' * k) := by
  rw [ConvexMeasureCellNs6, ← mul_assoc, h', mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem matrix_eq_lem_2564 (h : ConvexMeasureCellNs6 φ G G' k) (u : IsUnit k.det) : ConvexMeasureCellNs6 φ G' G k⁻¹ := by
  rw [ConvexMeasureCellNs6, ← mul_nonsing_inv_cancel_right _ G' u, h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem matrix_linear_eq_lem_2878 {Λ} {S : Subring A} (h : k ∈ MatrixLinearNs1452.G H Λ S) : k ∈ MatrixLinearNs1452.G H ⊤ ⊤ := (sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν _ _ _ => MatrixLinearNs1452.matrix_linear_ne_zero_lem_222
  (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν trivial trivial)) (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun _ a _ _ _ => MatrixLinearNs1452.matrix_linear_le_lem_2054 (Λ := ⊤) (A := ⊤) a trivial trivial) : MatrixLinearNs1452.T H S ⊔ MatrixLinearNs1452.U H S Λ ≤ MatrixLinearNs1452.G H ⊤ ⊤) h
theorem abs_ne_zero_lem_304 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {ϖ : Aˣ} (h : ϖ.1 = p) : H.tensorPower μ ϖ * coeffDef_30 p H μ A = (p : A) • 1 ∧
    coeffDef_30 p H μ A * H.tensorPower μ ϖ = (p : A) • 1 := by
  rw [coeffDef_30, PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, (commute_diagonal _ _).eq, and_self, diagonal_mul_diagonal, smul_one_eq_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rw [← h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add,
    Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w i)).2), sub_add_cancel, _root_.zpow_one]
theorem supp_coeff_eq_lem_16 {R : Type} [CommRing R] (h : MatrixLinearNs1720 p R) (f : Lift p φ) (s : Function.Surjective φ) (ι : A →+* R) (d : MatrixLinearRingNs4 R) (x : A) :
    d (ι x) = 0 := witt_subspace_eq_zero_lem_8 h.2 fun k => by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f x)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, Derivation.leibniz_pow,
      ← nsmul_add, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem (ih y) (Ideal.mul_mem_left _ _ (ih x)))
theorem polynomial_rings_eq_lem_7404 {Λ} (h : IsArtinGaloisNeZeroPred6 H Λ k) : IsArtinGaloisNeZeroPred6 H ⊤ k := ⟨h.1, fun _ _ _ => trivial⟩
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q : ArtinGaloisNs1088 e} {η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l}
  {c c' : ComplexAnalyticNs64 e.w C e.s 3} {h h' b b' g : CoreArithmeticNs1920 e.s.N e.K} {k k' : CoreArithmeticNs1920 e.s.N ℂ} {G G' j : CoreArithmeticNs1920 e.s.N e.W} {Y : CoreArithmeticNs1920 e.s.N e.w.V}
variable (e) in
abbrev coreArithmeticDef_926 : CoreArithmeticNs1920 e.s.N e.K →+* CoreArithmeticNs1920 e.s.N ℂ := e.K.subtype.mapMatrix
variable (e) in
abbrev mvpolyPolyDef_574 : CoreArithmeticNs1920 e.s.N e.W →+* CoreArithmeticNs1920 e.s.N e.K := e.W.subtype.mapMatrix
variable (e) in
abbrev sum_eq_lem_62 : CoreArithmeticNs1920 e.s.N e.K →+* CoreArithmeticNs1920 e.s.N e.K := (e.σ : e.K →+* e.K).mapMatrix
theorem matrix_linear_eq_of_matrix_lem_498 : Function.Injective (coreArithmeticDef_926 e) := Matrix.map_injective Subtype.val_injective
theorem core_arithmetic_eq_lem_1368 {x x'} (r : PolynomialRingsNs6 P Q) (u : ArtinGaloisNs1958 P c x (k * IsNormLePred22 e Y)) (v : ArtinGaloisNs1958 Q c x' k) (t : T e.toLoc (complex_analytic_eq_lem_4 c) x x' Y) : ArtinGaloisNs2082 P Q :=
  let ⟨π, s, y⟩ := t; ⟨r, c, x, x', k, _, π, Y, u, v, s, y⟩
theorem core_arithmetic_exists_lem_238 (n : ArtinGaloisNs2082 P Q) : ∃ c x x' k Y, ArtinGaloisNs1958 P c x (k * IsNormLePred22 e Y) ∧ ArtinGaloisNs1958 Q c x' k ∧ T e.toLoc (complex_analytic_eq_lem_4 c) x x' Y :=
  let ⟨_, c, x, x', k, _, π, Y, u, v, s, y⟩ := n; ⟨c, x, x', k, Y, u, v, π, s, witt_subspace_eq_lem_2896 y _ _⟩
theorem core_arithmetic_eq_lem_9490 {x} (u : ArtinGaloisNs1958 P c x k) (g) : ArtinGaloisNs1958 (P.matrix_linear_exists_lem g) c x (coreArithmeticDef_926 e g * k) :=
  let ⟨_, _, _, w, k, o⟩ := schemes_curves_exists_lem_172 u; matrix_linear_exists_lem_586 u.1 (by rw [Matrix.mul_assoc]; exact schemes_curves_eq_lem_3746 w g) k o
theorem combinatorics_graph_exists_lem_184 (r : PolynomialRingsNs6 P Q) (g) : PolynomialRingsNs6 P (Q.matrix_linear_exists_lem g) ∧ PolynomialRingsNs6 (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g) :=
  let ⟨P', Q', u, v, w⟩ := r; ⟨⟨P', Q'.matrix_linear_exists_lem g, u, schemes_curves_eq_lem_3746 v g, w⟩, P'.matrix_linear_exists_lem g, Q'.matrix_linear_exists_lem g, schemes_curves_eq_lem_3746 u g, schemes_curves_eq_lem_3746 v g, w⟩
theorem artin_galois_eq_of_prime_lem_52 {S : ArtinGaloisNs1088 e} (r : PolynomialRingsNs6 P Q) (u : Eq Q S) : PolynomialRingsNs6 P S := let ⟨P', Q', s, v, w⟩ := r; ⟨P', Q', s, schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 u) v, w⟩
theorem core_arithmetic_eq_lem_818 {S : ArtinGaloisNs1088 e} (n : ArtinGaloisNs2082 P Q) (u : Eq Q S) : ArtinGaloisNs2082 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := core_arithmetic_exists_lem_238 n; core_arithmetic_eq_lem_1368 (artin_galois_eq_of_prime_lem_52 n.1 u) a (matrix_linear_iff_lem_538 b u) t
theorem polynomial_rings_prop_of_matrix_det_lem_6 (q : b * sum_eq_lem_62 e h * mvpolyPolyDef_574 e G = (p : e.K) • h) (u : ConvexMeasureCellNs6 e.artinGaloisDef_1360 G' G j) :
    b * sum_eq_lem_62 e (h * mvpolyPolyDef_574 e j) * mvpolyPolyDef_574 e G' = (p : e.K) • (h * mvpolyPolyDef_574 e j) := by
  rw [map_mul, ← smul_mul_assoc, ← q, mul_assoc _ (mvpolyPolyDef_574 e G), ← map_mul (mvpolyPolyDef_574 e), u, map_mul, ← mul_assoc, ← mul_assoc]
  rfl
theorem cardDef_58 : IsRegular (p : e.K) := e.hϖ ▸ e.ϖ.isUnit.isRegular
variable (P h b c G) in
def CoreArithmeticNs1466 (x : c.R →+* e.W) : Prop := h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ ArtinGaloisNs1958 P c (e.ι.comp x) (coreArithmeticDef_926 e h) ∧ CoreArithmeticNs2796 p e.H (complex_analytic_eq_lem_4 c) e.artinGaloisDef_1360 x G ∧
  b * sum_eq_lem_62 e h * mvpolyPolyDef_574 e G = (p : e.K) • h
theorem CoreArithmeticNs1466.mk {x} (m : CoreArithmeticNs1466 P c h b G x) : MatrixLinearNs2044 P h b := ⟨m.1, c, x, m.2.1, _, G, mvpoly_poly_le_of_submodule_lem m.2.1.1, m.2.2⟩

variable (E : SchemesCurvesNs264 e)
include E
theorem SchemesCurvesNs264.submodule_eq_lem_196 (m : MatrixLinearNs2044 P h b) : ∃ c G x, CoreArithmeticNs1466 P c h b G x :=
  let ⟨u, c, x, a, _, G, f, v, w⟩ := m; ⟨c, G, x, u, a, (E.propIndicator a.1 f).1 v, w⟩
theorem SchemesCurvesNs264.polynomial_rings_eq_lem_90 {R : Type} [CommRing R] (τ : e.W →+* R) {g : CoreArithmeticNs1920 e.s.N R} (m : g ∈ MatrixLinearNs1452.G e.H Λ ⊤) : IsArtinGaloisNeZeroPred6 e.H Λ g ∧ g⁻¹ ∈ MatrixLinearNs1452.G e.H Λ ⊤ ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S), φ.mapMatrix g ∈ MatrixLinearNs1452.G e.H Λ ⊤ :=
  let ⟨_, a, u⟩ := E.G; have u := map_natCast τ _ ▸ u.map τ
  ⟨(a.aut u m).1, (a.aut u m).2, fun φ => MatrixLinearNs1452.matrix_surj_le_lem φ (a.two u) m⟩
theorem SchemesCurvesNs264.convexMeasureDef_860 : g ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring ↔ ∃ j ∈ MatrixLinearNs1452.G e.H Λ ⊤, mvpolyPolyDef_574 e j = g :=
  let ⟨_, a, u⟩ := E.G; (MatrixLinearNs1452.core_arithmetic_eq_of_inj_lem_56 (H := e.H) e.W.toSubring (a.two (R := e.W) u) Λ).symm ▸ Iff.rfl
theorem SchemesCurvesNs264.finrank_exists_of_card_abs_lem (a : IsArtinGaloisNeZeroPred6 e.H ⊤ j) (m : coreArithmeticDef_926 e (mvpolyPolyDef_574 e j) ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) : j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; b.desc (e.K.subtype.comp e.W.subtype) u a m
theorem SchemesCurvesNs264.sum_ne_zero_of_abs_lem {x x' : c.R →+* e.W} (m : c ∈ e.𝒜 3) (y : SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 c) (Ideal.span {(p : e.W)}) x x' j) : j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; let ⟨s, t, _⟩ := ((E.K ⊤).ty _ _ _ (IsAnalyticLtPred m) _ _ _ _ _ E.matrix_eq_lem_36 y.1).2 j y; b.sum_ne_zero_of_abs_lem u s (E.IsMatrixLinearLePred76 ▸ t)
theorem SchemesCurvesNs264.core_arithmetic_eq_lem_21936 {R : Type} [CommRing R] {m} {a : CoreArithmeticNs812 e.s.N m R} (o : a.ConvexMeasureSitesNs2 p e.H e.μ Λ) {x x'} (t : T e.toLoc a x x' Y) :
    k * IsNormLePred22 e Y⁻¹ * IsNormLePred22 e Y = k ∧ k * IsNormLePred22 e Y * IsNormLePred22 e Y⁻¹ = k := by
  have u := det_eq_of_matrix_lem_126 (t.polynomial_rings_eq_lem_90 E.v (E.K Λ) o).1
  simp only [mul_assoc, ← map_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u, map_one, mul_one, and_self]
theorem SchemesCurvesNs264.matrix_linear_eq_lem_120 {u} (n : ArtinGaloisNs2082 P Q) (v : ArtinGaloisNs1958 (Q.core_arithmetic_eq_lem_134 η) c' u k) : ∃ u' Y, ArtinGaloisNs1958 (P.core_arithmetic_eq_lem_134 η) c' u' (k * IsNormLePred22 e Y) ∧ T e.toLoc (complex_analytic_eq_lem_4 c') u' u Y := by
  obtain ⟨c, x, x', h, Y, a, a', t⟩ := core_arithmetic_exists_lem_238 n
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', rfl, rfl, q, r⟩ := E.matrix_linear_le_of_matrix_lem_2 a' v
  obtain ⟨z', Z, rfl, s, witt_subspace_eq_lem_336⟩ := t.up E.v (E.K ⊤) (IsAnalyticLtPred m) o.sum_le_lem_288 o.ul
  obtain ⟨Y', s', core_arithmetic_exists_lem_182⟩ := s.ideal_prime_eq_zero_lem E.v (E.K ⊤) (IsAnalyticLtPred v.1) o'.sum_le_lem_288
  exact ⟨_, Y', r P z' _ _ n.1 ((schemes_curves_iff_lem_26.1 s.core_arithmetic_le_lem_36).euclidDef MatrixLinearNs814.core_arithmetic_eq_lem_114) a (by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, map_mul, map_mul, ← mul_assoc, q, mul_assoc]), s'⟩
theorem SchemesCurvesNs264.matrix_linear_exists_of_finrank_matrix_lem {u} (n : ArtinGaloisNs2082 P Q) (v : ArtinGaloisNs1958 Q c' u k) : ∃ u' Y, ArtinGaloisNs1958 P c' u' (k * IsNormLePred22 e Y) ∧ T e.toLoc (complex_analytic_eq_lem_4 c') u' u Y :=
  schemes_curves_mem_lem_272 P ▸ E.matrix_linear_eq_lem_120 n ((schemes_curves_mem_lem_272 Q).symm ▸ v)
theorem SchemesCurvesNs264.trans {S : ArtinGaloisNs1088 e} (n : ArtinGaloisNs2082 P Q) (n' : ArtinGaloisNs2082 Q S) : ArtinGaloisNs2082 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := core_arithmetic_exists_lem_238 n'; let ⟨_, _, a', t'⟩ := E.matrix_linear_exists_of_finrank_matrix_lem n a
  core_arithmetic_eq_lem_1368 (matrix_linear_le_lem_1102 E.core_arithmetic_eq_lem_106 n.1 n'.1) (by rwa [map_mul, ← mul_assoc]) b (t'.trans E.v (E.K ⊤) (IsAnalyticLtPred a.1) t)
theorem SchemesCurvesNs264.artin_galois_eq_lem_4584 {x x'} (n : ArtinGaloisNs2082 P Q) (u : ArtinGaloisNs1958 P c x k) (v : ArtinGaloisNs1958 Q c x' k') (t : T e.toLoc (complex_analytic_eq_lem_4 c) x x' Y) : k = k' * IsNormLePred22 e Y := by
  obtain ⟨z, Z, a, s⟩ := E.matrix_linear_exists_of_finrank_matrix_lem n v
  obtain ⟨rfl, rfl⟩ := E.matrix_linear_iff_lem_538 u a (((schemes_curves_iff_lem_26.1 t.core_arithmetic_le_lem_36).euclidDef MatrixLinearNs814.core_arithmetic_eq_lem_114).euclidDef ((schemes_curves_iff_lem_26.1 s.core_arithmetic_le_lem_36).euclidDef MatrixLinearNs814.core_arithmetic_eq_lem_114))
  rw [s.matrix_linear_eq_of_mvpoly_poly_lem_8 E.v (E.K ⊤) (IsAnalyticLtPred v.1) t]
theorem SchemesCurvesNs264.core_arithmetic_exists_lem_994 {x u} (m : CoreArithmeticNs1466 P c h b G x) (i : η ∈ e.IsAbsExistsPred234) (v : ArtinGaloisNs1958 (P.core_arithmetic_eq_lem_134 η) c' u k) :
    ∃ x' j G', u = e.ι.comp x' ∧ j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ CoreArithmeticNs1466 (P.core_arithmetic_eq_lem_134 η) c' (h * mvpolyPolyDef_574 e j) b G' x' := by
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := m
  obtain ⟨k₁, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := (E.hk P c _ _ log_sum_prod_exists_lem η i).2 _ _ _ v
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', s, rfl, q, -⟩ := E.matrix_linear_le_of_matrix_lem_2 log_sum_prod_exists_lem v
  obtain ⟨w, rfl, rfl⟩ := E.schemes_curves_exists_lem_116 m log_sum_prod_exists_lem.1 o s
  obtain ⟨F, f1, -⟩ := (E.fb _ f m w).1
  obtain ⟨G', f2, -⟩ := (E.fb _ c' v.1 (w.comp φ')).1
  have a := polynomial_rings_prop_lem_392 o'.aut w
  obtain rfl : k = coreArithmeticDef_926 e (h * mvpolyPolyDef_574 e (Γ.map w * (Γ'.map w)⁻¹)) := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, show coreArithmeticDef_926 e h * coreArithmeticDef_926 e (mvpolyPolyDef_574 e (Γ.map w)) = k * coreArithmeticDef_926 e (mvpolyPolyDef_574 e (Γ'.map w)) from q, mul_assoc,
      ← map_mul, ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a), map_one, map_one, mul_one]
  rw [map_mul, mul_assoc] at linear_recurrence_eq_lem_500
  have j := E.finrank_exists_of_card_abs_lem (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 o.aut w) (linear_recurrence_eq_lem_872 a)) (inv_eq_left_inv (((E.polynomial_rings_eq_lem_90 e.W.subtype m1).1.1.1.map (coreArithmeticDef_926 e)).mul_left_cancel
    (linear_recurrence_eq_lem_500.symm.trans (mul_one _).symm)) ▸ (E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) (matrix_linear_eq_lem_2878 linear_recurrence_eq_lem_486)).2.1)
  exact ⟨_, _, G', rfl, j, mul_mem m1 ((E.polynomial_rings_eq_lem_90 (.id _) j).2.2 _), v, f2,
    polynomial_rings_prop_of_matrix_det_lem_6 val_fld_1812 (matrix_eq_lem_252 (matrix_eq_lem_2564 (o'.fb w F G' f1 f2) (det_eq_of_matrix_lem_126 a)) (o.fb w F G f1 abelian_heights_eq_lem_2914))⟩
theorem SchemesCurvesNs264.coreArithmeticDef_804 {x} (m : CoreArithmeticNs1466 P c h b G x) : ∃ j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, h⁻¹ * b * sum_eq_lem_62 e h = mvpolyPolyDef_574 e j * e.H.tensorPower e.μ e.ϖ := by
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := m
  obtain ⟨g, a, q⟩ := ((E.fb _ c log_sum_prod_exists_lem.1 x).2 G abelian_heights_eq_lem_2914).1
  obtain ⟨Y, y, q'⟩ := abelian_heights_eq_lem_2914
  obtain ⟨g₀, g1, g2⟩ := e.val_fld_2590.inr 3 c log_sum_prod_exists_lem.1 _ (e.ι.comp x) (mvpoly_poly_le_of_submodule_lem log_sum_prod_exists_lem.1)
  obtain ⟨d1, d2⟩ := abs_ne_zero_lem_304 (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) e.hϖ
  have witt_subspace_eq_lem_336 : mvpolyPolyDef_574 e G = coeffDef_30 p e.H e.μ e.K * mvpolyPolyDef_574 e g := by rw [q, map_mul, ← linear_recurrence_eq_lem_474 e.W.subtype]; rfl
  have : coreArithmeticDef_926 e (mvpolyPolyDef_574 e g) = coreArithmeticDef_926 e (e.H.tensorPower e.μ e.ϖ * mvpolyPolyDef_574 e Y) * g₀ := matrix_eq_lem_2352 (.of_ne_zero (Nat.cast_ne_zero.2 (combinatorics_graph_prop_lem_2 (p := p)).ne_zero)) (by
    rw [← mul_smul_comm, ← g2, show (p : ℂ) • coreArithmeticDef_926 e (mvpolyPolyDef_574 e g) = coreArithmeticDef_926 e ((p : e.K) • mvpolyPolyDef_574 e g) from rfl, ← smul_one_mul, ← d1, mul_assoc,
      ← witt_subspace_eq_lem_336, q', map_mul (mvpolyPolyDef_574 e), ← mul_assoc, map_mul]
    rfl)
  have j := E.finrank_exists_of_card_abs_lem a (this ▸ mul_mem ((E.polynomial_rings_eq_lem_90 e.W.subtype (mul_mem (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 _ trivial trivial))
    ((E.polynomial_rings_eq_lem_90 (.id _) (E.sum_ne_zero_of_abs_lem log_sum_prod_exists_lem.1 y)).2.2 _))).2.2 _) g1)
  refine ⟨_, (E.polynomial_rings_eq_lem_90 (.id _) j).2.1, matrix_eq_lem_2352 cardDef_58 ?_⟩
  rw [← mul_smul_one, ← d2, ← mul_one (coeffDef_30 _ _ _ _), ← map_one (mvpolyPolyDef_574 e), ← mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a), map_mul, ← mul_assoc (coeffDef_30 _ _ _ _),
    ← witt_subspace_eq_lem_336, mul_assoc (mvpolyPolyDef_574 e G), ← mul_assoc, mul_assoc h⁻¹, mul_assoc h⁻¹, val_fld_1812, mul_smul_comm,
    nonsing_inv_mul _ (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 e.W.subtype m1).1), smul_one_mul]
theorem SchemesCurvesNs264.polynomialRingsDef_124 {x x'} (m : CoreArithmeticNs1466 P c h b G x) (m' : CoreArithmeticNs1466 Q c' h' b' G' x') (r : PolynomialRingsNs6 P Q) : ∃ z, ∃ j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, ∃ F, ∃ Y ∈ MatrixLinearNs1452.G e.H ⊤ ⊤,
    CoreArithmeticNs1466 Q c (h' * mvpolyPolyDef_574 e j) b' F z ∧ T e.toLoc (complex_analytic_eq_lem_4 c) (e.ι.comp x) (e.ι.comp z) (Y.map e.ι) ∧ ConvexMeasureCellNs6 e.artinGaloisDef_1360 G F Y := by
  obtain ⟨u, k, v, n⟩ := schemes_curves_exists_lem_206 E.core_arithmetic_eq_lem_106 m.2.1 r m'.2.1
  obtain ⟨z, j, F, rfl, mvpolyPolyDef_950, w⟩ := E.core_arithmetic_exists_lem_994 m' matrix_mem_lem_256 ((schemes_curves_mem_lem_272 Q).symm ▸ v)
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (IsAnalyticLtPred v.1) _ _ _ _ _ E.matrix_eq_lem_36 (E.computable_eq_lem_4 n)).1
  exact ⟨z, j, mvpolyPolyDef_950, F, Y, E.sum_ne_zero_of_abs_lem v.1 y, schemes_curves_mem_lem_272 Q ▸ w, E.t y, ((E.fb _ c v.1 x).2 G m.2.2.1).2 z F Y w.2.2.1 y⟩
theorem SchemesCurvesNs264.matrix_linear_eq_of_ideal_lem (m : h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) (q : b * g = (p : e.K) • h) : IsUnit b ∧ IsUnit g :=
  have := (isUnit_iff_isUnit_det _).1 (q ▸ e.hϖ ▸ (E.polynomial_rings_eq_lem_90 e.W.subtype m).1.1.1.smul e.ϖ : IsUnit (b * g))
  by rwa [det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at this

omit E
variable (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : IsArtinGaloisExistsPred504)
include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red
theorem core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred52 := fun D C g s => (mvpolyPolyDef_862 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s).imp fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := core_arithmetic_exists_lem_238 n
    refine ⟨core_arithmetic_eq_lem_1368 (schemes_curves_eq_lem_772 E.core_arithmetic_eq_lem_106 n.1) ((E.core_arithmetic_eq_lem_21936 (IsAnalyticLtPred u.1) t).2.symm ▸ v) u (t.symm E.v K (IsAnalyticLtPred u.1)), fun S w => w.elim (E.trans n) (core_arithmetic_eq_lem_818 n),
      fun η i => ?_, fun g => core_arithmetic_eq_lem_1368 (combinatorics_graph_exists_lem_184 n.1 g).2 (by rw [mul_assoc]; exact core_arithmetic_eq_lem_9490 u g) (core_arithmetic_eq_lem_9490 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.matrix_linear_eq_lem_120 n w
      exact core_arithmetic_eq_lem_1368 (E.matrixLinearDef_284 P Q n.1 η (schemes_curves_lt_lem_22 i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.matrix_linear_exists_of_finrank_matrix_lem n a'
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := (E.hk P c _ _ a 1 matrix_mem_lem_256).2 _ _ _ ((schemes_curves_mem_lem_272 P).symm ▸ w)
    have r : h⁻¹ * h' * (IsNormLePred22 e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← prop_fld_68, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := linear_recurrence_eq_of_det_lem_2 core_arithmetic_eq_lem_9840 (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) (matrix_linear_eq_lem_2878 mvpolyPolyDef_950)).1).isRegular
      (inv_eq_right_inv r ▸ det_eq_lem f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.core_arithmetic_eq_lem_5498 E.v K (IsAnalyticLtPred w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact schemes_curves_eq_lem_718 E.core_arithmetic_eq_lem_106 w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.submodule_eq_lem_196 m
  have u := m.2.1
  have o := IsAnalyticLtPred u.1
  have d := fun {g} (m : g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring e.K)) => det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 e.W.subtype m).1
  refine ⟨core_arithmetic_eq_lem_1368 ?_ (by rwa [map_one, mul_one]) u (.core_arithmetic_eq_lem_114 E.v K o _), (E.coreArithmeticDef_804 m).elim fun j w => ⟨_, E.convexMeasureDef_860.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => CoreArithmeticNs1466.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact core_arithmetic_eq_lem_9490 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := schemes_curves_exists_lem_172 u
    exact ideal_le_lem_80 (coprime_eq_lem_38 w) (coprime_eq_lem_38 w) k (MatrixLinearNs1918.core_arithmetic_eq_lem_114 (matrix_linear_eq_lem_3546 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, mvpolyPolyDef_950, w⟩ := E.core_arithmetic_exists_lem_994 m i w
    exact ⟨_, w.mk, _, E.convexMeasureDef_860.2 ⟨j, mvpolyPolyDef_950, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = sum_eq_lem_62 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.polynomial_rings_eq_lem_90 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.submodule_eq_lem_196 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, mvpolyPolyDef_950, F, Y, core_arithmetic_le_lem_1694, w, t, q⟩ := E.polynomialRingsDef_124 m m' n.1
      obtain rfl : h = h' * mvpolyPolyDef_574 e j * mvpolyPolyDef_574 e Y := matrix_linear_eq_of_matrix_lem_498 ((E.artin_galois_eq_lem_4584 n u w.2.1 t).trans (map_mul (coreArithmeticDef_926 e) _ (mvpolyPolyDef_574 e Y)).symm)
      have s := polynomial_rings_prop_of_matrix_det_lem_6 w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.polynomial_rings_eq_lem_90 (.id _) (mul_mem mvpolyPolyDef_950 core_arithmetic_le_lem_1694)
      exact ⟨(E.matrix_linear_eq_of_ideal_lem m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.convexMeasureDef_860.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, mvpolyPolyDef_950, F, Y, core_arithmetic_le_lem_1694, w, t, -⟩ := E.polynomialRingsDef_124 m m' r
    have i := mul_mem w.1 ((E.polynomial_rings_eq_lem_90 (.id _) core_arithmetic_le_lem_1694).2.2 e.W.subtype)
    have s : ∀ g, coreArithmeticDef_926 e g * coreArithmeticDef_926 e (h' * mvpolyPolyDef_574 e j) * IsNormLePred22 e (Y.map e.ι) = coreArithmeticDef_926 e (g * (h' * mvpolyPolyDef_574 e j * mvpolyPolyDef_574 e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (mvpolyPolyDef_574 e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.polynomial_rings_eq_lem_90 e.W.subtype i).2.1, core_arithmetic_eq_lem_1368 (combinatorics_graph_exists_lem_184 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (core_arithmetic_eq_lem_9490 w.2.1 _) t⟩, fun g n => by
        rw [matrix_linear_eq_of_matrix_lem_498 ((E.artin_galois_eq_lem_4584 n.2 u (core_arithmetic_eq_lem_9490 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.artinGaloisDef_1108 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 t.core_arithmetic_le_lem_36) (coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹)
  refine ⟨Q, c, x', _, core_arithmetic_eq_lem_1368 r ((E.core_arithmetic_eq_lem_21936 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹ * IsNormLePred22 e Y from (E.core_arithmetic_eq_lem_21936 o t).1.symm, mul_assoc _ (IsNormLePred22 e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.polynomial_rings_eq_lem_90 e.W.subtype m.1).1.1.1.map (coreArithmeticDef_926 e)).mul ((linear_recurrence_eq_lem_872 (t.polynomial_rings_eq_lem_90 E.v K o).1).1.1.map (IsNormLePred22 e))))]⟩

theorem matrix_linear_eq_lem_10600 (core_arithmetic_eq_lem_15526 : IsBijExistsPred) (matrix_linear_eq_lem_308 : IsIdealExistsPred44) : IsMatrixLinearEqPred1560 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvpolyPolyDef_862 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c2, -, h2⟩ := core_arithmetic_eq_lem_15526 _ _ g.H g.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := matrix_linear_eq_lem_308 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, linear_recurrence_eq_lem_476, rfl⟩ i ⟨j, ideal_zmod_eventually_lem, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, abelian_heights_eq_lem_2914, val_fld_1812⟩ := E.submodule_eq_lem_196 m
  obtain ⟨k, linear_recurrence_eq_lem_486, rfl⟩ := E.convexMeasureDef_860.1 linear_recurrence_eq_lem_476
  obtain ⟨j, mvpolyPolyDef_950, rfl⟩ := E.convexMeasureDef_860.1 ideal_zmod_eventually_lem
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have abelian_heights_le_lem_112 := (E.polynomial_rings_eq_lem_90 (.id _) linear_recurrence_eq_lem_486).1
  have derivMvpolyPolyDef_2 := (E.polynomial_rings_eq_lem_90 (.id _) mvpolyPolyDef_950).1
  obtain ⟨n, a, o, tensorPower, core_arithmetic_eq_lem_4396, matrixLinearDef_936⟩ := h2 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ e.artinGaloisDef_1360 _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, linear_recurrence_eq_lem_872 derivMvpolyPolyDef_2, rfl⟩
  have cm : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.matrix_linear_eq_of_ideal_lem m1 val_fld_1812).1.mul_left_cancel (show _ * mvpolyPolyDef_574 e _ = _ * mvpolyPolyDef_574 e _ by
      rw [matrixLinearDef_936, map_mul, ← mul_assoc, val_fld_1812, map_mul, show mvpolyPolyDef_574 e (k.map e.artinGaloisDef_1360) = sum_eq_lem_62 e (mvpolyPolyDef_574 e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 e.W.subtype i).1), mul_assoc (h * mvpolyPolyDef_574 e k),
        show (h * mvpolyPolyDef_574 e k)⁻¹ * b * sum_eq_lem_62 e (h * mvpolyPolyDef_574 e k) = _ from q, map_mul, show mvpolyPolyDef_574 e (coeffDef_30 p e.H e.μ e.W) = _ from linear_recurrence_eq_lem_474 _,
        mul_assoc (h * mvpolyPolyDef_574 e k), mul_assoc (mvpolyPolyDef_574 e j), ← mul_assoc (e.H.tensorPower _ _), (abs_ne_zero_lem_304 (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 derivMvpolyPolyDef_2), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩, Y, y, linear_recurrence_eq_lem_360⟩, -⟩ := h3 ⊤ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ _ (IsAnalyticLtPred u.1) _ n e.artinGaloisDef_1360 a.φ x G a.G k⁻¹ tensorPower
    (E.IsMatrixLinearLePred76 ▸ inferInstance) abelian_heights_eq_lem_2914 (o.wn.imp fun _ t => ⟨polynomial_rings_eq_lem_7404 t.1, t.2⟩) (linear_recurrence_eq_lem_872 abelian_heights_le_lem_112) (matrix_eq_lem_2564 cm (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112))
  obtain ⟨Q, r, v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 (E.t y).core_arithmetic_le_lem_36) (coreArithmeticDef_926 e (h * mvpolyPolyDef_574 e k) * coreArithmeticDef_926 e (mvpolyPolyDef_574 e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(core_arithmetic_eq_lem_4396 i).1, tensorPower.2.2.1 i⟩, tensorPower.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, mvpoly_poly_le_of_submodule_lem u.1, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩, _, i, Q, core_arithmetic_eq_lem_1368 r (by
    rwa [show IsNormLePred22 e (Y.map e.ι) = coreArithmeticDef_926 e (mvpolyPolyDef_574 e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from linear_recurrence_eq_lem_360, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), map_one, mul_one]) v (E.t y), v⟩, rfl⟩

theorem core_arithmetic_eq_lem_9948 (matrixDef_160 : IsCoreArithmeticEqZeroPred38) : IsCoreArithmeticExistsPred428 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvpolyPolyDef_862 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c2, -, h2⟩ := matrixDef_160 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, core_arithmetic_eq_lem_4396, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩, h, i, P, norm_sum_eq_lem_28, u⟩ Z ρ z card_iff_lem_18 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, combinatorics_graph_eq_lem_5482, finrankDef_12, t, fl⟩ := T.artinGaloisDef_1108 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (card_iff_lem_18 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.ideal_prime_eq_zero_lem E.v (E.K ⊤) (IsAnalyticLtPred u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (IsAnalyticLtPred u.1) fun i =>
    h2 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ a o _ _ _ _ ⊤ n e.artinGaloisDef_1360 a.φ (.id _) F a.G G _ (witt_subspace_eq_lem_834 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (core_arithmetic_eq_lem_4396 i).2, pc⟩ ⟨1, K.mvpoly_poly_eq_lem o (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 o.pad.1) a.φ, (one_mul _).symm⟩ linear_recurrence_eq_lem_228
      (matrix_eq_lem_2564 linear_recurrence_eq_lem_836 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)) _ (supp_coeff_eq_lem_16 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 t'.core_arithmetic_le_lem_36) (coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹ * IsNormLePred22 e (κ.map ev))
  have n' : ArtinGaloisNs2082 Q U := E.trans norm_sum_eq_lem_28 (core_arithmetic_eq_lem_1368 r (by
    rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 ev)), map_mul, ← mul_assoc, (E.core_arithmetic_eq_lem_21936 o t).1]) v t')
  obtain ⟨y, b, F', s, coreArithmeticDef_352, -⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨_, mvpoly_poly_eq_zero_of_prime_val_lem, core_arithmetic_eq_lem_4108⟩ := E.G
  have ay := t.polynomial_rings_eq_lem_90 E.v K o
  have gi := mul_mem ((E.polynomial_rings_eq_lem_90 e.W.subtype i).2.2 e.K.subtype) ((E.polynomial_rings_eq_lem_90 e.ι (E.polynomial_rings_eq_lem_90 e.ι (mvpoly_poly_eq_zero_of_prime_val_lem.sum_ne_zero_of_abs_lem (map_natCast e.ι _ ▸ core_arithmetic_eq_lem_4108.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have ideal_iff_lem_78 : TensorLiouvilleNs16 I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (finrankDef_12 f)
  refine ⟨_, ev, _, coreArithmeticDef_352, core_arithmetic_eq_lem_818 n' s, ⟨(core_arithmetic_eq_lem_818 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (submoduleAbsDef_2 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, matrix_linear_iff_lem_538 v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.measurableDef_2 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => witt_subspace_eq_lem_886 _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using ideal_iff_lem_78 (.C (constantCoeff f)), fun j => by
        simp [(core_arithmetic_eq_lem_4396 j).1]⟩ ⟨witt_subspace_eq_lem_886 _, fun _ => rfl⟩) (.C x)
  · refine (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (by simpa using Ideal.mem_span_singleton.1 (finrankDef_12 (X j)))).trans (combinatorics_graph_eq_lem_5482.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ card_iff_lem_18 i)
    rw [u, val_le_of_mvpoly_poly_lem]
    exact r1
  rwa [show e.C h = coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹ * IsNormLePred22 e Y from (E.core_arithmetic_eq_lem_21936 o t).1.symm, mul_assoc _ (IsNormLePred22 e Y),
    nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) gi).1)]

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
