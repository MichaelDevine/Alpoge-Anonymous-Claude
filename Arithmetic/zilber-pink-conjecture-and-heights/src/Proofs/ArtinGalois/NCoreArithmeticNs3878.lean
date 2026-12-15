import Proofs.SchemesCurves.MatrixLinearNs1010SubmodulePred4
import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.MatrixLinear.AMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010.N
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.A PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open CoreArithmeticNs3762 (CoreArithmeticNs226 ComplexAnalyticNs64 ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)

section
variable {p : ℕ} {R V : Type} [CommRing R] [CommRing V] {X : Set (R →+* V)} {f g : R}
variable (p X) in
def CoreArithmeticNs3878 : Prop := ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ X, IsUnit (x f)
theorem CoreArithmeticNs3878.core_arithmetic_eq_lem_236 (h : CoreArithmeticNs3878 p X) (q : Prime (p : R)) (n : ¬ (p : R) ∣ g) : CoreArithmeticNs3878 p {x ∈ X | IsUnit (x g)} := fun f c =>
  (h (f * g) fun d => (q.dvd_or_dvd d).elim c n).imp fun x u =>
    have := IsUnit.mul_iff.1 (map_mul x f g ▸ u.2); ⟨⟨u.1, this.2⟩, this.1⟩
variable (h : CoreArithmeticNs3878 p X) (r : IsRegular (p : V)) (n : ¬ IsUnit (p : V))
include h r n
theorem CoreArithmeticNs3878.discr_finrank_dvd_lem (k : ℕ) (e : ∀ x ∈ X, (p : V) ^ k ∣ x f) : (p : R) ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ : (p : R) ∣ f := by_contra fun c => (h f c).elim fun x u =>
      n (isUnit_of_dvd_unit ((dvd_pow_self _ k.succ_ne_zero).trans (e x u.1)) u.2)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x u => ?_)
    obtain ⟨z, t⟩ := e x u
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact ⟨z, r.left t⟩
theorem CoreArithmeticNs3878.eq (c : MatrixLinearNs1720 p R) (e : ∀ x ∈ X, x f = x g) : f = g := sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 c.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h.discr_finrank_dvd_lem r n k fun x u => by rw [map_sub, e x u, sub_self]; exact dvd_zero _)
end

def IsMvpolyPolyCardExistsPred10 {Q} (h : MatrixLinearStruct116 Q) (s : PolynomialRingsNs1658) : ℕ := @Nat.find _ (Classical.decPred _) (h _ _ s.H s.hH.1)
theorem artin_galois_mem_lem_1034 {P : ℕ → Prop} {b : ℕ} (h : ∃ c, P c) (k : ∃ c ≤ b, P c) : @Nat.find _ (Classical.decPred _) h ≤ b :=
  let ⟨_, l, k⟩ := k; (@Nat.find_min' _ (Classical.decPred _) h _ k).trans l
theorem use {Q} (h : MatrixLinearStruct116 Q) {s : PolynomialRingsNs1658} {p : ℕ} [Fact p.Prime] (l : IsMvpolyPolyCardExistsPred10 h s < p) : Q p s.H s.μ ⊤ (IsMvpolyPolyCardExistsPred10 h s) :=
  (@Nat.find_spec _ (Classical.decPred _) (h _ _ s.H s.hH.1)).2 ⊤ p _ Fact.out l (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 s)

structure AbelianHeightsNs16 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (p : ℕ) [Fact p.Prime] extends PolynomialRingsNs1658 where
  v : CoreArithmeticNs226 p
  c : IsPolynomialRingsEqPred490 D.n ℝ
  𝔱 : MatrixLinearNs1520 D.n
  δ : CoreArithmeticNs1920 D.n ℚ
  (r m N : ℕ)
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (CoreArithmeticNs3762.MatrixDetStruct4 C s K₁ N)
  𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)
  F : CoreArithmeticNs3762.PolynomialRingsNs176 v C s H 𝒜 𝒢 r m c 𝔱
  core_arithmetic_eq_of_prime_lem_4 : r.Coprime p
  prod_mem_of_submodule_lem_12 : CoreArithmeticNs3762.MatrixLinearNs30 v C r m c 𝔱 δ
  pad : MatrixLinearNs1720 p v.V
  σ : ℂ ≃+* ℂ
  σ' : v.V →+* v.V
  core_arithmetic_eq_lem_482 : v.IsValLtPred4 σ ∧ ∀ x, (σ' x : ℂ) = σ x
  a₀ : ComplexAnalyticNs64 v C s 3
  x₀ : a₀.R →+* v.V
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  val_fld_400 : a₀ ∈ 𝒜 3 ∧ a₀.ArtinGaloisNs2186 x₀ c E₀
  G₀ : CoreArithmeticNs1920 s.N v.V
  K : WittSubspaceNs754 p H μ ⊤
  norm_integral_eq_of_measurable_lem : SchemesCurvesNs588.IsIdealPrimeInjExistsPred2
  mor : SchemesCurvesNs588.IsIdealDetExistsPred2
  can : SchemesCurvesNs588.IsAbelianHeightsEqPred958
  lt : IsMvpolyPolyCardExistsPred10 SchemesCurvesNs588.matrix_norm_sum_eq_lem toPolynomialRingsNs1658 < p ∧ IsMvpolyPolyCardExistsPred10 mor toPolynomialRingsNs1658 < p ∧ IsMvpolyPolyCardExistsPred10 can toPolynomialRingsNs1658 < p
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : AbelianHeightsNs16 C p} {M M' d d' : ℕ} {a : ComplexAnalyticNs64 e.v C e.s M} {b : ComplexAnalyticNs64 e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : CoreArithmeticNs1920 D.n ℚ} {x : a.R →+* e.v.V} {k : CoreArithmeticNs1920 e.s.N e.v.V} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R} {G : CoreArithmeticNs1920 e.s.N a.R}
variable (e) in
abbrev IsNormLePred22 : CoreArithmeticNs1920 e.s.N e.v.V →+* CoreArithmeticNs1920 e.s.N ℂ := e.v.V.subtype.mapMatrix
theorem matrix_linear_prop_lem_1556 : Function.Injective (IsNormLePred22 e) := Matrix.map_injective Subtype.val_injective
theorem nu_2 {z : e.v.V} : ¬ IsUnit z ↔ e.v.V.valuation z < 1 := (e.v.V.valuation_lt_one_iff z)
theorem polynomial_rings_exists_of_coeff_lem_6 : ¬ IsUnit (p : e.v.V) := nu_2.2 e.v.lt
variable (a φ G) in
def complex_analytic_eq_lem_4 : CoreArithmeticNs812 e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, G⟩
theorem polynomial_rings_eq_lem_3886 (m : a ∈ e.𝒜 M) : SchemesCurvesNs588.PolynomialRingsNs1660 p a.t := ⟨⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩, (e.F.dom M a m).1, a.measurableDef_2⟩
theorem mvpoly_poly_ideal_eq_zero_lem_18 (m : a ∈ e.𝒜 M) : Prime (p : a.R) := (e.norm_integral_eq_of_measurable_lem p _ _ _ Fact.out (polynomial_rings_eq_lem_3886 m)).1
theorem matrix_linear_eq_lem_3778 (m : a ∈ e.𝒜 M) : SchemesCurvesNs588.CoreArithmeticNs2678 p e.H ⊤ (complex_analytic_eq_lem_4 a φ G) :=
  ⟨⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩, (e.norm_integral_eq_of_measurable_lem p _ _ _ Fact.out (polynomial_rings_eq_lem_3886 m)).2.2.2.1, a.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ a.polynomial_rings_eq_of_inj_lem_26⟩
theorem sumDef_80 : SchemesCurvesNs588.coreArithmeticDef_2592 e.H e.μ ⊤ (complex_analytic_eq_lem_4 a φ G) := ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => by
  have := e.hH.2.2 i
  rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
  change _ = 0 ↔ _
  omega), a.sumDef_80⟩
theorem matrix_linear_prop_of_card_sum_lem_2 (m : a ∈ e.𝒜 M) (l : Lift p φ) (w : coreArithmeticDef_382 p e.H e.μ ⊤ G)
    (f : ∀ i, IsSumEqPred30 e.H (complex_analytic_eq_lem_4 a φ G) (complex_analytic_eq_lem_4 a φ G) (a.d i) (.id _) φ G) : (complex_analytic_eq_lem_4 a φ G).ConvexMeasureSitesNs2 p e.H e.μ ⊤ :=
  have o := matrix_linear_eq_lem_3778 (φ := φ) (G := G) m
  ⟨⟨o.1, l⟩, o.2, o.3, o.4, o.5, sumDef_80, fun i => by simpa [IsSumEqPred30, complex_analytic_eq_lem_4, a.dt] using f i, w⟩
theorem matrix_linear_eventually_of_ideal_prime_lem {R : Type} [CommRing R] {G : CoreArithmeticNs1920 e.s.N R} : CoreArithmeticNs3762.CoreArithmeticNs3732 G ↔ CoreArithmeticNs3732 e.H e.μ G := forall₂_congr fun i j => by
  have := e.hH.2.2 i; have := e.hH.2.2 j
  exact imp_congr_left (by rw [Fin.lt_def]; omega)
theorem core_arithmetic_eq_lem_10070 (R : Type) [CommRing R] : diagonal (fun c => (p : R) ^ (2 - e.s.w c : ℕ)) = coeffDef_30 p e.H e.μ R :=
  congrArg diagonal (funext fun i => congrArg _ (by have := e.hH.2.2 i; omega))
theorem core_arithmetic_le_lem_1308 (m : a ∈ e.𝒜 M) : 3 ∣ M := let ⟨⟨k, h, _⟩, _⟩ := e.F.core_arithmetic_eq_of_matrix_lem_476 M a m; ⟨k, h⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (m : a ∈ e.𝒜 M) (h : a.ArtinGaloisNs2186 x y E) (h' : a.ArtinGaloisNs2186 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'
  have : γ.1 = 1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((core_arithmetic_iff_lem_334.1
    (((e.prod_mem_of_submodule_lem_12.tower (p * ((γ.1 - 1) i j).natAbs + 1) 0 (by simp)).1 y y (matrix_linear_eq_lem_13062 (matrix_linear_eq_lem_3546 h))).2 γ (core_arithmetic_le_lem_6248 (core_arithmetic_le_lem_1308 m) g)
      (u ▸ matrix_linear_eq_lem_13062 (matrix_linear_eq_lem_3546 h))).1).2 i j) (by
    have := Nat.le_mul_of_pos_left ((γ.1 - 1) i j).natAbs (Fact.out : p.Prime).pos
    rw [Int.natAbs_natCast, ← Matrix.sub_apply]; omega))
  rw [this, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
theorem matrix_linear_eventually_lem_124 (m : a ∈ e.𝒜 M) (o : Over a b η g α) (h : a.ArtinGaloisNs2186 x y E) :
    ∃ E', b.ArtinGaloisNs2186 (x.comp η) (mvpoly_poly_eq_lem_4 α y) E' ∧ E' * coeff_deg_sum_mem_lem α = IsNormLePred22 e (g.1.map x) * E := by
  obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [matrix_linear_eq_of_mvpoly_poly_lem_8 m u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem statement_type_bridge (m : a ∈ e.𝒜 M) (o : Over a b η 1 1) (h : a.ArtinGaloisNs2186 x y E) : b.ArtinGaloisNs2186 (x.comp η) y E := by
  obtain ⟨F, u, w⟩ := matrix_linear_eventually_lem_124 m o h
  rw [matrix_mem_lem_142, Matrix.mul_one, Units.val_one, Matrix.map_one _ (map_zero x) (map_one x), map_one, Matrix.one_mul] at w
  rwa [matrix_linear_ne_zero_lem_240, w] at u
theorem artin_galois_iff_lem_86 (o : Over a b η g α) : IsArtinGaloisNeZeroPred6 e.H ⊤ g.1 ∧ CoreArithmeticNs3732 e.H e.μ g.1 ∧
    ∀ i, IsSumEqPred30 e.H (complex_analytic_eq_lem_4 a (.id _) 0) (complex_analytic_eq_lem_4 b (.id _) 0) (a.d i) (RingHom.id _) η g.1 :=
  ⟨⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩, matrix_linear_eventually_of_ideal_prime_lem.1 o.2.1, fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q⟩

variable (a x) in
def IsArtinGaloisExistsPred544 (α : CoreArithmeticNs1920 D.n ℚ) (k : CoreArithmeticNs1920 e.s.N e.v.V) : Prop := ∃ E, a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α e.c) E ∧ E * coeff_deg_sum_mem_lem α = IsNormLePred22 e k * e.E₀
variable (a x k) in
def CoreArithmeticNs112 : Prop := ∃ d α, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d α ∧ IsArtinGaloisExistsPred544 a x α k
theorem convex_measure_prop_of_zmod_lem_244 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : Over a b η g β) (h : a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α e.c) E) :
    IsArtinGaloisExistsPred544 a x α k ↔ IsArtinGaloisExistsPred544 b (x.comp η) (β * α) (g.1.map x * k) := by
  obtain ⟨F, u, w⟩ := matrix_linear_eventually_lem_124 m o h
  rw [← core_arithmetic_eq_lem_9512] at u
  refine ⟨fun ⟨_, t, s⟩ => ⟨F, u, ?_⟩, fun ⟨_, t, s⟩ => ⟨E, h, ?_⟩⟩
  · rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, w, matrix_linear_eq_of_mvpoly_poly_lem_8 m h t, Matrix.mul_assoc, s, map_mul, Matrix.mul_assoc]
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_8 m' t u, matrix_eq_lem_2252, ← Matrix.mul_assoc, w, map_mul, Matrix.mul_assoc, Matrix.mul_assoc] at s
    obtain ⟨z, q⟩ := ((g.isUnit.map x.mapMatrix).map (IsNormLePred22 e)).exists_left_inv
    have q : z * IsNormLePred22 e (g.1.map x) = 1 := q
    rw [← Matrix.one_mul (E * _), ← q, Matrix.mul_assoc, s, ← Matrix.mul_assoc, q, Matrix.one_mul]
theorem CoreArithmeticNs112.map (h : CoreArithmeticNs112 a x k) (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : ArtinGaloisNs3002 D D d β) (o : Over a b η g β) :
    CoreArithmeticNs112 b (x.comp η) (g.1.map x * k) :=
  let ⟨_, _, c', u', E, t⟩ := h; ⟨_, _, c.mul_left c', complex_analytic_prop_lem_10 u u', (convex_measure_prop_of_zmod_lem_244 m m' o t.1).1 ⟨E, t⟩⟩
variable (e) in
def MatrixLinearNs92 (P : ∀ {M} (a : ComplexAnalyticNs64 e.v C e.s M), (a.R →+* e.v.V) → CoreArithmeticNs1920 e.s.N e.v.V → Prop) : Prop := ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M',
  ∀ η g d α, Nat.Coprime d p → ArtinGaloisNs3002 D D d α → Over a b η g α → ∀ x k, CoreArithmeticNs112 a x k → (P a x k ↔ P b (x.comp η) (g.1.map x * k))
variable {P : ∀ {M} (a : ComplexAnalyticNs64 e.v C e.s M), (a.R →+* e.v.V) → CoreArithmeticNs1920 e.s.N e.v.V → Prop}
theorem matrix_linear_eq_lem_192 (i : MatrixLinearNs92 e P) {Q : Prop} (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : ArtinGaloisNs3002 D D d β) (o : Over a b η g β)
    (u' : ArtinGaloisNs3002 D D d α) (h : a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α e.c) E) :
    (∃ k, IsArtinGaloisExistsPred544 a x α k ∧ (P a x k ↔ Q)) ↔ ∃ k, IsArtinGaloisExistsPred544 b (x.comp η) (β * α) k ∧ (P b (x.comp η) k ↔ Q) := by
  have t := fun k s => i _ _ a m b m' η g d β c u o x k ⟨d, α, c, u', s⟩
  refine ⟨fun ⟨k, s, q⟩ => ⟨_, (convex_measure_prop_of_zmod_lem_244 m m' o h).1 s, (t k s).symm.trans q⟩, fun ⟨k, s, q⟩ => ?_⟩
  obtain ⟨z, w⟩ := (g.isUnit.map x.mapMatrix).exists_right_inv
  rw [← one_mul k, ← w, mul_assoc] at s q
  exact ⟨_, (convex_measure_prop_of_zmod_lem_244 m m' o h).2 s, (t _ ((convex_measure_prop_of_zmod_lem_244 m m' o h).2 s)).trans q⟩
theorem artin_galois_iff_of_coprime_lem (i : MatrixLinearNs92 e P) (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : ArtinGaloisNs3002 D D d α) (h : a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α e.c) E) :
    ∃ k, IsArtinGaloisExistsPred544 a x α k ∧ (P a x k ↔ P e.a₀ e.x₀ 1) := by
  obtain ⟨-, b, coreArithmeticDef_2492, j, s⟩ := e.F.core_arithmetic_eq_of_matrix_lem_476 M a m
  have X := (matrix_linear_eq_lem_3546 e.val_fld_400.2).choose_spec.1
  have u1 : ArtinGaloisNs3002 D D d 1 := matrix_iff_lem_14 u.1
  have h_eq_hyp_7248 := (matrix_linear_ne_zero_lem_240 e.c).symm ▸ e.val_fld_400.2
  obtain ⟨e₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, q₁, v₁⟩ := e.F.matrix_linear_exists_of_coprime_lem_4 1 d α e.c b coreArithmeticDef_2492 _ _ (Nat.coprime_one_left p) c u X (statement_type_bridge m s.2 h)
  obtain ⟨e₂, m₂, x₂, η₂, g₂, ⟨E₂, o₂⟩, q₂, v₂⟩ := e.F.matrix_linear_exists_of_coprime_lem_4 1 d 1 e.c e.a₀ e.val_fld_400.1 _ _ (Nat.coprime_one_left p) c u1 X h_eq_hyp_7248
  obtain ⟨e₃, m₃, ξ₁, ξ₂, f₁, f₂, x₃, w₁, w₂, rfl, rfl, E₃, artinGaloisDef_346⟩ := e.F.meet _ e₁ m₁ e₂ m₂ _ _ _ _ _ o₁ o₂
  rw [← matrix_linear_ne_zero_lem_240 e.c] at o₁ o₂ artinGaloisDef_346
  rw [matrix_linear_eq_lem_192 i m coreArithmeticDef_2492 c u1 s.2 u h, ← q₁, one_mul, ← mul_one α, ← matrix_linear_eq_lem_192 i m₁ coreArithmeticDef_2492 c u v₁ u1 o₁, ← mul_one (1 : CoreArithmeticNs1920 D.n ℚ),
    ← matrix_linear_eq_lem_192 i m₃ m₁ c u1 w₁ u1 artinGaloisDef_346, matrix_linear_eq_lem_192 i m₃ m₂ c u1 w₂ u1 artinGaloisDef_346, mul_one (1 : CoreArithmeticNs1920 D.n ℚ), matrix_linear_eq_lem_192 i m₂ e.val_fld_400.1 c u1 v₂ u1 o₂, q₂, mul_one]
  exact ⟨1, ⟨_, h_eq_hyp_7248, by rw [matrix_mem_lem_142, map_one, Matrix.mul_one, Matrix.one_mul]⟩, Iff.rfl⟩
theorem artin_galois_iff_lem_564 (i : MatrixLinearNs92 e P) (m : a ∈ e.𝒜 M) (h : CoreArithmeticNs112 a x k) : P a x k ↔ P e.a₀ e.x₀ 1 := by
  obtain ⟨d, α, c, u, E, t, s⟩ := h
  obtain ⟨k', ⟨E', t', s'⟩, q⟩ := artin_galois_iff_of_coprime_lem i m c u t
  rwa [matrix_linear_prop_lem_1556 (matrix_linear_mem_lem_1272 e.val_fld_400.2 (s.symm.trans (matrix_linear_eq_of_mvpoly_poly_lem_8 m t t' ▸ s')))]
theorem polynomial_rings_exists_lem_676 (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : ArtinGaloisNs3002 D D d α) (h : a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α e.c) E) : ∃ k, IsArtinGaloisExistsPred544 a x α k :=
  (artin_galois_iff_of_coprime_lem (P := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) m c u h).imp fun _ => And.left
theorem CoreArithmeticNs112.polynomial_rings_eq_lem_90 (h : CoreArithmeticNs112 a x k) (m : a ∈ e.𝒜 M) : IsArtinGaloisNeZeroPred6 e.H ⊤ k ∧ CoreArithmeticNs3732 e.H e.μ k :=
  (artin_galois_iff_lem_564 (P := fun _ _ k => IsArtinGaloisNeZeroPred6 e.H ⊤ k ∧ CoreArithmeticNs3732 e.H e.μ k) (fun _ _ _ _ _ _ _ g _ _ _ _ o x k _ => by
    have u := polynomial_rings_prop_lem_392 (artin_galois_iff_lem_86 o).1 x
    have f := IsCoreArithmeticEqPred1214 (artin_galois_iff_lem_86 o).2.1 x
    refine ⟨fun t => ⟨linear_recurrence_eq_lem_954 u t.1, matrix_linear_le_lem_816 f t.2⟩, fun t => ?_⟩
    rw [← nonsing_inv_mul_cancel_left _ k (det_eq_of_matrix_lem_126 u)]
    exact ⟨linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 u) t.1, matrix_linear_le_lem_816 (det_eq_lem f (det_eq_of_matrix_lem_126 u)) t.2⟩) m h).2 ⟨linear_recurrence_eq_lem_854, witt_subspace_eq_lem_3268⟩
theorem polynomial_rings_ne_zero_lem_52 (h : y ∈ D.X) (c) : y ∈ D.submoduleAbsDef ⊤ c := ⟨h, by
  rw [pi_eq_sum_univ' (y - c)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)⟩
theorem den (m : a ∈ e.𝒜 M) : CoreArithmeticNs3878 p {x | ∃ k, CoreArithmeticNs112 a x k} := fun f n => by
  obtain ⟨⟨M, rfl, c⟩, -⟩ := e.F.core_arithmetic_eq_of_matrix_lem_476 M a m
  obtain ⟨b, coreArithmeticDef_2492, η, l⟩ := e.F.loc _ a m f n
  obtain ⟨x, y, E, o⟩ := (e.F.dom _ b coreArithmeticDef_2492).2
  obtain ⟨α, x', E', ⟨⟨j, u⟩, -⟩, o', t⟩ := e.F.val_fld_3854 M c a m ⊤ (.inl rfl) _ y (polynomial_rings_ne_zero_lem_52 (matrix_linear_eq_lem_3546 o).choose_spec.1 _) E 1 1 (fun _ => f)
    (statement_type_bridge coreArithmeticDef_2492 l.1.2 o) (by simpa using l.2.1.map x)
  exact ⟨x', (polynomial_rings_exists_lem_676 m (e.core_arithmetic_eq_of_prime_lem_4.pow_left j) u o').imp fun _ s => ⟨_, _, e.core_arithmetic_eq_of_prime_lem_4.pow_left j, u, s⟩, by simpa using t⟩

end PureShimura.MatrixLinearNs1010.N
