import Proofs.CoreArithmetic.MatrixLinearNs1010MatrixLinearNs1262

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.A PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open CoreArithmeticNs3762 (CoreArithmeticNs226 ComplexAnalyticNs64 ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106 Over CombinatoricsGraphNs772 SchemesCurvesNs6)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : AbelianHeightsNs16 C p} {d : ℕ} {a b : ComplexAnalyticNs64 e.v C e.s 3} {α β : CoreArithmeticNs1920 D.n ℚ}
  {x ψ : a.R →+* e.v.V} {k : CoreArithmeticNs1920 e.s.N e.v.V} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)}
  {f : Fin (C.r 3) → a.R} {B : Type} [CommRing B] {ι : a.R →+* B} {ArtinGaloisNs2186 : (B →+* e.v.V) → IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℚ → Prop}
  {g : Fin (C.r 3) → B} {κ ε : ℕ} {x' : B →+* e.v.V}

variable (e) in
def ArtinGaloisNs2080 : Set (CoreArithmeticNs1920 D.n ℚ) := {β | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = matrixMatrixDef_106 γ'.1 * (e.δ * matrixMatrixDef_106 γ.1)}
variable (a x y k β) in
def ArtinGaloisNs2926 : Prop := β ∈ PolynomialRingsNs1434.submoduleMatrixDef D p 3 e.δ ∧ ∃ E E', a.ArtinGaloisNs2186 x y E ∧ a.ArtinGaloisNs2186 (e.σ'.comp x) (mvpoly_poly_eq_lem_4 β y) E' ∧
  (p : ℂ) • (E' * coeff_deg_sum_mem_lem β) = IsNormLePred22 e (k.map e.σ' * e.G₀ * k⁻¹) * E
variable (e y) in
def PolynomialRingsNs994 : Prop := ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ β ∈ PolynomialRingsNs1434.submoduleMatrixDef D p 3 e.δ, PolynomialRingsNs1434.IsValLtPred4 e.v C y (mvpoly_poly_eq_lem_4 β y) → ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = matrixMatrixDef_106 γ'.1 * (e.δ * matrixMatrixDef_106 γ.1)
variable (e) in
structure ArtinGaloisNs2300 : Prop where
  ext : ∃ h : SchemesCurvesNs588.IsMatrixExistsPred210, IsMvpolyPolyCardExistsPred10 h e.toPolynomialRingsNs1658 < p
  sec : SchemesCurvesNs588.IsMatrixEventuallyPred2
  schemes_curves_eq_lem_2158 : IsIdealDetEqPred
  schemes_curves_eq_lem_4022 : IsIdealDetExistsPred
  abelian_heights_le_lem_94 : ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred544 a x α k → ∃ α' β, ArtinGaloisNs3002 D D d α' ∧ β * α = α' * e.δ ∧ zmodDef_386 D β ∧
    ArtinGaloisNs2926 a β x k (mvpoly_poly_eq_lem_4 α e.c)
  polynomial_rings_ne_zero_of_matrix_abs_lem : IsRegular e.G₀.det ∧ ∃ g, e.G₀ = coeffDef_30 p e.H e.μ _ * g
  one : ∀ a ∈ e.𝒜 3, ∀ i f, SchemesCurvesNs6 a i f → ∃ r, ¬ (p : a.R) ∣ r ∧ ∀ x y E, a.ArtinGaloisNs2186 x y E → IsUnit (x r) → PolynomialRingsNs994 e y
  hh : ArtinGaloisNs2080 e ⊆ PolynomialRingsNs1434.submoduleMatrixDef D p 3 e.δ
theorem core_arithmetic_exists_lem_50 (h : y ∈ D.X) : ∃ l, C.θ 3 y l ≠ 0 := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.1 y h)
theorem matrix_linear_eq_of_matrix_lem_4 (artin_galois_exists_lem_268 : CoreArithmeticNs3762.MatrixLinearNs510 a ι ArtinGaloisNs2186 g κ ε i (ArtinGaloisNs2080 e)) (o : ArtinGaloisNs2186 x' y β) : ∃ s : ℂ, ∀ l, C.θ 3 (mvpoly_poly_eq_lem_4 β y) l = s * x' (g l) :=
  ⟨_ / p ^ ε, fun l => by
    rw [div_mul_eq_mul_div, mul_comm, artin_galois_exists_lem_268.2.2.2.2.2.2.1 x' y β o l, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
variable (co : SchemesCurvesNs6 a i f)
include co
theorem core_arithmetic_exists_lem_1380 (m : a ∈ e.𝒜 3) (X : y ∈ D.X) {s : ℂ} (h : ∀ l, C.θ 3 y l = s * ψ (f l)) : ∃ E, a.ArtinGaloisNs2186 ψ y E := by
  obtain ⟨z, F, o⟩ := e.F.all a m ψ
  obtain ⟨⟨X', n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨l, u⟩ := core_arithmetic_exists_lem_50 (C := C) X
  obtain ⟨γ, c, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep z X' y X).1 ⟨s / C.θ 3 z i,
    div_ne_zero (left_ne_zero_of_mul (h l ▸ u)) n, funext fun j => by rw [h, t, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨_, matrix_linear_eq_lem_11594 c o⟩
theorem core_arithmetic_prop_lem_378 (o : a.ArtinGaloisNs2186 x y E) (X : y' ∈ D.X) (n : C.θ 3 y' i ≠ 0) (h : ∀ j, ∃ F : e.v.V, C.θ 3 y' j / C.θ 3 y' i = F ∧
    ¬ IsUnit (F - x (f j ^ p))) : PolynomialRingsNs1434.IsValLtPred4 e.v C y y' := by
  obtain ⟨c, t⟩ := co _ _ _ o
  choose F u w using h
  have z : ∀ j, e.v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1 := fun j => by
    simpa [u, t] using nu_2.1 (w j)
  exact ⟨i, c, ⟨X, n, fun j => u j ▸ (F j).2, c.2.2.2.imp fun T s => ⟨s.1, fun j q => by
    have := congrArg (· ^ p) (s.2 j q)
    simp only [← map_pow, one_pow] at this
    exact (Valuation.map_eq_of_sub_lt _ (this ▸ z j)).trans this⟩⟩, z⟩
variable (artin_galois_exists_lem_268 : CoreArithmeticNs3762.MatrixLinearNs510 a ι ArtinGaloisNs2186 g κ ε i (ArtinGaloisNs2080 e))
include artin_galois_exists_lem_268
theorem linear_recurrence_le_lem (o : ArtinGaloisNs2186 x' y β) (o' : a.ArtinGaloisNs2186 ψ (mvpoly_poly_eq_lem_4 β y) E') : x' (g i) ≠ 0 ∧ ∀ l, x' (g l) = x' (g i) * ψ (f l) := by
  obtain ⟨s, h⟩ := matrix_linear_eq_of_matrix_lem_4 artin_galois_exists_lem_268 o
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o'
  rw [h] at n
  have := right_ne_zero_of_mul n
  refine ⟨fun z => this (congrArg _ z), fun l => Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, t, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul n), mul_div_cancel₀ _ this]
omit co in
theorem core_arithmetic_iff_lem_932 (o : a.ArtinGaloisNs2186 (x'.comp ι) y E) : ∃ β ∈ ArtinGaloisNs2080 e, ArtinGaloisNs2186 x' y β ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ArtinGaloisNs2186 x' y (submoduleDef_162 γ * β) :=
  (artin_galois_exists_lem_268.2.2.2.2.2.1 x' y E o).imp fun β h => ⟨h.1, (h.2 β).2 ⟨1, one_mem _, ((congrArg (· * β) coprime_exists_lem_22).trans (one_mul β)).symm⟩,
    fun γ c => (h.2 _).2 ⟨γ, c, rfl⟩⟩
theorem mvpolyPolySumDef (t : ArtinGaloisNs2300 e) (u : PolynomialRingsNs994 e y) (c : ArtinGaloisNs2926 a β x k y) :
    β ∈ ArtinGaloisNs2080 e ∧ ∀ x', RingHom.comp x' ι = x → (SchemesCurvesNs588.CoreArithmeticNs4008 ι g i (f · ^ p) x' ↔ ArtinGaloisNs2186 x' y β) := by
  obtain ⟨γ, v, u⟩ := u
  obtain ⟨h, E, E', o, o', -⟩ := c
  obtain ⟨⟨X, n, -⟩, s⟩ := co _ _ _ o'
  have z : ∀ j, ¬ IsUnit (e.σ'.comp x (f j) - x (f j ^ p)) := fun j => nu_2.2 (by simpa [e.core_arithmetic_eq_lem_482.2] using e.core_arithmetic_eq_lem_482.1 _ (x (f j)).2)
  obtain ⟨γ₁, v₁, rfl⟩ := u β h (core_arithmetic_prop_lem_378 co o X n fun j => ⟨_, (s j).symm, z j⟩)
  refine ⟨⟨γ, v, γ₁, v₁, rfl⟩, ?_⟩
  rintro x' rfl
  refine ⟨fun w => ?_, fun w => (linear_recurrence_le_lem co artin_galois_exists_lem_268 w o').imp_right fun q j => ⟨_, q j, z j⟩⟩
  obtain ⟨β, h₂, o₂, q⟩ := core_arithmetic_iff_lem_932 artin_galois_exists_lem_268 o
  obtain ⟨s, r⟩ := matrix_linear_eq_of_matrix_lem_4 artin_galois_exists_lem_268 o₂
  have X₂ := (t.hh h₂).1.2.1.2 y (matrix_linear_eq_lem_3546 o).choose_spec.1
  obtain ⟨l, n₂⟩ := core_arithmetic_exists_lem_50 (C := C) X₂
  have n₃ : C.θ 3 (mvpoly_poly_eq_lem_4 β y) i ≠ 0 := r i ▸ mul_ne_zero (left_ne_zero_of_mul ((r l ▸ n₂ :) : s * _ ≠ 0)) fun z => w.1 (Subtype.ext z)
  obtain ⟨γ₂, v₂, rfl⟩ := u β (t.hh h₂) (core_arithmetic_prop_lem_378 co o X₂ n₃ fun j => (w.2 j).imp fun F c => ⟨by
    rw [div_eq_iff n₃, r, r, c.1, MulMemClass.coe_mul]; ring, c.2⟩)
  have := q _ (mul_mem v₁ (inv_mem v₂))
  rwa [← mul_assoc, ← show submoduleDef_162 _ = _ * matrixMatrixDef_106 _ from core_arithmetic_eq_lem_18252 _ γ₂, inv_mul_cancel_right] at this
omit co artin_galois_exists_lem_268

theorem mvpoly_poly_exists_of_ideal_prime_lem {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [CharZero S] {η : R →+* S} (j : Function.Injective η)
    {ψ : a.R →+* S} {r} (h : CoreArithmeticNs3762.AbsStruct20 a f r) (q : ∀ z ∈ Set.range f ∪ {c | ∀ i, a.d i c = 0}, SchemesCurvesNs588.WittSubspaceNs1056 η (ψ z)) : SchemesCurvesNs588.WittSubspaceNs1056 η (ψ r) := by
  letI := η.toAlgebra
  let F := FractionRing S
  have i := IsFractionRing.injective S F
  have l : Subring.closure ((algebraMap S F).comp ψ '' (Set.range f ∪ {c | ∀ i, a.d i c = 0})) ≤
      (Subalgebra.algebraicClosure R F).toSubring := Subring.closure_le.2 (by
    rintro _ ⟨z, u, rfl⟩
    exact IsAlgebraic.algebraMap (q z u))
  obtain ⟨P, n, w⟩ := h F ((algebraMap S F).comp ψ)
  have u : IsAlgebraic (Subalgebra.algebraicClosure R F) (algebraMap S F (ψ r)) := ⟨P.map (Subring.inclusion l),
    (Polynomial.map_ne_zero_iff (Subring.inclusion_injective l)).2 n, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact w⟩
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (i.comp j)
  exact (isAlgebraic_algebraMap_iff i).1 (u.restrictScalars R)
theorem IsAbelianHeightsLePred24 (m : a ∈ e.𝒜 3) {S : Type} [CommRing S] (c : MatrixLinearNs1720 p S) {ξ val_fld_48 : a.R →+* S} (h : TensorLiouvilleNs16 (.span {(p : S)}) ξ val_fld_48) {z}
    (u : ∀ i, a.d i z = 0) : val_fld_48 z = ξ z := by
  obtain ⟨v, -, rfl, -⟩ := (matrix_linear_eq_lem_3778 (φ := .id _) (G := 0) m).artin_galois_eq_lem_4406 Fact.out (matrix_eq_lem_36 (e := e) c) h
  exact (SchemesCurvesNs588.ArtinGaloisNs2926.convex_measure_le_lem_2968 _ _ ξ v (s := ∅) u).trans (add_zero _)
theorem matrix_det_eq_lem_276 {z : CoreArithmeticNs1920 e.s.N e.v.V} (h : L.MatrixLinearNs2814 e.H.L z) (n : z.det ≠ 0) : z.det * z.det = 1 := by
  have n' : (IsNormLePred22 e z).det ≠ 0 := (e.v.V.subtype.map_det z) ▸ fun q => n (Subtype.ext q)
  have := congrArg det (L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 (g := IsNormLePred22 e z) (fun v => by
    simpa using linear_recurrence_eq_lem_36 e.v.V.subtype (c := 1) (fun x => (one_smul _ _).trans (h x)) v) (mul_nonsing_inv _ n'.isUnit))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← e.v.V.subtype.map_det, ← map_mul] at this
  exact Subtype.ext ((((e.K.tac_step_4 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).map e.v.V.subtype).k.mul_eq_right).1 this)

variable (a ι ArtinGaloisNs2186 g i f) in
def LinearRecurrenceNatNs8 (b : ComplexAnalyticNs64 e.v C e.s 3) (η : a.R →+* b.R) (φ : b.R →+* b.R) (G : CoreArithmeticNs1920 e.s.N b.R) : Prop := ∃ (s : B →+* b.R) (ε n : ℕ)
  (u : Fin n → B) (w : Fin n → CoreArithmeticNs1920 e.s.N a.R), s.comp ι = η ∧ (∀ l, s (g l) = s (g i) * φ (η (f l))) ∧
  (∃ v ∈ η.range ⊔ .closure (.range fun l => φ (η (f l))), IsRegular v ∧
    ∀ z, v * s z ∈ η.range ⊔ .closure (.range fun l => φ (η (f l)))) ∧
  (p : b.R) • ∑ k, s (u k) • (w k).map (φ.comp η) = (p : b.R) ^ ε • G ∧ ∀ x' ψ y β E E', ArtinGaloisNs2186 x' y β → a.ArtinGaloisNs2186 (x'.comp ι) y E →
    a.ArtinGaloisNs2186 ψ (mvpoly_poly_eq_lem_4 β y) E' → ((p : ℂ) ^ ε) • (E' * coeff_deg_sum_mem_lem β) = IsNormLePred22 e (∑ k, x' (u k) • (w k).map ψ) * E
theorem core_arithmetic_exists_lem_1212 (t : ArtinGaloisNs2300 e) (m : a ∈ e.𝒜 3) (co : SchemesCurvesNs6 a i f) (artin_galois_exists_lem_268 : CoreArithmeticNs3762.MatrixLinearNs510 a ι ArtinGaloisNs2186 g κ ε i (ArtinGaloisNs2080 e)) (cg : CoreArithmeticNs3762.IsIdealSumExistsPred2 a a ι ArtinGaloisNs2186 g i f) :
    ∃ b ∈ e.𝒜 3, ∃ h η φ G, ¬ (p : a.R) ∣ h ∧ CoreArithmeticNs3762.PolynomialRingsNs2010 a b h η ∧ LinearRecurrenceNatNs8 a i f ι ArtinGaloisNs2186 g b η φ G ∧ (complex_analytic_eq_lem_4 b φ G).ConvexMeasureSitesNs2 p e.H e.μ ⊤ ∧ CoreArithmeticNs3732 e.H e.μ G ∧
      (∀ x k, CoreArithmeticNs112 b x k → x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) ∧
      (∀ i, SchemesCurvesNs588.WittSubspaceNs1056 η (φ (b.t i))) ∧ ∀ i j, SchemesCurvesNs588.WittSubspaceNs1056 η (G i j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, norm_sum_eq_lem_28, u1⟩ := t.one a m i f co
  obtain ⟨h₀, e1, e2⟩ := e.F.eta 3 a m i f co
  obtain ⟨J, polynomialRingsDef_988⟩ := t.schemes_curves_eq_lem_4022 p _ _ _ _ hp (polynomial_rings_eq_lem_3886 m) a.dt _ f h₀ e1 e2
  have key : ∀ x k, CoreArithmeticNs112 a x k → IsUnit (x r) → ∃ y β, ArtinGaloisNs2926 a β x k y ∧ β ∈ ArtinGaloisNs2080 e ∧
      ∀ x', RingHom.comp x' ι = x → (SchemesCurvesNs588.CoreArithmeticNs4008 ι g i (f · ^ p) x' ↔ ArtinGaloisNs2186 x' y β) := fun x k ⟨d, α, c, u, o⟩ n =>
    let ⟨_, β, _, _, _, w⟩ := t.abelian_heights_le_lem_94 a m x d α k c u o; ⟨_, β, w, mvpolyPolySumDef co artin_galois_exists_lem_268 t (u1 _ _ _ o.choose_spec.1 n) w⟩
  obtain ⟨h, combinatorics_graph_mem_lem_360, sc⟩ := t.sec p _ _ _ ι g i (f · ^ p) e.v.V _ hp core_arithmetic_eq_lem_60 (mvpoly_poly_ideal_eq_zero_lem_18 m) e.v.lt artin_galois_exists_lem_268.1 artin_galois_exists_lem_268.2.1 artin_galois_exists_lem_268.2.2.1 (fun x' => by
    obtain ⟨y, E, o⟩ := e.F.all a m (x'.comp ι)
    obtain ⟨β, h, o₂, -⟩ := core_arithmetic_iff_lem_932 artin_galois_exists_lem_268 o
    obtain ⟨s, q⟩ := matrix_linear_eq_of_matrix_lem_4 artin_galois_exists_lem_268 o₂
    exact (core_arithmetic_exists_lem_50 (C := C) ((t.hh h).1.2.1.2 y (matrix_linear_eq_lem_3546 o).choose_spec.1)).imp fun l n z => n ((q l).trans (by rw [z]; exact mul_zero s)))
    ((den m).core_arithmetic_eq_lem_236 (mvpoly_poly_ideal_eq_zero_lem_18 m) norm_sum_eq_lem_28) fun x ⟨⟨k, o⟩, n⟩ => by
      obtain ⟨y, β, ⟨-, E, -, w, -⟩, c, q⟩ := key x k o n
      exact (existsUnique_congr fun x' => and_congr_right (q x')).2 (artin_galois_exists_lem_268.2.2.2.2.1 x y E w β c)
  have coreArithmeticDef_438 := fun d => ((mvpoly_poly_ideal_eq_zero_lem_18 m).dvd_or_dvd d).elim combinatorics_graph_mem_lem_360 fun d => ((mvpoly_poly_ideal_eq_zero_lem_18 m).dvd_or_dvd d).elim polynomialRingsDef_988 norm_sum_eq_lem_28
  obtain ⟨b, m', η, lc⟩ := e.F.loc 3 a m _ coreArithmeticDef_438
  have un := lc.2.1
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at un
  have deriv_norm_integral_le_lem_2 : ∀ x k, CoreArithmeticNs112 b x k → CoreArithmeticNs112 a (x.comp η) k := fun x k ⟨d, α, c, u, E, o, q⟩ => ⟨d, α, c, u, E, statement_type_bridge m' lc.1.2 o, q⟩
  obtain ⟨s, F, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := sc _ η core_arithmetic_eq_lem_60 un.1 fun z n => (den m' z n).imp fun x u => ⟨⟨u.1.imp (deriv_norm_integral_le_lem_2 x), un.2.2.map x⟩, u.2⟩
  have := b.tendsto_eq_lem_400
  have polynomial_rings_eq_lem_4420 := Ideal.mem_span_singleton_self (p : b.R)
  obtain ⟨measurableDef_2, cont_eq_zero_lem⟩ := t.schemes_curves_eq_lem_2158 p _ _ _ _ hp (polynomial_rings_eq_lem_3886 m') b.dt (fun j => η (f (J j))) (by
    convert un.2.1 using 1
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j => ((matrix_linear_eq_lem_3778 (φ := .id _) (G := 0) m).log_card_sum_le_lem polynomial_rings_eq_lem_4420 (b.d i) _).trans (by
      simp [complex_analytic_eq_lem_4, fun j => (lc.1.1 j).1, b.dt])))
  obtain ⟨φ₁, l₁⟩ := mvpoly_poly_coeff_ne_zero_lem_22 m'
  obtain ⟨φ, ⟨f1, f2⟩, -⟩ := measurableDef_2 _ _ b.tendsto_eq_lem_400 polynomial_rings_eq_lem_4420 φ₁ (fun j => F (J j)) fun j => by
    have := sub_mem (Ideal.mem_span_singleton.2 (s2 (J j)).2) (l₁ (η (f (J j))))
    rwa [map_pow, sub_sub_sub_cancel_right] at this
  have l : Lift p φ := fun z => sub_add_sub_cancel (φ z) (φ₁ z) _ ▸ add_mem (f1 z) (l₁ z)
  have pt : ∀ x k, CoreArithmeticNs112 b x k → (x.comp φ = e.σ'.comp x ∧ ∀ l, x (F l) = e.σ' (x (η (f l)))) ∧ x (s (g i)) ≠ 0 ∧
      ∃ y β, ArtinGaloisNs2926 a β (x.comp η) k y ∧ ArtinGaloisNs2186 (x.comp s) y β := fun x k o => by
    obtain ⟨y, β, c, -, q⟩ := key _ k (deriv_norm_integral_le_lem_2 x k o) (un.2.2.map x)
    have w := (q (x.comp s) (congrArg x.comp s1)).1 (witt_subspace_eq_lem_2272 x ⟨⟨k, deriv_norm_integral_le_lem_2 x k o⟩, un.2.2.map x⟩)
    obtain ⟨n, z⟩ := linear_recurrence_le_lem co artin_galois_exists_lem_268 w c.2.choose_spec.choose_spec.2.1
    have z' : ∀ l, x (F l) = e.σ' (x (η (f l))) := fun l => mul_left_cancel₀ n
      (((congrArg x (s2 l).1).trans (map_mul x _ _)).symm.trans (z l))
    exact ⟨⟨cont_eq_zero_lem _ _ _ e.pad.2.toIsHausdorff (sum_ne_zero_of_abs_lem l (witt_subspace_eq_lem_886 _)) fun j => (congrArg x (f2 j)).trans (z' _), z'⟩, n, y, β, c, w⟩
  obtain rfl : F = fun l => φ (η (f l)) := funext fun j => (den m').eq e.pad.1 polynomial_rings_exists_of_coeff_lem_6 core_arithmetic_eq_lem_60 fun x ⟨k, o⟩ =>
    ((pt x k o).1.2 j).trans (DFunLike.congr_fun (pt x k o).1.1 _).symm
  obtain ⟨ε', n, u, w, al, c1, c2⟩ := cg
  obtain ⟨matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := c2 _ s (φ.comp η) b.matrix_linear_eq_zero_of_norm_lem_2 inferInstance (fun l => (s2 l).1) _ rfl
  set c := ∑ k, s (u k) • (w k).map (φ.comp η) with hc
  obtain ⟨h_eq_hyp_3632, g₀, q₀⟩ := t.polynomial_rings_ne_zero_of_matrix_abs_lem
  have tac_step_4 := e.K.tac_step_4 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)
  have v1 : ∀ x k, CoreArithmeticNs112 b x k → ((p : b.R) • c).map x = (p : e.v.V) ^ ε' • (k.map e.σ' * e.G₀ * k⁻¹) := fun x k o => by
    obtain ⟨⟨q, -⟩, -, y, β, ⟨-, E, E', o₁, o₂, z⟩, v⟩ := pt x k o
    have := c1 _ _ y β E E' v ((show (x.comp s).comp ι = x.comp η from congrArg x.comp s1).symm ▸ o₁) o₂
    rw [← RingHom.comp_assoc, ← q] at this
    have := (smul_comm _ _ _).trans (congrArg ((p : ℂ) • ·) this)
    simp only [z, ← Matrix.smul_mul] at this
    ext i j
    simpa [c, Matrix.sum_apply] using (congrFun₂ (matrix_linear_mem_lem_1272 o₁ this) i j).symm
  have : ∀ i j, (p : b.R) ^ (ε' + (1 - e.H.wt i ⬝ᵥ e.μ).toNat) ∣ ((p : b.R) • c) i j := fun i j =>
    (den m').discr_finrank_dvd_lem e.pad.1 polynomial_rings_exists_of_coeff_lem_6 _ fun x ⟨k, o⟩ => by
      have := congrFun₂ (v1 x k o) i j
      rw [q₀, ← mul_assoc, tac_step_4.witt_subspace_eq_lem_622 (IsCoreArithmeticEqPred1214 (o.polynomial_rings_eq_lem_90 m').2 _), mul_assoc, mul_assoc, Matrix.smul_apply, coeffDef_30, diagonal_mul, smul_eq_mul,
        ← mul_assoc, ← pow_add] at this
      exact ⟨_, this⟩
  choose z hz using this
  have v2 : (p : b.R) • c = (p : b.R) ^ ε' • (coeffDef_30 p e.H e.μ _ * of z) := Matrix.ext fun i j => (hz i j).trans (by
    rw [Matrix.smul_apply, coeffDef_30, diagonal_mul, smul_eq_mul, pow_add, mul_assoc]; rfl)
  set G := coeffDef_30 p e.H e.μ _ * of z with hG
  have IsMvpolyPolyCoeffEventuallyPred := b.matrix_linear_eq_zero_of_norm_lem_2.pow ε'
  have v3 : ∀ x k, CoreArithmeticNs112 b x k → G.map x * k = k.map e.σ' * e.G₀ := fun x k o => by
    rw [matrix_eq_lem_2352 (e.pad.1.pow ε') (Eq.trans (Matrix.ext fun i j => by simp : _ • G.map x = _) (v2 ▸ v1 x k o)),
      nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 (o.polynomial_rings_eq_lem_90 m').1)]
  have mvpolyPolyDef_976 : L.MatrixLinearNs2814 e.H.L (of z) := witt_subspace_prop_of_abs_lem_2 (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) b.matrix_linear_eq_zero_of_norm_lem_2 fun y => matrix_eq_lem_2352 IsMvpolyPolyCoeffEventuallyPred (matrix_eq_lem_2352 IsMvpolyPolyCoeffEventuallyPred (by
    have : (p : b.R) ^ ε' • (p : b.R) • ((p : b.R) • c * ad e.H.L _ y) = ad e.H.L _ (((p : b.R) • c) *ᵥ y) * (p : b.R) • c := by
      rw [smul_mulVec, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e.hH.2.1, ← combinatoricsGraphDef_634 y, smul_comm,
        smul_comm _ (p : b.R) (c * _)]
    rwa [v2, smul_mulVec, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_comm (p : b.R)] at this))
  have core_arithmetic_eq_lem_10620 : ∀ (d : MatrixLinearRingNs4 b.R) (j : ℕ) (M : CoreArithmeticNs1920 e.s.N b.R), ((p : b.R) ^ j • M).map d = (p : b.R) ^ j • M.map d := fun d j M =>
    Matrix.ext fun _ _ => by simp
  obtain ⟨-, matrixLinearDef_510, -, -, -, h_step_hyp_27024⟩ := e.norm_integral_eq_of_measurable_lem p _ _ _ hp (polynomial_rings_eq_lem_3886 m)
  have mvpolyPolyAbsDef_78 := (h_step_hyp_27024 _ η _ ⟨core_arithmetic_eq_lem_60, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have h_step_hyp_23984 := (e.norm_integral_eq_of_measurable_lem p _ _ _ hp (polynomial_rings_eq_lem_3886 m')).2.1
  obtain ⟨x₁, ⟨k₁, o₁⟩, -⟩ := den m' 1 (mvpoly_poly_ideal_eq_zero_lem_18 m').not_dvd_one
  have := (e.v.V.subtype.comp x₁).charZero
  letI := η.toAlgebra
  have a1 : ∀ z, IsAlgebraic a.R (s z) := fun z => IsIntegral.isAlgebraic (s1 ▸ (artin_galois_exists_lem_268.1.to_isIntegral z).map s : η.IsIntegralElem _)
  obtain ⟨φ₀, l₀⟩ := mvpoly_poly_coeff_ne_zero_lem_22 m
  have a2 := fun r h => mvpoly_poly_exists_of_ideal_prime_lem (ψ := φ.comp η) (r := r) mvpolyPolyAbsDef_78 h (by
    rintro _ (⟨j, rfl⟩ | u)
    · exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (pt _ _ o₁).2.1)) (a1 (g i))
        ((s2 j).1 ▸ a1 (g j))
    · exact IsAbelianHeightsLePred24 m core_arithmetic_eq_lem_60 (ideal_eq_lem_466 (x := η) l₀ l) u ▸ isAlgebraic_algebraMap _)
  refine ⟨b, m', _, η, φ, G, coreArithmeticDef_438, lc, ⟨s, ε', n, u, w, s1, fun l => (s2 l).1, witt_subspace_eq_lem_3180, v2, c1⟩, matrix_linear_prop_of_card_sum_lem_2 m' l ⟨of z, ⟨⟨(isUnit_iff_isUnit_det _).2
    (.of_mul_eq_one (of z).det ((den m').eq e.pad.1 polynomial_rings_exists_of_coeff_lem_6 core_arithmetic_eq_lem_60 fun x ⟨k, o⟩ => ?_)), mvpolyPolyDef_976⟩, fun _ _ _ => trivial⟩, rfl⟩ fun j => matrix_eq_lem_2352 IsMvpolyPolyCoeffEventuallyPred ?_,
    fun i j q => IsMvpolyPolyCoeffEventuallyPred.left ((congrFun₂ v2 i j).symm.trans (by simp [matrix_linear_eventually_of_ideal_prime_lem.1 matrix_linear_eq_lem_12938 i j q])), fun x k o => ⟨(pt x k o).1.1, v3 x k o⟩,
    fun j => (lc.1.1 j).1 ▸ a2 _ (al.2 j), fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero IsMvpolyPolyCoeffEventuallyPred.ne_zero)
      ((isAlgebraic_nat p).pow ε') ?_⟩
  · rw [map_mul, map_one, RingHom.map_det]
    refine matrix_det_eq_lem_276 (fun v => by simpa using linear_recurrence_eq_lem_36 x (c := 1) (fun x => (one_smul _ _).trans (mvpolyPolyDef_976 x)) v) fun q => ?_
    have := congrArg det (v3 x k o)
    rw [hG, Matrix.map_mul, det_mul, det_mul, det_mul, show det ((of z).map x) = 0 from q, mul_zero, zero_mul] at this
    exact ((det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (o.polynomial_rings_eq_lem_90 m').1 e.σ')).isRegular.mul h_eq_hyp_3632).ne_zero this.symm
  · have := congrArg ((p : b.R) ^ 1 • ·) (combinatoricsGraphDef_290 (b.d j))
    simp only [smul_add, ← core_arithmetic_eq_lem_10620, ← smul_mul_assoc _ c, ← mul_smul_comm _ _ c, show ∀ z, s (ι z) = η z from DFunLike.congr_fun s1,
      RingHom.comp_apply, fun j => (lc.1.1 j).1, fun j => (lc.1.1 j).2, ← e.hH.2.1] at this
    rw [pow_one, v2, core_arithmetic_eq_lem_10620, smul_mul_assoc, mul_smul_comm, ← smul_add] at this
    exact this
  · rw [show _ * G i j = p * c i j from (congrFun₂ v2 i j).symm, hc, Matrix.sum_apply]
    exact (isAlgebraic_nat p).mul ((Subalgebra.algebraicClosure a.R b.R).sum_mem fun k _ => (a1 (u k)).mul (a2 _ (al.1 k i j)))

end PureShimura.MatrixLinearNs1010
