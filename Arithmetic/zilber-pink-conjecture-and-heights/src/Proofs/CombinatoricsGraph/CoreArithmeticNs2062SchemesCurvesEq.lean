import Proofs.MatrixLinear.CoreArithmeticNs2062MatrixLinear304
import Proofs.CoreArithmetic.QCoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs2062
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832.Q MvPowerSeries
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806 (matrixMatrixDef_106 artin_galois_eq_lem_6518 matrix_eq_lem_450 matrixLinearDef_1564)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
variable {D : PolynomialRingsNs280} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : LinearRecurrenceNs94 T} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}

theorem schemes_curves_eq_lem_1672 (t : ℂˣ) (x : T.X) (i) : T.ev (t • x) (m.z i) = t.1 * T.ev x (m.z i) := (m.matrix_linear_mem_lem_1776 i t x).trans (congrArg (· * _) (pow_one _))
theorem matrix_linear_exists_lem_198 (h : m.IsDiffMatrixExistsPred6 V) (x : T.X) : ∃ t : ℂˣ, m.ArtinGaloisNs1088 V (t • x) := by
  obtain ⟨c, k, n⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  obtain ⟨i₀, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.deg_lt_fld_2.1.ne (by simpa using m.deg_lt_fld_2.2 _ k))
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q' := V.valuation.pos_iff.1 ((V.valuation.pos_iff.2 (n _ r)).trans_le (l i₀ (Finset.mem_univ _)))
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [schemes_curves_eq_lem_1672, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, schemes_curves_eq_lem_1672, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (((V.valuation_le_one_iff _).2 (m.artin_galois_mem_lem_456 (K := ⊤) a _ (m.matrix_linear_mem_lem_1684 V c))).lt_of_ne fun z => k ⟨c, u, z⟩)
    ((V.valuation_le_one_iff _).2 (m.artin_galois_mem_lem_456 a _ (b c).2))
theorem combinatorics_graph_mem_lem_82 (s : ℂˣ) (g : T.G) (y : T.X) (i) : T.ev (s • g • y) (m.z i) = s.1 * T.ev y (T.ρ g⁻¹ (m.z i)) := by rw [schemes_curves_eq_lem_1672, artin_galois_eq_lem_146, inv_inv]
theorem combinatorics_graph_eq_lem_604 (b : PolynomialRingsNs1260 s g Φ) (a : s.1 ∈ AlgebraicNumbers) (i) : Φ (m.z i) = algebraMap AlgebraicNumbers _ ⟨_, a⟩ * T.ρ g⁻¹ (m.z i) := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun y => by
  rw [b, combinatorics_graph_mem_lem_82, map_mul, AlgHom.commutes]; rfl
theorem combinatorics_graph_eq_lem_3890 (g : T.G) : o.mat g * o.mat g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem combinatorics_graph_eq_lem_2714 (h : ArtinGaloisNs3002 D D d (o.mat g)) : ArtinGaloisNs3002 D D d (o.mat g⁻¹) :=
  let ⟨_, a, b, _⟩ := core_arithmetic_exists_lem_1094 h; left_inv_eq_right_inv b (combinatorics_graph_eq_lem_3890 g) ▸ a
theorem combinatorics_graph_eq_lem_2530 (g : T.G) : D.Hom D (o.mat g) := ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1
theorem submodule_eq_zero_lem_42 (h : s • g • x = x) : mvpoly_poly_eq_lem_4 (o.mat g) (o.pr x) = o.pr x := by rw [← o.eqv, ← polynomial_rings_exists_lem_664 s, h]
section
variable (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (r : m.WittSubspaceNs42 AlgebraicNumbers x) (z : T.ev x (m.z (I 0)) = 1)
include G c r z
theorem combinatorics_graph_mem_lem_252 (h : s • g • x = x) : s.1 * constantCoeff (τ (T.ρ g⁻¹ (m.z (I 0)))) = 1 ∧ s.1 ∈ AlgebraicNumbers :=
  have a := (congrArg _ (c.2.2.1 _)).trans ((combinatorics_graph_mem_lem_82 s g x _).symm.trans (h.symm ▸ z))
  ⟨a, eq_inv_of_mul_eq_one_left a ▸ inv_mem (coeff_mem_lem_46 G c r _ 0)⟩
omit r z in
theorem coeff_eq_lem_298 (f : IsArtinGaloisExistsPred136 C o m x σ) (n : C.SchemesCurvesNs244 σ (o.pr x) (o.pr x) u) {Ψ} (a : ConvexMeasureNs1594 C o m 3 σ u Ψ) {F} (h : Ψ F = F) (b) :
    σ (coeff b (τ F)) = coeff b (τ F) := by
  obtain ⟨A, l, k⟩ := m.polynomial_rings_lt_lem_186 fun _ : Unit => F
  obtain ⟨N, MatrixLinearNs996, q⟩ := (o.op A).1 l.op
  obtain ⟨t, w⟩ := a.2.2 N A MatrixLinearNs996 q x x u n artin_galois_eq_lem_6518
  obtain rfl := artin_galois_le_lem_368 (t := t) fun i => by rw [← f.1, ← w _ (submodule_matrix_exists_lem_4 l.le (m.core_arithmetic_mem_lem_118 i)), a.2.1]
  exact (congrArg (coeff b) ((congrArg τ h).symm.trans (absDef_436 G c l.op l.le a.1.1 a.2.1 (by simpa only [one_smul] using w) F (k ())))).symm
end
theorem witt_subspace_eq_lem_6 (fn : IsZetaLseriesExistsPred2) (core_arithmetic_eq_lem_20708 : IsPrimeValLtPred4) (abs_ne_zero_of_mvpoly_poly_lem_6 : IsArtinGaloisEqPred1248) (is : Is o 1 C 3 m) (G : ArtinGaloisNs636 m V p) (B : CoreArithmeticNs3758 m V p s g Φ x I τ) (z : T.ev x (m.z (I 0)) = 1)
    (f : ∀ σ, IsCoeffExistsPred14 V 1 σ → IsArtinGaloisExistsPred136 C o m x σ ∧ ∃ u, C.SchemesCurvesNs244 σ (o.pr x) (o.pr x) u ∧ ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1) : MatrixLinearNs898 m V p Φ τ :=
  fun i j b => core_arithmetic_eq_lem_20708 V p _ G.1 (val_lt_lem_142 G) (coeff_mem_lem_46 G B.matrix_linear_eq_lem_3254.1 B.matrix_linear_eq_lem_3254.2 _ b) ((B.fr i).2 j b) fun σ F => by
  obtain ⟨f, u, n, u1⟩ := f σ F
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  have k := abs_ne_zero_of_mvpoly_poly_lem_6 D C 3 T o m three_pos dvd_rfl is σ _ _ u Ψ g g n (C.wf _ _ _ _ n).2.2.1 a (matrix_linear_prop_of_prime_coprime_lem fn G.1 n (combinatorics_graph_eq_lem_2530 g) (submodule_eq_zero_lem_42 B.pb.2) u1)
  obtain ⟨q, al⟩ := combinatorics_graph_mem_lem_252 G B.matrix_linear_eq_lem_3254.1 B.matrix_linear_eq_lem_3254.2 z B.pb.2
  have hs : σ s.1 = s.1 := by
    rw [eq_inv_of_mul_eq_one_left q, map_inv₀]; exact congrArg _ (coeff_eq_lem_298 G B.matrix_linear_eq_lem_3254.1 f n a (k _) 0)
  rw [combinatorics_graph_eq_lem_604 B.pb.1 al, combinatorics_graph_eq_lem_604 B.pb.1 al j, mul_assoc, mul_assoc, ← mul_sub, map_mul, AlgHom.commutes, polynomial_rings_eq_lem_1726, coeff_C_mul, map_mul, hs,
    coeff_eq_lem_298 G B.matrix_linear_eq_lem_3254.1 f n a (by simp only [map_sub, map_mul, map_pow, k, a.2.1])]
theorem matrix_linear_eq_of_matrix_lem_4 (fn : IsZetaLseriesExistsPred2) (m0 : MatrixLinearNs806.MatrixLinearNs14) (is : Is o 1 C 3 m) (hp : p.Prime) (v : CoreArithmeticNs226 p) (core_arithmetic_ne_zero_lem_70 : p ≠ 3) (f : IsArtinGaloisExistsPred136 C o m x σ)
    (n : C.SchemesCurvesNs244 σ (o.pr x) (o.pr x) u) (u1 : ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1) {δ θ a : T.G} {i B} (h : ArtinGaloisNs3002 D D (p ^ i) (o.mat δ))
    (h' : ArtinGaloisNs3002 D D d (o.mat θ)) (c : d.Coprime p) (cm : Commute δ θ) (fx : s • θ • x = x)
    (b : (d : ℚ) • (o.mat θ - matrixMatrixDef_106 (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • matrixMatrixDef_106 B) (l : a ∈ m.Γ ⊓ val_lt_lem_128 θ m.Γ) :
    ∃ t : ℂ, ∀ j, σ (T.ev (δ⁻¹ • a • x) (m.z j)) = t * T.ev (θ • δ⁻¹ • a • x) (m.z j) := by
  obtain ⟨_, -, k⟩ := C.lin 3 σ _ _ u three_pos dvd_rfl n
  rw [← mul_smul δ⁻¹]
  obtain ⟨y, w, n', -⟩ := (k _ (artin_galois_iff_lem_260 (o := o) ((δ⁻¹ * a) • x))).1
  obtain ⟨β, hb, abs_exists_lem_148, rfl⟩ := fn D D C C σ _ _ _ y u w (combinatorics_graph_eq_lem_2530 (o := o) (δ⁻¹ * a)) n (o.eqv _ x ▸ n' : C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 _ _) y w)
  obtain ⟨u', wf, -⟩ := (m0 D (matrixLinearDef_1564 C) σ _ _ u n).1
  obtain ⟨γ, -, e⟩ := (artin_galois_iff_lem_124 is).1 l.1
  obtain ⟨γ', r, e'⟩ := (artin_galois_iff_lem_124 is (g := a * (θ * a⁻¹ * θ⁻¹))).1 (mul_mem l.1 (inv_mem l).2)
  obtain ⟨A₁, a₁⟩ := core_arithmetic_exists_lem_394 (combinatorics_graph_eq_lem_2714 h)
  obtain ⟨A₂, a₂⟩ := core_arithmetic_exists_lem_394 h
  obtain ⟨T₁, t₁⟩ := core_arithmetic_exists_lem_394 h'
  obtain ⟨T₂, t₂⟩ := core_arithmetic_exists_lem_394 (combinatorics_graph_eq_lem_2714 h')
  obtain ⟨G, q, coreArithmeticDef_2204⟩ := artinGaloisDef_1432 (α' := o.mat (δ⁻¹ * a)⁻¹) (A₁ := A₁ * γ.1) (A₂ := γ⁻¹.1 * A₂) hp v
    ((Nat.coprime_primes Nat.prime_three hp).2 core_arithmetic_ne_zero_lem_70.symm) abs_exists_lem_148 (core_arithmetic_ne_zero_lem_468 n) (core_arithmetic_ne_zero_lem_468 n') (C.wf _ _ _ _ n').2.2.1 u1
    (fun N z => ⟨_, (wf.inv N z).2⟩) (by rw [MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_1324, a₁, ← e, map_mul, smul_mul_assoc])
    (by rw [MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_1324, a₂, ← finrank_submodule_matrix_eq_lem e, _root_.mul_inv_rev, inv_inv, map_mul, mul_smul_comm]) (combinatorics_graph_eq_lem_3890 _) t₁ t₂ c b (by
      have := matrix_linear_eq_lem_9340 (matrix_linear_eq_lem_4920 (combinatorics_graph_eq_lem_2714 h)) (matrix_linear_eq_lem_4920 h) (coprime_eq_lem_22 (core_arithmetic_mem_lem_1012 r))
      rw [← e', matrix_eq_lem_350, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
      simp only [← map_mul]
      convert this using 2
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, cm.inv_right.eq])
  obtain ⟨η, r', rfl⟩ := artin_galois_le_lem_2804 (det_eq_lem_142 (q ▸ sum_mem_lem_286 (sum_mem_lem_286 (combinatorics_graph_eq_lem_2530 _) (sum_mem_lem_286 (combinatorics_graph_eq_lem_2530 _) (combinatorics_graph_eq_lem_2530 _))) hb) coreArithmeticDef_2204) coreArithmeticDef_2204
  obtain ⟨g, r₁, e₁⟩ := artin_galois_exists_lem_82 is r'
  have y : mvpoly_poly_eq_lem_4 β (o.pr x) = o.pr (g • θ • (δ⁻¹ * a) • x) := by
    rw [← mul_smul θ, o.eqv, o.eqv, e₁, q, ← core_arithmetic_eq_lem_9512, mul_assoc β, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel_right, core_arithmetic_eq_lem_9512, submodule_eq_zero_lem_42 fx]
  obtain ⟨Ψ, a⟩ := f.2 _ _ w n'
  obtain ⟨t, mv⟩ := a.2.2 3 m.Γ three_pos (fun g γ r e => (artin_galois_iff_lem_124 is).2 ⟨γ, r, e⟩) _ _ w (y ▸ show C.SchemesCurvesNs244 σ _ (mvpoly_poly_eq_lem_4 β (o.pr x)) w from n') artin_galois_eq_lem_6518
  exact ⟨t, fun j => by rw [← mv _ (m.core_arithmetic_mem_lem_118 j), a.2.1, schemes_curves_eq_lem_1672, ← T.matrix_linear_eq_lem_3452 g (m.z j) (θ • (δ⁻¹ * _) • x), m.core_arithmetic_mem_lem_118 j g r₁]⟩
theorem combinatorics_graph_eq_lem_3540 : IsArtinGaloisEqPred192 := by
  intro _ m0 fn t1 matrixDetMatrixDef_20 core_arithmetic_eq_lem_1694 convexMeasureDef_422 inj combinatorics_graph_eq_zero_of_mvpoly_poly_lem tan combinatoricsGraphDef_634 _ schemes_curves_eq_lem_2736 core_arithmetic_eq_lem_17476 mvpoly_poly_tot_deg_exists_lem_18 norm_le_of_matrix_abs_lem_2 core_arithmetic_eq_lem_20708 core_arithmetic_eq_lem_4394 tor abs_ne_zero_of_mvpoly_poly_lem_6 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 core_arithmetic_eq_lem_19620 matrixLinearDef_900 artin_galois_eq_lem_10258 rc D C 𝔱 one
  obtain ⟨ρ⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D 𝔱 one
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 C
  obtain ⟨x, polynomialRingsDef_452, r, h1, h2⟩ := coprime_exists_lem_12 inj combinatoricsGraphDef_634 core_arithmetic_eq_lem_17476 mvpoly_poly_tot_deg_exists_lem_18 tor core_arithmetic_eq_lem_19620 matrixLinearDef_900 one ρ is
  obtain ⟨N, coreArithmeticDef_1432, hN⟩ := sum_eq_lem_2018 ρ.e ρ.alg
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 h2 (core_arithmetic_eq_lem_14050 (rc D C 𝔱 one).2 (artin_galois_eq_lem_10258 D 𝔱 one))) (prime_eq_lem_160 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 h1 (matrix_linear_eq_lem_9710 artin_galois_exists_lem_128
    (val_lt_lem_18 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 is r (polynomialRingsDef_452 ▸ (matrix_linear_iff_lem_120 D _ 𝔱 one.1).1)).1)) (matrix_linear_eq_lem_9710 (matrixLinearDef_900 D C 3 T o m three_pos dvd_rfl is).2.1
      (matrix_linear_eq_lem_5476 fun i => matrix_linear_eq_lem_5476 fun b => matrix_linear_eq_lem_9710 (matrix_linear_mem_lem_848 (ρ.alg i b)) (matrix_linear_mem_lem_848 (coreArithmeticDef_1432 i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, matrix_linear_le_of_matrix_lem_2, measurableDef_2⟩, rc, artin_galois_eq_lem_10258⟩, ⟨⟨G, cp, pt⟩, core_arithmetic_ne_zero_lem_70, fx⟩, matrixLinearDef_900, IsIdealIffPred14⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((val_eq_lem_326 G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := core_arithmetic_exists_of_val_lem_2 c (t := (Units.mk0 _ z0)⁻¹) (by simp [(val_eq_lem_326 G c).2])
  obtain ⟨s, Φ, B⟩ := matrix_linear_le_of_matrix_lem_2 _ I τ c fun i => (schemes_curves_eq_lem_1672 _ x i).symm.subst (motive := (· ∈ AlgebraicNumbers)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (schemes_curves_eq_lem_1672 _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (polynomial_rings_exists_lem_664 _ x) z
  have h_eq_hyp_2506 := (polynomial_rings_exists_lem_664 (Units.mk0 _ z0)⁻¹ x).trans polynomialRingsDef_452
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, IsCoeffExistsPred14 v.V 1 σ → C.SchemesCurvesNs244 σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1 := fun σ u F n M k =>
    matrix_eq_lem_450 (coprime_eq_lem_40 k (by simpa only [matrix_eq_lem_350, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, mkPlacedTensor⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y h_eq_hyp_2506
  obtain ⟨P, coeffDef_30, eg⟩ := norm_le_of_matrix_abs_lem_2 T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := mkPlacedTensor δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (artin_galois_le_lem_368 (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (matrixLinearDef_1564 C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, scheme_eq_lem_284, q⟩ := artin_galois_eq_lem_10258 u u' (2 * i + 1) wf (prod_mem_lem_382 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := mkPlacedTensor θ scheme_eq_lem_284
  have al := (combinatorics_graph_mem_lem_252 G c B.matrix_linear_eq_lem_3254.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (convexMeasureDef_422 T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := matrixLinearDef_900 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := matrixLinearDef_900 _ 0 (k.pow_left 2)
  have E := measurableDef_2 _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := core_arithmetic_eq_lem_1694 T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (combinatorics_graph_eq_lem_2714 hθ) r)
    fun x => iff_of_true (matrix_linear_exists_lem_198 cp _) (matrix_linear_exists_lem_198 cp _)
  have polynomial_rings_eq_lem_4404 := (schemes_curves_eq_lem_2736 T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have finrankDef_12 := core_arithmetic_eq_lem_4394 T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (witt_subspace_eq_lem_6 fn core_arithmetic_eq_lem_20708 abs_ne_zero_of_mvpoly_poly_lem_6 is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [polynomialRingsDef_452] at n; exact ⟨h_eq_hyp_2506.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' coeffDef_30, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using mvpoly_poly_weighted_homog_le_lem_2 ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) polynomial_rings_eq_lem_4404 hπ pb f₂ (fun j => polynomial_rings_eq_lem_4404 _ (by
      obtain ⟨j', t⟩ := matrix_linear_eq_of_zmod_lem_140 ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, schemes_curves_eq_lem_1672, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.val_exists_lem_148.2 ⟨submodule_matrix_exists_lem_4 (le θ hθ) (core_arithmetic_eq_lem_25726 pb (m.core_arithmetic_mem_lem_118 j)), (m.val_exists_lem_148 (A := ⊥)).1 ?_ |>.2⟩
      rw [combinatorics_graph_eq_lem_604 pb al]
      exact mul_mem (m.artin_galois_le_lem_568 bot_le (m.matrix_linear_mem_lem_932 this)) ((iso.1 _).1 (by rw [artin_galois_eq_lem_12]; exact m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 _ j)))))
    F (fx' σ F).1 fun a r => matrix_linear_eq_of_matrix_lem_4 fn m0 is hp v core_arithmetic_ne_zero_lem_70 (fx' σ F) (h_eq_hyp_2506.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ scheme_eq_lem_284) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have matrix_linear_le_lem_2338 : ∀ {X : CoreArithmeticNs1920 D.n ℂ}, AbelianHeightsNs490 v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (matrix_linear_iff_lem_822.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := coeff_deg_sum_mem_lem (o.mat θ)) (g' := coeff_deg_sum_mem_lem (o.mat θ⁻¹)) (fun i a => (IsIdealIffPred14 i a).1) (matrix_linear_le_lem_2338 ?_) (artin_galois_eq_lem_9362 (Rat.castHom ℂ) hθ.2.1.1) (by rw [← matrix_eq_lem_2252, combinatorics_graph_eq_lem_3890, matrix_mem_lem_142])
      (fun _ => submodule_eq_lem_62 scheme_eq_lem_284 (ρ.tor _)) e₂ (fun j => val_lt_of_det_lem coeffDef_30 (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) finrankDef_12 (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (IsIdealIffPred14 j b).2))
  · have t : o.mat θ - matrixMatrixDef_106 (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • matrixMatrixDef_106 W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((matrix_linear_eq_lem_7130 (show MatrixLinearNs774 (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact core_arithmetic_ne_zero_lem_468 n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (AbelianHeightsNs490.mvpoly_poly_eq_lem_14 ⟨_, mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp k _) (core_arithmetic_eq_zero_lem_70 W), ((congrArg coeff_deg_sum_mem_lem t).trans (matrix_eq_lem_1030 _ _)).trans (by rw [pow_one]; rfl)⟩)).convexMeasureDef_16 ?_
    rw [matrix_eq_lem_2004]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [matrix_eq_lem_2004, matrix_mem_lem_142, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))

end PureShimura.MatrixLinearNs832.CoreArithmeticNs2062
