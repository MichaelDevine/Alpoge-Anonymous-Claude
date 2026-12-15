import Proofs.CoreArithmetic.MatrixLinearNs1010ArtinGaloisNs2080

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.A PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open CoreArithmeticNs3762 (CoreArithmeticNs226 ComplexAnalyticNs64 ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106 Over CombinatoricsGraphNs772 SchemesCurvesNs6)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : AbelianHeightsNs16 C p} {d M : ℕ} {a b : ComplexAnalyticNs64 e.v C e.s 3} {α β : CoreArithmeticNs1920 D.n ℚ}
  {x : a.R →+* e.v.V} {k : CoreArithmeticNs1920 e.s.N e.v.V} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R}
  {G : CoreArithmeticNs1920 e.s.N a.R}

variable (a) in
def IsCoeffExistsPred14 {B : Type} [CommRing B] (ι : a.R →+* B) (ArtinGaloisNs2186 : (B →+* e.v.V) → IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℚ → Prop) (g : Fin (C.r 3) → B) (i : Fin (C.r 3))
    (f : Fin (C.r 3) → a.R) : Prop := ∀ (s : B →+* a.R) φ x y E, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, s.comp ι = .id _ → Lift p φ → x (s (g i)) ≠ 0 →
  (∀ l, s (g l) = s (g i) * φ (f l)) → a.ArtinGaloisNs2186 x y E → ArtinGaloisNs2186 (x.comp s) y (e.δ * matrixMatrixDef_106 γ.1) → CoreArithmeticNs3762.MatrixLinearNs718 e.v C (e.δ * matrixMatrixDef_106 γ.1) y
variable (e) in
def ArtinGaloisNs842 : Prop := ∀ a ∈ e.𝒜 3, ∃ i f, ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B), ∃ ArtinGaloisNs2186 g κ ε, SchemesCurvesNs6 a i f ∧
  CoreArithmeticNs3762.MatrixLinearNs510 a ι ArtinGaloisNs2186 g κ ε i (ArtinGaloisNs2080 e) ∧ CoreArithmeticNs3762.IsIdealSumExistsPred2 a a ι ArtinGaloisNs2186 g i f ∧ IsCoeffExistsPred14 a ι ArtinGaloisNs2186 g i f
theorem core_arithmetic_exists_of_inj_lem_4 {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] {η : R →+* S} (j : Function.Injective η)
    {v z : S} (r : IsRegular v) (h : v ∈ η.range) (h' : v * z ∈ η.range) (i : η.IsIntegralElem z) : ∃ y, η y = z := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨w, q⟩ := h'
  obtain ⟨P, m, u⟩ := i
  have := j.nontrivial
  have i := IsFractionRing.injective R (FractionRing R)
  have n : algebraMap R (FractionRing R) v ≠ 0 := (map_ne_zero_iff _ i).2 fun t => r.ne_zero (t ▸ map_zero η)
  have s := Polynomial.scaleRoots_eval₂_mul (p := P) η z v
  rw [u, mul_zero, ← q, Polynomial.eval₂_at_apply, map_eq_zero_iff _ j] at s
  have t := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap R (FractionRing R)) (algebraMap _ _ w / algebraMap _ _ v) v
  rw [mul_div_cancel₀ _ n, Polynomial.eval₂_at_apply, s, map_zero] at t
  obtain ⟨y, c⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (mul_eq_zero.1 t.symm).resolve_left (pow_ne_zero _ n)⟩
  rw [eq_div_iff n, ← map_mul, mul_comm] at c
  exact ⟨y, r.left ((map_mul η _ _).symm.trans ((congrArg η (i c)).trans q))⟩
theorem core_arithmetic_eq_lem_8646 (o : (complex_analytic_eq_lem_4 a φ G).ConvexMeasureSitesNs2 p e.H e.μ ⊤) (h : x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) : CoreArithmeticNs4006 a φ G x k :=
  ⟨1, h.1 ▸ witt_subspace_eq_lem_2896 (e.K.mvpoly_poly_eq_lem o (matrix_eq_lem_36 (e := e) e.pad) _) _ _, h.2.trans (one_mul _).symm⟩
theorem core_arithmetic_eq_zero_lem_372 {g : CoreArithmeticNs1920 e.s.N ℂ} : (∃ g' ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), coeffDef_30 p e.H e.μ ℂ * g = (p : ℂ) • g') ↔ g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
  have n : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t : ∀ u, e.H.tensorPower e.μ u ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ) := fun u =>
    Submonoid.mem_sup_left (Submonoid.subset_closure ⟨_, u, trivial, trivial, rfl⟩)
  have q : coeffDef_30 p e.H e.μ ℂ = (p : ℂ) • e.H.tensorPower e.μ (Units.mk0 _ n)⁻¹ := by
    rw [PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658 i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ n]
    simp [div_eq_mul_inv]
  rw [q, smul_mul_assoc]
  refine ⟨fun ⟨g', u, w⟩ => ?_, fun h => ⟨_, mul_mem (t _) h, rfl⟩⟩
  have := mul_mem (t (Units.mk0 _ n)) u
  rwa [← smul_right_injective _ n w, ← mul_assoc, show e.H.tensorPower e.μ (Units.mk0 _ n) * e.H.tensorPower e.μ (Units.mk0 _ n)⁻¹ = 1 from
    (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun i => by
      rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, Units.val_one])), one_mul] at this
variable (t : ArtinGaloisNs2300 e) (cr : ArtinGaloisNs842 e)
include t cr
theorem inj_eq_lem_154 : WittSubspaceNs304 e := fun a m φ l => by
  obtain ⟨i, f, B, _, ι, ArtinGaloisNs2186, g, κ, ε, co, artin_galois_exists_lem_268, cg, -⟩ := cr a m
  obtain ⟨b, m', h, η, ψ, Γ, n, lc, -, o, -, u, a1, a2⟩ := core_arithmetic_exists_lem_1212 t m co artin_galois_exists_lem_268 cg
  obtain ⟨G, φ', o', l', c, Y, w, q⟩ := (use t.ext.1 t.ext.2 _ _ _ (complex_analytic_eq_lem_4 a φ 0) _ η (matrix_linear_eq_lem_3778 m) sumDef_80 (polynomial_rings_eq_lem_3886 m) h o
    ⟨core_arithmetic_eq_lem_60, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩ lc.1.1).2 a1 a2 φ l
  refine ⟨G, o', h, n, fun x k ⟨d, α, c₁, c₂, E, c₃, c₄⟩ v => ?_⟩
  obtain ⟨x', rfl, -⟩ := lc.2.2.2.2.2 _ x e.pad.2 v
  simpa using ((core_arithmetic_eq_lem_8646 o (u x' k ⟨d, α, c₁, c₂, E, lc.2.2.2.2.1 _ _ _ c₃, c₄⟩)).lift m' (witt_subspace_eq_lem_2896 w _ _)).ideal_prime_eq_zero_lem m' m lc.1.2 c (core_arithmetic_eq_lem_7168.2 q)
theorem ArtinGaloisStruct12 : CoreArithmeticNs3732 e.H e.μ e.G₀ ∧ ∀ M, ∀ a ∈ e.𝒜 M, ∀ x k, CoreArithmeticNs112 a x k → ∀ φ, Lift p φ → IsUnit (x (artin_galois_exists_of_poly_lem e.H e.μ (MatrixLinearNs1182 a φ))) := by
  have ex := inj_eq_lem_154 t cr
  obtain ⟨i, f, B, _, ι, ArtinGaloisNs2186, g, κ, ε, co, artin_galois_exists_lem_268, cg, -⟩ := cr _ e.val_fld_400.1
  obtain ⟨b, m', h, η, ψ, Γ, -, lc, -, o, fl, u, -⟩ := core_arithmetic_exists_lem_1212 t e.val_fld_400.1 co artin_galois_exists_lem_268 cg
  obtain ⟨x, ⟨k, z⟩, -⟩ := den m' 1 (mvpoly_poly_ideal_eq_zero_lem_18 m').not_dvd_one
  have v := z.polynomial_rings_eq_lem_90 m'
  have i : MatrixLinearNs92 e fun a x _ => ∀ φ, Lift p φ → IsUnit (x (artin_galois_exists_of_poly_lem e.H e.μ (MatrixLinearNs1182 a φ))) := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun s ψ l => (mvpoly_poly_coeff_ne_zero_lem_22 m).elim fun φ l' => (polynomial_rings_iff_of_det_abs_lem ex m m' w v o l' l).1 (s φ l'),
      fun s φ l => (mvpoly_poly_coeff_ne_zero_lem_22 m').elim fun ψ l' => (polynomial_rings_iff_of_det_abs_lem ex m m' w v o l l').2 (s ψ l')⟩
  refine ⟨?_, fun M a m x' k' w => (artin_galois_iff_lem_564 i m w).2 ((artin_galois_iff_lem_564 i e.val_fld_400.1 (z.map m' e.val_fld_400.1 (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 lc.1.2)).1
    fun φ l => (polynomial_rings_iff_of_det_abs_lem ex m' e.val_fld_400.1 (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 lc.1.2 o.pad.2 l).1 (IsUnit.map x ?_))⟩
  · rw [← nonsing_inv_mul_cancel_left _ e.G₀ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 v.1 e.σ')), ← (u x k z).2]
    exact matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 v.2 _) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 v.1 e.σ'))) (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 fl x) v.2)
  · rw [(matrix_linear_prop_lem_62 ex m' o.pad.2).matrix_linear_eq_of_mvpoly_poly_lem_8 m' ⟨o, 1, (mvpoly_poly_ideal_eq_zero_lem_18 m').not_dvd_one, fun x k z _ => core_arithmetic_eq_lem_8646 o (u x k z)⟩]
    exact (use e.can e.lt.2.2 _ _ _ o b.R).2.2.2.1 fl
variable (m : a ∈ e.𝒜 3) (l : Lift p φ)
include m l
theorem nat_deg_exists_lem (fl : CoreArithmeticNs3732 e.H e.μ (MatrixLinearNs1182 a φ)) (h : a.ArtinGaloisNs2186 x y E) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, CoreArithmeticNs3762.MatrixLinearNs718 e.v C (e.δ * matrixMatrixDef_106 γ.1) y ∧ CoreArithmeticNs3762.ArtinGaloisNs1958 a a p φ (MatrixLinearNs1182 a φ) (e.δ * matrixMatrixDef_106 γ.1) x y := by
  have ex := inj_eq_lem_154 t cr
  obtain ⟨i, f, B, _, ι, ArtinGaloisNs2186, g, κ, ε, co, artin_galois_exists_lem_268, cg, matrixMatrixDef_222⟩ := cr a m
  obtain ⟨b, m', r, η, ψ, Γ, -, lc, ⟨s, ε', n, u, w, s1, s2, ⟨v, v1, v2, v3⟩, witt_subspace_eq_lem_3180, c1⟩, o, -, z, -⟩ := core_arithmetic_exists_lem_1212 t m co artin_galois_exists_lem_268 cg
  have c : ψ.comp η = η.comp φ := RingHom.ext fun r => (den m').eq e.pad.1 polynomial_rings_exists_of_coeff_lem_6 core_arithmetic_eq_lem_60 fun x ⟨k, q⟩ =>
    (DFunLike.congr_fun (z x k q).1 _).trans (DFunLike.congr_fun (convex_measure_eq_lem_4656 ex m ⟨(ArtinGaloisStruct12 t cr).1, t.polynomial_rings_ne_zero_of_matrix_abs_lem.1⟩ l fl
      (q.map m' m (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 lc.1.2)).1 r).symm
  obtain rfl := ((matrix_linear_prop_lem_62 ex m l).pull m' m c lc.1 o.pad.2).matrix_linear_eq_of_mvpoly_poly_lem_8 m' ⟨o, 1, (mvpoly_poly_ideal_eq_zero_lem_18 m').not_dvd_one, fun x k q _ => core_arithmetic_eq_lem_8646 o (z x k q)⟩
  obtain ⟨-, matrixLinearDef_510, matrix_linear_eq_of_matrix_lem_1332, -, -, h_step_hyp_27024⟩ := e.norm_integral_eq_of_measurable_lem p _ _ _ Fact.out (polynomial_rings_eq_lem_3886 m)
  have mvpolyPolyAbsDef_78 := (h_step_hyp_27024 _ η _ ⟨core_arithmetic_eq_lem_60, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have c' : ∀ r, ψ (η r) = η (φ r) := DFunLike.congr_fun c
  rw [(sup_eq_left (a := η.range)).2 (Subring.closure_le.2 (Set.range_subset_iff.2 fun l => ⟨_, (c' (f l)).symm⟩))] at v1 v3
  choose s₀ hs using fun z => core_arithmetic_exists_of_inj_lem_4 mvpolyPolyAbsDef_78 v2 v1 (v3 z) (s1 ▸ (artin_galois_exists_lem_268.1.to_isIntegral z).map s)
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : B →+* a.R, η.comp s₀ = s := ⟨⟨⟨⟨s₀, mvpolyPolyAbsDef_78 (by simp [hs])⟩, fun _ _ => mvpolyPolyAbsDef_78 (by simp [hs])⟩, mvpolyPolyAbsDef_78 (by simp [hs]),
    fun _ _ => mvpolyPolyAbsDef_78 (by simp [hs])⟩, RingHom.ext hs⟩
  replace s1 : s₀.comp ι = .id _ := RingHom.ext fun r => mvpolyPolyAbsDef_78 (DFunLike.congr_fun s1 r)
  replace s2 : ∀ l, s₀ (g l) = s₀ (g i) * φ (f l) := fun l => mvpolyPolyAbsDef_78 ((s2 l).trans (by rw [map_mul, c']; rfl))
  have h' : a.ArtinGaloisNs2186 ((x.comp s₀).comp ι) y E := (congrArg x.comp s1).symm ▸ h
  obtain ⟨_, ⟨γ, g1, γ', g2, rfl⟩, -, q⟩ := core_arithmetic_iff_lem_932 artin_galois_exists_lem_268 h'
  replace q := q _ (inv_mem g2)
  rw [← mul_assoc, ← show submoduleDef_162 _ = _ * matrixMatrixDef_106 _ from core_arithmetic_eq_lem_18252 _ γ', inv_mul_cancel, coprime_exists_lem_22, one_mul] at q
  obtain ⟨s', j⟩ := matrix_linear_eq_of_matrix_lem_4 artin_galois_exists_lem_268 q
  obtain ⟨E', h₂⟩ := core_arithmetic_exists_lem_1380 (ψ := x.comp φ) (s := s' * x (s₀ (g i))) co m ((t.hh ⟨γ, g1, 1, one_mem _,
    ((congrArg (· * _) coprime_exists_lem_22).trans (one_mul _)).symm⟩).1.2.1.2 y (matrix_linear_eq_lem_3546 h).choose_spec.1) fun l => (j l).trans (by
      rw [RingHom.comp_apply, s2 l, map_mul, MulMemClass.coe_mul, mul_assoc]; rfl)
  refine ⟨γ, g1, matrixMatrixDef_222 s₀ φ x y E γ g1 s1 l (linear_recurrence_le_lem co artin_galois_exists_lem_268 q h₂).1 s2 h q, E, E', h, h₂, smul_right_injective _
    (pow_ne_zero ε' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)) ?_⟩
  refine (smul_comm _ _ _).trans ?_
  simp only [c1 _ _ _ _ _ _ q h' h₂, ← Matrix.smul_mul]
  refine congrArg (· * E) (Matrix.ext fun i j => ?_)
  have : p * ∑ k, s₀ (u k) * φ (w k i j) = p ^ ε' * MatrixLinearNs1182 a φ i j := mvpolyPolyAbsDef_78 (by simpa [Matrix.sum_apply, c'] using congrFun₂ witt_subspace_eq_lem_3180 i j)
  simpa [Matrix.sum_apply] using congrArg (e.v.V.subtype.comp x) this
theorem MatrixLinearStruct286 (core_arithmetic_eq_lem_13380 : IsSchemesCurvesMemPred24) (absMeasurableDef : zmodDef_386 D e.δ) (fl : CoreArithmeticNs3732 e.H e.μ (MatrixLinearNs1182 a φ)) (c : d.Coprime p) (u : ArtinGaloisNs3002 D D d α) (h : a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α e.c) E) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β', ArtinGaloisNs3002 D D d β' ∧ e.δ * matrixMatrixDef_106 γ.1 * α = β' * e.δ ∧ CoreArithmeticNs3762.ArtinGaloisNs1958 a a p φ (MatrixLinearNs1182 a φ) (e.δ * matrixMatrixDef_106 γ.1) x (mvpoly_poly_eq_lem_4 α e.c) := by
  obtain ⟨k, o⟩ := polynomial_rings_exists_lem_676 m c u h
  have o' : CoreArithmeticNs112 a x k := ⟨d, α, c, u, o⟩
  obtain ⟨α', β, a1, a2, a3, polynomial_rings_le_lem_1128, E₁, E', o₁, o₂, q⟩ := t.abelian_heights_le_lem_94 a m x d α k c u o
  obtain ⟨r1, r2⟩ := convex_measure_eq_lem_4656 (inj_eq_lem_154 t cr) m ⟨(ArtinGaloisStruct12 t cr).1, t.polynomial_rings_ne_zero_of_matrix_abs_lem.1⟩ l fl o'
  obtain ⟨γ, g, -, E₂, E₂', artinGaloisDef_346, h_eq_hyp_6526, q'⟩ := nat_deg_exists_lem t cr m l fl h
  obtain ⟨γ₂, g₂, -, rfl⟩ := ((a.fr _ _ _ (r1 ▸ o₂)).2.2 _ _).1 h_eq_hyp_6526
  rw [← r2, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 (o'.polynomial_rings_eq_lem_90 m).1), matrix_linear_eq_of_mvpoly_poly_lem_8 m o₁ artinGaloisDef_346, ← matrix_eq_lem_2290, Matrix.mul_assoc, ← matrix_eq_lem_2252] at q
  have tm : ∀ {α β}, zmodDef_386 D α → zmodDef_386 D β → zmodDef_386 D (α * β) := fun s s' z w => by rw [← mulVec_mulVec, s' z w, s z w]
  have := (core_arithmetic_eq_lem_13380 D C).2 _ _ _ _ _ _ _ (a.fr _ _ _ h_eq_hyp_6526).2.1 (complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g₂) polynomial_rings_le_lem_1128.1) (t.hh ⟨γ, g, 1, one_mem _,
    ((congrArg (· * _) coprime_exists_lem_22).trans (one_mul _)).symm⟩).1 (tm ((core_arithmetic_eq_lem_13380 D C).1 _ g₂) a3) (tm absMeasurableDef ((core_arithmetic_eq_lem_13380 D C).1 _ g))
    (smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0) (q.trans q'.symm))
  exact ⟨γ, g, submoduleDef_162 γ₂ * α', one_mul d ▸ complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g₂) a1, by rw [← this, mul_assoc, a2, mul_assoc], E₂, E₂', artinGaloisDef_346, h_eq_hyp_6526, q'⟩
theorem convex_measure_eq_lem_138 (ind : ComplexAnalyticStruct) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k') g,
    MatrixLinearNs1720 p R → Lie.MatrixLinearNs34 e.H.L g → g.map x ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ → g.map x' ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) :
    ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), IsNormLePred22 e ((MatrixLinearNs1182 a φ).map x) = (p : ℂ) • g := by
  have ex := inj_eq_lem_154 t cr
  obtain ⟨g, u, q⟩ := (matrix_linear_prop_lem_62 ex m l).1.wn
  have z : ∀ x : a.R →+* e.v.V, IsNormLePred22 e ((MatrixLinearNs1182 a φ).map x) = coeffDef_30 p e.H e.μ ℂ * g.map (e.v.V.subtype.comp x) := fun x =>
    (congrArg (Matrix.map · (e.v.V.subtype.comp x)) q).trans (Matrix.map_mul.trans (by rw [linear_recurrence_eq_lem_474]))
  obtain ⟨x', ⟨k, o⟩, -⟩ := den m 1 (mvpoly_poly_ideal_eq_zero_lem_18 m).not_dvd_one
  have := (e.norm_integral_eq_of_measurable_lem p _ _ _ Fact.out (polynomial_rings_eq_lem_3886 m)).2.1
  refine z x ▸ core_arithmetic_eq_zero_lem_372.2 (inc _ _ _ (e.v.V.subtype.comp x') _ g core_arithmetic_eq_lem_60 u.1 (core_arithmetic_eq_zero_lem_372.1 (z x' ▸ ?_)))
  obtain ⟨Y, w, s⟩ := o.coreArithmeticDef_584 ex m l
  have v := (matrix_linear_eq_lem_3778 m).core_arithmetic_dvd_lem_104 Fact.out (matrix_eq_lem_36 (e := e) e.pad) w.1 w
  have y := inc _ _ _ (IsLocalRing.residue _) e.v.V.subtype Y e.pad v.1.1 (by
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 ((congrArg _ (map_one (IsLocalRing.residue _).mapMatrix).symm).trans ((map_sub (RingHom.mapMatrix _) Y 1).symm.trans ?_))) (one_mem _)
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 fun n => polynomial_rings_exists_of_coeff_lem_6 (isUnit_of_dvd_unit (v.2 i j) n))
  have r := det_eq_of_matrix_lem_126 (o.polynomial_rings_eq_lem_90 m).1
  obtain ⟨d, α, c, u, o⟩ := o
  obtain ⟨-, β, -, -, -, polynomial_rings_le_lem_1128, E, E', o₁, o₂, q⟩ := t.abelian_heights_le_lem_94 a m x' d α k c u o
  obtain ⟨g₁, i₁, rfl⟩ := e.F.sum_eq_lem_2258 _ _ a m a m _ _ _ _ _ _ o₁ o₂
  obtain ⟨g₂, i₂, q₂⟩ := ind D _ _ e.H p 1 β _ E e.hH.2.1.symm e.hH.1 Fact.out e.K.hp.2 ((pow_one p).symm ▸ polynomial_rings_le_lem_1128.1) polynomial_rings_le_lem_1128.2.1
    (a.fr _ _ _ o₁).2.1
  rw [Matrix.mul_assoc, show E * coeff_deg_sum_mem_lem β = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  refine ⟨_, mul_mem y (mul_mem i₁ i₂), ?_⟩
  rw [← mul_smul_comm, matrix_linear_mem_lem_1272 o₁ q, ← mul_nonsing_inv_cancel_right k ((MatrixLinearNs1182 a φ).map x') r, s, mul_assoc Y, map_mul]
  rfl
omit m l
theorem convexMeasureDef_12 (core_arithmetic_eq_lem_13380 : IsSchemesCurvesMemPred24) (absMeasurableDef : zmodDef_386 D e.δ) (ind : ComplexAnalyticStruct) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k']
    (x : R →+* k) (x' : R →+* k') g, MatrixLinearNs1720 p R → Lie.MatrixLinearNs34 e.H.L g → g.map x ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ → g.map x' ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) :
    CoreArithmeticNs3762.CombinatoricsGraphStruct30 e.v C e.s e.H e.𝒜 MatrixLinearNs1182 e.c e.δ :=
  have ex := inj_eq_lem_154 t cr
  { core_arithmetic_eq_lem_3960 := fun _ _ m _ => core_arithmetic_eq_lem_3960 ex m
    iso := fun _ _ m _ m' _ m'' ι j s s' _ _ => prime_spectrum_ideal_norm_ideal_le_lem_2 ex m m' m'' ι j s s'
    nat := fun _ _ _ m _ m' _ _ _ _ w v o _ => polynomial_rings_eq_of_mvpoly_poly_lem_4 ex m m' w v o
    ord := fun _ m _ l f _ _ _ => nat_deg_exists_lem t cr m l (matrix_linear_eventually_of_ideal_prime_lem.1 f)
    can := fun _ _ m _ _ _ _ l o h => matrix_linear_eq_of_ideal_lem ex m l o (det_eq_lem_56 (e := e) ▸ h)
    sumDef_528 := fun _ _ m _ _ => sumDef_528 ex m
    hs := fun _ _ m φ _ _ _ _ l c u o => (polynomial_rings_exists_lem_676 m c u o).elim fun _ z => det_eq_lem_56 (e := e) ▸ (ArtinGaloisStruct12 t cr).2 _ _ m _ _ ⟨_, _, c, u, z⟩ φ l
    MatrixLinearStruct286 := fun _ m _ _ _ _ _ l f => MatrixLinearStruct286 t cr m l core_arithmetic_eq_lem_13380 absMeasurableDef (matrix_linear_eventually_of_ideal_prime_lem.1 f)
    inr := fun M a m φ x l => by
      obtain ⟨-, b, m', j, s⟩ := e.F.core_arithmetic_eq_of_matrix_lem_476 M a m
      obtain ⟨ψ, h⟩ := core_arithmetic_eq_lem_12882 j φ
      have l' := artin_galois_eq_lem_24 j l h
      change ∃ g ∈ _, IsNormLePred22 e ((MatrixLinearNs1182 a φ).map x) = _
      rw [(matrix_linear_prop_lem_62 ex m l).matrix_linear_eq_of_mvpoly_poly_lem_8 m ((matrix_linear_prop_lem_62 ex m' l').pull m m' (RingHom.ext fun f => (h f).symm) s l)]
      exact convex_measure_eq_lem_138 t cr m' l' (x := x.comp j.toRingHom) ind inc }

end PureShimura.MatrixLinearNs1010
