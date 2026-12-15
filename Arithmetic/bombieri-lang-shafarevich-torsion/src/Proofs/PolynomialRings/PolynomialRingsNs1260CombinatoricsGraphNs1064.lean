import Proofs.PolynomialRings.PolynomialRingsNs1260MvpolyPoly766
import Proofs.MatrixLinear.CoreArithmeticInjNsRingMatrixLinearEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260
open MatrixLinearNs2372.CurveReduction MvPolynomial Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36)

section CombinatoricsGraphNs1064
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def CombinatoricsGraphNs1064 (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def polynomialRingsDef_468 {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : CombinatoricsGraphNs1064 S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def polynomialRingsDef_784 {S : Set X} (p : S) : CombinatoricsGraphNs1064 S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (CombinatoricsGraphNs1064 S).subtype

def IsAbelianHeightsLePred24 (S : Set X) : ℂ →+* CombinatoricsGraphNs1064 S :=
  (Pi.constRingHom S ℂ).codRestrict (CombinatoricsGraphNs1064 S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem mvpoly_poly_mem_lem_46 {S : Set X} {a b : CombinatoricsGraphNs1064 S} (h : ∀ p, polynomialRingsDef_784 p a = polynomialRingsDef_784 p b) : a = b := Subtype.ext (funext h)

end CombinatoricsGraphNs1064

theorem polynomial_rings_prop_of_mvpoly_poly_lem_708 (hC : MatrixLinearNs1428.CardZmodStruct) (matrix_eq_zero_lem_168 : MatrixLinearNs1428.CoreArithmeticNs2978) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hc : AnalyticMvpolyPolyStruct h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ MatrixLinearNs1428.ArtinGaloisNs2080 g)
    (hS : IsConnected S) : IsDomain (CombinatoricsGraphNs1064 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (CombinatoricsGraphNs1064 S) := (polynomialRingsDef_784 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (CombinatoricsGraphNs1064 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, IsArtinGaloisLtPred82⟩ := a.2
    obtain ⟨G, hG, h_le_hyp_10430⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => mvpoly_poly_mem_lem_46 fun q => (h_le_hyp_10430 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (mvpoly_poly_mem_lem_46 fun p => (IsArtinGaloisLtPred82 p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := polynomial_rings_eq_lem_4406 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((mvpoly_poly_eq_lem_1986 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => IsAbsEqPred26 γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := complexAnalyticDef_36 γ) (f := fun w => (s w).1)
        (((matrix_eq_zero_lem_168 g).2.2 γ).1 _ (hs _ ((mvpoly_poly_eq_lem_1986 s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, IsAbsEqPred26 γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.schemes_curves_eq_lem_248 γ hγ _ ((mvpoly_poly_eq_lem_1986 s hs').2 w h1)
    have := congrArg (polynomialRingsDef_784 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (h_le_hyp_10430 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((IsArtinGaloisLtPred82 ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem cont_lt_lem_12 {g : ℕ} (b : Bool) (v : complexAnalyticDef_90 (g + g)) : AnalyticAt ℂ (complexAnalyticDef_116 b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [complexAnalyticDef_116, MatrixLinearNs1428.mvpolyPolySuppDef_10, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MatrixLinearNs1428.complexAnalyticDef_106 (g + g) => ℂ) _).analyticAt v

theorem polynomial_rings_eq_lem_2368 (hA : IsAnalyticEqPred) {g M m : ℕ} (l : ℕ) (c₀ : MatrixLinearNs1568 g M) (b : Bool) (a : ArtinGaloisFramesNs g) (q : TensorLiouvilleUltraNs (g + g) (Fin m))
    (h : sym (complexAnalyticDef_116 b q.1) ∈ absDef_314 g) (h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_116 b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : TensorLiouvilleUltraNs (g + g) (Fin m) => subsetEqualIndicator l c₀ (sym (complexAnalyticDef_116 b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : TensorLiouvilleUltraNs (g + g) (Fin m) => mvpolyPolyDef_720 (sym (complexAnalyticDef_116 b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : complexAnalyticDef_90 g => mvpolyPolyDef_720 (sym v) y) (f := fun q : TensorLiouvilleUltraNs (g + g) (Fin m) => complexAnalyticDef_116 b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := complexAnalyticDef_116 b) (cont_lt_lem_12 b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem polynomial_rings_iff_lem_436 {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = mvpolyPolyDef_574 f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, mvpolyPolyDef_574], fun h => funext fun o => by simp [mvpolyPolyDef_574, h]⟩

theorem polynomial_rings_eq_lem_6696 {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (coreArithmeticDef_2886 h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : coreArithmeticDef_2886 h k ^ (8 * h ^ 2) = 1 := by
    rw [coreArithmeticDef_2886, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem sum_eq_lem_856 {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : ArtinGaloisFramesNs g → ℂ} (S : WittSubspaceNs1120 h ζ u) (κ : ℂ) (a : ArtinGaloisFramesNs g) :
    ∃ s : (artinGaloisDef_1040 g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * coreArithmeticDef_62 (-a) (coreArithmeticDef_20 m)) / 2 ^ g *
      (u (h • coreArithmeticDef_20 m) / κ) ^ 3 * (u (-a + -a + h • coreArithmeticDef_20 m) / κ) := by
  obtain ⟨s, hs⟩ := S.core_arithmetic_prop_of_sum_lem_62
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [CoreArithmeticInjNs.matrix_linear_eq_lem_12598 S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * coreArithmeticDef_62 (-a) (coreArithmeticDef_20 m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem polynomial_rings_eq_lem_6584 (hC : MatrixLinearNs1428.CardZmodStruct) (matrix_eq_zero_lem_168 : MatrixLinearNs1428.CoreArithmeticNs2978) (hA : IsAnalyticEqPred) (hS : IsCoreArithmeticLtPred76) (hE : IsMatrixExistsPred210) : IsPolynomialRingsExistsPred454 := by
  intro g M m n h_step_hyp_62280 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ polynomial_rings_iff_lem_290 hl p₀ hp₀ hind
  classical
  haveI := polynomial_rings_prop_of_mvpoly_poly_lem_708 hC matrix_eq_zero_lem_168 polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290 polynomial_rings_iff_lem_290.hs polynomial_rings_iff_lem_290.conn
  have h_ne_zero_hyp_608 : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := h_step_hyp_62280
  let W : Fin (n + 1) → CombinatoricsGraphNs1064 𝒮 := fun i => polynomialRingsDef_468 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let core_arithmetic_eq_lem_13294 : MvPolynomial (Fin (n + 1)) ℚ →+* CombinatoricsGraphNs1064 𝒮 := eval₂Hom ((IsAbelianHeightsLePred24 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_step_hyp_29518 : ∀ p : 𝒮, (polynomialRingsDef_784 p).comp core_arithmetic_eq_lem_13294 = mvpolyPolyDef_766 fun i => p.1.1 (finSuccEquiv n i) := fun p => inj_eq_of_mvpoly_poly_lem fun i => by
    rw [polynomial_rings_eq_lem_1112, RingHom.comp_apply, eval₂Hom_X']; rfl
  have IsPolynomialRingsLtPred158 : ∀ i, core_arithmetic_eq_lem_13294.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((IsAbelianHeightsLePred24 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact core_arithmetic_eq_lem_13294.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → core_arithmetic_eq_lem_13294.IsIntegralElem (IsAbelianHeightsLePred24 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (core_arithmetic_eq_lem_13294.comp C) ((IsAbelianHeightsLePred24 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let matrixDerivDef_4 : Fin m → CombinatoricsGraphNs1064 𝒮 := fun i => polynomialRingsDef_468 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, core_arithmetic_eq_lem_13294.IsIntegralElem (matrixDerivDef_4 i) := fun i => by
    obtain ⟨q, hq, e⟩ := mvpoly_poly_iff_lem_10.1 (hξ i)
    refine ⟨q, hq, mvpoly_poly_mem_lem_46 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p p.2
    rw [Polynomial.hom_eval₂, h_step_hyp_29518, map_zero, ← funext (polynomial_rings_iff_lem_436.1 e1), show polynomialRingsDef_784 p (matrixDerivDef_4 i) = val φ (ξ i) from e2 i]
    exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (complexAnalyticDef_116 b p.2.1) ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_116 b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = artin_galois_eq_lem_56 M c₀ (sym (complexAnalyticDef_116 b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -, polynomial_rings_exists_lem_148⟩ := (polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (polynomial_rings_exists_lem_148 c).1⟩, ⟨a2, polynomial_rings_le_lem_1128, fun c => (polynomial_rings_exists_lem_148 c).2⟩]
  let U : Bool → ArtinGaloisFramesNs g → CombinatoricsGraphNs1064 𝒮 := fun b a => polynomialRingsDef_468 (fun p => subsetEqualIndicator l c₀ (sym (complexAnalyticDef_116 b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : TensorLiouvilleUltraNs (g + g) (Fin m) => subsetEqualIndicator l c₀ (sym (complexAnalyticDef_116 b q.1)) a)
      (polynomial_rings_eq_lem_2368 hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have combinatoricsGraphDef_120 : ∀ b a (p : 𝒮), polynomialRingsDef_784 p (U b a) = coreArithmeticDef_854 (2 * l) (sym (complexAnalyticDef_116 b p.1.2.1)) a / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_116 b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, core_arithmetic_eq_lem_13294.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) h_ne_zero_hyp_608 _ (hτ b p p.2).1).1
    have core_arithmetic_le_lem_2850 : ∀ μ : artinGaloisDef_1040 g → Fin 2, core_arithmetic_eq_lem_13294.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • coreArithmeticDef_20 μ)) := fun μ => by
      let c : MatrixLinearNs1568 g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • coreArithmeticDef_20 μ) = matrixDerivDef_4 (cond b (I.u' c) (I.u c)) := mvpoly_poly_mem_lem_46 fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [combinatoricsGraphDef_120, artin_galois_eq_lem_56, coreArithmeticDef_854]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => mvpolyPolyDef_720 _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, coreArithmeticDef_20, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine polynomial_rings_prop_of_sum_lem_42 (κ := artinGaloisDef_1040 g → Fin 2) core_arithmetic_eq_lem_13294 (U b)
      (CoreArithmeticInjNs.matrix_linear_finite_lem_12 _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => mvpoly_poly_mem_lem_46 fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [combinatoricsGraphDef_120, combinatoricsGraphDef_120, e, CoreArithmeticInjNs.core_arithmetic_eq_lem_23608 (sys p), CoreArithmeticInjNs.matrix_linear_eq_lem_5892, CoreArithmeticInjNs.matrix_linear_eq_lem_12598 (sys p) (b := 0) (coreArithmeticDef_62 ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((artinGaloisDef_1040 g → Fin 2) → Fin 2) → (artinGaloisDef_1040 g → Fin 2) → CombinatoricsGraphNs1064 𝒮 := fun s μ =>
        IsAbelianHeightsLePred24 𝒮 (coreArithmeticDef_2886 (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * coreArithmeticDef_62 (-a) (coreArithmeticDef_20 μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • coreArithmeticDef_20 μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • coreArithmeticDef_20 μ)) = 0 := mvpoly_poly_mem_lem_46 fun p => by
        obtain ⟨s, hs⟩ := sum_eq_lem_856 (sys p) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_116 b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, combinatoricsGraphDef_120]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (polynomial_rings_eq_lem_6696 h_ne_zero_hyp_608 _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (core_arithmetic_le_lem_2850 μ).mul _ ((core_arithmetic_le_lem_2850 μ).mul _ (core_arithmetic_le_lem_2850 μ))
  obtain ⟨h_le_hyp_8720, φ₀, e1, e2⟩ := polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p₀ hp₀
  have h_inj_hyp_40 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := polynomial_rings_exists_lem_518 hT φ₀ (by rw [funext (polynomial_rings_iff_lem_436.1 e1)]; exact h_inj_hyp_40)
  have h_step_hyp_26426 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (artin_galois_mem_lem_198 T i)).trans (polynomial_rings_iff_lem_436.1 e1 i)
  have h_eq_hyp_3244 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1058 hE hT.1 core_arithmetic_eq_lem_13294 (polynomialRingsDef_784 ⟨p₀, hp₀⟩) j (by
    rw [h_step_hyp_29518]; exact inj_eq_of_mvpoly_poly_lem fun i => by rw [polynomial_rings_eq_lem_1112, RingHom.comp_apply, polynomial_rings_eq_lem_1112, h_step_hyp_26426])
  choose Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun k => h1 _ (iC _ (polynomial_rings_eq_lem_6696 h_ne_zero_hyp_608 k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : GeneralPosition g L := ⟨Z, V false, V true, j, lin_indep_iff_of_mvpoly_poly_lem p₀.2, matrix_linear_iff_of_mvpoly_poly_lem_2 p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, IsPolynomialRingsPropPred40 G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (polynomialRingsDef_784 ⟨p, hp⟩)
    exact ⟨ψ, ⟨polynomial_rings_iff_lem_436.2 fun i => hψ _ (IsPolynomialRingsLtPred158 i) _ (h_step_hyp_26426 i), fun i => (hψ _ (iX i) _ (h_eq_hyp_3244 i)).symm,
      fun k => hψ _ (iC _ (polynomial_rings_eq_lem_6696 h_ne_zero_hyp_608 k)) _ (matrix_linear_ne_zero_lem_38 k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, matrix_linear_ne_zero_lem_38, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨polynomial_rings_iff_lem_436.2 h_step_hyp_26426, fun i => (h_eq_hyp_3244 i).symm, matrix_linear_ne_zero_lem_38, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_eq_hyp_3244]; exact h_le_hyp_8720
  · obtain ⟨ψ, ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := polynomial_rings_exists_lem_518 hT ψ (by rw [funext (polynomial_rings_iff_lem_436.1 u1), e]; exact h_inj_hyp_40)
    obtain ⟨s, hs⟩ := polynomial_rings_eq_lem_1838 hT j j' fun i => by rw [hj' _ (artin_galois_mem_lem_198 T i), polynomial_rings_iff_lem_436.1 u1 i, e, h_step_hyp_26426]
    have k : ∀ a ∈ mvpolyPolyDef_588 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (polynomial_rings_mem_lem_336 h)).trans (ha a h)),
      polynomial_rings_iff_lem_436.2 fun i => (k _ (artin_galois_mem_lem_198 T i)).trans (polynomial_rings_iff_lem_436.1 u1 i), fun i => (core_arithmetic_eq_lem_20322 i).trans (k _ (hξ i)).symm,
      fun i => (k _ (matrix_linear_mem_lem_1776 i)).trans (wittMvpolyPolyDef_84 i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260
