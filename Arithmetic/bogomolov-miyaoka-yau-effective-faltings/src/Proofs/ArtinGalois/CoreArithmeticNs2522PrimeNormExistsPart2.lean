import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432Part2
import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticEq

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix NumberField IntermediateField

def IsPrimeNormExistsPred2 (δ u : ArtinGaloisStruct462) (v : Set ArtinGaloisStruct462) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def IsPrimeNormEqPred (K : schemesCurvesDef_174) (δ z : ArtinGaloisStruct462) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p) (γ : primeDef_36 K),
  ‖ι δ‖ = 1 → IsPrimePropPred28 ι 1 γ.1 → γ.1 z = z

structure ArtinGaloisNs2698.AbsStruct18 {g k m : ℕ} (c : ArtinGaloisNs2698 g k m) (K : schemesCurvesDef_174) (δ : ArtinGaloisStruct462) :
    Prop where
  core_arithmetic_eq_of_log_prime_lem : ∀ a b : CoreArithmeticStruct10 (Fin g) 8, IsPrimeNormExistsPred2 δ (c.matrixMatrixDef_44 a) (c.matrixMatrixDef_44 '' {b' | ∃ t,
    coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    coreArithmeticDef_2590 l = (4 * artinGaloisDef_112 g k) • (coreArithmeticDef_2590 a + k • t) →
    ∀ i j, IsPrimeNormEqPred K δ (c.value i l / c.value j l)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

def IsPrimeNormPrimeIffPred {p g : ℕ} [Fact p.Prime] (ι : artinGaloisDef_782 →+* PadicAlgCl p) (y : CoreArithmeticStruct10 (Fin g) 8 →
    artinGaloisDef_782) : Prop :=
  ∀ a b : CoreArithmeticStruct10 (Fin g) 8, ∃ b' t, coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + 2 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

private theorem norm_exists_of_prime_lem_14 {p g : ℕ} [Fact p.Prime] {ι : artinGaloisDef_782 →+* PadicAlgCl p}
    {y : CoreArithmeticStruct10 (Fin g) 8 → artinGaloisDef_782} : IsPrimeNormPrimeIffPred ι y ↔
    ∀ b : CoreArithmeticStruct10 (Fin g) 8, ∃ b',
      (∃ l, 4 • (matrixDef_680 b' - matrixDef_680 b) = wittSubspaceDef_170 l) ∧ y b' ≠ 0 ∧ ∀ a,
      ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have sum_ne_zero_of_abs_lem (b b' : CoreArithmeticStruct10 (Fin g) 8) (t) :
    coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + 2 • t ↔
    4 • (matrixDef_680 b' - matrixDef_680 b) = wittSubspaceDef_170 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (sum_ne_zero_of_abs_lem b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (sum_ne_zero_of_abs_lem b c t).2 q, z, le a⟩

theorem SchemesCurvesNs684.core_arithmetic_iff_lem_70 {K : artinGaloisDef_1604} [NumberField K] {A : SchemesCurvesStruct128 K}
    {e : artinGaloisDef_782 →+* ℂ} {g k : ℕ}
    (F : SchemesCurvesNs684 A e g) {Ω} {y : CoreArithmeticStruct10 (Fin g) 8 →
      artinGaloisDef_782} (k₀ : k ≠ 0) (cover : CombinatoricsGraphNs90 F.exp.ker Ω k)
    (rep : PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 Ω)) {w : primeSpectrumDef_50 K} (odd : ¬ IsIdealMemPred10 w 2) :
    IsSchemesCurvesPropPred20 A w ↔ ∀ E : IsWittSubspaceExistsPred246 w, IsPrimeNormPrimeIffPred E.e y ∧ ∀ s : primeDef_36 K,
      IsPrimePropPred28 E.e 1 s.1 →
      ∀ P : SchemesCurvesStruct194 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, inf_place_fld_8, hy⟩ := rep
  simp only [norm_exists_of_prime_lem_14]
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  let j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 (AbelianHeightsNs338.matrixDef_248 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ matrixDef_640 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_of_matrix_lem (A := AbelianHeightsNs338.matrixDef_248 A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact schemes_curves_iff_lem_120.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (AbelianHeightsNs338.schemes_curves_eq_of_matrix_lem_12 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := schemes_curves_iff_lem_120.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (AbelianHeightsNs338.schemes_curves_eq_of_matrix_lem_12 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, N₀, hj⟩ hε
  have point (c : CoreArithmeticStruct10 (Fin g) 8) :
    wittSubspaceDef_998 (wittSubspaceDef_624 c) = matrixDef_680 c := by
      ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624]
  have value (c) : κ * e (y c) = X.c * e (X.θ (wittSubspaceDef_624 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.finrankDef_12.mvpolyPolyDef_720 (wittSubspaceDef_624 c) :)
  have c₀ : X.c ≠ 0 := (combinatorics_graph_ne_zero_lem_124 X.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have sum_ne_zero_of_abs_lem (c c' : CoreArithmeticStruct10 (Fin g) 8) :
    4 • (wittSubspaceDef_624 c' - wittSubspaceDef_624 c) ∈ submoduleMatrixPrimeDef _ ↔ ∃ l,
    4 • (matrixDef_680 c' - matrixDef_680 c) = wittSubspaceDef_170 l := by
    rw [complex_analytic_iff_lem_10,
      show wittSubspaceDef_998 (4 • (wittSubspaceDef_624 c' - wittSubspaceDef_624 c)) = 4 • (matrixDef_680
      c' - matrixDef_680 c) by
        ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624]]
  have val_iff_lem_160 (E : IsWittSubspaceExistsPred246 w) (m : ℕ) : IsIdealMemPred10 w m ↔ E.p ∣ m :=
    (SchemesCurvesPointsNs4.artin_galois_iff_lem_444 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : IsWittSubspaceExistsPred246 w) :=
    core_arithmetic_eq_lem_15776 (ι := E.e) b (fun q => odd ((val_iff_lem_160 E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c =>
    ((h E).1 c).imp fun c' q =>
    ⟨(sum_ne_zero_of_abs_lem c c').2 q.1, norm_ne_zero_of_prime_lem_16 _ inf_place_fld_8 value q.2⟩⟩ γ f m R fun d => o ((val_iff_lem_160 E m).2 d)⟩
  obtain ⟨four, wittSubspaceDef_676⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((val_iff_lem_160 E m).1 d)
  exact ⟨fun c => (wittSubspaceDef_676 c).imp fun c' q =>
    ⟨(sum_ne_zero_of_abs_lem c c').1 q.1, norm_ne_zero_of_prime_lem_16 E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g k m n : ℕ} {K : schemesCurvesDef_174}

def ArtinGaloisNs2698.ConvexMeasureFixedNs (c : ArtinGaloisNs2698 g k m) (γ : RingAut ArtinGaloisStruct462) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, coreArithmeticDef_2590 l = (4 * artinGaloisDef_112 g k) • (coreArithmeticDef_2590 a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.core_arithmetic_exists_of_discr_finrank_lem [NumberField K] {c : ArtinGaloisNs2698 g k m} (v : c.CoreArithmeticModelNs K n) :
    ∃ A : SchemesCurvesStruct128 K, schemesCurvesDef_674 A = g ∧ c.ArtinGaloisNs138 A ∧ ∀ w, ¬ IsIdealMemPred10 w 2 →
      (IsSchemesCurvesPropPred20 A w ↔
      ∀ E : IsWittSubspaceExistsPred246 w, IsPrimeNormPrimeIffPred E.e c.matrixMatrixDef_44 ∧ ∀ s : primeDef_36 K, IsPrimePropPred28 E.e 1 s.1 →
        c.ConvexMeasureFixedNs s.1) := by
  obtain ⟨e, Ω, κ, h_step_hyp_61992, inf_place_fld_8, table⟩ := v.core_arithmetic_prop_of_inj_lem_36
  have k₀ := v.ne_zero
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k)
    (coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k))) = 0 :=
    (congrArg _ core_arithmetic_eq_zero_lem_726).trans (smul_zero _)
  have hy (b) : CoreArithmeticNs2522.matrixMatrixDef_44 8 Ω b = κ * e (c.matrixMatrixDef_44 b) := by
    obtain ⟨b', q⟩ := abelian_heights_eq_lem_2820 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, witt_subspace_eq_lem_3402 h_step_hyp_61992, complex_analytic_prop_lem_48, complex_analytic_eq_zero_lem_40,
      zero_add, core_arithmetic_eq_lem_22874 b', q,
      show wittSubspaceDef_170 ((2 * k) • coreArithmeticDef_2590 b) = (2 * k) • wittSubspaceDef_170
        (coreArithmeticDef_2590 b) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _, CoreArithmeticNs2522.matrixMatrixDef_44,
        core_arithmetic_eq_lem_22874]
    simp only [Complex.ofReal_zero, mul_zero, matrix_linear_ne_zero_lem_794, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := matrixLinearDef_746 h_step_hyp_61992 k₀ (L := c.submodule_eq_lem_8) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.matrix_linear_prop_of_submodule_abs_lem_6 inf_place_fld_8 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show CoreArithmeticNs2522.matrixMatrixDef_44 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ inf_place_fld_8]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.matrix_linear_eq_zero_of_matrix_sum_lem.trans (by
      simp only [c.matrix_linear_iff_lem_524 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have cone := @h.sum_prod_iff_of_submodule_lem _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  have h_eq_hyp_652 (l) {a} (q : 16 • a = core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (coreArithmeticDef_2590 l)) :
    PolynomialRingsRepresentsNs e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have core_arithmetic_eq_zero_lem_680 : PolynomialRingsRepresentsNs e c.origin (f 0) := by
    simpa only [origin, map_zero] using h_eq_hyp_652 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : schemesCurvesDef_498 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, polynomial_rings_eq_lem_2166, coord, galois_mem_lem_4⟩ := core_arithmetic_iff_lem_906 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨core_arithmetic_eq_zero_lem_680.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.nat_deg_ne_zero_of_coeff_lem.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.nat_deg_ne_zero_of_coeff_lem.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (i := algebraMap K ArtinGaloisStruct462) e rfl) :=
    inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
  have rep (Q : SchemesCurvesStruct194 A) : ∃ a, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl Q = F.exp (T (P a)) :=
    ((F.val_fld_6328.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have abelian_heights_le_lem_242 (l x) (hl : coreArithmeticDef_2590 l = (4 * artinGaloisDef_112 g k) • x) : ∃ R : SchemesCurvesStruct194 A,
      SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g x))) ∧
        ∀ γ : primeDef_36 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (artinGaloisDef_112 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := h_eq_hyp_652 l (a := (4 : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g x) (by
      rw [core_arithmetic_eq_lem_118, hl, show wittSubspaceDef_170 (_ • x) = _ • IsMatrixLinearNeZeroPred10 g x from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (polynomial_rings_eq_lem_2166 _ _ y).imp fun R hR => ⟨hR, fun γ => galois_mem_lem_4 R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 core_arithmetic_eq_zero_lem_680, fun y => ?_⟩, fun w odd =>
    (F.core_arithmetic_iff_lem_70 k₀ ⟨h_step_hyp_61992, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ,
      inf_place_fld_8, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun artin_galois_mem_lem_604 Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have forms (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (forms y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (forms y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : PolynomialRingsRepresentsNs e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (polynomial_rings_eq_lem_2166 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact abelian_heights_iff_of_matrix_lem.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := abelian_heights_iff_of_matrix_lem.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := abelian_heights_le_lem_242 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : MatrixStruct42 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.submodule_eq_lem_8, ∃ R : SchemesCurvesStruct194 A,
        SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ :=
          core_arithmetic_exists_lem_252 (m := 4 * k) (coreArithmeticDef_2590 a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) (4 * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ :=
          abelian_heights_eq_lem_2820 (s := 4 * artinGaloisDef_112 g k) (t := 16 * k * artinGaloisDef_112 g k) (by
            positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := abelian_heights_le_lem_242 l _ hl
        refine ⟨R, ?_, (iff γ).2 (artin_galois_mem_lem_604 l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • IsMatrixLinearNeZeroPred10 g u = k • IsMatrixLinearNeZeroPred10 g u by module,
            (ker _).2 ((mem (k • IsMatrixLinearNeZeroPred10 g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem Isomorphic.matrix_linear_eq_lem_12950 {A B : SchemesCurvesStruct128 K} (i : Isomorphic A B) {w : primeSpectrumDef_50 K}
    (h : IsSchemesCurvesPropPred20 B w) : IsSchemesCurvesPropPred20 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg SchemesCurvesGaloisNs2.schemesCurvesDef_356 (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change schemesCurvesDef_374 _ (schemes_curves_eq_lem_46 γ) ≫ (φ P).schemesCurvesDef_356 = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.core_arithmetic_iff_lem_70 [NumberField K] {c : ArtinGaloisNs2698 g k m} (v : c.CoreArithmeticModelNs K n)
    {A : SchemesCurvesStruct128 K}
    (d : c.ArtinGaloisNs138 A) (w : primeSpectrumDef_50 K) (h : ¬ IsIdealMemPred10 w 2) : IsSchemesCurvesPropPred20 A w ↔
      ∀ E : IsWittSubspaceExistsPred246 w, IsPrimeNormPrimeIffPred E.e c.matrixMatrixDef_44 ∧ ∀ s : primeDef_36 K, IsPrimePropPred28 E.e 1 s.1 →
        c.ConvexMeasureFixedNs s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.core_arithmetic_exists_of_discr_finrank_lem
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(schemes_curves_prop_lem_506 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).matrix_linear_eq_lem_12950,
    (schemes_curves_prop_lem_506 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).matrix_linear_eq_lem_12950⟩ (good w h)

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open NumberField IntermediateField

section
variable {K : schemesCurvesDef_174} [NumberField K] {g k m n : ℕ} {c : ArtinGaloisNs2698 g k m}
    {A : SchemesCurvesStruct128 K}

omit [NumberField K] in
theorem ideal_norm_iff_lem {w : primeSpectrumDef_50 K} (E : IsWittSubspaceExistsPred246 w) (x : 𝓞 K) :
    ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge,
    le_antisymm (Place.prime_spectrum_norm_le_lem_2 (E.e.comp (algebraMap K ArtinGaloisStruct462)) x)⟩

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.core_arithmetic_iff_lem_972 (v : c.CoreArithmeticModelNs K n) (d : c.ArtinGaloisNs138 A) (x : 𝓞 K) :
    c.AbsStruct18 K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w),
      ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → IsSchemesCurvesPropPred20 A w := by
  have odd {w : primeSpectrumDef_50 K} (E : IsWittSubspaceExistsPred246 w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) :
    ¬ IsIdealMemPred10 w 2 := fun o =>
    (ideal_norm_iff_lem E _).1 h (w.asIdeal.mul_mem_right x (by simpa [IsIdealMemPred10] using o))
  refine ⟨fun h w E u => (v.core_arithmetic_iff_lem_70 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (ideal_norm_iff_lem E' _).2 ((ideal_norm_iff_lem E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.core_arithmetic_eq_of_log_prime_lem a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : IsWittSubspaceExistsPred246 (Place.primeSpectrumIdealDef_10 (ι.comp (algebraMap K ArtinGaloisStruct462))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (v.core_arithmetic_iff_lem_70 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

end CoreArithmeticNs2522

end
