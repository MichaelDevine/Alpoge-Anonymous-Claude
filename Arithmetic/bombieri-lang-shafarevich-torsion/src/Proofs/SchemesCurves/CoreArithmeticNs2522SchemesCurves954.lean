import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs422
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart24
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEqPart2

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K CategoryTheory AlgebraicGeometry Matrix

variable {K : AlgClosureLoc10} {A A' : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type}

private theorem WittSubspaceNs1084.schemes_curves_prop_lem_954 (c : WittSubspaceNs1084 A.X ι) {σ U} {t : Fin g → _} {u : _ →+ ArtinGaloisNs1088 A σ}
    (x : SchemesCurvesStruct78 (U := U) t u) {y : (Fin g → ℂ) → ι → ℂ} (hy : Continuous y) (y₀ : ∀ z, y z ≠ 0) {D} (hD : Dense D)
    (h : ∀ z ∈ D, c.SchemesCurvesNs414 (u z).artinGaloisDef_16 (y z)) (z : Fin g → ℂ) : c.SchemesCurvesNs414 (u z).artinGaloisDef_16 (y z) := by
  let c' : PolynomialRingsNs410.SchemesCurvesNs6 A.X ι :=
    { U := c.domain, t := c.ratio, mvpolyPolyIdealDef_66 := c.affine, cover := c.cover, one := c.ratio_self, inf := c.inf_eq,
      mul := c.ratio_mul, gen := c.generate }
  obtain ⟨-, j, hj, -⟩ := c'.schemes_curves_exists_lem_120 (u z).artinGaloisDef_16
  have key (i) : y z i = y z j * ev (u z).artinGaloisDef_16 (c.domain j) (c.ratio j i) := by
    obtain ⟨o, d⟩ := x.artin_galois_prop_lem_1672 (c.domain j) (c.ratio j i)
    refine Set.EqOn.of_subset_closure (f := fun w => y w i)
      (g := fun w => y w j * ev (u w).artinGaloisDef_16 (c.domain j) (c.ratio j i)) (fun w hw => ?_) (by fun_prop)
      (((continuous_apply j).comp hy).continuousOn.mul d.continuousOn) Set.inter_subset_left
      (hD.open_subset_closure_inter o) hj
    obtain ⟨k₁, k₂⟩ := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 c' (h w hw.2) j
    exact k₂ (k₁.1 hw.1) i
  exact ⟨j, hj, Ne.isUnit fun n => y₀ z (funext fun i => by rw [key, n, zero_mul, Pi.zero_apply]), key⟩

private theorem SchemesCurvesNs684.schemes_curves_eq_lem_6 (F : SchemesCurvesNs684 A e g) :
    DenseRange fun q : ConvexMeasureNs60 g → ℚ => F.period *ᵥ fun i => (q i : ℂ) :=
  F.val_fld_1082.2.2.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)

variable [NumberField K]

open private SchemesCurvesNs684.matrix_eq_lem_1502 MatrixLinearNs2484.schemes_curves_eq_of_matrix_lem SchemesCurvesNs684.schemes_curves_eq_lem_80
  from Proofs.SchemesCurves.CoreArithmeticNs2522MatrixEq1502 in
private theorem SchemesCurvesNs684.schemes_curves_eq_lem_1428 (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : CoreArithmeticNs92 K) (P : CoreArithmeticNs1034 A) (P' : CoreArithmeticNs1034 A') z w, IsOfFinAddOrder P → ArtinGaloisNs1088.map A e rfl P = F.exp z →
      ArtinGaloisNs1088.map A' e rfl P' = F'.exp (T z) → ArtinGaloisNs1088.map A e rfl (s • P) = F.exp w → ArtinGaloisNs1088.map A' e rfl (s • P') = F'.exp (T w)) :
    ∃ f : A.X ≅ A'.X, ∀ q : ConvexMeasureNs60 g → ℚ, (F.exp (F.period *ᵥ fun i => (q i : ℂ))).artinGaloisDef_16 ≫ f.hom.left =
      (F'.exp (T (F.period *ᵥ fun i => (q i : ℂ)))).artinGaloisDef_16 := by
  obtain ⟨a, ha⟩ := SchemesCurvesNs684.matrix_eq_lem_1502 F F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := SchemesCurvesNs684.matrix_eq_lem_1502 F' F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (MatrixLinearNs2484.schemes_curves_eq_of_matrix_lem F.val_fld_1082 ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.core_arithmetic_exists_lem_774 F' linear
  have value : ∀ q, ArtinGaloisNs1088.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (ArtinGaloisNs1088.map A' e rfl : CoreArithmeticNs1034 A' →+ _) := SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A') e rfl
  obtain ⟨f, ψ, hf, hψ⟩ := (core_arithmetic_eq_lem_21912 K A A' e g F F' a linear).2 unit fun s =>
    (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.prop_fld_370 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (SchemesCurvesNs684.schemes_curves_eq_lem_80 F N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  refine ⟨f, fun q => ?_⟩
  rw [← value, ← F.map_torsion, hφ, ← hψ]
  exact (Category.assoc _ _ _).trans
    (congrArg (specMap e ≫ ·) (congrArg CommaMorphism.left (hf (F.torsion q))).symm)

open private WittSubspaceNs1084.tensorLiouvilleDef_10 WittSubspaceNs1084.schemes_curves_iff_lem_212 from Proofs.SchemesCurves.CoreArithmeticNs2522MatrixEq1502 in
private theorem SchemesCurvesNs684.AbelianHeightsNs8.schemes_curves_eq_lem_1968 [Fintype ι] {F : SchemesCurvesNs684 A e g} {X : CombinatoricsGraphNs30 g k _ _}
    (cover : F.AbelianHeightsNs8 X) {ψ : ι → V (Fin g) → ℂ} (s : X.SchemesCurvesNs554 ψ)
    (core_arithmetic_prop_lem_1492 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ c : WittSubspaceNs1084 A.X ι, ∀ a, c.SchemesCurvesNs414 (X.map a).artinGaloisDef_16 fun i => ψ i (16 • a) := by
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have tor := h.tor (e := e) core_arithmetic_prop_lem_1492
  obtain ⟨B, c, u, hu⟩ := tor.witt_subspace_exists_lem_108 K fun σ hσ =>
    h.schemes_curves_exists_lem_314 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩
  obtain ⟨N, N₀, hN⟩ := cover.1
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have val (z) : F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (L.symm z) := (hT _).trans (congrArg u (by simp))
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (convex_measure_exists_lem_240 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (val _).trans (congrArg u (L.symm_apply_apply _))⟩
  obtain ⟨φ, hφ⟩ := F.schemes_curves_eq_lem_1428 F' (L.symm.trans T.symm.toLinearEquiv) (fun z => by
    obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _) fun γ Q Q' z w fin hQ hQ' hw => by
      obtain ⟨a, ha, ha'⟩ := rep z
      obtain ⟨b, hb, hb'⟩ := rep w
      obtain ⟨σ, hσ⟩ := SchemesCurvesNs286.T.prime_spectrum_ideal_prop_lem e γ.1
      obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
      rw [hb']
      refine (hu.galois_mem_lem_4 (g := γ) hσ (hQ'.trans ha') _).2 (h.artin_galois_eq_lem_36 s
        (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
        (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) ?_)
      rw [← ha, ← hb, ← hQ, ← hw]
      exact cover.abelian_heights_eq_lem_2238 hσ Q
  let c' : WittSubspaceNs1084 B.X ι := ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul, c.gen⟩
  have all := (WittSubspaceNs1084.tensorLiouvilleDef_10 c' φ).schemes_curves_prop_lem_954 F.val_fld_6328 (y := fun z => f (L.symm z))
    (h.embeds.differentiable.continuous.comp L.symm.toLinearMap.continuous_of_finiteDimensional)
    (fun z => h.embeds.ne_zero _) F.schemes_curves_eq_lem_6 (by
      rintro _ ⟨q, rfl⟩
      rw [WittSubspaceNs1084.schemes_curves_iff_lem_212, hφ, val]
      exact hu.co _)
  refine ⟨WittSubspaceNs1084.tensorLiouvilleDef_10 c' φ, fun a => ?_⟩
  obtain ⟨d, d₀, hd⟩ := h.value a
  have := all (L (convex_measure_exists_lem_240 X.Ω a))
  rw [L.symm_apply_apply, hd, WittSubspaceNs1084.schemes_curves_iff_lem_212] at this
  rw [hN, WittSubspaceNs1084.schemes_curves_iff_lem_212]
  exact (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul c this).2 ⟨(Units.mk0 d d₀)⁻¹, (inv_smul_smul₀ d₀ _).symm⟩

theorem schemes_curves_ne_zero_lem_156 : IsAbelianHeightsExistsPred62 := by
  rintro K _ A e g F χ E k _ hχ hE k₀ inv N₀ ⟨n, rfl⟩
  have n₀ : n ≠ 0 := right_ne_zero_of_mul N₀
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨X, ⟨L, L₀, hL⟩, act⟩ := F.core_arithmetic_prop_lem_2340 hχ hE k₀ inv
  obtain ⟨Y, h_step_hyp_61992, hact, hY⟩ := X.artin_galois_eq_lem_7086 n₀
  have cover : F.AbelianHeightsNs8 Y := ⟨⟨((n : ℝ)⁻¹ : ℝ) • L, by rw [det_smul_of_tower]; simp [L₀, n₀], fun a => by
    rw [hY, hL, h_step_hyp_61992, matrix_linear_eq_lem_5394, mulVec_smul, smul_mulVec]
    rfl⟩, hact ▸ act⟩
  have M₀ : 16 * (k * n) * (k * n) ≠ 0 := by positivity
  obtain ⟨B, κ, ω, inf_place_fld_8, split, low⟩ := cover.artin_galois_exists_lem_452 M₀ (dvd_mul_right _ _)
  obtain ⟨m, -, ψ, s, hψ⟩ := CombinatoricsGraphNs30.matrix_linear_prop_lem_998 M₀ dvd_rfl split inf_place_fld_8 (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨c, hc⟩ := cover.schemes_curves_eq_lem_1968 s fun i => (hψ i).core_arithmetic_prop_lem_1492
  obtain ⟨ker, exp⟩ := X.artin_galois_eq_zero_lem_510 (u := fun z => F.exp (L *ᵥ z)) hL
  have up (x : V (Fin g)) : Y.map (n • x) = F.exp (L *ᵥ convex_measure_exists_lem_240 X.Ω x) := by
    rw [hY, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ r₀, hL]
  have level (x : V (Fin g)) : 16 • n • x = ((16 * n : ℕ) : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul, mul_smul]
  refine ⟨m, ⟨⟨F.artin_galois_eq_lem_7100, F.parameter, F.exp, X.Ω, L, c, fun l x => ψ l (((16 * n : ℕ) : ℝ) • x), F.dim_eq, F.val_fld_6328,
    X.absDef_314, L₀, k₀, ker, exp, fun l => ?_, fun l x hx => funext fun y => ?_, fun b => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨f, hf, val⟩ := (s.isTheta l).1
    refine ⟨fun z => f (((16 * n : ℕ) : ℂ) • z), by fun_prop, fun x => ?_⟩
    simp only [val, h_step_hyp_61992, Prod.smul_fst, matrix_linear_eq_lem_558, matrix_linear_eq_lem_5394, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_natCast]
    congr 2
    push_cast
    ring
  · have := congrFun ((s.isTheta l).2 _ ((up x).trans hx)) (((16 * n : ℕ) : ℝ) • y)
    rw [← this, level, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, smul_add, matrix_linear_eq_lem_10952, matrix_linear_eq_lem_4620]
    congr 2
    push_cast
    ring
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := s.core_arithmetic_exists_lem_702 (t := IsConvexMeasureExistsPred2 b) fun y hy => by
      obtain ⟨l, hl⟩ := X.integral _ ((hY y).symm.trans hy)
      rw [(inv_smul_eq_iff₀ r₀).1 hl, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, smul_smul, matrix_linear_eq_lem_10952, matrix_linear_eq_lem_4620, matrix_linear_eq_lem_9828]
      generalize (PolynomialRingsNs1402.up b).1 ⬝ᵥ l.2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ l.1 = z
      exact ⟨z, by push_cast; field_simp⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, funext fun x => ?_⟩
    rw [witt_subspace_ne_zero_lem_248 X.absDef_314, ← h_step_hyp_61992, core_arithmetic_eq_lem_15176, Finset.sum_apply]
    rfl
  · have := hc (n • x)
    rwa [up, level] at this

end CoreArithmeticNs2522
