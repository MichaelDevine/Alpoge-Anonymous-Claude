import Proofs.ArtinGalois.PolynomialRingsNs1678ArtinGaloisMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEqPart3
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.L PureShimura.CoreArithmeticNs1968.Q Filter Topology
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Lie (MatrixLinearNs34)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {q c : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {Z a z : IsPolynomialRingsEqPred490 s.s.N ℂ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l}
  {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ} {N M : ℕ} {θ : CoreArithmeticNs1920 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N} {ξ : g.R →+* ℂ}
open W (CombinatoricsGraphNs186)
open MatrixLinearNs1352 (card_eq_lem_560 core_arithmetic_eq_lem_16788 matrix_linear_eq_lem_13628 matrix_linear_eq_lem_3742)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
end
theorem artin_galois_le_lem_3590 (c₁ c₂ c₃ : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 c₁).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 c₂).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 c₃))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => artin_galois_le_lem_252 h (matrix_linear_mem_lem_62 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (core_arithmetic_eq_lem_14088 h (u.trans_eq (pow_one X).symm) (core_arithmetic_eq_lem_14088 h (core_arithmetic_eq_lem_14088 h (v.trans_eq (pow_one X).symm) w) (matrix_linear_mem_lem_62 (by positivity)
      (core_arithmetic_eq_lem_14088 h (core_arithmetic_eq_lem_14088 h (v.trans_eq (pow_one X).symm) (core_arithmetic_eq_lem_14088 h (core_arithmetic_eq_lem_14088 h (matrix_linear_mem_lem_62 n.cast_nonneg w) (matrix_linear_mem_lem_62 n.cast_nonneg w)) (matrix_linear_mem_lem_62 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem artin_galois_eq_lem_738 {S : WittSubspaceNs1120} (ExpStruct28 : PolynomialRingsNs606.IsMvpolyPolyCoeffLePred12 S) (zmodZmodDef_192 : PolynomialRingsNs606.IsPolynomialRingsExistsPred404) (matrixLinearDef_580 : IsPolynomialRingsEventuallyPred30) (matrixLinearDef_166 : IsMvpolyPolyCoeffNeZeroPred2) (fl : IsInjCoeffExistsPred) (core_arithmetic_eq_lem_13294 : IsArtinGaloisLePred34) (cr : CoreArithmeticNs3740.ArtinGaloisNs72 D)
    (g : CoreArithmeticNs3762.MatrixDetStruct4 (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 s).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 c₁))))) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c₂ : ℕ) => ∀ ξ y (E : MatrixLinearNs718 s D) k η U t Λ
    (q c : CoreArithmeticNs1920 s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.ArtinGaloisNs2186 ξ y E → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → IsPolynomialRingsEqPred386 s U t y Λ (q * E) → D.SchemesCurvesNs30 U B → MatrixLinearNs34 s.H.L q → CoreArithmeticNs3732 s.H s.μ q →
    ArtinGaloisNs3002 D D n θ → mvpoly_poly_eq_lem_4 θ y = y → E * coeff_deg_sum_mem_lem θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin (matrixDef_2 s Λ)) ℂ), AbelianHeightsNs112 s.H s.μ ⊤ W ∧ AbelianHeightsNs112 s.H s.μ ⊤ W' ∧ AbelianHeightsNs112 s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ CoreArithmeticNs3732 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 (X ^ c₂) ((W i).coeff ν) ∧ ArtinGaloisNs2100 (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, ExpStruct28⟩ := ExpStruct28 D cr
  obtain ⟨c₂, zmodZmodDef_192⟩ := zmodZmodDef_192 D cr
  obtain ⟨c₄, c0, nu⟩ := artin_galois_le_lem_3590 c₁ c₂ c₃
  choose ce h_eq_hyp_5898 matrixLinearDef_166 using fun d => (matrixLinearDef_166 d 3).ex
  choose val_lt_lem_128 h_eq_hyp_5898 core_arithmetic_eq_lem_13294 using fun d => (core_arithmetic_eq_lem_13294 D _ s K N g d 3 fd).ex
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * val_lt_lem_128 d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 hk f e x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 hk f e
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := matrixLinearDef_580 D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := artin_galois_ne_zero_lem_332 on
  have val_fld_3528 := ho.1
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have PolynomialRingsNs1210 : 2 ≤ X := by linarith
  have PolynomialRingsNs1846 : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n PolynomialRingsNs1210 (add_nonneg linear_recurrence_eq_lem_476 val_fld_3528) x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916
  have p := hk.1
  have ExpStruct28 := ExpStruct28 y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← complexAnalyticDef_38] at ExpStruct28
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 ((X ^ c₄) ^ (ce (matrixDef_2 s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (matrixDef_2 s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854⟩ := ExpStruct28 (fun i => .X (J (finSuccEquiv _ i))) hi ho (abelian_heights_eq_lem_404 A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (core_arithmetic_eq_lem_13728 hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := complex_analytic_iff_lem_66.1 hk; ⟨A, B, a, b⟩⟩ (zmodZmodDef_192 y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := MatrixLinearNs1854 _ (abelianHeightsDef_260 ⟨_, complex_analytic_eq_lem_994 l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, LinearRecurrenceNs106 (d := matrixDef_2 s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine card_eq_lem_560 (matrixLinearDef_166 _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (PolynomialRingsNs1210.trans PolynomialRingsNs1846) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans PolynomialRingsNs244).trans nu)
      (fun μ => ?_) (fun i => card_eq_lem_560 ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact PureShimura.W.MatrixLinearNs852.mono (BinaryPolynomial μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (matrixDef_2 s Λ) + 1)) ^ val_lt_lem_128 (matrixDef_2 s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * val_lt_lem_128 d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * val_lt_lem_128 d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have core_arithmetic_eq_lem_13294 := fun ψ W => core_arithmetic_eq_lem_13294 (matrixDef_2 s Λ) _ ξ ψ W ((PolynomialRingsNs1210.trans PolynomialRingsNs1846).trans (le_self_pow₀ (by linarith) (ce (matrixDef_2 s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨card_eq_lem_560 (core_arithmetic_eq_lem_13294 _ _ m (fun j => key (.inl j)) i ν d) b,
    card_eq_lem_560 (core_arithmetic_eq_lem_13294 _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem artin_galois_eq_lem_862 (ch : PureShimura.N.PolynomialRingsMapsNs) : IsArtinGaloisEqPred1290 := by
  intro S ExpStruct28 zmodZmodDef_192 ta _ matrixLinearDef_580 subsetLogPrice gt matrixLinearDef_166 fl core_arithmetic_eq_lem_13294 li D G _ cr
  have convexMeasureDef_662 := G.tac_step_26.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ h_eq_hyp_5898 co using fun g => (artin_galois_eq_lem_738 (s := G.toPolynomialRingsNs1658) ExpStruct28 zmodZmodDef_192 matrixLinearDef_580 matrixLinearDef_166 fl core_arithmetic_eq_lem_13294 cr g convexMeasureDef_662.fin.2.1 c₁).ex
  obtain ⟨c₃, polynomial_rings_eq_lem_3516⟩ := PureShimuraBounds.CoreArithmeticNs3352.core_arithmetic_mem_lem_236 (S := (PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 G))) convexMeasureDef_662.fin.1 c₂ fun _ m => PureShimuraBounds.CoreArithmeticNs3352.artin_galois_eq_lem_8834 (g := G) m
  obtain ⟨c₄, li⟩ := li G.toPolynomialRingsNs1658 fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := convexMeasureDef_662.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := prod_mem_of_submodule_lem_12 (artin_galois_ne_zero_lem_16 (s := G.toPolynomialRingsNs1658) on)
    have a := (tac_step_4 _).mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 l
    exact artin_galois_mem_lem_1026 ch (complex_analytic_eq_lem_24 (artin_galois_ne_zero_lem_16 on) (linear_recurrence_eq_lem_872 a).1 (det_eq_lem f (det_eq_of_matrix_lem_126 a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := artin_galois_ne_zero_lem_16 (s := G.toPolynomialRingsNs1658) on
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, Λ, A⟩ := subsetLogPrice D _ E y p U t ge
  have witt_subspace_eq_lem_336 := complex_analytic_eq_lem_578 witt_subspace_eq_lem_336
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (mvpoly_poly_coeff_ne_zero_lem_2 ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := mvpolyPolyDef_720 T p (mvpoly_poly_coeff_ne_zero_lem_2 ge)
  have val_fld_3528 := ho.1
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, abelianHeightsDef_260, -, matrix_linear_mem_lem_1776, complexAnalyticDef_38, matrix_linear_ne_zero_lem_38, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de witt_subspace_eq_lem_336.1 core_arithmetic_exists_lem_182 T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, core_arithmetic_le_lem_1694, v3, y2, f2, linear_recurrence_eq_lem_228, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (artin_galois_eq_zero_lem_436 (complex_analytic_eq_lem_24 p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 PolynomialRingsNs1210 ⊢
  have b := artin_galois_le_lem_252 PolynomialRingsNs1210 le_rfl ((polynomial_rings_eq_lem_3516 ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have WittSubspaceNs1126 := PolynomialRingsNs1210.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : IsPolynomialRingsEqPred490 G.s.N (MvPowerSeries (Fin d) ℂ)}, MatrixLinearNs34 G.H.L q → CoreArithmeticNs3732 G.H G.μ q → AbelianHeightsNs112 G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → CoreArithmeticNs3732 G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (tac_step_4 G.toPolynomialRingsNs1658).map (MvPowerSeries.C (σ := Fin d))
    have f := IsCoreArithmeticEqPred1214 f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.linear_recurrence_eq_lem_504, G'.linear_recurrence_eq_lem_504, show _ ∘ W = 0 from funext w, core_arithmetic_eq_zero_lem_780, mul_one] at f
    exact congrFun (cont_eq_zero_lem (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (tac_step_4 _) (polynomial_rings_exists_lem_10 a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, core_arithmetic_eq_zero_lem_780, one_mul])) i⟩
  have G' := (tac_step_4 G.toPolynomialRingsNs1658).map (MvPowerSeries.C (σ := Fin (matrixDef_2 G.toPolynomialRingsNs1658 ⊤)))
  obtain rfl := cont_eq_zero_lem G' (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 c1) _) (G'.linear_recurrence_eq_lem_116 v1)) core_arithmetic_le_lem_1694 v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ linear_recurrence_eq_lem_228)
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := (li _ Λ q W Z WittSubspaceNs1126 witt_subspace_eq_lem_336.1 abelianHeightsDef_260 matrix_linear_mem_lem_1776 (c0 witt_subspace_eq_lem_336.1 core_arithmetic_exists_lem_182 matrix_linear_mem_lem_1776 complexAnalyticDef_38 f1) matrix_linear_ne_zero_lem_38 f1 fun i ν d => card_eq_lem_560 (h1 i ν d).1 b).1
  have convexMeasureDef_642 := (li _ ⊤ c V Y WittSubspaceNs1126 c1 v1 core_arithmetic_le_lem_1694 (c0 c1 c2 core_arithmetic_le_lem_1694 v3 f2) y2 f2 fun i ν d => card_eq_lem_560 (h2 i ν d).1 b).2 rfl
    fun i ν d => card_eq_lem_560 (h2 i ν d).2 b
  rw [← pow_mul] at convexMeasureDef_642 l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => card_eq_lem_560 (l1 i j) (artin_galois_le_lem_252 PolynomialRingsNs1210 le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [matrix_linear_mem_of_submodule_lem_186 gt A witt_subspace_eq_lem_336.1, hc, sqrtNormIntegralDef]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine card_eq_lem_560 (sub_eq_add_neg (c i j) _ ▸ core_arithmetic_eq_lem_16788 (B' := 0) (convexMeasureDef_642 i j) (matrix_linear_eq_lem_13628 (matrix_linear_eq_lem_3742 ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ core_arithmetic_eq_lem_14088 PolynomialRingsNs1210 le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]
end PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
