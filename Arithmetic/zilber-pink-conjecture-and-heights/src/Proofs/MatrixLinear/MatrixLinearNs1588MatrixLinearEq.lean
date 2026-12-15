import Proofs.AbelianHeights.ZCardStruct40
import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.MatrixLinearNs1588
open PureShimura PureShimura.Z PureShimura.H Matrix
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4)
variable {D : PolynomialRingsNs280} {R R' M M' k : ℕ} {C : D.LinearRecurrenceNs6} {α : CoreArithmeticNs1920 D.n ℚ}

theorem matrix_linear_eq_lem_12628 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨polynomial_rings_le_lem_736 h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => matrix_linear_le_lem_554 (h.2.2 i) l⟩
theorem witt_subspace_eq_lem_6 (h : D.MatrixLinearNs62 D α) : MatrixLinearNs898 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (submoduleMatrixMatrixDef_2 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.submoduleDef_14 0 ≤ ⊥) u), mulVec_zero]
theorem matrix_linear_eq_lem_13020 : matrixLinearDef_440 C M M' α = IsPolynomialRingsExistsPred280 D.X (C.θ M) fun y => C.θ M' (submoduleMatrixMatrixDef_2 α *ᵥ y + 0) := by
  simp only [add_zero]
  exact funext fun u => propext ⟨fun ⟨x, m, ⟨s, h, e⟩, s', h', e'⟩ => ⟨x, m, s, s', h, h', Prod.ext e e'⟩,
    fun ⟨x, m, s, s', h, h', e⟩ => ⟨x, m, ⟨s, h, congrArg Prod.fst e⟩, s', h', congrArg Prod.snd e⟩⟩
theorem polynomial_rings_eq_lem_24 (a b : matrixLinearDef_768 D.n) (x : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (a * b) x = arithmeticAction a (arithmeticAction b x) := by
  unfold arithmeticAction
  rw [mulVec_mulVec, Units.val_mul]
  exact congrArg (· *ᵥ x) (Matrix.map_mul (f := Int.castRingHom ℝ))
theorem polynomial_rings_le_lem_12 (x : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction 1 x = x := by
  unfold arithmeticAction
  rw [Units.val_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
theorem mvpolyPolyDef_12 (f : ∀ i, D.ArtinGaloisNs1316 M k (C.θ M · i)) {t δ : matrixLinearDef_768 D.n} (h : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) {u} (g : matrixLinearDef_440 C M M (submoduleDef_162 t) u) : matrixLinearDef_440 C M M (submoduleDef_162 (t * δ)) u := by
  obtain ⟨x, m, ⟨s, s0, e⟩, q⟩ := g
  have m' := ConvexMeasureSitesNs.polynomial_rings_mem_lem_224 (inv_mem h) m
  have c : arithmeticAction δ (arithmeticAction δ⁻¹ x) = x := by rw [← polynomial_rings_eq_lem_24, mul_inv_cancel, polynomial_rings_le_lem_12]
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, ∃ s : ℂ, C.θ M (arithmeticAction γ y) = s • C.θ M y := fun γ a y b => ⟨_, funext fun i => (f i).2 γ a y b⟩
  obtain ⟨a, ha⟩ := k δ h _ m'
  obtain ⟨b, hb⟩ := k _ (inv_mem h) x m
  rw [c] at ha
  refine ⟨_, m', ?_, by rw [ConvexMeasureSitesNs.core_arithmetic_mem_lem_614, polynomial_rings_eq_lem_24, c, ← ConvexMeasureSitesNs.core_arithmetic_mem_lem_614]; exact q⟩
  by_cases z : a = 0
  · rw [z, zero_smul] at ha
    exact ⟨1, one_ne_zero, by rw [e, hb, ha]; simp⟩
  · exact ⟨s * a, mul_ne_zero s0 z, by rw [e, mul_smul, ← ha]⟩
theorem sumDef_200 (h : ArtinGaloisNs818 D R) : ‖D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have := (K.MatrixLinearNs2644.norm_le_lem_130 R _ (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 Complex.ofRealHom (h.2.2 (i, ())))).1
  exact (Complex.norm_real _).symm.trans_le this

theorem core_arithmetic_prop_lem_1676 : IsAbelianHeightsEqPred46 := fun F S g nm red cone norm_exists_lem_134 mult polynomial_rings_eq_lem_184 dep combinatorics_graph_eq_lem_1058 fin D R sd => by
  have up : ∀ {j} R, j ≤ 99 → F^[j] R ≤ IsCombinatoricsGraphLePred60 F R := fun R h => polynomial_rings_le_lem_860 g h R
  have le : ∀ R, R ≤ F R := card_abs_le_lem_6 g (Nat.zero_le 9)
  have matrix_linear_eq_lem_2250 : ∀ {a b}, a ≤ (b + 3) ^ 3 → a ≤ F b := fun h => (polyDef_8 h).trans (card_abs_le_lem_6 g (by omega) _)
  have combinatoricsGraphDef_634 : ∀ b : ℕ, 4 * b + 1 ≤ (b + 3) ^ 3 := fun b => by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  have core_arithmetic_le_lem_1308 : ∀ {R}, ArtinGaloisNs818 D R → ConvexMeasureSitesNs 3 R := fun h => ⟨by omega, dvd_rfl, le_trans (by norm_num) h.1⟩
  have z0 : ∀ {R}, ArtinGaloisNs818 D R → IsArtinGaloisEqPred1018 ℝ R (0 : IsPolynomialRingsEqPred490 D.n ℝ) := fun h j => PolynomialRingsNs274.polynomial_rings_le_lem_102 (le_trans (by norm_num) h.1)
  have u1 : F R ≤ IsCombinatoricsGraphLePred60 F R := up (j := 1) R (by omega)
  have core_arithmetic_eq_lem_20322 : F (F R) ≤ IsCombinatoricsGraphLePred60 F R := up (j := 2) R (by omega)
  have h_le_hyp_9428 : 65536 ≤ R := sd.1
  have lR := le R
  obtain ⟨c, hc, -⟩ := (norm_exists_lem_134 D R _ sd le_rfl).1
  have convexMeasureDef_106 := nm.nm D 3 R sd (core_arithmetic_le_lem_1308 sd)
  obtain ⟨k, hk, -, -, polynomial_rings_iff_lem_218, -⟩ := convexMeasureDef_106.bs
  have my : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  refine ⟨c, ⟨polynomial_rings_le_lem_736 sd.1 (lR.trans u1), (matrix_linear_eq_lem_2250 ?_).trans core_arithmetic_eq_lem_20322, k, hk.trans u1, polynomial_rings_iff_lem_218⟩, fun y m => ⟨?_, ?_⟩, mult D R _ sd u1, ?_, fun m => ?_, fun q q0 => ?_⟩
  · have := combinatoricsGraphDef_634 (F R); have := convexMeasureDef_106.r; have := sd.2.1.1; omega
  · refine ((cone D R _ sd le_rfl).1 y m).2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h : F R ^ F R ≤ IsCombinatoricsGraphLePred60 F R := ((tensorPower (b := F R) (by omega) (by omega)).trans (card_abs_le_lem_6 g (by omega) _)).trans core_arithmetic_eq_lem_20322
    rw [PolynomialRingsNs736.mvpoly_poly_coeff_ne_zero_lem, mul_pow]
    exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) u1) (by positivity) (by positivity)
  · obtain ⟨γ, h, l⟩ := polynomial_rings_eq_lem_184 D R _ sd u1 k polynomial_rings_iff_lem_218 y m
    refine ⟨γ, h, le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) l⟩
    have p : 0 ≤ ‖(S.C D).θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k := mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _)
    have p' := norm_nonneg (arithmeticAction γ y)
    exact le_trans (by nlinarith [mul_nonneg p p']) (le_self_pow₀ (by nlinarith [mul_nonneg p p']) (by omega))
  · have b := c.bij.2 _ my
    have p : (0 : ℝ) < IsCombinatoricsGraphLePred60 F R := Nat.cast_pos.2 (by omega)
    have l : R + 1 ≤ F R := matrix_linear_eq_lem_2250 (by have := combinatoricsGraphDef_634 R; omega)
    refine ⟨_, b.1, (1 / IsCombinatoricsGraphLePred60 F R) ^ IsCombinatoricsGraphLePred60 F R, by positivity, _, le_rfl, fun t r ht e => ?_⟩
    rw [b.2.1] at e ⊢
    obtain ⟨i₀, I, h⟩ := combinatorics_graph_eq_lem_1058 D (F R) _ (matrix_linear_eq_lem_12628 sd lR) core_arithmetic_eq_lem_20322 c hc _ ⟨my, (sumDef_200 sd).trans (by exact_mod_cast l)⟩ t r ht
      (by rw [e, ← mul_pow, one_div_mul_eq_div])
    exact ⟨i₀, I, h.1, h.2.1, h.2.2.1, fun v m => (h.2.2.2.1 v m).2.2, h.2.2.2.2⟩
  · obtain ⟨q, l, q0, h⟩ := dep D (IsCombinatoricsGraphLePred60 F R + m) _ (matrix_linear_eq_lem_12628 sd (by omega)) (up (j := 1) _ (by omega))
    have p : (0 : ℝ) < IsCombinatoricsGraphLePred60 F (IsCombinatoricsGraphLePred60 F R + m) := Nat.cast_pos.2 (by omega)
    refine ⟨q, l, _, inv_pos.2 p, q0, fun y my => (h m (by omega) y my).imp fun α h => ⟨h.1, (inv_mul_le_iff₀ p).2 h.2⟩⟩
  · have s0 : ArtinGaloisNs818 D (IsCombinatoricsGraphLePred60 F R + q) := matrix_linear_eq_lem_12628 sd (by omega)
    obtain ⟨M, a, 𝒜, l, o, lv, sq, h⟩ := fin D _ _ s0 le_rfl q (by omega) q0
    generalize IsCombinatoricsGraphLePred60 F R + q = T at s0 l sq ⊢
    have s1 := matrix_linear_eq_lem_12628 s0 (le T)
    have s2 := matrix_linear_eq_lem_12628 s1 (le _)
    obtain ⟨q', d, dq⟩ := lv.2.1
    have MvpolyPolyCardStruct14 : ConvexMeasureSitesNs M (F T) := ⟨lv.1, (dvd_mul_right 3 _).trans d, by omega⟩
    have h_log_card_le_hyp_20 : ConvexMeasureSitesNs M (F (F T)) := ⟨MvpolyPolyCardStruct14.1, MvpolyPolyCardStruct14.2.1, MvpolyPolyCardStruct14.2.2.trans (le _)⟩
    have zmod_le_lem_104 := nm.nm D M _ s1 MvpolyPolyCardStruct14
    have h_eq_hyp_4580 := nm.nm D 3 _ s1 (core_arithmetic_le_lem_1308 s1)
    obtain ⟨k', -, -, -, h_step_hyp_38630, -⟩ := zmod_le_lem_104.bs
    refine ⟨M, a, 𝒜, PolynomialRingsNs160.mono ⟨⟨lv, o⟩, ⟨matrix_linear_eq_lem_2250 ?_, matrix_linear_le_lem_554 zmod_le_lem_104.ζ (le _), matrix_linear_le_lem_554 h_eq_hyp_4580.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
      (show F (F (F T)) ≤ _ from up (j := 3) T (by omega)), h⟩
    · have := combinatoricsGraphDef_634 (F (F T)); have := zmod_le_lem_104.r; have := h_eq_hyp_4580.r; have := s2.2.1.1; have := le (F T); omega
    · rw [matrix_linear_eq_lem_13020]
      exact artin_galois_le_lem_1798 (nm.matrixLinearDef_1292 D D _ 0 M 3 _ s1 s1 MvpolyPolyCardStruct14 (core_arithmetic_le_lem_1308 s1) (sq i) (z0 s1) (witt_subspace_eq_lem_6 (dq i).1.1)) (le _)
    · obtain ⟨t, st, t1, hδ⟩ := ((red D _ s1).2.2 M MvpolyPolyCardStruct14.1 MvpolyPolyCardStruct14.2.2).2 γ (ConvexMeasureSitesNs.core_arithmetic_exists_lem_1084 hγ fun _ _ => one_dvd _)
      have e : matrixLinearDef_440 (S.C D) M M (submoduleDef_162 γ) = matrixLinearDef_440 (S.C D) M M (submoduleDef_162 t) := funext fun u => propext
        ⟨fun p => by simpa using mvpolyPolyDef_12 h_step_hyp_38630 (inv_mem hδ) p, fun p => by simpa using mvpolyPolyDef_12 h_step_hyp_38630 hδ p⟩
      rw [e, matrix_linear_eq_lem_13020]
      exact nm.matrixLinearDef_1292 D D _ 0 M M _ s2 s2 h_log_card_le_hyp_20 h_log_card_le_hyp_20 (fun i j => PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (st i j).1 (le_trans (by norm_num) s2.1)) (z0 s2) (witt_subspace_eq_lem_6 (ConvexMeasureSitesNs.core_arithmetic_mem_lem_410 t1))

theorem matrix_linear_eq_lem_3238 : IsAbelianHeightsEqPred1144 := fun sz F S g core_arithmetic_prop_lem_1676 D R sd y k _ r i mvpoly_poly_tot_deg_exists_lem_18 => by
  obtain ⟨c, h⟩ := core_arithmetic_prop_lem_1676 D R sd
  obtain ⟨e, l, H⟩ := sz D _ c F _ g h
  have g1 := N.core_arithmetic_eq_lem_8354 g
  have g2 := N.mono_eq_lem_72 g1
  have h_le_hyp_9428 : 65536 ≤ R := sd.1
  have convexMeasureDef_642 : R ≤ IsCombinatoricsGraphLePred60 F R := card_abs_le_lem_6 g1 (Nat.zero_le 9) R
  have l1 : F R ≤ artinGaloisDef (IsCombinatoricsGraphLePred60 F) R := (polynomial_rings_le_lem_860 g (j := 1) (k := 99) (by omega) R).trans (polynomial_rings_le_lem_860 g1 (j := 1) (k := IsCombinatoricsGraphLePred60 F R) (by omega) R)
  have sqrtNormIntegralDef : e ≤ IsCombinatoricsGraphLePred60 (artinGaloisDef (IsCombinatoricsGraphLePred60 F)) R := l.trans ((g2.mono l1).trans (polynomial_rings_le_lem_860 g2 (j := 2) (k := 99) (by omega) R))
  obtain ⟨p, s, s0, q⟩ := H y k r i mvpoly_poly_tot_deg_exists_lem_18
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o sqrtNormIntegralDef) (nonneg_of_mul_nonneg_right p (by positivity))
  exact ⟨p.trans m, s, s0, fun i => ⟨(q i).1, (q i).2.1, fun σ => ((q i).2.2 σ).trans (Real.exp_le_exp.2 m)⟩⟩
end PureShimuraBounds.Z.MatrixLinearNs1588
