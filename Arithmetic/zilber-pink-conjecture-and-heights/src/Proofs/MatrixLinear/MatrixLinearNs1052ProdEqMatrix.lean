import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.PolynomialRings.PolynomialRingsNs688PolynomialRingsLe
import Proofs.MatrixLinear.MatrixLinearNs1876MatrixLinearEventually
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1052
open PureShimura Matrix PureShimura.L MvPolynomial PureShimuraBounds.K PureShimuraBounds.ArtinGaloisNs2270 PureShimuraBounds.MatrixLinearNs1876 PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs688
open MatrixLinearNs2372 (AbelianHeightsNs14 artinGaloisDef_1040 MatrixLinearNs1568 ConvexMeasureNs1122 combinatoricsGraphDef_32 toR matrixMatrixDef_80 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 absDef_314)
open PolynomialRingsNs1402 (PolynomialRingsNs402 CoreArithmeticNs782 matrix_iff_lem_174)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556 polynomial_rings_prop_lem_952)
attribute [local irreducible] PureShimuraBounds.A
variable {g R : ℕ} {D : PolynomialRingsNs280}
theorem prod_eq_of_matrix_sum_lem (card_le_lem_176 : IsCoreArithmeticLePred84) {ρ π} (s : MatrixLinearNs806.IsInjSumIffPred (g := g) D ρ π) (abs_lt_lem_418 : ContainsSpecialLinear R) (nR : D.n ≤ R) (matrixDef_32 : g ≤ R) (h1 : ∀ i, MatrixLinearNs1734 R (ρ (Pi.single i 1)))
    {τ} (m : τ ∈ absDef_314 g) (c : CoreArithmeticNs782 D R (π τ)) : sumDef_210 τ (A 30 R) := by
  obtain ⟨⟨hy, cm⟩, al⟩ := c
  choose K linear_recurrence_eq_lem_486 using fun i => (s.2.2.1 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [submoduleDef_248, e]⟩
  have linear_recurrence_eq_lem_500 : ∀ i p q, |K i p q| ≤ R := fun i p q => by simpa [linear_recurrence_eq_lem_486, combinatoricsGraphDef_32] using (poly_coeff_nat_deg_eq_lem (h1 i p q)).2
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : A 12 R ≤ A 12 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (artinGaloisDef_1040 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact ArtinGaloisNs2270.ad abs_lt_lem_418 (IsIdealAbsExistsPred matrixDef_32) (IsIdealAbsExistsPred matrixDef_32)
  let U : Set (AbelianHeightsNs14 g ℤ) := {M | (∃ x ∈ D.submoduleDef_14 (π τ), combinatoricsGraphDef_32 M = ρ x) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have polynomialRingsDef_124 : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, e⟩, -⟩ M' ⟨⟨x', u', e'⟩, -⟩
    refine MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_exists_lem_626 ?_
    rw [MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772, e, e', ← sub_eq_zero, ← s.2.2.2.1, matrix_linear_iff_lem_1120.1 (MatrixLinearNs806.ArtinGaloisNs1886.submodule_exists_lem_18.1 cm u') x u, map_zero]
  have sp : MatrixLinearNs2372.artinGaloisDef_132 τ ∈ Submodule.span ℝ ((fun M : AbelianHeightsNs14 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : AbelianHeightsNs14 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    rw [s.2.2.2.2.2 τ m]
    refine W.smul_mem _ ((submodule_iff_lem_198 (W := W.comap (Fintype.linearCombination ℝ fun i => toR (ρ (Pi.single i 1))))).2 (fun x u => ?_)
      (matrix_linear_eq_lem_13516 hy).2.2)
    have := MatrixLinearNs806.MatrixLinearNs1450.propIndicator (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (ρ (Pi.single i 1))))
      (card_le_lem_176 D R _ abs_lt_lem_418 nR al cm) (fun a u l => e ▸ Submodule.subset_span ⟨of fun p q => ∑ i, a i * K i p q, ⟨⟨_, u, by
        rw [pi_eq_sum_univ' (submoduleDef_248 a), map_sum]
        ext p q
        simp only [map_smul, linear_recurrence_eq_lem_486]
        simp [combinatoricsGraphDef_32, submoduleDef_248, Matrix.sum_apply]⟩, fun p q => (matrix_linear_eventually_of_submodule_lem fun i => matrix_card_abs_le_lem (l i) (linear_recurrence_eq_lem_500 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418))⟩,
          Matrix.ext fun p q => by simp [Fintype.linearCombination_apply, Matrix.sum_apply, linear_recurrence_eq_lem_486, submoduleDef_248, toR, combinatoricsGraphDef_32, Rat.smul_def]⟩) u
    rw [Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [matrix_linear_prop_of_prime_lem_26, Rat.cast_smul_eq_qsmul]
    exact this
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  exact ⟨m, U, fun M u => ⟨polynomialRingsDef_124 M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 (polynomialRingsDef_124 M' u' M u)).trans (MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_2440 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((matrix_linear_eventually_of_submodule_lem fun p => card_abs_le_of_matrix_lem_16 (card_abs_le_of_matrix_lem_16 (card_abs_le_of_matrix_lem_16 j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418)))⟩, sp⟩
theorem matrix_linear_mem_of_mvpoly_poly_lem_172 {κ : Type} {Λ k j} {s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : ∀ i, (s · i) ∈ submoduleDef_304 Λ k) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    (fun y => eval (s y) P) ∈ submoduleDef_304 Λ (k * j) := ⟨AbelianHeightsNs16.mvpoly_poly_mem_lem_102 (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p _ (s y)).trans (by rw [pow_mul]))⟩
theorem prod_eq_of_card_lem {σ τ : Type} [Fintype σ] [Fintype τ] {m : ℕ} (B : ContainsSpecialLinear R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l₁ : m ≤ R)
    (l' : Fintype.card (τ × (Fin m → σ)) ≤ R) {Z : (τ × (Fin m → σ) → ℂ) → Prop} (z : IsArtinGaloisEqPred1512 R Z) :
    IsArtinGaloisEqPred1512 (A 1 (A 1 (A 1 R))) fun p : (σ → ℂ) × (τ → ℂ) => Z fun i => p.2 i.1 * ∏ l, p.1 (i.2 l) := by
  have n := matrix_linear_le_lem_1868.le.trans l
  have q : MatrixLinearNs2040 ℂ (A 1 (A 1 R)) fun (p : (σ → ℂ) × (τ → ℂ)) (i : τ × (Fin m → σ)) => p.2 i.1 * ∏ l, p.1 (i.2 l) := fun i => by
    refine ⟨X (Sum.inr (i.1.1, ())) * ∏ l, X (Sum.inl (i.1.2 l, ())), PolynomialRingsNs274.polynomial_rings_eq_lem_1320 (PolynomialRingsNs274.polynomial_rings_eq_lem_1784 (IsIdealAbsExistsPred n) (PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (P.IsCoreArithmeticEqPred2 (matrix_linear_mem_of_mvpoly_poly_lem_134 B)) _)
      (PolynomialRingsNs274.polynomial_rings_eq_lem_1320 (PolynomialRingsNs274.card_prod_mem_lem_46 n ((Finset.card_fin m).trans_le l₁) fun _ _ => PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (P.IsCoreArithmeticEqPred2 B) _) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 B)) (P.IsCoreArithmeticEqPred2 (matrix_linear_mem_of_mvpoly_poly_lem_134 B)))
        (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 B)), fun p => ?_⟩
    simp only [ev, map_mul, map_prod, eval_X]
    rfl
  exact matrix_iff_lem_174 (P.matrix_linear_eq_lem_5214 (IsIdealAbsExistsPred (IsIdealAbsExistsPred n)) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (matrix_linear_lt_lem_72.le.trans l'))) (P.IsCoreArithmeticEqPred2 (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 B))) q (matrix_iff_lem_174 z (IsIdealAbsExistsPred (IsIdealAbsExistsPred le_rfl)))) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 B)))
theorem abelian_heights_le_lem_14 {F : ℕ → ℕ} (diffOnDiffProdDef : PolynomialRingsNs712 F) (abs_lt_lem_418 : ContainsSpecialLinear R) {σ : Type} [Fintype σ] {k i w r m : ℕ} (_ : k ≤ R) (_ : i ≤ R) (_ : w ≤ R)
    (c : Fintype.card σ ≤ R) (_ : r ≤ R) (_ : m ≤ R) : ∃ d, 1 + (k * i + w * (i * 1)) = d ∧ d ≤ F R ∧ (w + k) * d ≤ F R ∧
      Fintype.card σ + Fintype.card (Fin r) ≤ F R ∧ Fintype.card (Fin r × (Fin m → σ)) ≤ F R := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  generalize Fintype.card σ = c at *
  refine ⟨_, rfl, le_trans ?_ (diffOnDiffProdDef.le R), le_trans ?_ (diffOnDiffProdDef.le R), le_trans ?_ (diffOnDiffProdDef.le R), le_trans ?_ (diffOnDiffProdDef.le R)⟩ <;>
  repeat' first | exact IsIdealAbsExistsPred ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418
theorem matrix_linear_eq_lem_5146 (go : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (lv : PureShimura.F.CanonicalHeights) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (cl : PolynomialRingsNs1402.IsFinrankPrimeValExistsPred) : MixedShimuraBounds.H.IsMatrixLinearEqPred1640 := by
  intro matrix_linear_eq_lem_11552 _ _ card_le_lem_176 _ artin_galois_eq_lem_5750 matrix_linear_eq_lem_12876 F S diffOnDiffProdDef nm coeff_sum_mem_lem_80 val g D ρ π s M R h_dvd_hyp_108 coreArithmeticDef_1016 matrixDef_32 sd h1
  obtain ⟨⟨tac_step_4, -⟩, hT⟩ := (go g M (h_dvd_hyp_108.mono (by decide) le_rfl)).pure
  have MvpolyPolyCardStruct14 : ConvexMeasureSitesNs M R := ⟨h_dvd_hyp_108.1, h_dvd_hyp_108.core_arithmetic_le_lem_20 (by norm_num) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 8 (by omega)), tac_step_4.le.1.trans coreArithmeticDef_1016⟩
  obtain ⟨Λ, k, m, H, t, h_step_hyp_26804, km, ht, H0, IsFinrankHasSumSumExistsPred⟩ := matrix_linear_eq_lem_11552 g D ρ π s M _ R tac_step_4.polynomial_rings_prop_lem_952 MvpolyPolyCardStruct14.2.1 sd.1 matrixDef_32 MvpolyPolyCardStruct14.2.2 sd.2.1.1
  obtain ⟨rr, ⟨w, abelianHeightsDef_260, ⟨𝒯, b, -⟩, polynomial_rings_lt_lem_158, linear_recurrence_eq_lem_96, -, full⟩, -⟩ := nm.nm D M R sd MvpolyPolyCardStruct14
  obtain ⟨e, e1, mvpolyPolyDef_720⟩ := artin_galois_eq_lem_5750 g M _ tac_step_4 hT
  replace val : PolynomialRingsNs1402.Val F D R ((S.C D).θ M) := val D M R sd MvpolyPolyCardStruct14
  generalize (S.C D).θ M = θ at *
  have Q := (coeff_sum_mem_lem_80 D R sd).1
  have core_arithmetic_le_lem_1308 := (polynomial_rings_prop_lem_952 (D := D) MvpolyPolyCardStruct14.1 MvpolyPolyCardStruct14.2.1).1
  have artin_galois_mem_lem_526 : Λ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) ≠ 0 := fun e => h_step_hyp_26804.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right core_arithmetic_le_lem_1308 e)
  have u := abs_eq_lem_1510 diffOnDiffProdDef
  have core_arithmetic_le_lem_4728 := polynomial_rings_le_lem_80 diffOnDiffProdDef ((Subgroup.relIndex_le_of_le_right core_arithmetic_le_lem_1308 h_step_hyp_26804.2.1.ne').trans h_step_hyp_26804.2.2)
  have linear_recurrence_eq_lem_486 := polynomial_rings_le_lem_80 diffOnDiffProdDef (le_self_add.trans km)
  have m1 := polynomial_rings_le_lem_80 diffOnDiffProdDef (le_add_self.trans km)
  have c1 : Fintype.card (MatrixLinearNs1568 g M) ≤ F R := (show _ = M ^ (2 * g) by simp [two_mul]).trans_le (tac_step_4.le.2.trans (coreArithmeticDef_1016.trans (u R)))
  obtain ⟨d, hd, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, c2, matrix_linear_eq_lem_12938⟩ := abelian_heights_le_lem_14 diffOnDiffProdDef (sd.1.trans (u R)) linear_recurrence_eq_lem_486 core_arithmetic_le_lem_4728 abelianHeightsDef_260 c1 rr m1
  have core_arithmetic_eq_lem_20322 : F (F R) ≤ F^[4] R := (u _).trans (u _)
  have u0 : R ≤ F (F R) := (u _).trans (u _)
  have abs_lt_lem_418 : ContainsSpecialLinear (F^[4] R) := sd.1.trans (u0.trans core_arithmetic_eq_lem_20322)
  have n0 : ∀ y ∈ D.X, (fun I : Fin m → MatrixLinearNs1568 g M => H y * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (t y) (I l)) ≠ 0 := fun y o z => by
    obtain ⟨j, P, ideal_zmod_eventually_lem, p, n, -⟩ := IsFinrankHasSumSumExistsPred.matrix_linear_prop_lem_1924 y o
    exact n (by simpa [z, ideal_zmod_eventually_lem.ne'] using OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p 0 0)
  have f1 : ∀ i : _ × (Fin m → MatrixLinearNs1568 g M), (fun y => θ y i.1 * (H y * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (t y) (i.2 l))) ∈ submoduleDef_304 Λ (w + k) := fun i =>
    ⟨mul_mem (s := AbelianHeightsNs16.finrankDef_12 D) (linear_recurrence_eq_lem_96 _).1 (IsFinrankHasSumSumExistsPred.polynomial_rings_iff_lem_218.2.2.2.2 _).1, fun γ o y v => (congrArg₂ (· * ·) ((linear_recurrence_eq_lem_96 _).2 γ (IsFinrankHasSumSumExistsPred.polynomial_rings_iff_lem_218.2.2.2.1.1 o) y v)
      ((IsFinrankHasSumSumExistsPred.polynomial_rings_iff_lem_218.2.2.2.2 _).2 γ o y v)).trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩
  refine ⟨_, matrix_iff_lem_174 (prod_eq_of_card_lem (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418)) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (c2.trans core_arithmetic_eq_lem_20322))) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (m1.trans ((u _).trans core_arithmetic_eq_lem_20322)))) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (matrix_linear_eq_lem_12938.trans core_arithmetic_eq_lem_20322)))
    (cl _ _ {y | CoreArithmeticNs782 D (F (F (F R))) y} (fun y i => θ y i.1 * (H y * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (t y) (i.2 l))) d (A 37 (F^[4] R)) (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (IsIdealAbsExistsPred (matrix_linear_eq_lem_12938.trans core_arithmetic_eq_lem_20322))
      (IsIdealAbsExistsPred (core_arithmetic_le_lem_3474.trans core_arithmetic_eq_lem_20322)) fun y c => ?_)) (core_arithmetic_eq_zero_lem_8 diffOnDiffProdDef (i := 4) (j := 41) (by rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860])), ?_⟩
  · refine core_arithmetic_le_lem_2860 (j := 1) (k := 36) ▸ polynomial_rings_eq_lem_5428 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) ((val _ (u0.trans (u _)) y c).mono (IsIdealAbsExistsPred le_rfl)) ⟨n0 y c.1.1, ?_⟩
    obtain ⟨τ, o, rfl⟩ := s.2.2.2.2.1.2.2 c.1.1
    have z := u0.trans core_arithmetic_eq_lem_20322
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, a, a0, linear_recurrence_eq_lem_320⟩ := mvpolyPolyDef_720 _ _ (prod_eq_of_matrix_sum_lem card_le_lem_176 s abs_lt_lem_418 (sd.2.1.1.trans z) (matrixDef_32.trans z) (fun i => combinatorics_graph_le_lem_3198 (h1 i) z) o (c.mono (u _)))
    have v := tensorPower (j := 31) abs_lt_lem_418 (ArtinGaloisNs2270.ad (j := 30) (b := 2) abs_lt_lem_418 le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) (up (e1.trans (PolynomialRingsNs1402.mono_le_lem_88 30 (coreArithmeticDef_1016.trans z))))
    refine ⟨a ^ m / H (π τ), div_ne_zero (pow_ne_zero _ a0) (H0 _ c.1.1), fun I => ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ c.1.1), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact PolynomialRingsNs274.polynomial_rings_le_lem_1476 (PolynomialRingsNs274.prod_le_of_card_lem_2 ((Finset.card_fin m).trans_le (IsIdealAbsExistsPred (IsIdealAbsExistsPred (m1.trans ((u _).trans core_arithmetic_eq_lem_20322))))) fun l _ => matrix_linear_eq_lem_12876 _ K _ (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) linear_recurrence_eq_lem_486.2.1
      (linear_recurrence_eq_lem_500.trans v) (linear_recurrence_eq_lem_320 (I l)).1 (W.MatrixLinearNs852.mono (linear_recurrence_eq_lem_320 _).2 (by exact_mod_cast v))) ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418))).trans_eq (by rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860]))
  rintro τ o y p _ _ ⟨a, a0, rfl⟩ ⟨c, c0, rfl⟩
  have x := s.2.2.2.2.1.1 o
  have a1 := div_ne_zero (pow_ne_zero m a0) (H0 _ x)
  have v : ∀ I : Fin m → MatrixLinearNs1568 g M, ∏ l, (a • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (I l) = a ^ m / H (π τ) * (H (π τ) * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (t (π τ)) (I l)) := fun I => by
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ x), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]; rfl
  simp only [v]
  refine ⟨fun h => ?_, fun ⟨γ, i, _, q, e⟩ j l P hP z => ?_⟩
  · obtain ⟨γ, i, r, abelianHeightsDef_526, e⟩ := abs_le_of_sum_lem lv ho nu artin_galois_mem_lem_526 polynomial_rings_lt_lem_158 one_pos n0 full (fun _ _ => ⟨1, fun _ _ => one_ne_zero, fun P q => by
      simpa using matrix_linear_mem_of_mvpoly_poly_lem_172 IsFinrankHasSumSumExistsPred.polynomial_rings_iff_lem_218.2.2.2.2 q⟩) p (smul_ne_zero c0 (b.model.ne y p)) (smul_ne_zero a1 (n0 _ x))
        fun P q z => h _ hd.le P q fun y c => z y c.1.1
    obtain ⟨δ, j, _, rfl, e'⟩ := IsFinrankHasSumSumExistsPred.sep _ x _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv i p) ⟨r⁻¹ * _, mul_ne_zero (inv_ne_zero abelianHeightsDef_526) a1, by
      rw [mul_smul, e, inv_smul_smul₀ abelianHeightsDef_526]⟩
    obtain ⟨r, abelianHeightsDef_526, e⟩ := (b.sep y p _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv i p)).2 ⟨γ, i, rfl⟩
    obtain ⟨r', r1, e''⟩ := (b.sep _ x _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv i p)).2 ⟨δ, j, e'⟩
    exact ((b.sep _ x y p).1 ⟨r⁻¹ * r', mul_ne_zero (inv_ne_zero abelianHeightsDef_526) r1, by rw [mul_smul, ← e'', e, inv_smul_smul₀ abelianHeightsDef_526]⟩).imp
      fun γ i => ⟨i.1, _, rfl, i.2⟩
  obtain ⟨r, -, e⟩ := (b.sep _ x y p).2 ⟨γ, i, q ▸ e⟩
  refine (congrArg (eval · P) (funext fun i => ?_)).trans ((OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP (c * r * (a ^ m / H (π τ))) _).trans (mul_eq_zero_of_right _
    (Q.core_arithmetic_eq_lem_9302 _ u0 Λ _ ((Nat.mul_le_mul_left _ l).trans combinatorics_graph_eq_lem_3330) _ (PolynomialRingsNs1402.core_arithmetic_le_lem_1238 h_step_hyp_26804 ((polynomial_rings_le_lem_80 diffOnDiffProdDef le_rfl).trans (u _))) (core_arithmetic_iff_lem_556.2 (matrix_linear_mem_of_mvpoly_poly_lem_172 f1 hP)) z _ x)))
  simp only [e, Pi.smul_apply, smul_eq_mul]
  ring
end PureShimuraBounds.MatrixLinearNs1052
