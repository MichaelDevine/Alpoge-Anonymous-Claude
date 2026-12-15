import Proofs.ArtinGalois.FArtinGalois1410
import Proofs.ArtinGalois.KSchemesCurvesNs450Part2
import Proofs.MatrixLinear.AbelianHeightsNs16PolynomialRingsMem
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs1418DerivExistsMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs388CoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs2614Exists2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimura.AbelianHeightsNs16 Matrix MvPolynomial
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open CoreArithmeticNs1418.ArtinGaloisNs2422.K (SchemesCurvesNs450)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 CombinatoricsGraphNs30)
variable {D : PolynomialRingsNs280} {M : ℕ} {Γ : Subgroup (matrixLinearDef_768 D.n)}

theorem artin_galois_le_lem_2368 (f : SchemesCurvesNs450) {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯} (m : MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯) (h : MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) Y)
    {w : ℕ} (k : ∀ c : Fin (w + 2) → κ, ∃ P e, P ≠ 0 ∧ IsHomogeneous P e ∧ ∀ τ ∈ Y, eval (θ τ ∘ c) P = 0) : MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) Y ≤ w := by
  obtain ⟨τ, hτ⟩ := h.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (m.ne τ (CoreArithmeticNs1418.CoreArithmeticNs388.core_arithmetic_subset_lem_24 h.1 hτ))
  rw [(f.val_fld_4112 A κ X θ 𝒯 m).2 Y c h ⟨τ, hτ, hc⟩]
  by_contra! l
  obtain ⟨j, hj⟩ := ((f.val_fld_2068 κ _ (((f.val_fld_1576 A κ X θ 𝒯 m).2 c).1 Y h ⟨τ, hτ, hc⟩).1).1 (w + 1)).1 l
  obtain ⟨P, e, p0, p1, p2⟩ := k (Fin.cons c j)
  have t : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin (w + 1) => x i.succ / x 0)
      (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ e * eval x P := fun x z => by
    rw [comp_aeval_apply, ← CoreArithmeticNs1418.WittSubspaceNs26.mvpoly_poly_eq_lem_336 p1, aeval_eq_eval]
    exact congrArg (eval · P) (funext (Fin.cases (by simp [z]) fun i => by simp [div_eq_inv_mul]))
  rw [hj (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (mem_vanishingIdeal_iff.2 (by
    rintro _ ⟨σ, s, rfl⟩
    rw [aeval_rename]
    exact (t (θ σ ∘ Fin.cons c j) s.2).trans (by rw [p2 σ s.1, mul_zero])))] at t
  refine mul_ne_zero p0 (X_ne_zero 0) (MvPolynomial.funext fun x => ?_)
  by_cases z : x 0 = 0
  · simp [z]
  · simpa [z] using t x z
theorem norm_integral_eq_of_measurable_lem (lv : PureShimura.F.CanonicalHeights) : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ s ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ * s * γ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := fun γ g s h => by
  obtain ⟨a, c⟩ := ((lv D M).1 s).1 h
  refine ((lv D M).1 _).2 ⟨polynomial_rings_eq_lem_90 lv (mul_mem (mul_mem g (((lv D 1).1 s).2 ⟨a, fun _ _ => one_dvd _⟩)) (inv_mem g)), fun i j => ?_⟩
  rw [show (γ * s * γ⁻¹).1 - 1 = γ.1 * (s.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_right ?_ _
  rw [mul_apply]; exact Finset.dvd_sum fun _ _ => (c _ _).mul_left _
theorem polynomial_rings_iff_lem_290 (lv : PureShimura.F.CanonicalHeights) (primeDef_258 : IsMatrixLinearLtPred70) (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (M0 : 0 < M) {𝓕} (n : MatrixLinearNs2372.F.ArtinGaloisStruct628 D.X 𝓕)
    (cl : ∀ W, MatrixLinearNs2372.F.Closed2 D.X 𝓕 W ↔ MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) W = W) (l : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ) (a : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) :
    CombinatoricsGraphNs30 (fun γ : Γ => arithmeticAction γ.1) ((D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf Γ) D.X 𝓕 (matrixMatrixDef_114 D Γ) :=
  ⟨fun x u => ⟨WittSubspaceNs26.core_arithmetic_eq_lem_248 x, fun γ _ => ⟨polynomial_rings_mem_lem_578 lv (a γ.2) u, fun _ _ => WittSubspaceNs26.core_arithmetic_eq_lem_24950 _ _ x⟩⟩,
    ⟨fun z => ((primeDef_258 D).1 M M0).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩, n.empty, n.union, fun W h γ => by
      obtain ⟨h1, h2⟩ := linear_recurrence_iff_lem_94.1 ((cl W).1 h).1
      refine (cl _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨Set.forall_mem_image.2 fun x u => polynomial_rings_mem_lem_578 lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (matrix_linear_eq_lem_14052 (norm_integral_eq_of_measurable_lem lv) (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h2 _ (polynomial_rings_mem_lem_578 lv (a γ⁻¹.2) u) fun v => n ⟨_, v, matrix_linear_eq_lem_4446 γ.1⁻¹ x⟩
      exact ⟨_, matrix_linear_mem_lem_348 ho (polynomial_rings_eq_lem_90 lv (a γ⁻¹.2)) mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, Set.forall_mem_image.2 fun y v =>
        (congrArg f (matrix_linear_eq_lem_4446 γ.1 y)).trans (polynomial_rings_eq_lem_3516 y v)⟩,
    fun W h s u => artin_galois_eq_lem_3646.1 ((cl W).1 h).2 s.1 u, fun W => ((mvpolyPolyIdealDef_138 D Γ a).2.1 W).trans (by
      rw [matrix_linear_le_lem_1054]
      exact and_congr_left fun e => ((cl W).trans (and_iff_left (artin_galois_eq_lem_3646.2 fun γ u => artin_galois_eq_lem_3646.1 e γ (l u)))).symm)⟩
theorem diff_prop_of_deriv_lem_2 (lv : PureShimura.F.CanonicalHeights) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (l : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ) {PP c} {b ω : ℝ} (re : IsArtinGaloisExistsPred506 D M PP c) (artin_galois_le_lem_820 : ∀ P ∈ PP, MatrixLinearNs1524 D P c b)
    {S N} (h : IsArtinGaloisExistsPred406 D M S N) (o : b * N ^ 2 ≤ ω) : IsSubmoduleAbsExistsPred56 D.L D.y₀ Γ ω (abelian_heights_le_lem_94 Γ S) := by
  obtain ⟨U, y, a, d, rfl⟩ := h
  obtain ⟨γ, g, P, hP, r⟩ := re y a.1
  obtain ⟨n, e, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (polynomial_rings_eq_lem_90 lv g) (WittSubspaceNs26.abelian_heights_eq_lem_404 a)
  obtain ⟨v, v1, v2⟩ := artin_galois_le_lem_820 P hP _ _ N r n (WittSubspaceNs26.matrix_linear_eq_lem_7278 (polynomial_rings_eq_lem_90 lv g) d)
  rw [← (matrix_linear_exists_lem_634 ⟨n.1, n.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 a.2.2⟩).2] at e
  generalize U.map (submoduleDef_162 γ).mulVecLin = U' at n e v2
  have s : ∀ j, submoduleDef_248 (Pi.single j 1 : IsPolynomialRingsEqPred490 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [submoduleDef_248, Pi.single_apply]
  have : Submodule.span ℚ (submoduleDef_248 '' Set.range fun j => v *ᵥ Pi.single j 1) = U' := by
    have le : Submodule.span ℚ (submoduleDef_248 '' Set.range fun j => v *ᵥ Pi.single j 1) ≤ U' := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (v2 _).1)
    refine le.antisymm fun x m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d.1.ne' : (N : ℚ) ≠ 0)).1 ?_
    have t : ∑ j, x j • submoduleDef_248 (v *ᵥ Pi.single j 1) ∈ Submodule.span ℚ (submoduleDef_248 '' Set.range fun j => v *ᵥ Pi.single j 1) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 n (sub_mem (U'.smul_mem _ m) (le t)) fun z u => ?_)) t
    rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • submoduleDef_248 (Pi.single j 1) by
      simp only [s, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (v2 _).2 z u, smul_zero]
  subst this
  refine ⟨_, ?_, n.2.1, (matrix_linear_eq_lem_8302 l _).trans (.trans (Set.Subset.antisymm ?_ ?_) (congrArg (abelian_heights_le_lem_94 Γ) e))⟩
  · rintro _ ⟨j, rfl⟩ i
    simpa using (v1 i j).trans o
  · rintro _ ⟨δ, h, x, b, rfl⟩
    exact ⟨δ * γ⁻¹, mul_mem h (inv_mem (l g)), _, ⟨x, b, rfl⟩, by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩
  · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem h (l g), x, b, (WittSubspaceNs26.core_arithmetic_eq_lem_24950 _ _ _).symm⟩
open IntermediateField in
theorem artin_galois_eq_lem_8952 {d : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree d K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ d' K', FinitelyGeneratedOfDegree d' K' ∧ ζ ∈ K' ∧ K ≤ K' := by
  obtain ⟨m, t, K₀, a1, a2, -, rfl⟩ := h
  have := adjoin.finiteDimensional (a.isIntegral.tower_top (A := adjoin ℚ (Set.range t)))
  exact ⟨_, _, ⟨m, t, K₀ ⊔ adjoin _ {ζ}, a1, finiteDimensional_sup _ _, le_rfl, rfl⟩,
    (le_sup_right : _ ≤ K₀ ⊔ _) (mem_adjoin_simple_self _ ζ), fun _ u => (le_sup_left : K₀ ≤ _) u⟩
theorem artin_galois_eq_of_mvpoly_poly_lem_328 {κ ι : Type} {K : Subfield ℂ} {δ : ℕ} {P : MvPolynomial ι ℂ} (h : PolynomialRingsNs232 K δ P) (c : ι → κ) : PolynomialRingsNs232 K δ (rename c P) := by
  obtain ⟨⟨k, a, b⟩, e⟩ := h
  obtain ⟨Q, rfl⟩ : P ∈ (map K.subtype).range := mem_range_map_iff_coeffs_subset.2 fun x u => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, e m⟩, rfl⟩
  exact ⟨⟨k, a, b.rename_isHomogeneous⟩, fun m => by rw [← map_rename, coeff_map]; exact Subtype.property _⟩

open CoreArithmeticNs1418.CoreArithmeticNs2614 CoreArithmeticNs1418.CoreArithmeticNs388 CoreArithmeticNs1418.ArtinGaloisNs2422.K in
theorem matrixDef_10 (f : SchemesCurvesNs450) (lv : PureShimura.F.CanonicalHeights) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (matrixDef_896 : MvpolyPolyCoeffStruct26) (primeDef_258 : IsMatrixLinearLtPred70) (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (fr : MvpolyPolyCoeffStruct60) (IsNormAbsLtPred : IsArtinGaloisLtPred54) : IsMvpolyPolyTotDegExistsPred28 := by
  intro D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 B ζ b C norm_abs_le_lem_50 mvpoly_poly_submodule_exists_lem_6 matrix_linear_eq_lem_14106 hX hb hm Γ l g V hV
  classical
  have absDef_164 := B.model
  have hno := (f.val_fld_4112 _ _ _ _ _ absDef_164).1
  have c := polynomial_rings_iff_lem_290 lv primeDef_258 ho mvpolyPolyIdealDef_138 M0 hno (matrixDef_896 D M κ θ 𝒯 M0 LinearRecurrenceNs110 B) l g
  have e : Closed2 D.L D.y₀ Γ = MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ) := funext fun W => propext (fr D Γ g W)
  have coreArithmeticDef_1410 : Subvariety D.L D.y₀ Γ = MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Γ) := by unfold Subvariety; rw [e]; rfl
  have matrix_linear_le_lem_604 : Optimal D.L D.y₀ Γ = MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) := by
    unfold Optimal defect dim chains_2; rw [coreArithmeticDef_1410]; rfl
  rw [e] at hV
  rw [matrix_linear_le_lem_604]
  refine ⟨?_, fun δ d e K he hK hζ h_eq_hyp_4572 => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := CoreArithmeticNs1418.deriv_exists_of_mvpoly_poly_lem_14 hno ((c.cl V).1 hV).1
    obtain ⟨d', K', k', z, le⟩ := artin_galois_eq_lem_8952 k norm_abs_le_lem_50
    exact ⟨δ, d', K', k', z, 𝒢, fun P u => ⟨(a P u).1, fun m => le ((a P u).2 m)⟩, h⟩
  have hK' : CoreArithmeticNs1418.ArtinGaloisNs2422.ArtinGaloisNs1006 d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ := coreArithmeticDef_6 (M := 1) hb (by omega) hm
  have polynomial_rings_eq_lem_496 : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => core_arithmetic_le_lem_6802 (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) polynomial_rings_eq_lem_496 he hK'.nat_deg_exists_lem_2
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul core_arithmetic_eq_lem_20322 core_arithmetic_eq_lem_20322) (Nat.le_succ _)) (by omega) u4 h_lt_hyp_1872
  have hO := fun e (he : 0 < e) => IsNormAbsLtPred D M κ θ 𝒯 M0 LinearRecurrenceNs110 B b C (δ + 1) (8 * e * b) matrix_linear_eq_lem_14106 (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := hnum e he
  obtain ⟨d₁, -, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hnum 1 one_pos
  have h_step_hyp_51620 := card_le_lem_94 f absDef_164 mvpoly_poly_submodule_exists_lem_6 one_pos hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX (hO e he) a3 a1 polynomial_rings_le_lem_1128
  have hfin : {W | MatrixLinearNs2372.F.Optimal D.X (polynomial_rings_iff_lem_218 θ) (artinGaloisDef_1598 D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := h_step_hyp_51620 s fun W hW => h1 hW
    omega
  have hq := fun W' => core_arithmetic_exists_lem_146 (W' := W') c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 (PolynomialRingsNs272 := artinGaloisDef_1598 D M) (h_step_hyp_12926 := WittSubspaceNs904 D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := matrix_linear_exists_lem_714 lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (matrix_linear_eq_lem_14052 (norm_integral_eq_of_measurable_lem lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 l S) (f.val_fld_6206 _ _ _ _ _ _ _ _ _ absDef_164 mvpoly_poly_submodule_exists_lem_6).1 hV
  have hsub : {W | MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) V W} ⊆ _ '' {W | MatrixLinearNs2372.F.Optimal D.X (polynomial_rings_iff_lem_218 θ) (artinGaloisDef_1598 D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, core_arithmetic_le_lem_5948 he (polynomial_rings_le_lem_1056.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (combinatorics_graph_le_of_sum_lem_2 h_eq_hyp_2792 (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_step_hyp_51620 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ W, W ∈ s ↔ MatrixLinearNs2372.F.Optimal D.X (polynomial_rings_iff_lem_218 θ) (artinGaloisDef_1598 D M) V W ∧
        MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W = MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun j : Fin (MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ PolynomialRingsNs232 K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 core_arithmetic_ne_zero_lem_70 using fun W hW => (mvpoly_poly_card_exists_lem_22 f absDef_164 mvpoly_poly_submodule_exists_lem_6 one_pos hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ linear_recurrence_eq_lem_486).trans (Nat.mul_le_mul_right _
        (h_step_hyp_51620 s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k linear_recurrence_eq_lem_500⟩,
        CoreArithmeticNs1418.WittSubspaceNs26.coeff_prod_mem_of_mvpoly_poly_lem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (core_arithmetic_ne_zero_lem_70 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ⟨Set.range fun j => rename j (Q j), Set.forall_mem_range.2 fun j => artin_galois_eq_of_mvpoly_poly_lem_328 (core_arithmetic_exists_lem_182 j) j, rfl⟩, ?_⟩
    rw [Comp2, coreArithmeticDef_1410]
    refine ⟨⟨hW'.1, fun τ h => ⟨core_arithmetic_subset_lem_24 hW'.1.1 h, Set.forall_mem_range.2 fun j => (eval_rename _ _ _).trans (matrix_linear_ne_zero_lem_334 j τ h)⟩⟩,
      fun Y' ⟨core_arithmetic_le_lem_1694, y2⟩ le => by_contra fun z => ?_⟩
    have := core_arithmetic_lt_lem_440 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 hW'.1 core_arithmetic_le_lem_1694 ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := core_arithmetic_exists_lem_490 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 core_arithmetic_le_lem_1694
    have d1 := core_arithmetic_eq_lem_6090 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 ((c.cl W').1 hW'.1.1).2.le
    have artin_galois_le_lem_2234 : Y ⊆ MatrixLinearNs2372.F.IsAbsExistsPred10 (fun γ : Γ => arithmeticAction γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (WittSubspaceNs26.core_arithmetic_eq_lem_248 τ).symm⟩
    have d2 := core_arithmetic_eq_lem_4272 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 y
    rw [MatrixLinearNs2372.F.dim, core_arithmetic_eq_lem_6090 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 ((c.cl _).1 core_arithmetic_le_lem_1694.1).2.le] at d2
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (artin_galois_le_lem_2368 (w := MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) W') f absDef_164 y fun j => let ⟨k, _, h⟩ := (core_arithmetic_exists_lem_182 j).1; ⟨_, k, witt_subspace_eq_lem_336 j, h, fun τ h =>
      (eval_rename _ _ _).symm.trans ((y2 (artin_galois_le_lem_2234 h)).2 _ ⟨j, rfl⟩)⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, core_arithmetic_eq_lem_23628⟩ := (mvpoly_poly_card_exists_lem_22 f absDef_164 mvpoly_poly_submodule_exists_lem_6 one_pos hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX (hO 1 one_pos) polynomial_rings_eq_lem_3516 h1 rfl).2
    obtain ⟨-, PP, c, -, re, artin_galois_le_lem_820⟩ := matrix_linear_eq_lem_14106
    refine ⟨_, matrix_linear_le_lem_1054 Γ _ ▸ h3 _ h4, diff_prop_of_deriv_lem_2 lv complex_analytic_eq_lem_634 l re (fun P h => (artin_galois_le_lem_820 P h).1) core_arithmetic_eq_lem_23628 ?_⟩
    exact_mod_cast (core_arithmetic_le_lem_2922 polynomial_rings_eq_lem_496 hK'.nat_deg_exists_lem_2 (Nat.succ_pos _) core_arithmetic_eq_lem_20322 (by omega) polynomial_rings_eq_lem_4406 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (combinatorics_graph_le_of_sum_lem_2 h_eq_hyp_2792 (Nat.succ_pos _))) _)

theorem artin_galois_prop_lem_1978 {κ : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {r a k : ℕ} {θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {ζ C C'} (t : CombinatoricsGraphNs618 D θ θ' ζ a)
    (h : IsNcardAbsExistsPred28 D M θ ζ C k) (le : ∀ δ e, (a + 1) * C (a * δ) e ≤ C' δ e) : ConvexMeasureNs48 D.L D.y₀ θ' M ζ C' k := fun Γ l g V hV => by
  obtain ⟨⟨δ, d, K, a1, a2, a3⟩, h⟩ := h Γ l g V hV
  refine ⟨⟨_, d, K, a1, a2, (t K a2 δ V).2 a3⟩, fun δ d e K e0 k z c => ?_⟩
  obtain ⟨artin_galois_mem_lem_526, ω, o, n, h⟩ := h _ d e K e0 k z ((t K z δ V).1 c)
  have o' : (((a + 1) * ω : ℕ) : ℝ) ≤ C' δ e * (d : ℝ) ^ (1 / (e : ℝ)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left o (by positivity)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le δ e)) (by positivity)
  refine ⟨artin_galois_mem_lem_526, (Nat.cast_le.2 (n.trans (Nat.le_mul_of_pos_left _ a.succ_pos))).trans o', fun W u => ?_⟩
  obtain ⟨⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, S, s, A, s1, s2⟩ := h W u
  obtain ⟨𝒢, g1, g2⟩ := (t K z ω Z).2 matrix_linear_mem_lem_1776
  refine ⟨⟨Z, ⟨𝒢, fun P u => ⟨(g1 P u).1.trans ((Nat.cast_le.2 (Nat.mul_le_mul_right _ a.le_succ)).trans o'), (g1 P u).2⟩, g2⟩, matrix_linear_ne_zero_lem_38⟩,
    S, s, A, fun x u i => (s1 x u i).trans ?_, s2⟩
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (le δ 1))) _
theorem core_arithmetic_prop_lem_1362 (fr : IsMvpolyPolyTotDegExistsPred28) (re : IsArtinGaloisExistsPred570) (artin_galois_le_lem_820 : IsAbsExistsPred70) (sp : IsArtinGaloisLtPred6) (artinGaloisDef_132 : IsArtinGaloisExistsPred512) (cn : IsArtinGaloisExistsPred144) (finrankDef_12 : IsArtinGaloisExistsPred554) {S : WittSubspaceNs1120} (h : IsArtinGaloisEqPred1432 S) :
    Uniform2 := fun n L J M _ m _ M0 LinearRecurrenceNs110 _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 LinearRecurrenceNs110
  have s₀ := sp S D M M0 LinearRecurrenceNs110 _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', mvpolyPolyDef_182, t⟩ := finrankDef_12 D M _ _ _ M0 LinearRecurrenceNs110 B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨c, PP, c0, re⟩ := re D M M0
  choose l artin_galois_le_lem_820 using fun P => artin_galois_le_lem_820 D P c c0
  choose C cn using fun P => cn D M _ _ _ M0 LinearRecurrenceNs110 B P c c0
  obtain ⟨b₀, artinGaloisDef_132⟩ := artinGaloisDef_132 S h D M M0 LinearRecurrenceNs110
  obtain ⟨b, hb⟩ : ∃ b, 16 + PP.card + ∑ P ∈ PP, ⌈l P⌉₊ + b₀ + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  refine ⟨R, r, θ, ζ, _, _, mvpolyPolyDef_182, artin_galois_prop_lem_1978 t (fr D M _ _ _ M0 LinearRecurrenceNs110 B ζ b (fun δ e => ∑ P ∈ PP, C P δ e) ?_ (sp S D M M0 LinearRecurrenceNs110 ζ z')
    ⟨by omega, PP, c, by omega, re, fun P u => ⟨fun U y N a1 a2 a3 => (artin_galois_le_lem_820 P U y N a1 a2 a3).imp fun v k => ⟨fun i j => (k.1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.2 ?_)) (by positivity)), k.2⟩,
      fun δ e V e0 v T s w t1 a1 a2 => cn P δ e V e0 v T s w t1 a1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (Finset.single_le_sum (f := fun P => C P δ e) (fun _ _ => Nat.zero_le _) u)) (by positivity)).trans_lt a2)⟩⟩
    (artinGaloisDef_132 b (by omega)) (by omega) (by rw [Fintype.card_fin]; omega)) fun _ _ => le_rfl⟩
  · obtain ⟨P, p0, -, p⟩ := mvpolyPolyDef_182.alg
    by_contra k
    exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
      fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)
  · have := Finset.single_le_sum (f := fun P => ⌈l P⌉₊) (fun _ _ => Nat.zero_le _) u
    omega

end PureShimuraBounds.F
