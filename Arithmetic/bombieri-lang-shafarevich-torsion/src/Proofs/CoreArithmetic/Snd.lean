import Proofs.AbelianHeights.CanonicalHeightsConvexMeasureLe
import Proofs.SchemesCurves.ArtinGaloisNs2868TacStep34
import Proofs.CoreArithmetic.CoreArithmeticNs2622FinrankExistsCard
import Proofs.MatrixLinear.CoreArithmeticNs2522IdealCardAbs
import Proofs.CoreArithmetic.CoreArithmeticNs896ArtinGaloisNs394
set_option autoImplicit false

open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix CanonicalHeights.P.ArtinGaloisNs2868 in
open Arithmetic2.AbelianHeights.RelativeForm (IsArtinGaloisExistsPred326) in
open CoreArithmeticNs2522.RelativeForm (matrixDef_636) in
theorem CanonicalHeights.P.snd (core_arithmetic_eq_lem_3584 : CanonicalHeights.IsMatrixDetExistsPred54) (combinatorics_graph_ne_zero_lem_162 : CanonicalHeights.IsMatrixNeZeroPred16) (norm_le_of_matrix_abs_lem_2 : CanonicalHeights.IsSumExistsPred130) (convex_measure_eq_lem_4656 : CanonicalHeights.IsMvpolyPolyMemPred14) : CanonicalHeights.IsLogNeZeroPred6 := by
  intro K _ A m c s
  have core_arithmetic_mem_lem_1062 := s.finrankDef_12.sg
  have h_eq_hyp_2422 := s.emb.tr.sg
  obtain ⟨Λ, hΛ, idealDef_134⟩ := witt_subspace_iff_lem_84 core_arithmetic_mem_lem_1062
  obtain ⟨P, hP⟩ := core_arithmetic_mem_lem_1062.polynomial_rings_prop_lem_1754
  obtain ⟨P₀, hP₀⟩ := CoreArithmeticNs146.mvpoly_poly_coeff_ne_zero_lem h_eq_hyp_2422
  have on : ∀ z, ∃ b, convex_measure_exists_lem_240 s.W b = z := hP ▸ P.surjective
  have ad : ∀ a b, convex_measure_exists_lem_240 s.W (a + b) = convex_measure_exists_lem_240 s.W a + convex_measure_exists_lem_240 s.W b := hP ▸ map_add P
  have artin_galois_le_lem_2234 : ∀ a b, convex_measure_exists_lem_240 s.W (a - b) = convex_measure_exists_lem_240 s.W a - convex_measure_exists_lem_240 s.W b := hP ▸ map_sub P
  have matrixLinearDef_666 : ∀ a b : PolynomialRingsStruct384 (Fin (8 * A.dim)), linear_recurrence_eq_of_computable_lem (a - b) = linear_recurrence_eq_of_computable_lem a - linear_recurrence_eq_of_computable_lem b := map_sub (CoreArithmeticNs146.matrix_linear_iff_lem_120 _)
  have hD : Dense (Set.range fun a => convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem a)) := hP ▸ P.surjective.denseRange.comp (CoreArithmeticNs2622.den _) P.continuous
  obtain ⟨prodDef_92, Θ, h_tot_deg_le_hyp_18, h_step_hyp_22904, h_step_hyp_30912, hΘ⟩ := fourCycleEndpoints core_arithmetic_eq_lem_3584 c s.emb.tr
  obtain ⟨ψ, h1, h2, -⟩ := norm_le_of_matrix_abs_lem_2 K A m c s
  obtain ⟨a, sh⟩ := s.wittSubspaceDef_454
  obtain ⟨χ, hχ, h_step_hyp_56056⟩ := polynomial_rings_mem_lem_2 (P₀.toLinearMap.toAddMonoidHom.comp (CoreArithmeticNs146.matrix_linear_iff_lem_120 _).toAddMonoidHom) (fun b => convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem b)) s.φ
    (fun i => (s.un.iso.lin i).imp fun N o b => (hP₀ _).symm.trans (o b)) ((0 : Fin 4).natAdd 4) (fun j : Fin 4 => j.castAdd 4) (a 0)
  obtain ⟨X, N, x1, core_arithmetic_le_lem_5742⟩ := ArtinGaloisNs2868.ext core_arithmetic_mem_lem_1062 h_eq_hyp_2422 (f := χ) (h_step_hyp_56056.imp fun N o b => (hP₀ _).trans (o b))
  obtain ⟨Y, N', core_arithmetic_le_lem_1694, y2⟩ := ArtinGaloisNs2868.ext h_eq_hyp_2422 core_arithmetic_mem_lem_1062 (h1 4).1.1
  have idealDef_14 : ∀ v, X (Y v) = v := CoreArithmeticNs146.den (X ∘ₗ Y) .id fun v => by
    obtain ⟨b, hb⟩ := s.un.combinatorics_graph_eq_lem_462 (Pi.single 4 v)
    have e := h2 b
    simp only [hb] at e
    rw [ArtinGaloisNs2868.mvpoly_poly_eq_lem] at e
    show X (Y (linear_recurrence_eq_of_computable_lem v)) = linear_recurrence_eq_of_computable_lem v
    rw [core_arithmetic_le_lem_1694, x1, ← e, hχ]
    simp only [hb]
    rw [card_prod_ne_zero_lem]
  have jx : ∀ b, s.j (X (linear_recurrence_eq_of_computable_lem b)) = SchemesCurvesNs36.ArtinGaloisNs1088.map (IsIntegralExistsPred A) s.e rfl (s.π (χ b)) := fun b => by rw [x1, s.matrix_linear_eq_lem_6810]
  have card_le_lem_444 : ∀ b ∈ CoreArithmeticNs1946 _, s.j (X b) = 0 := fun b o => by
    obtain ⟨b, rfl⟩ := CoreArithmeticNs146.polynomial_rings_eq_lem_38 o
    rw [jx, hχ, AddMonoidHom.mem_ker.1 ((sh b).1 (CoreArithmeticNs146.mvpolyPolyDef_42.1 o) 0).2, map_zero]
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ v, s.j v = 0 → Y v ∈ CoreArithmeticNs1946 _ := fun v o => by
    obtain ⟨b, rfl⟩ := CoreArithmeticNs146.polynomial_rings_eq_lem_38 (s.emb.tr.ker.1 o)
    rw [core_arithmetic_le_lem_1694]
    exact CoreArithmeticNs146.mvpolyPolyDef_42.2 ((h1 4).1.2 b (SchemesCurvesNs36.inj_prop_lem_106 (IsIntegralExistsPred A) s.e rfl ((s.matrix_linear_eq_lem_6810 b).trans (o.trans (map_zero _).symm))))
  choose mvpoly_poly_le_of_submodule_lem hl using prodDef_92
  refine ⟨X, fun a => Y (mvpoly_poly_le_of_submodule_lem a), fun a => (congrArg s.j (idealDef_14 _)).trans (hl a), fun v => ⟨Y v, idealDef_14 v⟩, fun σ fx => ?_⟩
  obtain ⟨γ, hγ⟩ := tensor_liouville_le_lem_2 s.k s.e fx
  have k : ∀ z ∈ K, σ (s.e z) = s.e z := fun z o => fx ⟨z, s.le o⟩
  have v1 : ∀ b b', ArtinGaloisNs818 σ (CoreArithmeticNs1168.K.suppCoeffDef 4 s.W b) (CoreArithmeticNs1168.K.suppCoeffDef 4 s.W b') ↔ ArtinGaloisNs818 σ (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W b)) (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W b')) := fun b b' => by
    rw [core_arithmetic_mem_lem_1062.complex_analytic_eq_lem_190, core_arithmetic_mem_lem_1062.complex_analytic_eq_lem_190]
    exact artin_galois_iff_lem_26 (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have lv : matrixDef_636 s.W = CoreArithmeticNs1168.K.suppCoeffDef 4 s.W := funext fun b => funext fun i => CoreArithmeticNs2522.matrix_linear_eq_lem_9638 core_arithmetic_mem_lem_1062.1 4 _ i
  have v2 : ∀ b b', IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ b b' ↔ ArtinGaloisNs818 σ (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W b)) (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W b')) := fun b b' => by
    rw [lv]
    exact v1 b b'
  have v3 : ∀ b b', ConvexMeasureNs1122 (polynomialRingsDef_1212 4 s.ε s.θ b') (γ ∘ polynomialRingsDef_1212 4 s.ε s.θ b) → ArtinGaloisNs818 σ (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem b))) (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem b'))) := fun b b' o => by
    have e : ∀ b, CoreArithmeticNs1168.K.suppCoeffDef 4 s.W (linear_recurrence_eq_of_computable_lem b) = s.κ • (s.e ∘ polynomialRingsDef_1212 4 s.ε s.θ b) := fun b => funext (CoreArithmeticNs1650.CoreArithmeticNs896.core_arithmetic_eq_lem_1276 s.finrankDef_12 b)
    have h_ne_zero_hyp_520 : s.κ ≠ 0 := left_ne_zero_of_smul ((e b).symm.trans_ne ((witt_subspace_eq_lem_3548 core_arithmetic_mem_lem_1062).ne _))
    rw [← v1, e, e, artin_galois_iff_lem_26 h_ne_zero_hyp_520 h_ne_zero_hyp_520]
    exact mvpoly_poly_exists_of_ideal_prime_lem hγ o
  have tor : ∀ n : ℕ, n ≠ 0 → ∃ U : PolynomialRingsStruct384 (Fin (8 * A.dim)) →ₗ[ℚ] PolynomialRingsStruct384 (Fin (8 * A.dim)), ∀ b, n • b ∈ MatrixLinearNs2444 _ →
      ArtinGaloisNs818 σ (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem b))) (abelianHeightsDef_556 4 s.W (convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem (U b)))) ∧ CanonicalHeights.galois_mem_lem_4 s.le γ • s.π (χ b) = s.π (χ (U b)) := fun n n0 => by
    obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := s.law γ n n0
    refine ⟨U, fun b o => ⟨v3 _ _ ⟨1, one_ne_zero, ((combinatorics_graph_ne_zero_lem_162 _ _ _ _ _ _ s.finrankDef_12 s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ n U _ n0 u1 core_arithmetic_eq_lem_20322 o).symm.trans
      (one_smul _ _).symm⟩, ?_⟩⟩
    rw [hχ, hχ]
    exact sum_eq_lem_4 s.π (AddMonoidHom.mk' (fun P : CoreArithmeticNs1034 A => CanonicalHeights.galois_mem_lem_4 s.le γ • P) (smul_add _)) (a 0) (wittMvpolyPolyDef_84 b o _) fun j => wittMvpolyPolyDef_84 b o _
  have g1 : ArtinGaloisNs636 Λ fun z => Θ (N *ᵥ z) := ⟨h_tot_deg_le_hyp_18.comp (cont_eq_of_diff_matrix_lem N), fun _ => h_step_hyp_22904 _, fun z l o => by
    obtain ⟨z, rfl⟩ := on z
    obtain ⟨l, rfl⟩ := on l
    show ∃ c : ℂ, Θ (N *ᵥ _) = c • Θ (N *ᵥ _)
    rw [← ad, ← core_arithmetic_le_lem_5742, ← core_arithmetic_le_lem_5742]
    exact h_step_hyp_30912 _ _ (by rw [map_add, map_add, card_le_lem_444 l ((hΛ l).1 o), add_zero])⟩
  have g2 : ArtinGaloisNs636 Λ fun z => abelianHeightsDef_556 4 s.W (N' *ᵥ (N *ᵥ z)) := ⟨idealDef_134.diff.comp ((cont_eq_of_diff_matrix_lem N').comp (cont_eq_of_diff_matrix_lem N)), fun _ => idealDef_134.ne _, fun z l o => (idealDef_134.inj _ _).2 (by
    obtain ⟨l, rfl⟩ := on l
    rw [mulVec_add, mulVec_add, add_sub_cancel_left, ← core_arithmetic_le_lem_5742, ← y2]
    exact (hΛ _).2 (matrix_linear_eventually_of_submodule_lem_4 _ (card_le_lem_444 l ((hΛ l).1 o))))⟩
  have linear_recurrence_eq_lem_486 := sum_eq_lem_20 (σ := σ) (tac_step_34 idealDef_134) idealDef_134.diff idealDef_134.ne idealDef_134.inj hD g1 g1 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show ArtinGaloisNs818 σ (Θ (N *ᵥ convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem b))) (Θ (N *ᵥ convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem (U b))))
    rw [← core_arithmetic_le_lem_5742, ← core_arithmetic_le_lem_5742, hΘ σ k, jx, jx, schemes_curves_eq_lem_2542 (IsIntegralExistsPred A) k (CanonicalHeights.galois_mem_lem_4 s.le γ) hγ, (hU b o).2])
  have linear_recurrence_eq_lem_500 := sum_eq_lem_20 (σ := σ) (tac_step_34 idealDef_134) idealDef_134.diff idealDef_134.ne idealDef_134.inj hD g2 g2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show ArtinGaloisNs818 σ (abelianHeightsDef_556 4 s.W (N' *ᵥ (N *ᵥ convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem b)))) (abelianHeightsDef_556 4 s.W (N' *ᵥ (N *ᵥ convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem (U b)))))
    rw [← core_arithmetic_le_lem_5742, ← core_arithmetic_le_lem_5742, ← y2, ← y2, x1, x1, core_arithmetic_le_lem_1694, core_arithmetic_le_lem_1694]
    exact v3 _ _ (convex_measure_eq_lem_4656 K A m c s _ (h1 4).1 γ _ _ (hU b o).2))
  have c1 : ∀ b, ∃ b', IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ b b' := fun b => by
    obtain ⟨z, hz⟩ := (linear_recurrence_eq_lem_486 (convex_measure_exists_lem_240 s.W b)).1
    obtain ⟨b', rfl⟩ := on z
    exact ⟨b', (v2 _ _).2 hz⟩
  have matrix_linear_eq_lem_12938 : ∀ b b', IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ b b' → val_lt_lem_128 (IsIntegralExistsPred A) k (s.j (X b)) = s.j (X b') := fun b b' o => by
    rw [← hΘ σ k, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742]
    exact (linear_recurrence_eq_lem_486 _).2 _ ((v2 _ _).1 o)
  refine ⟨c1, fun b b' d d' o o' => ?_, fun b b' o => ⟨RingHom.ext fun z => k z z.2, matrix_linear_eq_lem_12938 b b' o⟩, fun p p' ⟨_, o⟩ => ?_⟩
  · rw [v2, artin_galois_le_lem_2234, artin_galois_le_lem_2234]
    refine ArtinGaloisNs2868.core_arithmetic_prop_lem_12 (tac_step_34 idealDef_134) idealDef_134.diff idealDef_134.ne idealDef_134.inj hD ?_ ((v2 _ _).1 o) ((v2 _ _).1 o')
    rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨n, n0, o⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    obtain ⟨n', h_ne_zero_hyp_1888, o'⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 d
    obtain ⟨U, hU⟩ := tor (n * n') (mul_ne_zero n0 h_ne_zero_hyp_1888)
    have w : (n * n') • b ∈ MatrixLinearNs2444 _ := by rw [mul_comm n, mul_smul]; exact nsmul_mem o _
    have w' : (n * n') • d ∈ MatrixLinearNs2444 _ := by rw [mul_smul]; exact nsmul_mem o' _
    have := (hU (b - d) (by rw [smul_sub]; exact sub_mem w w')).1
    rw [map_sub, matrixLinearDef_666, matrixLinearDef_666, artin_galois_le_lem_2234, artin_galois_le_lem_2234] at this
    exact ⟨_, _, (hU b w).1, (hU d w').1, this⟩
  · obtain ⟨b', q⟩ := c1 (Y (mvpoly_poly_le_of_submodule_lem p))
    have e0 := matrix_linear_eq_lem_12938 _ _ q
    rw [idealDef_14] at e0
    have e := (congrArg (val_lt_lem_128 (IsIntegralExistsPred A) k) (hl p)).symm.trans e0
    have r : ArtinGaloisNs818 σ (abelianHeightsDef_556 4 s.W (N' *ᵥ (N *ᵥ convex_measure_exists_lem_240 s.W (Y (mvpoly_poly_le_of_submodule_lem p))))) (abelianHeightsDef_556 4 s.W (N' *ᵥ (N *ᵥ convex_measure_exists_lem_240 s.W b'))) := (linear_recurrence_eq_lem_500 _).2 _ ((v2 _ _).1 q)
    rw [← core_arithmetic_le_lem_5742, ← core_arithmetic_le_lem_5742, idealDef_14, ← y2, ← y2] at r
    refine (v2 _ _).2 (r.right ((idealDef_134.inj _ _).2 ?_))
    show convex_measure_exists_lem_240 s.W (Y (X b')) - convex_measure_exists_lem_240 s.W (Y (mvpoly_poly_le_of_submodule_lem p')) ∈ Λ
    rw [← artin_galois_le_lem_2234, hΛ, ← map_sub]
    exact matrix_linear_eventually_of_submodule_lem_4 _ ((map_sub s.j _ _).trans (sub_eq_zero.2 (e.symm.trans (Eq.trans o (hl p').symm))))
