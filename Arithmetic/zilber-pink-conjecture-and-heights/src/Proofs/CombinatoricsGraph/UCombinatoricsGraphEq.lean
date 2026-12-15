import Proofs.ArtinGalois.GArtinGalois2418

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.AbelianHeightsNs16 Matrix Set PureShimuraBounds.U.CoreArithmeticNs1482 PureShimuraBounds.K

theorem combinatorics_graph_eq_lem_5934 (lv : F.CanonicalHeights) (D : PolynomialRingsNs280) {i : ℕ} (l : 3 ^ (D.n * D.n) ≤ i) : WittSubspaceNs16 D.L D.y₀ (core_arithmetic_eq_of_matrix_lem_476 D.L D.y₀ 3) i := by
  classical
  refine ⟨fun γ g => polynomial_rings_eq_lem_90 lv (M := 3) g, Finset.univ.image fun m : Fin D.n × Fin D.n → ZMod 3 => Classical.epsilon fun t : matrixLinearDef_768 D.n =>
    IsMatrixLinearEqPred634 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = m, Finset.card_image_le.trans (by simpa using l),
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun p => (γ.1 p.1 p.2 : ZMod 3)), ?_⟩⟩
  suffices k : ∀ t : matrixLinearDef_768 D.n, (IsMatrixLinearEqPred634 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) =
      fun p => (γ.1 p.1 p.2 : ZMod 3)) → t⁻¹ * γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 from k _ (Classical.epsilon_spec (p := fun t : matrixLinearDef_768 D.n => IsMatrixLinearEqPred634 D.L D.y₀ t ∧
        (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = fun p => (γ.1 p.1 p.2 : ZMod 3)) ⟨γ, g, rfl⟩)
  rintro t ⟨a, b⟩
  refine ((lv D 3).1 _).2 ⟨polynomial_rings_eq_lem_90 lv (mul_mem (inv_mem (matrix_linear_iff_lem_886 lv a)) (matrix_linear_iff_lem_886 lv g)), fun i j => ?_⟩
  rw [Units.val_mul, ← t.inv_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun b (k, j))) _
theorem combinatorics_graph_eq_lem_3788 {n : ℕ} {L : MatrixMatrixSumStruct n} {J Γ} {c c' : ℕ → ℕ} (h : OptimalBound L J Γ c) (l : ∀ δ, c δ ≤ c' δ) : OptimalBound L J Γ c' :=
  fun V v => ⟨(h V v).1, fun δ u => let ⟨a, b, d⟩ := (h V v).2 δ u; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z =>
    ⟨z.1.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t.2⟩, z.2⟩⟩⟩
theorem combinatorics_graph_le_lem_440 {b t x : ℕ} (h : b ≤ t) (l : x ≤ ack 21 t) : A 1 (x + b) ≤ ack 21 (t + 2) := by
  have := lt_ack_right 21 t
  refine (ack_le_ack (show 6 ≤ 20 by omega) (le_trans ?_ ((ack_mono_left _ (show 2 ≤ 20 by omega)).trans_eq
    (ack_succ_succ 20 t).symm))).trans_eq (ack_succ_succ 20 (t + 1)).symm
  simp only [ack_two]
  change _ ≤ 2 * ack 21 t + 3
  omega
theorem abs_le_lem_1068 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (h : ∀ R, ContainsSpecialLinear R → F R ≤ ack 18 R) {a y : ℕ} (b : ContainsSpecialLinear a) (l : a + 99 ≤ y) (m : ℕ) :
    (fun d => IsCombinatoricsGraphLePred60 F (d + a))^[m] y ≤ ack 21 (y + m) := by
  induction m with
  | zero => exact (lt_ack_right _ _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := lt_ack_right 21 (y + m)
    obtain ⟨z, e⟩ : ∃ z, ack 21 (y + m) = z + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have b' : ContainsSpecialLinear (z + 1 + a) := b.trans le_add_self
    have k : ∀ j, (coreArithmeticDef_1832 g b').convex_measure_le_lem_54 j ≤ ack 19 (z + 1 + a + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
      ((coreArithmeticDef_1832 g b').computable_eq_lem_30 j).trans_le ((h _ ((coreArithmeticDef_1832 g b').abs_lt_lem_418 j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
    refine (g.mono.iterate 99 (Nat.add_le_add_right (ih.trans_eq e) a)).trans ((k 99).trans (((ack_mono_right 19 (le_trans ?_
      (ack_mono_left z (show 2 ≤ 20 by omega)))).trans_eq (ack_succ_succ 19 z).symm).trans_eq
        ((congrArg (ack 20) e.symm).trans (ack_succ_succ 20 _).symm)))
    simp only [ack_two]
    omega

theorem polynomial_rings_mem_lem_534 (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (lv : F.CanonicalHeights) (sp : InjStruct50) (polyIdealPrimeDef : CardStruct106) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) : U.IsArtinGaloisEqPred972 := fun core_arithmetic_ne_zero_lem_632 artin_galois_eq_lem_7748 core_arithmetic_le_lem_1308 primeDef_258 mv F ok artin_galois_le_lem_818 n L J Γ s m matrix_linear_le_lem_2338 i => by
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i := fun i => le_self_add.trans ((coreArithmeticDef_1832 g b).up (Nat.zero_le i))
  have matrix_linear_exists_lem_1100 : ∀ i, ConvexMeasurePermNs L ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) := fun i => ⟨matrix_linear_le_lem_2338.1.trans (o i), fun a j k => (matrix_linear_le_lem_2338.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ok.sumDef_200 n L _ b (matrix_linear_exists_lem_1100 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ mvpolyPolyDef_950⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : ArtinGaloisNs818 D ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨(coreArithmeticDef_1832 g b).abs_lt_lem_418 1, matrix_linear_exists_lem_1100 1, core_arithmetic_eq_lem_9840⟩
  have l : ConvexMeasureSitesNs 3 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  obtain ⟨S, N, core_arithmetic_le_lem_4224⟩ := artin_galois_exists_lem_848 ok.finrankDef_12
  have up : ∀ j, F ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (2 + j) := fun j => ((coreArithmeticDef_1832 g b).computable_eq_lem_30 1).ge.trans (coreArithmeticDef_1832 g b).up
  have u0 := fun j => (ok.matrixLinearDef_1292.1.linear_recurrence_eq_lem_96 _).trans (up j)
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := N.nm D 3 _ sd l
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) ((S.C D).r 3) 2 := ⟨n1.trans (u0 0)⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) D.n 0 := ⟨(matrix_linear_exists_lem_1100 0).1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (A 27 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2)) 5 := ⟨abs_sum_eq_lem_10 g b 2 3 le_rfl⟩
  have mvpolyPolyDef_182 := ((S.C D).base 3 three_pos dvd_rfl).1.model
  obtain ⟨α, a1, a2, a3⟩ := G.artin_galois_exists_lem_744 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.matrixLinearDef_1292 D D α 0 3 3 _ sd sd l l a1 (fun _ => artin_galois_le_lem_174 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have dg := ArtinGaloisNs298.A.ArtinGaloisNs3186.mono ((ArtinGaloisNs298.A.computable_eq_lem_1272 fx mvpolyPolyDef_182 (δ := (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 6) (mvpoly_poly_exists_lem_76 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 2) (absDef _ _ _) (absDef _ _ _) polyIdealPrimeDef matrixMatrixDef_114
    (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 gp (u0 0)) mvpolyPolyDef_182) (absDef _ _ _) (absDef _ _ _) (V := D.X) ⟨∅, nofun, by simp⟩).2 _
      ⟨⟨((sp S D).sub _ (sp S D).top).1, subset_rfl⟩, fun _ u _ => u.2⟩) (ω' := (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) (by rw [ArtinGaloisNs298.A.IsCoreArithmeticLePred110]; exact absDef _ _ _)
  have f1 : Monotone fun d => IsCombinatoricsGraphLePred60 F (d + (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := fun _ _ h => g.mono.iterate 99 (Nat.add_le_add_right h _)
  have f2 : Monotone fun δ => (fun d => IsCombinatoricsGraphLePred60 F (d + (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1))^[3 * (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15 + 9] (δ + (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) :=
    fun _ _ h => f1.iterate _ (Nat.add_le_add_right h _)
  obtain ⟨a, x1, r, θ, ζ, -, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := artin_galois_le_lem_818 D _ 3 _ sd (core_arithmetic_le_lem_4224 D) l
  obtain ⟨core_arithmetic_le_lem_1694, T, y2, h_val_hyp_172⟩ := ((mv _ _ J m _ mvpolyPolyDef_950).1 Γ s id).1 i
  refine ((mv _ _ J m _ mvpolyPolyDef_950).1 Γ s _).2 (combinatorics_graph_eq_lem_3788 (primeDef_258 _ _ _ D.mem _ Γ _ _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) (combinatorics_graph_eq_lem_5934 lv D (absDef _ _ _)) ⟨core_arithmetic_le_lem_1694, T, y2.trans (o 15), h_val_hyp_172⟩
    (fun _ _ h => ack_mono_right 6 (Nat.add_le_add_right (f2 h) _)) (core_arithmetic_le_lem_1308 D _ _ _ r θ ζ a ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15)
      ⟨n1.trans (u0 13), polynomial_rings_not_lem_24.imp fun _ k => ⟨k.1.trans (u0 13), k.2⟩, convexMeasureDef_106, artin_galois_le_lem_3056 polynomial_rings_le_lem_1608 (u0 13), polynomial_rings_le_lem_1756⟩ (x1.trans (up 13)) f2 (G.mvpoly_poly_eq_lem_1026 core_arithmetic_le_lem_5742 (up 13)) core_arithmetic_le_lem_5916
      (artin_galois_eq_lem_7748 D _ _ _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) (absDef _ _ _) dg f1 (fun x => (core_arithmetic_le_lem_2526 g (by omega) x).trans (g.mono.iterate 99 le_self_add))
        (core_arithmetic_ne_zero_lem_632 F ok D _ _ sd (core_arithmetic_le_lem_4224 D))))) fun δ => ?_)
  have b' : ContainsSpecialLinear (δ + s + 65536) := le_add_self
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b') ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) 15 := ⟨g.mono.iterate 15 (Nat.add_le_add_right le_add_self _)⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b') δ 0 := ⟨le_self_add.trans le_self_add⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b') (A 1 (δ + (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15)) 17 := ⟨abs_sum_eq_lem_10 g b' 16 1 (absDef _ _ _)⟩
  refine (combinatorics_graph_le_lem_440 (by omega) (combinatorics_graph_le_lem_440 (by omega) (abs_le_lem_1068 g ok.matrixLinearDef_1292.2 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 1) ((absDef (coreArithmeticDef_1832 g b) _ 15).trans le_add_self) _))).trans
    ((ack_mono_right 21 (((absDef (coreArithmeticDef_1832 g b') _ 99).trans (G.artin_galois_le_lem_3654 g ok.matrixLinearDef_1292.2 _ b')).trans ?_)).trans_eq (ack_succ_succ 21 _).symm)
  exact ((ack_mono_right 20 (le_trans (by omega) (add_add_one_le_ack 21 (δ + s)))).trans_eq (ack_succ_succ 20 _).symm).trans
    (ack_succ_right_le_ack_succ_left 21 _)

end PureShimuraBounds.U
