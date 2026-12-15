module

public import Proofs.CoreArithmetic.CoreArithmeticNs2870CoreArithmetic1350

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinDedekindLSeries.CombinatoricsGraphNs508
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem core_arithmetic_eq_lem_782 (N : ℕ) (y : 𝓞 L) (j : D) : b.repr ((N : 𝓞 L) * y) j = (N : ℤ) * b.repr y j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem combinatorics_graph_eq_lem_5800 (G : CoreArithmeticNs3528 b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (a : convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n)) (h : convexMeasureDef_696 D M') :
    CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM (a, h) =
      zmodDef_370 b (G.M 0) (core_arithmetic_iff_lem_206 b a + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * core_arithmetic_iff_lem_206 b h) := by
  funext j
  rw [CoreArithmeticNs2870.coreArithmeticDef_1350, CoreArithmeticNs1058.zmod_eq_lem_994]
  have e : ((G.q₀ : ℕ) ^ G.n : 𝓞 L) = (((G.q₀ : ℕ) ^ G.n : ℕ) : 𝓞 L) := by push_cast; rfl
  simp only [zmodDef_370, e, map_add, Finsupp.add_apply, core_arithmetic_eq_lem_782, artin_galois_eq_lem_6138]
  push_cast
  rfl

theorem zmod_dvd_lem_20 (G : CoreArithmeticNs3528 b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (y : convexMeasureDef_696 D (G.M 0)) (j : D) :
    ((CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM).symm y).1 j =
      ZMod.castHom (hM ▸ dvd_mul_right _ _ : (G.q₀ : ℕ) ^ G.n ∣ G.M 0) _ (y j) := by
  set p := (CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM).symm y
  have hy : y = CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM p := (Equiv.apply_symm_apply _ y).symm
  rw [hy, CoreArithmeticNs2870.coreArithmeticDef_1350, CoreArithmeticNs1058.zmod_eq_lem_994, map_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem combinatorics_graph_dvd_lem_28 (G : CoreArithmeticNs3528 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    ∃ B : ℕ, (G.q₀ : ℕ) ^ G.n ∣ B ∧ G.artinGaloisDef_44 = (B : 𝓞 L) := by
  refine ⟨∑ k ∈ Finset.range G.n, G.s ^ k * (G.q₀ : ℕ) ^ (G.n - k), Finset.dvd_sum fun k hk => ?_, ?_⟩
  · have hk : k ≤ G.n := (Finset.mem_range.1 hk).le
    have h1 : (G.q₀ : ℕ) ^ k ∣ G.s ^ k := by
      rw [CoreArithmeticNs3528.s, ← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left k (by have := G.abs_le_lem_1178; omega))
    have h2 : (G.q₀ : ℕ) ^ G.n = (G.q₀ : ℕ) ^ k * (G.q₀ : ℕ) ^ (G.n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2]
    exact mul_dvd_mul_right h1 _
  · unfold CoreArithmeticNs3528.artinGaloisDef_44 CoreArithmeticNs3528.prodDef_2
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hπ, Finset.prod_const, Nat.card_Ico]

theorem combinatorics_graph_eq_lem_3066 (G : CoreArithmeticNs3528 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M']
    [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : towerBound) :
    ((CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM).symm (CoreArithmeticNs562.top G j ω)).1 =
      ((CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM).symm (CoreArithmeticNs562.top G 0 ω)).1 := by
  obtain ⟨B, hB, hbe⟩ := combinatorics_graph_dvd_lem_28 G hπ
  have hS : (G.q₀ : ℕ) ^ G.n ∣ G.S :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left G.n (by have := G.abs_le_lem_1178; omega))
  have key : ∀ i : ℕ, ∀ d : D, ((CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM).symm (CoreArithmeticNs562.top G i ω)).1 d =
      ((b.repr (CoreArithmeticNs562.lam G ω) d : ℤ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
    intro i d
    rw [zmod_dvd_lem_20]
    simp only [CoreArithmeticNs562.top, zmodDef_370, map_intCast, hbe, map_add, Finsupp.add_apply, core_arithmetic_eq_lem_782]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 hB, (ZMod.natCast_eq_zero_iff _ _).2 hS]
    ring
  funext d
  rw [key j d, key 0 d]

theorem combinatorics_graph_exists_lem_296 (G : CoreArithmeticNs3528 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ∃ (g : ℕ → convexMeasureDef_312) (E : towerBound → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n)) (H : Fin 2 → towerBound → convexMeasureDef_696 D M'),
      (∀ j < G.N, (∀ k < G.n, convex_measure_eq_lem_1760 (g j) (G.X k) = fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ∧
        convex_measure_eq_lem_1760 (g j) G.Z = G.MatrixLinearNs332 j) ∧
      MatrixLinearNs1134 (fun ω => (E ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j.1) (fun ω => zmodDef_370 b (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠
        zmodDef_370 b (G.M 0) (core_arithmetic_iff_lem_206 b (E ω) + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * core_arithmetic_iff_lem_206 b (H j ω))) ≤
        2 * G.n * Fintype.card D / G.u := by
  classical
  have hg : ∀ j : ℕ, ∃ g : convexMeasureDef_312, j < G.N →
      (∀ k < G.n, convex_measure_eq_lem_1760 g (G.X k) = fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ∧
        convex_measure_eq_lem_1760 g G.Z = G.MatrixLinearNs332 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := CoreArithmeticNs562.log_sum_ne_zero_lem G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  refine ⟨g, CoreArithmeticNs2870.coreArithmeticDef_2732 G M' hM, fun j => CoreArithmeticNs2870.coreArithmeticDef_1394 G M' hM j.1,
    fun j hj => hg j hj, CoreArithmeticNs2870.artin_galois_prop_lem_2910 G hπ hN hn M' hM, ?_⟩
  intro j
  have hj : j.1 < G.N := by rw [hN]; exact j.2
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  have hd : (1 : ℝ) ≤ Fintype.card D := by
    have : Nonempty D := b.index_nonempty
    exact_mod_cast Fintype.card_pos
  calc card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j.1) (fun ω => zmodDef_370 b (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠
        zmodDef_370 b (G.M 0) (core_arithmetic_iff_lem_206 b (CoreArithmeticNs2870.coreArithmeticDef_2732 G M' hM ω) +
          ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * core_arithmetic_iff_lem_206 b (CoreArithmeticNs2870.coreArithmeticDef_1394 G M' hM j.1 ω)))
      ≤ card_abs_prod_le_lem (fun ω => ∃ k ∈ Finset.range G.n, core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j.1 ω))) ≠
          core_arithmetic_iff_lem_206 b (G.X k ω) + G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j.1 ω)) := by
        refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem => ?_
        by_contra hno
        push_neg at hno
        apply coeff_ne_zero_of_val_lem
        have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * core_arithmetic_iff_lem_206 b (G.X k ((g j.1).1.symm ω)) =
            (G.s : 𝓞 L) ^ k * core_arithmetic_iff_lem_206 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j.1 ω) := by
          intro k hk
          have h1 : G.X k ((g j.1).1.symm ω) = coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j.1 ω)) :=
            congrFun ((hg j.1 hj).1 k (Finset.mem_range.1 hk)) ω
          rw [h1, hno k hk]
          ring
        have IsConvexMeasureExistsPred82 : G.Z ((g j.1).1.symm ω) = G.MatrixLinearNs332 j.1 ω := congrFun (hg j.1 hj).2 ω
        have hsum : CoreArithmeticNs562.lam G ((g j.1).1.symm ω) + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.Z ((g j.1).1.symm ω)) =
            CoreArithmeticNs562.lam G ω + G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j.1 ω) + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j.1 ω) := by
          unfold CoreArithmeticNs562.lam
          rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, IsConvexMeasureExistsPred82]
          unfold CoreArithmeticNs3528.artinGaloisDef_44
          rw [Finset.sum_mul]
        show zmodDef_370 b (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ((g j.1).1.symm ω)) = _
        rw [CoreArithmeticNs562.core_arithmetic_eq_lem_10658 G, zmod_eq_lem_198, hsum, ← combinatorics_graph_eq_lem_5800 G M' hM]
        have hp : (CoreArithmeticNs2870.coreArithmeticDef_2732 G M' hM ω, CoreArithmeticNs2870.coreArithmeticDef_1394 G M' hM j.1 ω) =
            (CoreArithmeticNs2870.coreArithmeticDef_1350 G M' hM).symm (CoreArithmeticNs562.top G j.1 ω) :=
          Prod.ext (combinatorics_graph_eq_lem_3066 G hπ M' hM j.1 ω).symm rfl
        rw [hp, Equiv.apply_symm_apply]
        rfl
    _ ≤ ∑ k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
        (CoreArithmeticNs562.sum_exists_lem_126 _ _).trans
          (Finset.sum_le_sum fun k hk => CoreArithmeticNs562.convex_measure_ne_lem_136 G hj (Finset.mem_range.1 hk))
    _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * G.n * Fintype.card D / G.u := by
        rw [div_le_div_iff_of_pos_right hu]
        have : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
        nlinarith

end ArtinDedekindLSeries.CombinatoricsGraphNs508

end
