module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ArtinGalois.ArtinGaloisNs1508ArtinGalois788
public import Proofs.ArtinGalois.ArtinGaloisNs1508ArtinGaloisLt
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs508CoreArithmeticEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs1508
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem artin_galois_eq_lem_1328 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : convexMeasureDef_696 D q)
    (j : D) : b.repr (core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  rw [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem artin_galois_eq_lem_2662 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} [NeZero q]
    {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) : core_arithmetic_iff_lem_206 b (zmodDef_370 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [artin_galois_eq_lem_1328 b]
  simp only [zmodDef_370]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem artin_galois_eq_lem_4376 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {Q M' : ℕ} [NeZero Q]
    [NeZero M'] [NeZero (Q * M')] (x : convexMeasureDef_696 D Q) (y : convexMeasureDef_696 D M') :
    core_arithmetic_iff_lem_206 b (zmodDef_370 b (Q * M') (core_arithmetic_iff_lem_206 b x + (Q : 𝓞 L) * core_arithmetic_iff_lem_206 b y)) = core_arithmetic_iff_lem_206 b x + (Q : 𝓞 L) * core_arithmetic_iff_lem_206 b y := by
  apply artin_galois_eq_lem_2662 b
  intro j
  have hQ : (Q : 𝓞 L) * core_arithmetic_iff_lem_206 b y = (Q : ℤ) • core_arithmetic_iff_lem_206 b y := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [hQ, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, artin_galois_eq_lem_1328 b, artin_galois_eq_lem_1328 b, smul_eq_mul]
  have hx : (x j).val < Q := ZMod.val_lt _
  have hy : (y j).val < M' := ZMod.val_lt _
  have hx' : ((x j).val : ℤ) < Q := by exact_mod_cast hx
  have hy' : ((y j).val : ℤ) + 1 ≤ M' := by exact_mod_cast hy
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]

theorem artin_galois_exists_of_card_lem_8 (E : SchemesCurvesNs564 L) (r : ℕ) (G : CoreArithmeticNs3528 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.w.artinGaloisDef_1328) (hq : (G.q₀ : ℕ) = E.P)
    (hn : G.n = r) (hN : G.N = 2) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hM : G.M 0 = E.top) (hr : 1 ≤ r)
    (h_eq_hyp_5682 : r ≤ ⌈E.Z ^ 5⌉₊) (hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4) :
    ∃ (g : Fin 2 → convexMeasureDef_312) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H : Fin 2 → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (∀ j : Fin 2, ∀ k < G.n,
        convex_measure_eq_lem_1760 (g j) (G.X k) = E.w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * E.w.artinGaloisDef_1058 1 (G.CoreArithmeticNs286 j.1) o) ∧
      MatrixLinearNs1134 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠
        E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (H j) ω) ≤ E.sc.τ / 4 := by
  have key : ∀ (Q : ℕ) [NeZero Q], (G.q₀ : ℕ) ^ G.n = Q → G.M 0 = Q * E.artinGaloisDef_740 r →
      ∃ (g : Fin 2 → convexMeasureDef_312) (Ê : towerBound → convexMeasureDef_696 E.w.D Q) (H : Fin 2 → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
        (∀ j : Fin 2, ∀ k < G.n,
          convex_measure_eq_lem_1760 (g j) (G.X k) = E.w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * E.w.artinGaloisDef_1058 1 (G.CoreArithmeticNs286 j.1) o) ∧
        MatrixLinearNs1134 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
        ∀ j : Fin 2, card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠
          E.w.artinGaloisDef_1058 1 Ê ω + ((Q : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (H j) ω) ≤ E.sc.τ / 4 := by
    intro Q _ hQ h_step_hyp_5328
    subst hQ
    obtain ⟨g, Ê, H, h_cont_hyp_126, hunif, h_step_hyp_12752⟩ :=
      CombinatoricsGraphNs508.combinatorics_graph_exists_lem_296 G hπ hN (by omega) (E.artinGaloisDef_740 r) h_step_hyp_5328
    refine ⟨fun j => g j.1, Ê, H, fun j k hk => (h_cont_hyp_126 j.1 (by rw [hN]; exact j.2)).1 k hk, hunif, fun j => ?_⟩
    refine le_trans (artin_galois_le_lem_270 fun ω hA => ?_) ((h_step_hyp_12752 j).trans hu)
    intro hB
    apply hA
    haveI : NeZero ((G.q₀ : ℕ) ^ G.n * E.artinGaloisDef_740 r) := ⟨by rw [← h_step_hyp_5328]; exact NeZero.ne _⟩
    show core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (convex_measure_eq_lem_1760 (g j.1) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω) = _
    rw [hB, h_step_hyp_5328]
    have h := artin_galois_eq_lem_4376 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Ê ω) (H j ω)
    push_cast at h ⊢
    exact h
  have hM' : G.M 0 = E.P ^ r * E.artinGaloisDef_740 r := by
    rw [hM]
    unfold SchemesCurvesNs564.top SchemesCurvesNs564.artinGaloisDef_740
    rw [← pow_add]
    congr 1
    omega
  exact key (E.P ^ r) (by rw [hq, hn]) hM'

theorem artin_galois_le_lem_186 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c' →
    ∀ (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.CoreArithmeticNs114 m r F → Nonempty (ArtinGaloisNs724.ArtinGaloisStruct606 E m r F c) := by
  intro c
  obtain ⟨c', hc'⟩ := artin_galois_lt_lem_236 (L := L) c
  refine ⟨c', fun E hE m r F hm1 h_mem_hyp_2948 hmn hr1 h_lin_indep_hyp_70 hF => ?_⟩
  obtain ⟨convexMeasureDef_462, val_fld_5684⟩ := artin_galois_le_lem_3798 E hF
  obtain ⟨G, hq, hn, hN, hπ, hM, h_eq_hyp_5914, hadm⟩ := hc' E hE m r convexMeasureDef_462 hm1 h_mem_hyp_2948 hmn hr1 h_lin_indep_hyp_70
  obtain ⟨C, hC⟩ := val_fld_5684 G.n (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T)) hn (by rw [hq])
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_eq_hyp_5682 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : (r : ℝ) ≤ E.Z ^ 5 := h_lin_indep_hyp_70.trans (pow_le_pow_right₀ val_fld_588 (by norm_num))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4 := by
    have h_dvd_hyp_98 := h_eq_hyp_5914.card_le_fld_20
    have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
    have hd : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    rw [div_le_iff₀ hu0] at h_dvd_hyp_98 ⊢
    change 8 * ((G.n : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * G.u at h_dvd_hyp_98
    nlinarith
  obtain ⟨g, Ê, H, h_cont_hyp_126, hunif, h_step_hyp_48690⟩ := artin_galois_exists_of_card_lem_8 E r G hq hn hN hπ hM hr1 h_eq_hyp_5682 hu
  have h_eq_hyp_1204 : ∀ i ≤ G.n, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (C.convex_measure_ne_zero_lem_166 i) := by
    intro i hi
    rw [hC i hi]
    have hFi : E.CoreArithmeticNs114 m i F :=
      ⟨hF.1, fun i' hi' => hF.2.1 i' (by omega), fun i' hi' => hF.2.2 i' (by omega)⟩
    exact ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ConvexMeasureNs288.convex_measure_eq_lem_7096 E ⟨F, hFi, rfl⟩⟩
  exact ⟨⟨convexMeasureDef_462, G, C, hq, hn, hN, hπ, hM, hC, h_eq_hyp_5914, h_eq_hyp_1204, hadm, g, h_cont_hyp_126, Ê, H, hunif, h_step_hyp_48690⟩⟩

end ArtinDedekindLSeries.ArtinGaloisNs1508

namespace ArtinDedekindLSeries.ArtinGaloisNs724

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_186 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c' →
    ∀ (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.CoreArithmeticNs114 m r F → Nonempty (ArtinGaloisStruct606 E m r F c) :=
  ArtinDedekindLSeries.ArtinGaloisNs1508.artin_galois_le_lem_186

end ArtinDedekindLSeries.ArtinGaloisNs724

end
