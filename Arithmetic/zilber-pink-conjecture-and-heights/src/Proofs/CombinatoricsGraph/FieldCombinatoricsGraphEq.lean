module
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs976ArtinGaloisEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs976SumEq1298

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem combinatorics_graph_eq_lem_5426 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : zmodDef_370 b q t = zmodDef_370 b q t') : ι t = ι t' := by
  have h1 : zmodDef_370 b q (t - t') = 0 := by
    have e := map_sub (coreArithmeticDef_320 b q) t t'
    simp only [ideal_iff_lem_4] at e
    rw [e, h, sub_self]
  rw [combinatorics_graph_eq_lem_5302] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem combinatorics_graph_mem_of_ideal_lem_6 {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem combinatorics_graph_mem_lem_14 {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem combinatorics_graph_eq_of_zmod_lem_86 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : convexMeasureDef_696 D q} {l : convexMeasureDef_696 D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (core_arithmetic_iff_lem_206 b x) = ι (core_arithmetic_iff_lem_206 b l) := by
  apply combinatorics_graph_eq_lem_5426 ι b hs
  funext j
  simp only [zmodDef_370, artin_galois_eq_lem_6138, Int.cast_natCast]
  exact hx j

private theorem combinatorics_graph_eq_lem_5432 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (core_arithmetic_iff_lem_206 b (zmodDef_370 b q t)) = ι t :=
  combinatorics_graph_eq_lem_5426 ι b hq (zmod_eq_lem_198 b _)

private theorem combinatorics_graph_eq_lem_2792 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : convexMeasureDef_696 D q) (t : O) : ι (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x t)) = ι (core_arithmetic_iff_lem_206 b x) + ι t := by
  rw [← map_add]
  apply combinatorics_graph_eq_lem_5426 ι b hq
  rw [zmod_eq_lem_198, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198]
  rfl

def combinatoricsGraphDef_448 (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : convexMeasureDef_696 D N₁) (r : convexMeasureDef_696 D ρ)
    (z : convexMeasureDef_696 D M) : convexMeasureDef_696 D N :=
  zmodDef_370 b N (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x (π * core_arithmetic_iff_lem_206 b r)) + (s : O) * core_arithmetic_iff_lem_206 b z)

theorem combinatorics_graph_eq_of_ideal_zmod_lem {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_dvd_hyp_234 : s ∣ N₁) {x : convexMeasureDef_696 D N₁}
    {l : convexMeasureDef_696 D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : convexMeasureDef_696 D ρ)
    (z : convexMeasureDef_696 D M) : ι (core_arithmetic_iff_lem_206 b (combinatoricsGraphDef_448 b π s N x r z)) = ι (core_arithmetic_iff_lem_206 b l) := by
  obtain ⟨h_step_hyp_24270, hsk⟩ := combinatorics_graph_mem_of_ideal_lem_6 hπ
  have h_le_hyp_9864 := combinatorics_graph_mem_lem_14 hsk (show s ∣ N from ⟨M, hNM⟩)
  have h_eq_hyp_9504 := combinatorics_graph_mem_lem_14 hsk h_dvd_hyp_234
  unfold combinatoricsGraphDef_448
  rw [combinatorics_graph_eq_lem_5432 ι b h_le_hyp_9864, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    combinatorics_graph_eq_lem_2792 ι b h_eq_hyp_9504, map_mul, RingHom.mem_ker.mp h_step_hyp_24270, zero_mul, add_zero]
  exact combinatorics_graph_eq_of_zmod_lem_86 ι b hsk hx

theorem combinatorics_graph_prop_of_ideal_zmod_lem {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_dvd_hyp_234 : s ∣ N₁) (h_lt_hyp_108 : s ∣ ρ)
    {L : towerBound → convexMeasureDef_696 D N} (hL : MatrixLinearNs1134 L) {X₁ : towerBound → convexMeasureDef_696 D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : towerBound → convexMeasureDef_696 D ρ} {Z' : towerBound → convexMeasureDef_696 D M} (h_step_hyp_47912 : MatrixLinearNs1134 fun ω => (R ω, Z' ω)) {Δ : Type} {W : towerBound → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (h_step_hyp_36184 : Indep (fun ω => ι (core_arithmetic_iff_lem_206 b (L ω))) W) :
    MatrixLinearNs1134 (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨h_step_hyp_24270, hsk⟩ := combinatorics_graph_mem_of_ideal_lem_6 hπ
  have h_le_hyp_9864 := combinatorics_graph_mem_lem_14 hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := CombinatoricsGraphNs976.card_eq_of_ideal_lem_4 ι b hπ hNM h_dvd_hyp_234 h_lt_hyp_108 (D := D)
  have hK : ∀ (x : convexMeasureDef_696 D N₁) (c : convexMeasureDef_696 D N),
      (Finset.univ.filter fun e : convexMeasureDef_696 D ρ × convexMeasureDef_696 D M => combinatoricsGraphDef_448 b π s N x e.1 e.2 = c).card =
        if ι (core_arithmetic_iff_lem_206 b c) = ι (core_arithmetic_iff_lem_206 b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × convexMeasureDef_696 D N × convexMeasureDef_696 D N₁ => p.2.2)
  have h_step_hyp_27468 : ∀ ω, ι (core_arithmetic_iff_lem_206 b (X₁ ω)) = ι (core_arithmetic_iff_lem_206 b (L ω)) := fun ω => combinatorics_graph_eq_of_zmod_lem_86 ι b hsk (hX ω)
  have key : ∀ (c : convexMeasureDef_696 D N) (w : Δ),
      card_abs_prod_le_lem (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (convexMeasureDef_696 D ρ × convexMeasureDef_696 D M) * card_abs_prod_le_lem (fun ω => ι (core_arithmetic_iff_lem_206 b (L ω)) = ι (core_arithmetic_iff_lem_206 b c)) *
          card_abs_prod_le_lem (fun ω => W ω = w) := by
    intro c w
    have e1 := convex_measure_eq_lem_6512 h_step_hyp_47912 hi (fun (hasDerivDef_8 : Δ × convexMeasureDef_696 D N × convexMeasureDef_696 D N₁) (e : convexMeasureDef_696 D ρ × convexMeasureDef_696 D M) =>
      combinatoricsGraphDef_448 b π s N hasDerivDef_8.2.2 e.1 e.2 = c ∧ hasDerivDef_8.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : convexMeasureDef_696 D ρ × convexMeasureDef_696 D M, card_abs_prod_le_lem (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : convexMeasureDef_696 D N₁, if combinatoricsGraphDef_448 b π s N x e.1 e.2 = c then card_abs_prod_le_lem (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.mvpoly_poly_eq_lem_28 hW).comp (fun p => combinatoricsGraphDef_448 b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [sum_mem_lem_1402 hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact convex_measure_eq_zero_lem_50 fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have matrix_linear_eq_lem_9940 : ∀ x : convexMeasureDef_696 D N₁, (∑ e : convexMeasureDef_696 D ρ × convexMeasureDef_696 D M,
        if combinatoricsGraphDef_448 b π s N x e.1 e.2 = c then card_abs_prod_le_lem (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (core_arithmetic_iff_lem_206 b c) = ι (core_arithmetic_iff_lem_206 b x) then (K₀ : ℝ) * card_abs_prod_le_lem (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [matrix_linear_eq_lem_9940]
    have hA' : Loc fun ω => ι (core_arithmetic_iff_lem_206 b (L ω)) = ι (core_arithmetic_iff_lem_206 b c) ∧ W ω = w :=
      (hL.1.mvpoly_poly_eq_lem_28 hW).comp (fun p => ι (core_arithmetic_iff_lem_206 b p.1) = ι (core_arithmetic_iff_lem_206 b c) ∧ p.2 = w)
    have matrix_linear_eq_lem_662 : (∑ x : convexMeasureDef_696 D N₁, if ι (core_arithmetic_iff_lem_206 b c) = ι (core_arithmetic_iff_lem_206 b x) then (K₀ : ℝ) * card_abs_prod_le_lem (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * card_abs_prod_le_lem (fun ω => ι (core_arithmetic_iff_lem_206 b (L ω)) = ι (core_arithmetic_iff_lem_206 b c) ∧ W ω = w) := by
      rw [sum_mem_lem_1402 hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← h_step_hyp_27468 ω, h.2]
        exact hx.symm
      · have h0 : card_abs_prod_le_lem (fun ω => (ι (core_arithmetic_iff_lem_206 b (L ω)) = ι (core_arithmetic_iff_lem_206 b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          convex_measure_eq_zero_lem_50 fun ω h => hx (by rw [← h.2, h_step_hyp_27468 ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [matrix_linear_eq_lem_662]
    have matrix_linear_eq_lem_8308 := convex_measure_eq_lem_6438 h_step_hyp_36184 (fun k => k = ι (core_arithmetic_iff_lem_206 b c)) w
    rw [matrix_linear_eq_lem_8308]
    ring
  have h_step_hyp_52250 : Loc fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.mvpoly_poly_eq_lem_28 h_step_hyp_47912.1).comp (fun p => combinatoricsGraphDef_448 b π s N p.1 p.2.1 p.2.2)
  obtain ⟨core_arithmetic_mem_lem_1062, h_step_hyp_13802⟩ := sum_mem_lem_1314 hW
  have artin_galois_eq_lem_4962 : ∀ c : convexMeasureDef_696 D N, card_abs_prod_le_lem (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (convexMeasureDef_696 D ρ × convexMeasureDef_696 D M) * card_abs_prod_le_lem (fun ω => ι (core_arithmetic_iff_lem_206 b (L ω)) = ι (core_arithmetic_iff_lem_206 b c)) := by
    intro c
    have hA : Loc fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω) = c := h_step_hyp_52250.comp (fun d => d = c)
    rw [sum_mem_lem_1402 hA hW h_step_hyp_13802]
    simp_rw [key]
    rw [← Finset.mul_sum, sum_mem_lem_1544 hW h_step_hyp_13802, mul_one]
  have matrix_linear_le_lem_250 : ∀ a a' : convexMeasureDef_696 D N, ι (core_arithmetic_iff_lem_206 b (a + a')) = ι (core_arithmetic_iff_lem_206 b a) + ι (core_arithmetic_iff_lem_206 b a') := by
    intro a a'
    rw [← map_add]
    apply combinatorics_graph_eq_lem_5426 ι b h_le_hyp_9864
    rw [zmod_eq_lem_198, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198, zmod_eq_lem_198]
  have h0 : ι (core_arithmetic_iff_lem_206 b (0 : convexMeasureDef_696 D N)) = 0 := by
    have := matrix_linear_le_lem_250 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : convexMeasureDef_696 D N, (Finset.univ.filter fun l : convexMeasureDef_696 D N => ι (core_arithmetic_iff_lem_206 b l) = ι (core_arithmetic_iff_lem_206 b c)).card =
      (Finset.univ.filter fun l : convexMeasureDef_696 D N => ι (core_arithmetic_iff_lem_206 b l) = ι (core_arithmetic_iff_lem_206 b (0 : convexMeasureDef_696 D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := matrix_linear_le_lem_250 (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination matrix_linear_le_lem_250 l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : convexMeasureDef_696 D N, card_abs_prod_le_lem (fun ω => ι (core_arithmetic_iff_lem_206 b (L ω)) = ι (core_arithmetic_iff_lem_206 b c)) =
      card_abs_prod_le_lem (fun ω => ι (core_arithmetic_iff_lem_206 b (L ω)) = ι (core_arithmetic_iff_lem_206 b (0 : convexMeasureDef_696 D N))) := by
    intro c
    have ha := combinatorics_graph_eq_lem_4750 hL.1 (fun l => ι (core_arithmetic_iff_lem_206 b l) = ι (core_arithmetic_iff_lem_206 b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := combinatorics_graph_eq_lem_4750 hL.1 (fun l => ι (core_arithmetic_iff_lem_206 b l) = ι (core_arithmetic_iff_lem_206 b (0 : convexMeasureDef_696 D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : convexMeasureDef_696 D N, card_abs_prod_le_lem (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (convexMeasureDef_696 D N) := by
    have core_arithmetic_eq_lem_7230 : ∀ c : convexMeasureDef_696 D N, card_abs_prod_le_lem (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        card_abs_prod_le_lem (fun ω => combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [artin_galois_eq_lem_4962, artin_galois_eq_lem_4962, hpr c]
    have hsum := sum_mem_lem_1544 h_step_hyp_52250 (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [core_arithmetic_eq_lem_7230] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [core_arithmetic_eq_lem_7230 c]
    have hpos : (0 : ℝ) < Fintype.card (convexMeasureDef_696 D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨h_step_hyp_52250, hκ⟩, h_step_hyp_52250, hW, fun c w => ?_⟩
  rw [key, artin_galois_eq_lem_4962]

theorem card_ne_lem_14 (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_dvd_hyp_234 : s ∣ N₁) {X₁ : towerBound → convexMeasureDef_696 D N₁} {R : towerBound → convexMeasureDef_696 D ρ} {Z' : towerBound → convexMeasureDef_696 D M}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (combinatoricsGraphDef_448 b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X₁ ω) (π * core_arithmetic_iff_lem_206 b (R ω))) + (s : O) * core_arithmetic_iff_lem_206 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  CombinatoricsGraphNs976.card_ne_lem_44 b hNM h_dvd_hyp_234 IsConvexMeasureExistsPred82
    (convex_measure_eq_lem_5114 hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end AnalyticZeroFree.Field
