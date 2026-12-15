module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableExpEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs1508
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_788 (E : SchemesCurvesNs564 L) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) : WittSubspaceNs8 E.g where
  φ := fun _ => 1
  f := fun t => if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.CoreArithmeticNs2718 then F (min i r) τ (t / E.N₁) else 0
  prop_fld_1072 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem artin_galois_lt_lem_824 (E : SchemesCurvesNs564 L) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (artinGaloisDef_788 E F r i τ).f t =
      if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.CoreArithmeticNs2718 then F (min i r) τ (t / E.N₁) else 0 := rfl

theorem artin_galois_eq_lem_3608 (E : SchemesCurvesNs564 L) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (artinGaloisDef_788 E F r i τ).φ t = 1 := rfl

theorem artin_galois_iff_lem_712 {N j t : ℕ} (hN : 0 < N) :
    (j * N ≤ t ∧ t < j * N + (N - 1)) ↔ (t / N = j ∧ t % N < N - 1) := by
  have e := Nat.div_add_mod t N
  have hm := Nat.mod_lt t hN
  have matrix_linear_eq_lem_9940 : j * N = N * j := mul_comm _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : t / N = j := by
      refine Nat.div_eq_of_lt_le h1 ?_
      have h3 : t < j * N + N := by omega
      simpa [Nat.succ_mul, add_mul] using h3
    refine ⟨hd, ?_⟩
    rw [hd] at e
    omega
  · rintro ⟨hd, h2⟩
    rw [hd] at e
    omega

theorem sum_lt_lem_148 (E : SchemesCurvesNs564 L) (f : SchemesCurvesNs564.ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (∑ t ∈ Finset.range E.g.K, if k < (if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.CoreArithmeticNs2718 then f τ (t / E.N₁) else 0)
      then (1 : ℝ≥0) * (E.g.absDef_114 t).indicator 1 μ else 0) =
    ∑ j ∈ Finset.range E.CoreArithmeticNs2718, if k < f τ j then (E.artinGaloisDef_566 j).indicator 1 μ else 0 := by
  have hN : 0 < E.N₁ := by have := E.prop_fld_1156; omega
  rw [E.matrix_linear_eq_lem_10742, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range E.CoreArithmeticNs2718) (g := fun t => t / E.N₁)
    (fun t ht => by
      rw [Finset.mem_range] at ht ⊢
      exact Nat.div_lt_of_lt_mul ht)]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h_step_hyp_22144 : (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ≥0) μ = ∑ t ∈ E.card_le_lem_4 j, (E.g.absDef_114 t).indicator 1 μ := by
    unfold SchemesCurvesNs564.artinGaloisDef_566
    exact Finset.indicator_biUnion_apply _ _ (fun a _ b _ hab => E.g.disjoint_le_lem_14 hab) μ
  have hmem : ∀ t, t ∈ E.card_le_lem_4 j ↔ (t / E.N₁ = j ∧ t % E.N₁ < E.N₁ - 1) := fun t => by
    unfold SchemesCurvesNs564.card_le_lem_4
    have e1 : (j + 1) * E.N₁ - 1 = j * E.N₁ + (E.N₁ - 1) := by
      rw [add_mul, one_mul]
      omega
    rw [Finset.mem_Ico, e1]
    exact artin_galois_iff_lem_712 hN
  have hsub : E.card_le_lem_4 j ⊆ (Finset.range (E.N₁ * E.CoreArithmeticNs2718)).filter (fun t => t / E.N₁ = j) := by
    intro t ht
    obtain ⟨hd, hm⟩ := (hmem t).1 ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hd⟩
    have e := Nat.div_add_mod t E.N₁
    rw [hd] at e
    have h1 : E.N₁ * (j + 1) ≤ E.N₁ * E.CoreArithmeticNs2718 := Nat.mul_le_mul_left _ hj
    have e2 : E.N₁ * (j + 1) = E.N₁ * j + E.N₁ := by ring
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [h_step_hyp_22144]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.CoreArithmeticNs2718 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_pos hk, one_mul]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.CoreArithmeticNs2718 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_neg hk]
  · intro t ht hnot
    rw [Finset.mem_filter] at ht
    have hm : ¬ t % E.N₁ < E.N₁ - 1 := fun hm => hnot ((hmem t).2 ⟨ht.2, hm⟩)
    rw [if_neg (show ¬ (t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.CoreArithmeticNs2718) from fun h => hm h.1)]
    simp

theorem artin_galois_le_lem_3798 (E : SchemesCurvesNs564 L) {m r : ℕ} {F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L} (hF : E.CoreArithmeticNs114 m r F) :
    ∃ convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L), ∀ (n : ℕ) (ϑ : ℝ), n = r → (E.P : ℝ) * (1 - 1 / E.sc.T) ≤ ϑ →
      ∃ C : ArtinGaloisNs3010 E.g m n convexMeasureDef_462 ϑ, ∀ i ≤ n, C.convex_measure_ne_zero_lem_166 i = E.IsSubmoduleIffPred (F i) := by
  classical
  obtain ⟨hF0, hFs, h_le_hyp_6994⟩ := hF
  choose! convexMeasureDef_462 combinatoricsGraphDef_306 h_step_hyp_38906 core_arithmetic_exists_lem_630 using hFs
  refine ⟨convexMeasureDef_462, fun n ϑ hn val_fld_2606 => ?_⟩
  have hN : 0 < E.N₁ := by have := E.prop_fld_1156; omega
  have h_le_hyp_860 : Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ ϑ := by
    have hη := E.g.val_fld_6058
    have h1 : ((E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ 1 / 50 := by
      have h0 : ((E.N₁ - 1 : ℕ) : ℝ) ≤ E.N₁ := by exact_mod_cast Nat.sub_le _ _
      nlinarith [E.prop_fld_1272]
    have h2 : Real.exp (1 / 50 : ℝ) ≤ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_le]; constructor <;> norm_num)
      rw [abs_le] at h
      nlinarith [h.2]
    have hT : (1 : ℝ) / E.sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith [E.sc.artin_galois_le_lem_1846]) (by norm_num)]
      linarith [E.sc.artin_galois_le_lem_1846]
    have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
    calc Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 h1
      _ ≤ 2 := h2
      _ ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by nlinarith
      _ ≤ ϑ := val_fld_2606
  refine ⟨{
      S := fun i τ => artinGaloisDef_788 E F r i τ
      l := fun i => combinatoricsGraphDef_306 i * E.N₁
      Lw := fun _ => E.N₁ - 1
      det_deriv_iff_lem := fun _ _ _ => rfl
      val_le_lem_24 := ?_
      core_arithmetic_eq_zero_lem_604 := ?_
      contNormDef := fun _ _ => h_le_hyp_860
      core_arithmetic_eq_lem_6556 := ?_
      prop_fld_2104 := ?_ }, ?_⟩
  · intro i τ t
    simp only [artin_galois_lt_lem_824]
    split_ifs
    · exact h_le_hyp_6994 _ (min_le_right _ _) _ _
    · exact Nat.zero_le _
  · intro τ t
    simp only [artin_galois_lt_lem_824, Nat.zero_min, hF0]
    simp
  · intro i hi t
    have hir : i < r := by omega
    have hjk := h_step_hyp_38906 i hir
    have hw : (combinatoricsGraphDef_306 i * E.N₁ ≤ t ∧ t < combinatoricsGraphDef_306 i * E.N₁ + (E.N₁ - 1)) ↔ (t / E.N₁ = combinatoricsGraphDef_306 i ∧ t % E.N₁ < E.N₁ - 1) :=
      artin_galois_iff_lem_712 hN
    simp only [artin_galois_lt_lem_824, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, core_arithmetic_exists_lem_630 i hir,
      Function.update_self, Function.update_apply, hw]
    clear core_arithmetic_exists_lem_630 h_le_hyp_6994 hw
    split_ifs <;> simp_all <;> omega
  · intro i hi τ' hτ'
    have hir : i < r := by omega
    funext t
    simp only [artin_galois_lt_lem_824, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, core_arithmetic_exists_lem_630 i hir,
      Function.update_apply, if_neg hτ']
  · intro i hi
    funext τ k μ
    simp only [ArtinGaloisNs3010.convex_measure_ne_zero_lem_166, WittSubspaceNs8.convex_measure_eq_lem_2594, SchemesCurvesNs564.IsSubmoduleIffPred, artin_galois_lt_lem_824, artin_galois_eq_lem_3608,
      min_eq_left (show i ≤ r by omega)]
    exact sum_lt_lem_148 E (F i) τ k μ

end ArtinDedekindLSeries.ArtinGaloisNs1508

end
