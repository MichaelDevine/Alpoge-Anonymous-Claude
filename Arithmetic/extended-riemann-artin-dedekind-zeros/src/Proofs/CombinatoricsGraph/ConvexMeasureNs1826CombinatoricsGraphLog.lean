module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart5
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.ConvexMeasure.ConvexMeasureNs1826LogLe1228

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1826

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem combinatorics_graph_prop_of_log_exp_lem {sc : CoreArithmeticNs3364} {κ m : ℕ} (hm1 : 1 ≤ m) {q : MatrixLinearNs1586 κ m → ℕ} [∀ α, NeZero (q α)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) a) (X : ∀ α, towerBound → ZMod (q α)) (hX : ∀ α, MatrixLinearNs1134 (X α))
    (wt : MatrixLinearNs1586 κ m → ℝ≥0) (hwt : ∀ α, (wt α : ℝ) ≤ m) {τ' : ℝ} (hτ : sc.τ ≤ τ') (hτ1 : 2 * τ' ≤ 1)
    (hN : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2) (h_le_hyp_11988 : (m : ℝ) ≤ sc.G)
    (h_step_hyp_3144 : (m : ℝ) * sc.e ≤ 1) :
    sc.ω.ConvexMeasureNs2124 ((Fintype.card (MatrixLinearNs1586 κ m) + 1) * sc.e) fun P =>
      ∀ E' : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n), (∀ α, ConvexMeasureNs634 τ' (E' α) (core_arithmetic_iff_lem_206 (X α))) →
        dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt α • (J α).Y (X α)))
          (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt α • w.cone_2 P sc.n a (E' α)) ≤
        20 * (Fintype.card (MatrixLinearNs1586 κ m) + 1) * (m * sc.e) + sc.e +
          Fintype.card (MatrixLinearNs1586 κ m) * (m * (sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T)) := by
  classical
  set N := Fintype.card (MatrixLinearNs1586 κ m) with h_step_hyp_57466
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 1 ≤ sc.Y := by
    have h1 := (sc.computable_exists_lem_38 P₀ hP₀).2
    have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P₀ hP₀
    linarith
  have hq : ∀ α, ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q α ≤ sc.τ := by
    intro α P hP
    have h_mem_hyp_2086 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_hyp_8564 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by linarith) (sc.computable_exists_lem_38 P hP).2 _
    have h2 := (J α).hat
    rw [div_le_iff₀ h_mem_hyp_2086]
    have : 0 ≤ sc.Y ^ sc.n := by positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_step_hyp_8564 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have h1 := Real.log_le_log (by linarith) (sc.computable_exists_lem_38 P hP).2
    have h2 := sc.log_le_fld_60
    have h3 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have h_exists_hyp_116 : ∀ α, ∃ J' : w.ArtinGaloisNs814 sc.ω (q α) sc.n a sc.G sc.G (sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    (J α).toArtinGaloisNs814.convex_measure_le_lem_586 w (J α).convex_measure_eq_lem_2594 (J α).le_one hτ hτ1 (hq α) hh
  choose J' hJ' using h_exists_hyp_116
  have h_step_hyp_38256 := sc.ω.matrix_linear_mem_lem_1724 Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 τ' E (core_arithmetic_iff_lem_206 (X α)) →
      dist (w.A.primeDef_126 P ((J α).Y (X α))) (w.cone_2 P sc.n a E) ≤ sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T)
    (fun α _ => by
      have h := (J' α).names (X α) (hX α)
      rw [hJ' α] at h
      exact h)
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he0 := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := by
    refine sc.tot_deg_le_lem_36.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have happ : ∀ α ∈ (Finset.univ : Finset (MatrixLinearNs1586 κ m)),
      w.ConvexMeasureNs14 (wt α • (J α).Y (X α)) (m * sc.G) (m * sc.G) (m * sc.e) := by
    intro α _
    have h := CombinatoricsGraphNs232.ConvexMeasureNs14.smul (w := w) ((J α).approx (X α) (hX α)) (wt α)
    exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h (mul_le_mul_of_nonneg_right (hwt α) (by linarith))
      (mul_le_mul_of_nonneg_right (hwt α) (by linarith)) (mul_le_mul_of_nonneg_right (hwt α) he0.le)
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 3 * sc.G ^ 2 := by push_cast; exact hN
  have hsum := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
    (fun α => wt α • (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := m * sc.G) (B₀ := m * sc.G) (e₀ := m * sc.e)
    (e₁ := sc.e) (S := ((N + 1 : ℕ) : ℝ) * (m * sc.G + 2))
    (fun α _ => ConvexMeasureNs1988.convex_measure_eq_zero_lem_804 (wt α) (J α).toArtinGaloisNs814.toConvexMeasureNs1988 (X α) (hX α)) happ (fun _ _ => le_rfl)
    (by nlinarith) (by nlinarith) (mul_pos (by linarith) he0) h_step_hyp_3144 he0 rfl
    (log_le_lem_1228 (by push_cast; linarith) hN' h_le_hyp_4530 h_le_hyp_11988 h_step_hyp_3144 (by linarith) he0 he1 sc.prop_fld_1558)
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_step_hyp_38256 hsum.2) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_57466]
    linarith
  · rintro P _ ⟨hn, hs⟩ E' h_exp_le_hyp_114
    simp only [one_smul] at hs
    calc dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt α • (J α).Y (X α)))
          (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt α • w.cone_2 P sc.n a (E' α))
        ≤ dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt α • (J α).Y (X α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P (wt α • (J α).Y (X α))) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P (wt α • (J α).Y (X α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt α • w.cone_2 P sc.n a (E' α)) := dist_triangle _ _ _
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ α, dist (w.A.primeDef_126 P (wt α • (J α).Y (X α))) (wt α • w.cone_2 P sc.n a (E' α)) :=
          add_le_add hs (sum_le_lem_206 _ _ _)
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ _α : MatrixLinearNs1586 κ m, (m : ℝ) * (sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T) := by
          gcongr with α
          rw [convex_measure_eq_of_prime_lem_58, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          exact mul_le_mul (hwt α) (hn α (Finset.mem_univ _) (E' α) (h_exp_le_hyp_114 α)) dist_nonneg (by linarith)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_57466]
          push_cast
          ring

theorem zmod_eq_lem_240 {κ m M : ℕ} [NeZero M] (b : ℤ) (Z : MatrixLinearNs1586 κ m → ZMod M) (k : Fin κ) (i : Fin (m + 1)) :
    sumDef_528 (b : ZMod M) (fun l => Z (k, l)) i = combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b Z (k, i) := by
  classical
  simp only [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct, combinatorics_graph_eq_lem_26]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (m + 1) => i < l)]
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => ¬ i < l),
      ((l : ℕ).choose i : ZMod M) * (b : ZMod M) ^ ((l : ℕ) - i) * Z (k, l) = Z (k, i) := by
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro l hl coeff_ne_zero_of_val_lem
      have hli : (l : ℕ) < i := by
        have := (Finset.mem_filter.mp hl).2
        have : l < i := lt_of_le_of_ne (not_lt.mp this) coeff_ne_zero_of_val_lem
        exact this
      simp [Nat.choose_eq_zero_of_lt hli]
  rw [h2, add_comm]
  congr 1
  push_cast
  simp

theorem combinatorics_graph_eq_lem_2644 {m : ℕ} (i : Fin (m + 1)) (a : ℕ → ℝ → ℝ≥0) :
    ((m : ℕ) - (i : ℕ)) • a = ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • a := by
  funext j μ
  simp [nsmul_eq_mul]

variable {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

theorem combinatorics_graph_mem_of_zmod_lem_2 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    {E' : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ n)} (h_exp_le_hyp_114 : MatrixLinearNs1134 fun o α => E' α o) :
    ∃ 𝒦 : Set (w.core P).W'.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ α, primeZmodDef_20 (w.sys P h7) n a (E' α) ∈ 𝒦) ∧
      ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y :=
  convex_measure_mem_lem_294 (convex_measure_eq_of_zmod_lem_4 h_exp_le_hyp_114) fun α =>
    ⟨(Cone.convex_measure_eq_lem_180 (w.sys P h7) ha).coreArithmeticDef_824 _ (convex_measure_prop_of_zmod_lem_218 h_exp_le_hyp_114 α),
      (Cone.convex_measure_eq_lem_180 (w.sys P h7) ha).eqv.polynomial_rings_exists_lem (convex_measure_prop_of_zmod_lem_218 h_exp_le_hyp_114 α)⟩

theorem combinatorics_graph_prop_of_zmod_lem_14 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (b : ℤ)
    (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ n))
    (h_exp_le_hyp_114 : MatrixLinearNs1134 fun o α => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α)
    {𝒦 : Set (w.core P).W'.M.F} (hK : CoreArithmeticNs488 𝒦)
    (hmem : ∀ α, primeZmodDef_20 (w.sys P h7) n a
      (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) ∈ 𝒦) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
      IsAbsZmodPropPred8 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b)) =
    core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • primeZmodDef_20 (w.sys P h7) n a
      (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) := by
  have h_abs_hyp_36 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      primeZmodDef_20 (w.sys P h7) n (((m : ℕ) - (i : ℕ)) • a) (fun o => sumDef_528 (b : ZMod ((P : ℕ) ^ n))
        (fun l => E (k, l) o) i) =
      ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • primeZmodDef_20 (w.sys P h7) n a
        (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
    intro k i
    have core_arithmetic_eq_lem_15176 : (fun o => sumDef_528 (b : ZMod ((P : ℕ) ^ n)) (fun l => E (k, l) o) i) =
        fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i) := by
      funext o; exact zmod_eq_lem_240 b (fun β => E β o) k i
    rw [core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_2644 i a]
    exact Cone.artin_galois_mem_lem_746 (w.sys P h7) ha _ ((convex_measure_iff_lem_316.1 h_exp_le_hyp_114).1 (k, i))
  calc (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
      IsAbsZmodPropPred8 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b))
      = core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin (m + 1) =>
          ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • primeZmodDef_20 (w.sys P h7) n a
            (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
        refine convex_measure_eq_lem_5068 fun k _ => ?_
        simp only [IsAbsZmodPropPred8, zmodZmodDef_46, Cone.ideal_mem_of_mvpoly_poly_lem]
        exact convex_measure_eq_lem_5068 fun i _ => h_abs_hyp_36 k i
    _ = _ := by
        have mvpoly_poly_tot_deg_le_lem_206 := hK.core_arithmetic_eq_lem_576 (σ := Fin κ) (τ := Fin (m + 1))
          (w := fun q : Fin κ × Fin (m + 1) => ((m : ℝ≥0) - ((q.2 : ℕ) : ℝ≥0)) • primeZmodDef_20 (w.sys P h7) n a
            (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) q))
          (fun q => hK.smul _ _ (hmem q))
        exact mvpoly_poly_tot_deg_le_lem_206.symm

theorem combinatorics_graph_eq_of_zmod_lem_146 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ n))
    (h_step_hyp_57612 : ∀ α, MatrixLinearNs1134 (E α)) {𝒦 : Set (w.core P).W'.M.F} (hK : CoreArithmeticNs488 𝒦)
    (hmem : ∀ α : MatrixLinearNs1586 κ m, primeZmodDef_20 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) ∈ 𝒦) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
      IsAbsZmodPropPred8 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none) =
    core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
      primeZmodDef_20 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) := by
  classical
  set u : MatrixLinearNs1586 κ m → (w.core P).W'.M.F := fun α => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
    primeZmodDef_20 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) with h_step_hyp_27284
  have hu : ∀ α, u α ∈ 𝒦 := fun α => hK.smul _ _ (hmem α)
  have h_abs_hyp_36 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      primeZmodDef_20 (w.sys P h7) n (((m : ℕ) - ((Fin.rev i : Fin (m + 1)) : ℕ)) • a) (fun o => E (k, i) o) =
        u (k, Fin.rev i) := by
    intro k i
    simp only [h_step_hyp_27284, Fin.rev_rev]
    rw [combinatorics_graph_eq_lem_2644 (Fin.rev i) a]
    exact Cone.artin_galois_mem_lem_746 (w.sys P h7) ha _ (h_step_hyp_57612 (k, i))
  set e : Fin κ × Fin (m + 1) → MatrixLinearNs1586 κ m := fun q => (q.1, Fin.rev q.2) with h_step_hyp_55846
  have he : ∀ x ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))), ∀ y ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))),
      e x = e y → x = y := by
    intro x _ y _ h
    simp only [h_step_hyp_55846, Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  have h_step_hyp_6472 : (Finset.univ : Finset (Fin κ × Fin (m + 1))).image e = Finset.univ :=
    Finset.image_univ_of_surjective fun q => ⟨(q.1, Fin.rev q.2), by simp [h_step_hyp_55846]⟩
  calc (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
      IsAbsZmodPropPred8 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none)
      = core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin (m + 1) => u (k, Fin.rev i) := by
        refine convex_measure_eq_lem_5068 fun k _ => ?_
        simp only [IsAbsZmodPropPred8, zmodDef_228, Cone.ideal_mem_of_mvpoly_poly_lem, Function.comp]
        exact convex_measure_eq_lem_5068 fun i _ => h_abs_hyp_36 k i
    _ = core_arithmetic_prop_lem_1546 Finset.univ fun q : Fin κ × Fin (m + 1) => u (e q) :=
        (hK.core_arithmetic_eq_lem_576 (σ := Fin κ) (τ := Fin (m + 1)) (w := fun q => u (e q)) fun q => hu _).symm
    _ = core_arithmetic_prop_lem_1546 ((Finset.univ : Finset (Fin κ × Fin (m + 1))).image e) u :=
        convex_measure_mem_lem_464 hK u hu e Finset.univ he
    _ = core_arithmetic_prop_lem_1546 Finset.univ u := by rw [h_step_hyp_6472]

end ArtinDedekindLSeries.ConvexMeasureNs1826
