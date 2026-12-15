module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs736ArtinGalois1478
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGalois2038
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs736.ArtinGaloisNs2576
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

theorem artin_galois_eq_lem_6206 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ν : Type} (D : ν → Prop)
    [DecidablePred D] (y : ν → X) (l : List ν) :
    (l.map fun i => (if D i then (1 : ℝ≥0) else 0) • y i).foldr (· ⊞₂ ·) 0 =
      ((l.filter fun i => decide (D i)).map y).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : D i
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_pos (by simpa using hi), List.map_cons,
        List.foldr_cons, if_pos hi, one_smul, ih]
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_neg (by simpa using hi), if_neg hi,
        CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2438, ih]

theorem artin_galois_mem_lem_338 {ν : Type} [DecidableEq ν] {l m : List ν} (hl : l.Nodup) (hm : m <:+ l) :
    (l.filter fun i => decide (i ∈ m)) = m := by
  obtain ⟨pre, rfl⟩ := hm
  have hd := List.disjoint_of_nodup_append hl
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun a ha => by simpa using fun h' => hd ha h'),
    List.filter_eq_self.2 (fun a ha => by simpa using ha), List.nil_append]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_mem_of_card_lem_4 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      E.IsArtinGaloisPropPred54 X → ∀ (i : ν) (l : List ν), (i :: l) <:+ (Finset.univ : Finset ν).toList →
      (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i), E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ∈ artinGaloisDef_328 E.ℛ E.g ∧
      E.CoreArithmeticNs236 ((l.map fun j => E.ℛ.matrix_linear_exists_lem_470 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) ∧
      CoreArithmeticNs1634 E.w.toExt {E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)} {(l.map fun j => E.ℛ.matrix_linear_exists_lem_470 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0} ∧
      tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ((l.map fun j => E.ℛ.matrix_linear_exists_lem_470 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) = 0 := by
  intro κ
  obtain ⟨c, hc⟩ := card_le_lem_46 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard h_eq_hyp_5914 matrix_eq_zero_lem_168 i l h_ne_zero_hyp_970 => ?_⟩
  set y : ν → E.w.W.M.F := fun j => E.ℛ.matrix_linear_exists_lem_470 (a j) (q j) (X j) with hy
  have hU : ∀ j, MatrixLinearNs1134 (X j) := (convex_measure_iff_lem_316 (E := X)).1 matrix_eq_zero_lem_168 |>.1
  have h_eq_hyp_1204 : ∀ j, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a j) := fun j =>
    ⟨(h_eq_hyp_5914 j).1, (h_eq_hyp_5914 j).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (h_eq_hyp_5914 j).2.2.2.1⟩
  have hfix : ∀ j, ConvexMeasureConeNs2 (X j) (y j) := fun j => E.ℛ.fix (X j) (h_eq_hyp_1204 j) (h_eq_hyp_5914 j).2.2.2.2 (hU j)
  have h_step_hyp_39696 : (i :: l).Nodup := (Finset.nodup_toList _).sublist h_ne_zero_hyp_970.sublist
  have artin_galois_eq_lem_4524 : i ∉ l := (List.nodup_cons.1 h_step_hyp_39696).1
  have hl : l <:+ (Finset.univ : Finset ν).toList := (List.suffix_cons i l).trans h_ne_zero_hyp_970
  have h_step_hyp_26984 : (l.map y).foldr (· ⊞₂ ·) 0 = core_arithmetic_prop_lem_1546 Finset.univ fun j => (if j ∈ l then (1 : ℝ≥0) else 0) • y j := by
    unfold core_arithmetic_prop_lem_1546
    refine Eq.symm ((artin_galois_eq_lem_6206 (fun j => j ∈ l) y _).trans ?_)
    beta_reduce
    rw [artin_galois_mem_lem_338 (Finset.nodup_toList _) hl]
  have h_step_hyp_4904 : ∀ f : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ f = 0 := fun f => by
    simp [core_arithmetic_prop_lem_1546]
  have ht := hc E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim)
    (fun j => if j ∈ l then 1 else 0) (fun _ => 0) hcard
    (by simpa using pow_nonneg (by linarith [E.prop_fld_1142] : (0 : ℝ) ≤ E.Z) κ) h_eq_hyp_5914 hU (fun j => j.elim)
    (fun j => j.elim) (fun j => by split_ifs <;> simp) (fun j => j.elim)
  rw [h_step_hyp_4904, convex_measure_eq_lem_2852, ← h_step_hyp_26984] at ht
  let T' : towerBound → ∀ z : {z // z ≠ i}, convexMeasureDef_696 E.w.D (q z.1) := fun ω z => X z.1 ω
  have h_step_hyp_16184 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X i) T') :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 (Equiv.piSplitAt i (fun z => convexMeasureDef_696 E.w.D (q z)))
  have h_step_hyp_58292 : ∀ l' : List ν, (∀ j ∈ l', j ≠ i) → ConvexMeasureConeNs2 T' ((l'.map y).foldr (· ⊞₂ ·) 0) := by
    intro l' hl'
    induction l' with
    | nil => exact (closed_abs_eq_lem_2 T').1.zero
    | cons j l' ih =>
      have hj : j ≠ i := hl' j (by simp)
      exact (closed_abs_eq_lem_2 T').1.box _ (ConvexMeasureConeNs2.mono (hfix j) (fun ω ω' h => congrFun h ⟨j, hj⟩)) _
        (ih fun k hk => hl' k (by simp [hk]))
  have hap : CoreArithmeticNs1634 E.w.toExt {y i} {(l.map y).foldr (· ⊞₂ ·) 0} :=
    ConvexMeasureIncNs.artin_galois_prop_lem_2038 h_step_hyp_16184 (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hfix i)
      (fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        exact h_step_hyp_58292 l fun j hj hji => artin_galois_eq_lem_4524 (hji ▸ hj))
  refine ⟨⟨m, q i, inferInstance, a i, a i, X i, (h_eq_hyp_5914 i).1, (h_eq_hyp_5914 i).2.1, (h_eq_hyp_5914 i).2.2.2.1, (h_eq_hyp_5914 i).2.2.2.1,
    (h_eq_hyp_5914 i).2.2.2.2, hU i, rfl⟩, ht, hap, ?_⟩
  obtain ⟨g, I, I', hd, hA, hB⟩ := hap
  have h1 := ConvexMeasureIncNs.ArtinGaloisNs276.artin_galois_prop_of_prime_zmod_lem_20 (h := E.w.toExt) hd (g • y i)
    ⟨(E.ℛ.coreArithmeticDef_824 (X i) (h_eq_hyp_1204 i) (h_eq_hyp_5914 i).2.2.2.2 (hU i)).g g, hA _ (Set.mem_singleton _)⟩
    (g • (l.map y).foldr (· ⊞₂ ·) 0) (hB _ (Set.mem_singleton _))
  rwa [convex_measure_eq_lem_3466] at h1

end ArtinDedekindLSeries.ArtinGaloisNs736.ArtinGaloisNs2576

namespace ArtinDedekindLSeries.ArtinGaloisNs736
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_1134 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      E.IsArtinGaloisPropPred54 X →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs2576.artin_galois_mem_of_card_lem_4 (L := L) κ
  refine ⟨max c₁ (2 * (κ + k + 1)), fun E hE ν _ _ m a q _ X hcard h_eq_hyp_5914 matrix_eq_zero_lem_168 => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, h_tendsto_hyp_62⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.matrix_linear_exists_lem_470 (a j) (q j) (X j) with hy
  set e : ℝ := 2 * (E.Z ^ (κ + k + 1))⁻¹ with he
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ e := by positivity
  have core_arithmetic_exists_lem_630 : 2 * (E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹) ≤ e ^ 2 := by
    have hc0 : max c₁ (2 * (κ + k + 1)) ≠ 0 := by
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hγ : E.γ ≤ E.sc.T⁻¹ := h_tendsto_hyp_62.trans (inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 hc0))
    have h_le_hyp_10418 : E.Z ^ ((κ + k + 1) * 2) ≤ E.sc.T := by
      refine le_trans (pow_le_pow_right₀ val_fld_588 ?_) hZT
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have h_step_hyp_26376 : E.sc.T * (E.sc.T ^ 2)⁻¹ = E.sc.T⁻¹ := by
      rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ val_fld_2864.ne', one_mul]
    have hTi : E.sc.T⁻¹ ≤ (E.Z ^ ((κ + k + 1) * 2))⁻¹ := inv_anti₀ (by positivity) h_le_hyp_10418
    rw [h_step_hyp_26376, he, mul_pow, inv_pow, ← pow_mul]
    linarith
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      dist (E.S.zmodZmodDef ((l.map y).foldr (· ⊞₂ ·) 0)) ((l.map fun j => E.S.zmodZmodDef (y j)).foldr (· ⊞₂ ·) 0) ≤
        l.length * e := by
    intro l hl
    induction l with
    | nil =>
      have h0 := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S 0
      simp only [List.map_nil, List.foldr_nil, List.length_nil, CharP.cast_eq_zero, zero_mul]
      unfold norm_integral_eq_of_measurable_lem at h0
      rw [h0, dist_self]
    | cons i l ih =>
      obtain ⟨h_step_hyp_18170, h_step_hyp_62602, hap, hip⟩ := hc₁ E h_step_hyp_23638 m a q X hcard h_eq_hyp_5914 matrix_eq_zero_lem_168 i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      set S := (l.map y).foldr (· ⊞₂ ·) 0 with hS
      set R := (l.map fun j => E.S.zmodZmodDef (y j)).foldr (· ⊞₂ ·) 0 with hR
      have h_step_hyp_7524 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (y i)) (E.S.zmodZmodDef S) ≤ E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹ :=
        E.indep.matrix_linear_eq_zero_lem_1342 (y i) (y i) h_step_hyp_18170 S h_step_hyp_62602.1 hap ((E.sc.T ^ 2)⁻¹) (by positivity) h_step_hyp_62602.2
      have hsq := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S (y i) S
      rw [hip, sub_zero] at hsq
      have core_arithmetic_eq_lem_3242 : dist (E.S.zmodZmodDef (y i ⊞₂ S)) (E.S.zmodZmodDef (y i) ⊞₂ E.S.zmodZmodDef S) ≤ e :=
        (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1 (by linarith)
      have has_deriv_eq_lem_62 := convex_measure_eq_lem_7224 (E.S.zmodZmodDef (y i)) (E.S.zmodZmodDef S) (E.S.zmodZmodDef (y i)) R
      rw [dist_self, zero_add] at has_deriv_eq_lem_62
      show dist (E.S.zmodZmodDef (y i ⊞₂ S)) (E.S.zmodZmodDef (y i) ⊞₂ R) ≤ ((i :: l).length : ℝ) * e
      calc dist (E.S.zmodZmodDef (y i ⊞₂ S)) (E.S.zmodZmodDef (y i) ⊞₂ R)
          ≤ dist (E.S.zmodZmodDef (y i ⊞₂ S)) (E.S.zmodZmodDef (y i) ⊞₂ E.S.zmodZmodDef S) +
            dist (E.S.zmodZmodDef (y i) ⊞₂ E.S.zmodZmodDef S) (E.S.zmodZmodDef (y i) ⊞₂ R) := dist_triangle _ _ _
        _ ≤ e + l.length * e := by linarith
        _ = ((i :: l).length : ℝ) * e := by rw [List.length_cons]; push_cast; ring
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [hlen] at hfin
  refine hfin.trans ?_
  have h_lt_hyp_1880 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := by positivity
  have h2 : 2 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_diff_hyp]; linarith [E.prop_fld_1142]
  calc (Fintype.card ν : ℝ) * e ≤ E.Z ^ κ * e := mul_le_mul_of_nonneg_right hcard he0
    _ = (E.Z ^ k)⁻¹ * (2 * E.Z⁻¹) := by
        rw [he, show κ + k + 1 = κ + k + 1 from rfl, pow_succ, pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := by nlinarith

theorem sum_eq_zero_of_card_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      E.IsArtinGaloisPropPred54 X → ∀ n : E.S.X, E.S.convex_measure_eq_lem_7024 n = 0 → dist n Chain2.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.artinGaloisDef_332 a q X) n := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs2576.artin_galois_mem_of_card_lem_4 (L := L) κ
  refine ⟨max c₁ (κ + k + 1), fun E hE ν _ _ m a q _ X hcard h_eq_hyp_5914 matrix_eq_zero_lem_168 n hn hno => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, h_tendsto_hyp_62⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.matrix_linear_exists_lem_470 (a j) (q j) (X j) with hy
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      (l.map fun j => E.S.b (y j) n).sum - l.length * ((E.A : ℝ) * E.γ) ≤
        E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n := by
    intro l hl
    induction l with
    | nil =>
      have h0 := E.S.norm_iff_lem.convex_measure_eq_lem_1024 0 0 (0 : E.w.W.M.F) n
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_zero, zero_mul] at h0
      simp only [List.map_nil, List.sum_nil, List.length_nil, CharP.cast_eq_zero, zero_mul, sub_zero,
        List.foldr_nil]
      exact h0.ge
    | cons i l ih =>
      obtain ⟨h_step_hyp_18170, h_step_hyp_62602, hap, -⟩ := hc₁ E h_step_hyp_23638 m a q X hcard h_eq_hyp_5914 matrix_eq_zero_lem_168 i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      have hsup : E.S.b (y i) n + E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n - (E.A : ℝ) * E.γ ≤
          E.S.b (y i ⊞₂ (l.map y).foldr (· ⊞₂ ·) 0) n :=
        E.indep.sup (y i) (y i) h_step_hyp_18170 _ h_step_hyp_62602.1 hap n hn hno
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  have hsum : ((Finset.univ : Finset ν).toList.map fun j => E.S.b (y j) n).sum = ∑ i, E.S.b (y i) n :=
    Finset.sum_map_toList _ _
  rw [hlen, hsum] at hfin
  have hγ : E.γ ≤ (E.Z ^ (κ + k))⁻¹ := by
    refine h_tendsto_hyp_62.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (κ + k) ≤ E.Z ^ max c₁ (κ + k + 1) :=
          pow_le_pow_right₀ val_fld_588 (by have := le_max_right c₁ (κ + k + 1); omega)
      _ ≤ E.sc.T := hZT
      _ ≤ E.sc.T ^ max c₁ (κ + k + 1) :=
          le_self_pow₀ val_fld_5822 (by have := le_max_right c₁ (κ + k + 1); omega)
  have hcg : (Fintype.card ν : ℝ) * E.γ ≤ (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * E.γ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
          mul_le_mul hcard hγ E.val_fld_704.le (by positivity)
      _ = (E.Z ^ k)⁻¹ := by rw [pow_add]; field_simp
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_sum_hyp_8 : (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.A * (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) = E.A * ((Fintype.card ν : ℝ) * E.γ) := by ring
      _ ≤ E.A * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hcg h_ne_zero_hyp_1368
  refine le_trans ?_ hfin
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs736

end
