module

public import Proofs.Measure.MeasureFilterNnreal9
public import Proofs.Measure.MeasurableMeasureFilterEq11
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureZmodPrimeEq25
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs5264

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs5754


variable {w : aux_sym_9833.AuxNs1686}

theorem dist_eq_lem_43 (p : w.A.M.F) : aux_sym_2804 p = dist p 0 := by
  rw [← dist_eq_lem_127 (0 : w.A.M.F) p, aux_sym_3680, dist_comm]

theorem finset_eq_zero_lem_8 : H (aux_sym_9859 (∅ : Finset aux_sym_247)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset aux_sym_247)) → Fin (AuxClass.size (n : aux_sym_247))),
      (aux_sym_297 fun ω => aux_sym_9859 (∅ : Finset aux_sym_247) ω = c) = 1 := by
    intro c
    have : (fun ω => aux_sym_9859 (∅ : Finset aux_sym_247) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [aux_sym_297]
  simp [hs]

theorem aux_lem_10031 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : w.A.M.F) := aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 Z

theorem eq_zero_of_nnreal_lem_20 (θ : ℝ≥0) : aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ (0 : w.A.M.F)) = 0 := by
  have hB : (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247)).Is (aux_sym_9859 (∅ : Finset aux_sym_247)) := by
    rw [aux_sym_1069.iff_of_finset_lem_31]
    ext a b
    unfold aux_sym_4249.aux_sym_3124
    exact Iff.rfl
  rw [aux_eq_lem_11924 hB (aux_lem_10031 _) θ]
  have hneg : aux_sym_2804 (finsetDef_215 w.A.toAuxStruct53 (∅ : Finset aux_sym_247)) = 0 := by
    have h2 := (eq_of_finset_lem_109 (W := w.A.toAuxStruct53) (∅ : Finset aux_sym_247)).2
    rw [finset_eq_zero_lem_8] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247)) = finsetDef_215 w.A.toAuxStruct53 ∅ := by
    simp [aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51]
  refine le_antisymm ?_ (aux_sym_6881 _)
  calc aux_sym_2804 (aux_decl_921 (aux_sym_9859 ∅) (0 ⊞₂ θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 ∅)))
      ≤ aux_sym_2804 (0 ⊞₂ θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247))) := Lift.aux_le_lem_8409 _ _
    _ ≤ aux_sym_2804 (0 : w.A.M.F) + aux_sym_2804 (θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247))) :=
        aux_sym_4249.aux_sym_1256.AuxNs423.aux_le_lem_3726 _ _
    _ = 0 := by rw [aux_eq_zero_lem_2150, aux_eq_lem_14871, hB', hneg]; simp

theorem le_of_nnreal_lem_189 (θ : ℝ≥0) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {u : w.A.M.F} (hu : aux_sym_34 Z u) :
    aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ u) ≤ aux_sym_2804 u := by
  have h1 := dist_le_of_nnreal_lem_42 (W := w.A.toAuxStruct53) (hu.aux_lem_32935 aux_sym_5944) ((aux_lem_10031 (w := w) Z).aux_lem_32935 aux_sym_5944) θ
  have h2 := dist_triangle (aux_sym_23 w.A.toAuxStruct53 θ u) (aux_sym_23 w.A.toAuxStruct53 θ 0) 0
  rw [dist_eq_lem_43, dist_eq_lem_43]
  rw [← dist_eq_lem_43 (aux_sym_23 w.A.toAuxStruct53 θ 0), eq_zero_of_nnreal_lem_20] at h2
  rw [← dist_eq_lem_43 u] at h1 ⊢
  linarith

theorem aux_lem_16682 (R : ℝ) (hR : 0 ≤ R) : aux_sym_740 (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [aux_sym_6440.aux_sym_8603, show -R ≤ 0 by linarith]
  · intro a ha
    simp [aux_sym_6440.aux_sym_8603, show ¬ a ≤ 0 by intro h; linarith]

theorem aux_lem_16805 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem eq_zero_of_finset_lem_40 {σ : Type} (s : Finset σ) : aux_sym_4518 s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, aux_sym_3680]

theorem sum_le_of_finset_lem_42 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  have h := dist_sum_le_of_finset_lem_2 s u (fun _ => (0 : w.A.M.F))
  rw [eq_zero_of_finset_lem_40] at h
  rw [dist_eq_lem_43]
  simpa [← dist_eq_lem_43] using h
theorem le_of_nnreal_lem_28 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : AuxNs269 → AuxStruct302 w Γ)
    {F : ℝ} (hz : ∀ v (X : aux_sym_1797 → Γ), AuxNs2909 X → aux_sym_2804 ((z v).Y X) ≤ F) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_2804 ((nnrealDef_221 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i)))
      (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun _ => AuxNs207.aux_sym_256) (4 * F + 2 / ϖ) := by
    refine AuxNs207.aux_sym_7087.aux_sym_5632 aux_sym_11033 aux_lem_16805 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (aux_sym_4323 (aux_sym_1160 i) • (z (aux_sym_1160 i)).Y Y) 0 ≤ 4 * F
    rw [← dist_eq_lem_43, aux_eq_lem_14871]
    have hc : (aux_sym_4323 (aux_sym_1160 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [aux_sym_4323, aux_sym_1160] <;> norm_num
    have hF := hz (aux_sym_1160 i) Y hY
    have h0 := aux_sym_6881 ((z (aux_sym_1160 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (aux_sym_4323 (aux_sym_1160 i))]
  have h2 : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w Γ)) AuxNs207.aux_sym_256
      (2 * 0 + 22 / ϖ) := by
    refine AuxNs207.of_nnreal_lem_450 aux_sym_11033 aux_lem_16805 (by norm_num) hϖ AuxNs207.aux_sym_256 (fun Y hY => ?_)
    exact ⟨0, aux_lem_16682 _ (by positivity), by simp [AuxNs207.aux_sym_256]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show aux_sym_2804 ((3 : ℝ≥0) • (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R _).Y X) ≤ _
  rw [aux_eq_lem_14871, dist_eq_lem_43]
  have aux_sym_7858 := dist_triangle ((AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i))).Y X)
    ((AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w Γ)).Y X) 0
  have : (AuxNs207.aux_sym_256 : AuxStruct302 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

theorem aux_lem_22340 {Γ Δ : Type} {X : aux_sym_1797 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

theorem log_card_le_lem_123 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_2804 ((auxDef_66 (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show aux_sym_2804 (aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))) ≤ _
  refine (sum_le_of_finset_lem_42 _ _).trans ?_
  have hi : ∀ i, aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := aux_lem_22340 hX.1 (fun x => auxDef_10052 v i (T x))
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 hl]
    apply Real.sqrt_le_sqrt
    rw [← AuxNs2909.H hX]
    exact aux_le_lem_9674 hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

theorem card_le_of_finset_lem_73 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (hinj : Function.Injective (finsetDef_400 𝓔 N))
    {aux_sym_2776 : ℝ} (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (h0 : 0 ≤ aux_sym_2776) :
    (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (2 * aux_sym_2776 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊aux_sym_2776⌋ with hM
  have hmem : ∀ x α, finsetDef_400 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (h_step_15686 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(finsetDef_400 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨finsetDef_400 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have aux_sym_7333 : 0 ≤ M := Int.floor_nonneg.mpr h0
  have h_step_7053 : (M : ℝ) ≤ aux_sym_2776 := Int.floor_le aux_sym_2776
  have hcard : Fintype.card (AuxStruct196 κ m) = κ * (m + 1) := by simp [AuxStruct196]
  rw [hcard] at hc
  calc (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * aux_sym_2776 + 1) ^ (κ * (m + 1)) := by
        have h_step_47355 : (0 : ℝ) ≤ M := by exact_mod_cast aux_sym_7333
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith


theorem indicator_le_lem_10 (g : aux_sym_6503) (i₀ kl aux_sym_2565 m j : ℕ) (μ : ℝ) :
    Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1) j μ ≤ 1 := by
  unfold Cone.auxDef_5939
  split_ifs
  · by_cases h : μ ∈ auxDef_568 g i₀ kl aux_sym_2565
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · simp

theorem measurable_lem_67 (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) : MeasurableSet (auxDef_568 g i₀ kl aux_sym_2565) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc

theorem measurable_indicator_lem_4 (g : aux_sym_6503) (i₀ kl aux_sym_2565 m j : ℕ) :
    Measurable (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1) j) := by
  unfold Cone.auxDef_5939
  split_ifs
  · exact measurable_const.indicator (measurable_lem_67 g i₀ kl aux_sym_2565)
  · exact measurable_const

theorem mem_of_finset_lem_84 {g : aux_sym_6503} {i₀ kl aux_sym_2565 i : ℕ} (hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565)) {μ : ℝ}
    (hμ : μ ∈ g.aux_sym_2084 i) : μ ∈ auxDef_568 g i₀ kl aux_sym_2565 :=
  Set.mem_iUnion₂.2 ⟨i, hi, hμ⟩

theorem indicator_lem_5 {g : aux_sym_6503} {i₀ kl aux_sym_2565 : ℕ} (aux_sym_8910 : kl ≤ i₀) (m : ℕ) :
    (AuxNs3637.expDef_23 g i₀ kl aux_sym_2565).AuxNs4445 (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1)) := by
  refine ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · have hi' : i < kl + aux_sym_2565 := hi
    rw [AuxNs3637.aux_eq_lem_4579] at hμ hμ'
    have hmem : i + (i₀ - kl) ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := mem_of_finset_lem_84 hmem hμ
    have h2 := mem_of_finset_lem_84 hmem hμ'
    unfold Cone.auxDef_5939
    split_ifs
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · rfl
  · have hn : μ ∉ auxDef_568 g i₀ kl aux_sym_2565 := by
      intro h
      obtain ⟨i', hi', hμ'⟩ := Set.mem_iUnion₂.1 h
      have hi'' := Finset.mem_Ico.1 hi'
      have h3 := hμ (i' - (i₀ - kl)) (by show i' - (i₀ - kl) < kl + aux_sym_2565; omega)
      rw [AuxNs3637.aux_eq_lem_4579, Nat.sub_add_cancel hi''.1] at h3
      exact h3 hμ'
    unfold Cone.auxDef_5939
    split_ifs
    · exact Set.indicator_of_notMem hn _
    · rfl

theorem aux_le_lem_3197 {g : aux_sym_6503} {m n i₀ kl aux_sym_2565 : ℕ} {ε : ℝ} (hmn : m ≤ n) (aux_sym_8910 : kl ≤ i₀)
    (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1 / 10) (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊) (h_step_9585 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    integralNnrealFinsetDef n (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1))
      (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1)) ≤ m * ε⁻¹ := by
  have aux_sym_6778 : integralNnrealFinsetDef n (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1))
      (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1)) =
      integralNnrealFinsetDef m (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1))
        (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1)) := by
    unfold integralNnrealFinsetDef
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : ¬ j < m := by simpa using hj
    simp [Cone.auxDef_5939, hj']
  rw [aux_sym_6778]
  refine (le_of_measurable_nnreal_lem_7 (indicator_lem_5 aux_sym_8910 m) (indicator_le_lem_10 g i₀ kl aux_sym_2565 m)
    (measurable_indicator_lem_4 g i₀ kl aux_sym_2565 m)).trans ?_
  have hη := g.fld_2681
  have h_step_17229 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith)
  have h_step_28972 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have aux_sym_2961 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have aux_sym_7560 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [h_step_9585]
    exact Nat.ceil_lt_add_one (div_nonneg h_step_17229 hη.le)
  have aux_sym_514 : (aux_sym_2565 : ℝ) < Real.log 2 / g.η + 1 := by
    rw [h_step_22961]
    exact Nat.ceil_lt_add_one (div_nonneg h_step_42120 hη.le)
  have h_step_21851 := g.fld_1681
  have hK : ((AuxNs3637.expDef_23 g i₀ kl aux_sym_2565).K : ℝ) * (AuxNs3637.expDef_23 g i₀ kl aux_sym_2565).η ≤ ε⁻¹ := by
    show ((kl + aux_sym_2565 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg m)

end aux_sym_10207.AuxNs5264
