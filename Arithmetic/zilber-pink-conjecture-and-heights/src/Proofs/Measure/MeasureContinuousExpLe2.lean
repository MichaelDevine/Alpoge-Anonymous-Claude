module
public import Proofs.General.LogNnrealLe15
public import Proofs.Measure.MeasureExpLogLe22
public import Proofs.Measure.MeasureExpLogLe26
public import Proofs.Measure.MeasurableMeasureExp16
public import Proofs.Measure.MeasurableMeasureIntegrableLe86
public import Proofs.Measure.MeasureZmodLogNe4
public import Proofs.Measure.MeasureZmodLogNe3
public import Proofs.Measure.MeasureZmodNnreal30
public import Proofs.Measure.MeasurableMeasureLog8
public import Proofs.Measure.MeasurableContinuousLogLt2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs4016
open aux_sym_9833.AuxNs38

section complexDistDef_7
variable {w : AuxNs1686} {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA aux_sym_6470 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem aux_le_lem_1716 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
  have hκ := h_step_51115.fld_1405
  have h_step_47870 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_step_47870 (by omega)
      _ ≤ m := h_step_51115.fld_581
  have aux_sym_6639 : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans h_step_51115.fld_1307
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) aux_sym_6639
  have h_step_40688 : (m : ℝ) ^ 3 ≤ wd :=
    aux_sym_6639.trans ((le_self_pow₀ hS1 (by norm_num)).trans (aux_le_lem_10002 h_step_51115))
  refine ⟨hm, hℓ, aux_sym_6639, h_step_40688, ?_⟩
  have hA := h_step_51115.aux_sym_4136
  have h_step_37854 : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
      have h12 : (0 : ℝ) ≤ (m : ℝ) ^ 12 := by positivity
      calc 4 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := by gcongr
        _ = (m : ℝ) ^ 13 := by ring
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := h_step_51115.fld_1307

theorem aux_le_lem_10128 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, h_step_40688, -⟩ := aux_le_lem_1716 h_step_51115
  have h_step_45511 : 0 ≤ wd := le_trans (by positivity) h_step_40688
  have h_step_6812 : 0 ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
  have h_step_37854 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact h_step_51115.aux_sym_4136
        · exact h_step_51115.fld_581
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := h_step_51115.fld_46

theorem of_nnreal_card_lem_7 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, AuxNs5949 (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    AuxNs2219 ω S (2 * m) a := by
  obtain ⟨hm, hℓ, aux_sym_6639, -, h_step_109⟩ := aux_le_lem_1716 h_step_51115
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) aux_sym_6639
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans h_step_109, fun P hP => ?_⟩
  have aux_sym_5417 := h_step_51115.log_fld_18 P hP
  have h_step_46413 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact aux_sym_5417.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := aux_sym_6639

theorem aux_le_lem_722 (A α : ℕ) {x y : ℝ} (hxy : x ≤ y) : aux_decl_55 A α x ≤ aux_decl_55 A α y := by
  unfold aux_decl_55
  exact min_le_min le_rfl (max_le_max (by gcongr) le_rfl)

theorem eq_zero_of_nnreal_lem_43 {x y z : ℝ≥0} (h : min 1 (x + y + z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x + y + z = 0 := by
    rcases min_choice (1 : ℝ≥0) (x + y + z) with h' | h'
    · rw [h'] at h; exact absurd h one_ne_zero
    · rwa [h'] at h
  obtain ⟨hxy, hz⟩ := add_eq_zero.mp h1
  obtain ⟨hx, hy⟩ := add_eq_zero.mp hxy
  exact ⟨hx, hy, hz⟩

theorem aux_le_lem_4473 (B₁ : ℕ) : 0 ≤ logDef_8 B₁ := by
  unfold logDef_8
  have : (1 : ℝ) ≤ (aux_sym_10891 B₁ : ℝ) := by unfold aux_sym_10891; norm_cast; omega
  have := Real.log_nonneg this
  linarith

theorem aux_lem_18960 (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (α a : Fin (2 ^ h)) :
    AuxNs5949 (2 * m) (fun i μ =>
      (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · have hc : Continuous (aux_decl_55 (2 ^ h) a) := by
      unfold aux_decl_55; fun_prop
    exact (hc.measurable.comp ((measurable_lem_77 m k wd (r α) i).div_const _)).real_toNNReal
  · have : aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m)) ≤ 1 := by
      unfold aux_decl_55; exact min_le_left _ _
    simpa using this
  · apply Real.toNNReal_le_toNNReal
    apply aux_le_lem_722
    exact div_le_div_of_nonneg_right (aux_lem_9194 m k wd (r α) μ (Nat.le_succ i))
      (aux_le_lem_4473 _)
  · funext μ
    have hj := congrFun ((aux_lem_25404 (ℓ := 0) hT α a).2.2.2 i hi) μ
    exact (eq_zero_of_nnreal_lem_43 hj).1

theorem aux_lem_2409 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : AuxNs5372 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (aux_decl_55 (2 ^ h) (h_step_5853 x).2 (logFinsetSumDef_17 m k wd (r (h_step_5853 x).1) μ i / logDef_8 (aux_sym_6783 m))).toNNReal)
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_step_40688, h_step_109⟩ := aux_le_lem_1716 h_step_51115
  have h_step_45511 : 0 ≤ wd := le_trans (by positivity) h_step_40688
  have h_step_6812 : 0 ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_step_42719 := aux_le_lem_10128 h_step_51115
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_step_42719
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_step_37358 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_13102 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_step_37358]; refine le_trans (le_of_eq ?_) h_step_42719; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_step_38439 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m)) ≤ 1 := by
      unfold aux_decl_55; exact min_le_left _ _
    simpa using this
  have h_step_43678 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact h_step_109
  have aux_sym_8200 := AuxNs1686.AuxNs346.aux_decl_100 (w := w) h_step_51115.aux_sym_2732 (n := 2 * m) (A := 2 ^ h) h_step_43678
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => aux_lem_18960 hT α a) h_step_38439 (aux_le_lem_10203 h_step_51115 hq _).1 H
  have hst : AuxNs2219 ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (aux_decl_55 (2 ^ h) x.1 (logFinsetSumDef_17 m k wd (r x.2) μ i / logDef_8 (aux_sym_6783 m))).toNNReal) := by
    refine of_nnreal_card_lem_7 h_step_51115 ?_ (fun _ _ x => aux_lem_18960 hT x.2 x.1) (fun P x => h_step_38439 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have aux_sym_8919 := AuxNs2014.of_nnreal_lem_448 (w := w) ((Equiv.prodComm _ _).trans h_step_5853.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (aux_decl_55 (2 ^ h) (h_step_5853 x).2 (logFinsetSumDef_17 m k wd (r (h_step_5853 x).1) μ i / logDef_8 (aux_sym_6783 m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) aux_sym_8200
  refine AuxNs1686.AuxNs346.mono' aux_sym_8919 ?_ ?_
  · rw [h_step_37358]
  · rw [h_step_13102]

theorem aux_lem_27728 (g : aux_sym_6503) {i j : ℕ} (hij : i < j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  unfold aux_sym_6503.aux_sym_2084
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    have := g.fld_2271
    have := g.fld_2681
    gcongr
  linarith

theorem aux_le_lem_8718 {L : ℕ} (t : AuxStruct14 g L) (iA d : ℕ) (μ : ℝ) :
    t.nnrealFinsetIndicatorDef iA d μ ≤ 1 := by
  unfold AuxStruct14.nnrealFinsetIndicatorDef
  calc ∑ i ∈ Finset.range iA, (if d < t.aux_sym_8131 i then (g.aux_sym_2084 i).indicator 1 μ else 0)
      ≤ ∑ i ∈ Finset.range iA, (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ 1 := by
      by_cases hμ : ∃ i ∈ Finset.range iA, μ ∈ g.aux_sym_2084 i
      · obtain ⟨i₀, hi₀, h_step_52593⟩ := hμ
        have aux_sym_8036 : ∀ j ∈ Finset.range iA, j ≠ i₀ → (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ≥0) μ = 0 := by
          intro j _ hj
          apply Set.indicator_of_notMem
          intro h_step_14393
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact Set.disjoint_left.mp (aux_lem_27728 g h') h_step_14393 h_step_52593
          · exact Set.disjoint_left.mp (aux_lem_27728 g h') h_step_52593 h_step_14393
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ aux_sym_8036]
        simp [Set.indicator_of_mem h_step_52593]
      · push Not at hμ
        rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hμ i hi) _)]
        exact zero_le_one

theorem aux_lem_17506 (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (α a : Fin (2 ^ h)) :
    AuxNs5949 (2 * m) ((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef L) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => aux_le_lem_8718 _ _ _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold AuxStruct14.nnrealFinsetIndicatorDef
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_one.indicator (by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc)
    · exact measurable_const
  · unfold AuxStruct14.nnrealFinsetIndicatorDef
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < (auxDef_5223 hT α a α.isLt).aux_sym_8131 i
    · have h2 : d < (auxDef_5223 hT α a α.isLt).aux_sym_8131 i := by omega
      simp [h1, h2]
    · simp [h1]
  · funext μ
    have hj := congrFun ((aux_lem_25404 (ℓ := 0) hT α a).2.2.2 d hd) μ
    exact (eq_zero_of_nnreal_lem_43 hj).2.2

theorem card_lem_137 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : AuxNs5372 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef L) (fun _ => q) (m * wd) ((m : ℝ) ^ 38)⁻¹) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef L) (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_step_40688, h_step_109⟩ := aux_le_lem_1716 h_step_51115
  have h_step_45511 : 0 ≤ wd := le_trans (by positivity) h_step_40688
  have h_step_47870 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [h_step_51115.fld_1188])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_step_42719 := aux_le_lem_10128 h_step_51115
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_step_5853, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_13102 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_step_42719
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ h_step_109
  have hsg := AuxNs1686.AuxNs346.sum_of_nnreal_card_lem (w := w) h_step_51115.aux_sym_2732 (n := 2 * m) hσ
    (s := fun x (_ : Nat.Primes) => (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef L)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => aux_lem_17506 hT (h_step_5853 x).1 (h_step_5853 x).2)
    (fun x _ d μ => by exact_mod_cast aux_le_lem_8718 _ L d μ) (aux_le_lem_10203 h_step_51115 hq σ).1 H
  refine AuxNs1686.AuxNs346.mono' hsg ?_ ?_
  · rw [hsum]
  · rw [h_step_13102]

end complexDistDef_7

end AuxNs4016
end aux_sym_9833
