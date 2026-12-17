import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X X' : Type} {n : ℕ}

private lemma aux_sym_6856 (U : aux_sym_2191 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.aux_sym_127 g ≤ U.aux_sym_127 g' := by
  unfold aux_sym_2191.aux_sym_127
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma norm_log_of_complex_lem_2 {U : aux_sym_2191 X n} {f : X → ℂ} (hf : U.AuxNs3221 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.AuxNs670 fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : aux_sym_5167.aux_sym_7962.aux_sym_273 (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma sum_mem_of_finset_lem (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.AuxNs670 (B i)) : U.AuxNs670 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, aux_sym_1264, -⟩ := l.aux_sym_11016 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aux_sym_1264 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma aux_lem_9344 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {B : X → ℝ} (h : U.AuxNs670 B)
    (k : ℕ) : U.AuxNs670 ((k : ℝ) • B) := by
  have := sum_mem_of_finset_lem l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma aux_lem_18399 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {B : X → ℝ} (h : U.AuxNs670 B) :
    U.AuxNs179 B :=
  ⟨B, 0, h, (l.aux_sym_11016 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma aux_lem_18799 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ} (hφ : U.AuxNs179 φ)
    (hψ : U.AuxNs179 ψ) : U.AuxNs179 (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, aux_sym_1264, -⟩ := l.aux_sym_11016 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', aux_sym_1264 _ _ hB hC, aux_sym_1264 _ _ hB' hC', by abel⟩

private lemma aux_lem_664 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ} (hφ : U.AuxNs179 φ)
    (hψ : U.AuxNs179 ψ) : U.AuxNs179 (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, aux_sym_1264, -⟩ := l.aux_sym_11016 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, aux_sym_1264 _ _ hB hC', aux_sym_1264 _ _ hB' hC, by abel⟩

private lemma aux_lem_23556 {U : aux_sym_2191 X n} {φ : X → ℝ} (h : U.AuxNs179 φ) : U.AuxNs627 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma aux_lem_23132 {n' : ℕ} {U : aux_sym_2191 X n} {U' : aux_sym_2191 X n'} (h_step_31574 : ∀ B, U.AuxNs670 B → U'.AuxNs670 B) {φ : X → ℝ}
    (h : U.AuxNs179 φ) : U'.AuxNs179 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', h_step_31574 B hB, h_step_31574 B' hB', rfl⟩

private lemma aux_lem_24008 {U U' : aux_sym_2191 X n} (h_step_54887 : U'.Ω ⊆ U.Ω) (aux_sym_3024 : ∀ f, U.AuxNs3221 f → U'.AuxNs3221 f)
    {B : X → ℝ} (h : U.AuxNs670 B) : U'.AuxNs670 B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => aux_sym_3024 _ (hW i), fun x hx => hpos x (h_step_54887 hx)⟩

private lemma aux_le_lem_3368 (l : AuxNs263) {d m : ℕ} (W : aux_sym_2191 X' n) (hW : W.mvpolyEvalDef_9)
    (z : X' → AuxStruct22 (d + 2)) (hz : ∀ x, Function.Injective (z x) ∧ z x 0 = 0 ∧ z x 1 = 1) (hm : 0 < m)
    (hr : AuxNs1525 W z m) : ∃ θ' : X' → ℝ, W.AuxNs179 θ' ∧ ∃ K : ℝ, ∀ x ∈ W.Ω,
      aux_sym_153 z x / m ≤ θ' x ∧ θ' x ≤ aux_sym_153 z x / m + K := by
  classical
  choose! r h_step_51937 h_step_22520 using hr
  have h_step_53201 : (0 : ℝ) < m := by exact_mod_cast hm
  have aux_sym_8036 : ∀ i j, i ≠ j → ∀ x ∈ W.Ω, r i j x ≠ 0 := by
    intro i j hij x hx h0
    have h := h_step_22520 i j hij x hx
    rw [h0, zero_pow hm.ne'] at h
    exact hij ((hz x).1 (sub_eq_zero.1 h.symm))
  have hQ : ∀ i j, i ≠ j → ∀ x ∈ W.Ω,
      Real.log (‖r i j x‖ ^ 2) = Real.log (‖z x i - z x j‖ ^ 2) / m := by
    intro i j hij x hx
    have h : ‖z x i - z x j‖ ^ 2 = (‖r i j x‖ ^ 2) ^ m := by
      rw [← h_step_22520 i j hij x hx, norm_pow]
      ring
    rw [h, Real.log_pow (‖r i j x‖ ^ 2) m]
    field_simp
  set a : Fin (d + 1) → X' → ℂ := fun k => r k.succ 0 with ha
  have h_step_27902 : ∀ k, W.AuxNs3221 (a k) := fun k => h_step_51937 _ _ (Fin.succ_ne_zero k)
  have h_step_36865 : ∀ x ∈ W.Ω, aux_sym_1914 (z x) = ∑ k, (‖a k x‖ ^ 2) ^ m := by
    intro x hx
    have hA : ∀ k : Fin (d + 1), ‖z x k.succ‖ ^ 2 = (‖a k x‖ ^ 2) ^ m := by
      intro k
      have h := h_step_22520 k.succ 0 (Fin.succ_ne_zero k) x hx
      rw [(hz x).2.1, sub_zero] at h
      rw [← h, norm_pow]
      ring
    unfold aux_sym_1914
    rw [Fin.sum_univ_succ, (hz x).2.1, norm_zero]
    simp [hA]
  have h_step_49122 : ∀ x ∈ W.Ω, 0 < aux_sym_5167.aux_sym_7962.aux_sym_273 a x := by
    intro x hx
    have h0 : a 0 x ≠ 0 := aux_sym_8036 _ _ (Fin.succ_ne_zero 0) x hx
    unfold aux_sym_5167.aux_sym_7962.aux_sym_273 aux_sym_1914
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h0) 2)
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖a k x‖) (Finset.mem_univ 0))
  have hP : ∀ x ∈ W.Ω, aux_sym_18 z x / m ≤ Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) ∧
      Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) ≤ aux_sym_18 z x / m + Real.log (d + 1) := by
    intro x hx
    have hS := h_step_49122 x hx
    have h_step_53826 : aux_sym_5167.aux_sym_7962.aux_sym_273 a x = ∑ k, ‖a k x‖ ^ 2 := rfl
    have h_step_37854 : ∀ k, 0 ≤ ‖a k x‖ ^ 2 := fun k => sq_nonneg _
    have h_step_109 : ∀ k, ‖a k x‖ ^ 2 ≤ aux_sym_5167.aux_sym_7962.aux_sym_273 a x := fun k => by
      rw [h_step_53826]; exact Finset.single_le_sum (fun j _ => h_step_37854 j) (Finset.mem_univ k)
    have h_step_3403 : aux_sym_18 z x = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by rw [aux_sym_18, h_step_36865 x hx]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hT : 0 < ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h0 : a 0 x ≠ 0 := aux_sym_8036 _ _ (Fin.succ_ne_zero 0) x hx
      exact lt_of_lt_of_le (pow_pos (pow_pos (norm_pos_iff.2 h0) 2) m)
        (Finset.single_le_sum (fun k _ => pow_nonneg (h_step_37854 k) m) (Finset.mem_univ 0))
    have aux_sym_8976 : ∑ k, (‖a k x‖ ^ 2) ^ m ≤ aux_sym_5167.aux_sym_7962.aux_sym_273 a x ^ m := by
      rw [hm']
      calc ∑ k, (‖a k x‖ ^ 2) ^ (m' + 1) = ∑ k, (‖a k x‖ ^ 2) ^ m' * ‖a k x‖ ^ 2 := by
            simp only [pow_succ]
        _ ≤ ∑ k, aux_sym_5167.aux_sym_7962.aux_sym_273 a x ^ m' * ‖a k x‖ ^ 2 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h_step_37854 k) (h_step_109 k) m') (h_step_37854 k)
        _ = aux_sym_5167.aux_sym_7962.aux_sym_273 a x ^ (m' + 1) := by rw [← Finset.mul_sum, ← h_step_53826, pow_succ]
    have aux_sym_10764 : aux_sym_5167.aux_sym_7962.aux_sym_273 a x ^ m / ((d : ℝ) + 1) ^ m' ≤ ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k => ‖a k x‖ ^ 2)
        (fun k _ => h_step_37854 k) m'
      rw [Finset.card_univ, Fintype.card_fin, ← h_step_53826] at h
      rw [hm']
      push_cast at h
      exact h
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hL : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h1 : Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) ≤ m * Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hT aux_sym_8976
    have h2 : m * Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) - m' * Real.log ((d : ℝ) + 1) ≤
        Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by
      have h := Real.log_le_log (by positivity) aux_sym_10764
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      exact h
    have hmm : (m' : ℝ) ≤ m := by rw [hm']; push_cast; linarith
    rw [h_step_3403]
    constructor
    · rw [div_le_iff₀ h_step_53201]
      linarith
    · have h3 : m * Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) ≤
          Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1) := by nlinarith
      calc Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) = m * Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) / m := by
            field_simp
        _ ≤ (Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1)) / m := by gcongr
        _ = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) / m + Real.log ((d : ℝ) + 1) := by field_simp
  have h_step_31319 : W.AuxNs670 fun x => Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) :=
    ⟨d + 1, a, h_step_27902, fun x hx => ⟨h_step_49122 x hx, rfl⟩⟩
  refine ⟨fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) - Real.log (‖r i j x‖ ^ 2)), ?_,
    ∑ _i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase _i, Real.log ((d : ℝ) + 1), ?_⟩
  · refine ⟨∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, fun x => Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x),
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, fun x => Real.log (‖r i j x‖ ^ 2), ?_, ?_, ?_⟩
    · exact sum_mem_of_finset_lem l hW _ fun i _ => sum_mem_of_finset_lem l hW _ fun j _ => h_step_31319
    · exact sum_mem_of_finset_lem l hW _ fun i _ => sum_mem_of_finset_lem l hW _ fun j hj =>
        norm_log_of_complex_lem_2 (h_step_51937 i j (Finset.ne_of_mem_erase hj).symm) (aux_sym_8036 i j (Finset.ne_of_mem_erase hj).symm)
    · funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
  · intro x hx
    dsimp only
    have aux_sym_8526 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) - Real.log (‖r i j x‖ ^ 2))) = aux_sym_153 z x / m +
        ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, (Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) - aux_sym_18 z x / m) := by
      rw [aux_sym_153, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ i j (Finset.ne_of_mem_erase hj).symm x hx]
      ring
    rw [aux_sym_8526]
    constructor
    · have h := Finset.sum_nonneg fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ.erase i) => sub_nonneg.2 (hP x hx).1
      linarith
    · have h := Finset.sum_le_sum fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ.erase i) => (by linarith [(hP x hx).2] :
          Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 a x) - aux_sym_18 z x / m ≤ Real.log ((d : ℝ) + 1))
      linarith

private lemma norm_exp_lt_of_complex_lem (l : AuxNs263) {e : ℕ} {U V : aux_sym_2191 X n} {J : X → ℂ} {π : X' → X}
    (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V J) (hπ : U.AuxNs151 π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (h_step_42243 : U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (h_step_23956 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).aux_sym_127 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, h_step_38912, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, h_step_21602, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [h_step_38912 _ hg]
  calc (U.pull π).aux_sym_127 (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).aux_sym_127 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine aux_sym_6856 _ fun z hz => ?_
        by_cases aux_sym_5952 : J (π z) = 0
        · simp [aux_sym_5952]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 aux_sym_5952) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [h_step_23956 z hz])
    _ = U.aux_sym_127 (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := h_step_21602 _
    _ ≤ U.aux_sym_127 (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine aux_sym_6856 _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold aux_sym_2191.aux_sym_127
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) h_step_42243

theorem aux_lem_28059 : auxDef_4772 := by
  intro l c aux_sym_5033 aux_sym_662 n d m e X X' _ _ U V J y κ π hU hy hκ h_step_42243 hUV hπ hm hroots
  have hUs : U.mvpolyEvalDef_9 := hU.1
  have hVs : V.mvpolyEvalDef_9 := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_54887, -⟩ := hUV.2.2.1
    rw [h_step_54887]
    exact fun x hx => hx.1
  have h_step_49833 : V.AuxNs3221 J := hUV.2.2.2.2.1
  have h_step_35628 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨-, -, h_step_6745, hcov⟩ := l.change (n + 1) X U V J hU hUV
  obtain ⟨h_step_35884, -, h_step_20997, -, -⟩ := hcov X' π e hπ
  obtain ⟨h_step_30760, -, -, -, h_step_25093, -, -, -, -, -⟩ := l.cover (n + 1) X X' U π e hUs hπ
  obtain ⟨hWs, -, -, h_step_23375, -, -, -, -, -, -⟩ := l.cover (n + 1) X X' V π e hVs h_step_35884
  obtain ⟨-, h_step_10554, h_step_30164, -, -, -⟩ := aux_sym_662 (n + 1) d X U y hUs hy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  obtain ⟨θ', h_step_38430, K, h_step_23956⟩ := aux_le_lem_3368 l (U.pull π) h_step_30760 (y ∘ π)
    (fun x => hy.2.1 (π x)) hm hroots
  have h_step_41360 : (V.pull π).AuxNs179 θ' :=
    aux_lem_23132 (fun B hB => aux_lem_24008 hWU h_step_20997 hB) h_step_38430
  have h_step_54311 : (V.pull π).AuxNs179 (κ ∘ π) := by
    obtain ⟨B, B', hB, hB', h_step_52636⟩ := hκ
    refine ⟨B ∘ π, B' ∘ π, aux_lem_24008 hWU h_step_20997 (h_step_25093 B hB),
      aux_lem_24008 hWU h_step_20997 (h_step_25093 B' hB'), ?_⟩
    rw [h_step_52636]
    rfl
  have h_step_52312 : (V.pull π).AuxNs670 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    norm_log_of_complex_lem_2 (h_step_23375 J h_step_49833) fun z hz => h_step_35628 _ hz
  have h_step_34361 : (V.pull π).AuxNs179 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z :=
    aux_lem_664 l hWs (aux_lem_664 l hWs h_step_54311 (aux_lem_18399 l hWs h_step_52312)) h_step_41360
  have h_step_29639 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (V.pull π).Ω :=
    ((l.aux_sym_11016 (n + 1) X' (V.pull π) hWs).2.2.2.2.2.2.2.2 _ (aux_lem_23556 h_step_34361)).1
  have h_step_10052 := norm_exp_lt_of_complex_lem l hU hUV hπ (h_step_42243 (1 / m) (by positivity)) (θ' := θ')
    (fun z hz => by
      have h : aux_sym_153 y (π z) / m ≤ θ' z := (h_step_23956 z hz).1
      calc 1 / (m : ℝ) * aux_sym_153 y (π z) = aux_sym_153 y (π z) / m := by ring
        _ ≤ θ' z := h) h_step_29639
  have h_step_11883 : V.AuxNs627 κ := h_step_6745 κ (aux_lem_23556 hκ)
  have h_step_35864 : V.AuxNs627 (aux_sym_153 y) := h_step_6745 _ (aux_lem_23556 h_step_10554)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 X' (V.pull π) hWs,
    ((aux_sym_5033 n X V hVs).1 κ h_step_11883).1, ((aux_sym_5033 n X V hVs).1 _ h_step_35864).1,
    c.aux_sym_5147 n X' (V.pull π) _ hWs h_step_29639 h_step_10052] with L h_step_47016 aux_sym_7648 h_step_46578 h_step_36284 h_step_53199
  obtain ⟨h_step_54344, h_step_42747, -, -, -, h_step_40629, -, -⟩ := h_step_47016
  obtain ⟨hCs, -, -, h_step_154, h_step_48957, -, -, -⟩ := aux_sym_7648
  have hC : (V.pull π).aux_sym_215 L = (V.aux_sym_215 L).pull π := rfl
  have h_step_11493 : (V.aux_sym_215 L).AuxNs151 π e := ⟨fun x hx => h_step_35884.1 x hx.1, fun x hx => h_step_35884.2 x hx.1⟩
  obtain ⟨-, h_step_40226, -, -, -, h_step_12996, -, -, -, -⟩ := l.cover 1 X X' (V.aux_sym_215 L) π e h_step_54344 h_step_11493
  obtain ⟨-, -, -, -, h_step_17765⟩ := l.degree X (V.aux_sym_215 L) h_step_54344
  obtain ⟨-, h_step_5911, h_step_11287, -, h_step_43137⟩ := l.degree X' ((V.pull π).aux_sym_215 L) hCs
  obtain ⟨-, -, -, -, -, -, h_step_13895, -, -⟩ := l.aux_sym_11016 1 X' ((V.pull π).aux_sym_215 L) hCs
  set C := (V.pull π).aux_sym_215 L with h_step_29206
  have h_step_7316 : C.AuxNs627 (κ ∘ π) := by rw [hC]; exact h_step_12996 κ (h_step_40629 κ h_step_11883)
  have h_step_39674 : C.AuxNs627 (aux_sym_153 y ∘ π) := by rw [hC]; exact h_step_12996 _ (h_step_40629 _ h_step_35864)
  have h_step_34327 : C.AuxNs179 θ' := aux_lem_23132 h_step_48957 h_step_41360
  have hJC : C.AuxNs670 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_step_48957 _ h_step_52312
  have h_step_1050 : C.AuxNs179 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    aux_lem_18799 l hCs (aux_lem_664 l hCs (aux_lem_23132 h_step_48957 h_step_54311)
      (aux_lem_18399 l hCs hJC)) (aux_lem_18399 l hCs (aux_lem_9344 l hCs h_step_13895 n))
  have h_step_13793 : C.aux_sym_327 (κ ∘ π) = e * V.aux_sym_8850 κ := by
    rw [hC, (h_step_17765 κ (h_step_40629 κ h_step_11883)).2.2.2 X' π e h_step_11493, h_step_46578]
  have h_step_35984 : C.aux_sym_327 (aux_sym_153 y ∘ π) = e * V.aux_sym_8850 (aux_sym_153 y) := by
    rw [hC, (h_step_17765 _ (h_step_40629 _ h_step_35864)).2.2.2 X' π e h_step_11493, h_step_36284]
  have h_step_53473 : C.aux_sym_327 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    h_step_11287 (J ∘ π) (h_step_154 _ (h_step_23375 J h_step_49833)) fun z hz => h_step_35628 _ hz.1
  have h_step_7792 : C.aux_sym_327 C.α = e * V.aux_sym_377 := by
    rw [h_step_5911, hC, h_step_40226, h_step_42747]
    push_cast
    ring
  have hJt : C.AuxNs627 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := aux_lem_23556 (aux_lem_18399 l hCs hJC)
  have hαt : C.AuxNs627 ((n : ℝ) • C.α) :=
    aux_lem_23556 (aux_lem_18399 l hCs (aux_lem_9344 l hCs h_step_13895 n))
  have h_step_7552 : C.aux_sym_327 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.aux_sym_8850 κ + e * n * V.aux_sym_377 := by
    have h1 := ((h_step_43137 _ (Submodule.sub_mem _ h_step_7316 hJt)).2.2.1 _ hJt).1
    have h2 := ((h_step_43137 _ (Submodule.sub_mem _ h_step_7316 hJt)).2.2.1 _ hαt).1
    have h3 := (h_step_43137 _ (aux_lem_23556 (aux_lem_18399 l hCs h_step_13895))).2.1 n
    rw [sub_add_cancel, h_step_13793, h_step_53473] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, h_step_7792]
    linarith
  have h_step_36575 : C.Le θ' ((1 / (m : ℝ)) • (aux_sym_153 y ∘ π)) := ⟨K, fun z hz => by
    have h : θ' z ≤ aux_sym_153 y (π z) / m + K := (h_step_23956 z (hWU hz.1)).2
    calc θ' z ≤ aux_sym_153 y (π z) / m + K := h
      _ = ((1 / (m : ℝ)) • (aux_sym_153 y ∘ π)) z + K := by simp [div_eq_inv_mul]⟩
  have h_step_17330 : C.aux_sym_327 θ' ≤ e * V.aux_sym_8850 (aux_sym_153 y) / m := by
    have h1 := ((h_step_43137 _ (aux_lem_23556 h_step_34327)).2.2.1 _ (Submodule.smul_mem _ (1 / (m : ℝ)) h_step_39674)).2 h_step_36575
    rw [(h_step_43137 _ h_step_39674).2.1, h_step_35984] at h1
    calc C.aux_sym_327 θ' ≤ 1 / (m : ℝ) * (e * V.aux_sym_8850 (aux_sym_153 y)) := h1
      _ = e * V.aux_sym_8850 (aux_sym_153 y) / m := by ring
  have h_step_35532 : C.Le 0 θ' := by
    obtain ⟨K₀, hK₀⟩ := h_step_30164
    refine ⟨K₀ / m, fun z hz => ?_⟩
    have h1 : aux_sym_153 y (π z) / m ≤ θ' z := (h_step_23956 z (hWU hz.1)).1
    have h2 : 0 ≤ (aux_sym_153 y (π z) + K₀) / m := div_nonneg (hK₀ _ (hVU hz.1)) (Nat.cast_nonneg m)
    rw [add_div] at h2
    show (0 : ℝ) ≤ θ' z + K₀ / m
    linarith
  have h_step_38663 : C.aux_sym_127 (fun z => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) z - 1 * θ' z))) < ⊤ := by
    convert h_step_53199 using 4 with z
    ring_nf
  have hadj := c.adjunction X' C _ θ' 1 hCs h_step_1050 h_step_34327 h_step_35532 zero_le_one h_step_38663
  rw [h_step_7552] at hadj
  have key : (e : ℝ) * (n * V.aux_sym_377 + (V.aux_sym_8850 κ - 2 * V.aux_sym_8850 (aux_sym_153 y) / m)) =
      e * V.aux_sym_8850 κ + e * n * V.aux_sym_377 - 2 * (e * V.aux_sym_8850 (aux_sym_153 y) / m) := by ring
  rw [key]
  linarith

end aux_sym_5167.aux_sym_7962.aux_sym_116
