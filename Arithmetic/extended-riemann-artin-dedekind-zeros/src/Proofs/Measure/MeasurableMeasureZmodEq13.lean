module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Matrix.MatrixDetAlgHomEq4
public import Proofs.Measure.MeasureMatrixDetEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs1394
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

variable {w : aux_sym_9833.AuxNs1686}

private lemma aux_eq_lem_7828 {g : aux_sym_6503} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.aux_sym_2084 a → μ ∈ g.aux_sym_2084 b → a ≤ b := by
    intro a b ha hb
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.fld_2271.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.fld_2681.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma aux_lt_lem_137 {g : aux_sym_6503} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i₀)
    (j : ℕ) : nnrealFinsetIndicatorDef_6 g f j μ = if j < f i₀ then 1 else 0 := by
  unfold nnrealFinsetIndicatorDef_6
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ aux_sym_8036
    have hn : μ ∉ g.aux_sym_2084 i := fun h => aux_sym_8036 (aux_eq_lem_7828 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma aux_eq_zero_lem_1754 {g : aux_sym_6503} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) (j : ℕ) :
    nnrealFinsetIndicatorDef_6 g f j μ = 0 := by
  unfold nnrealFinsetIndicatorDef_6
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma aux_eq_lem_13627 {g : aux_sym_6503} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i₀) :
    finsetSumDef_115 g f μ = f i₀ := by
  unfold finsetSumDef_115
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ aux_sym_8036
    have hn : μ ∉ g.aux_sym_2084 i := fun h => aux_sym_8036 (aux_eq_lem_7828 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma aux_eq_zero_lem_1747 {g : aux_sym_6503} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    finsetSumDef_115 g f μ = 0 := by
  unfold finsetSumDef_115
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma aux_eq_lem_1110 (g : aux_sym_6503) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    aux_sym_305.aux_sym_294 (finsetSumDef_115 g f) j μ = nnrealFinsetIndicatorDef_6 g f j μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [aux_lt_lem_137 hi₀ hμ, aux_sym_305.aux_sym_294, aux_eq_lem_13627 hi₀ hμ]
  · push_neg at h
    rw [aux_eq_zero_lem_1754 h, aux_sym_305.aux_sym_294, aux_eq_zero_lem_1747 h]
    simp

private lemma aux_le_lem_3636 (g : aux_sym_6503) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : nnrealFinsetIndicatorDef_6 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [aux_lt_lem_137 hi₀ hμ]
    split_ifs <;> simp
  · push_neg at h
    rw [aux_eq_zero_lem_1754 h]
    exact zero_le_one

private lemma aux_lem_2760 (g : aux_sym_6503) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : AuxNs5949 n (nnrealFinsetIndicatorDef_6 g f) := by
  refine ⟨fun j => ?_, ⟨1, aux_le_lem_3636 g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold nnrealFinsetIndicatorDef_6
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.aux_sym_2084 i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold nnrealFinsetIndicatorDef_6
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold nnrealFinsetIndicatorDef_6
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) : AuxNs5949 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma eq_of_zmod_lem_32 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Classical in
theorem nnreal_finset_eq_of_zmod_lem_2 (g : aux_sym_6503) (f : ℕ → ℕ) {n : ℕ} (aux_sym_875 : ∀ i, f i ≤ n) (m k : ℕ) {ϖ : ℝ≥0} (hϖ : 0 < ϖ)
    (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    aux_sym_10693 (w := w) n ϖ m k g f P E = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      aux_sym_312 (P : ℕ) (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (aux_sym_86.zmodNnrealDef_27 (w := w) (r := m) P n (![0, 1, 2] : Fin 3 → ℤ) aux_sym_1160 ϖ (fun i => aux_sym_4323 (aux_sym_1160 i))
          (fun i => aux_sym_8906 k (aux_sym_1160 i)) (fun _ _ => nnrealFinsetIndicatorDef_6 g f) E)
        (aux_sym_86.zmodDef_273 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := hP
  set Z : aux_sym_1797 → Fin (m + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (m + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold aux_sym_10693
  rw [dif_pos h7]
  unfold aux_sym_305.aux_decl_212
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_step_5657 : (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, AuxNs269.aux_sym_205, eq_comm]
  have aux_sym_2202 : aux_sym_86.zmodDef_273 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [aux_sym_86.zmodDef_273]
  have hn3 : aux_sym_305.auxDef_8627 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold aux_sym_305.auxDef_8627
    simp [AuxNs269.aux_sym_205]
  have h_step_18726 : AuxNs269.aux_sym_205 (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [AuxNs269.aux_sym_205]
  have hch : ∀ j u : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [AuxNs269.aux_sym_205, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := eq_of_zmod_lem_32 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have aux_sym_9320 : ∀ u : Fin 3, aux_sym_86.zmodNnrealDef_27 (w := w) (r := m) P n ![0, 1, 2] aux_sym_1160 ϖ (fun i => aux_sym_4323 (aux_sym_1160 i))
      (fun i => aux_sym_8906 k (aux_sym_1160 i)) (fun _ _ => nnrealFinsetIndicatorDef_6 g f) E
      (AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * aux_sym_4323 (aux_sym_1160 u)) • zmodDef_159 (w.sys P h7) n
        (aux_sym_86.nnrealDef_5 (r := m) (aux_sym_8906 k (aux_sym_1160 u)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) ()) Z
        (aux_sym_1160 u) := by
    intro u
    have hex : ∃ i, AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold aux_sym_86.zmodNnrealDef_27
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    unfold aux_sym_86.aux_sym_8110
    rw [dif_pos h7, Finset.univ_unique, aux_eq_lem_1467]
  have h_step_41249 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * aux_sym_4323 (aux_sym_1160 u)) •
      aux_sym_86.nnrealDef_5 (r := m) (aux_sym_8906 k (aux_sym_1160 u)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) () : aux_decl_584 m) =
      ϖ • aux_sym_305.auxDef_9918 (m := m) (fun i => 3 * (m - i)) (finsetSumDef_115 g f) := by
    intro u hu
    have hcu : aux_sym_4323 (aux_sym_1160 u) = 3 ∧ aux_sym_8906 k (aux_sym_1160 u) = 0 := by
      fin_cases u
      · exact absurd rfl hu
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [aux_sym_86.nnrealDef_5, Pi.smul_apply, smul_eq_mul, aux_sym_305.auxDef_9918, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, aux_eq_lem_1110, add_zero]
    push_cast
    try simp only [aux_eq_lem_1110]
    ring
  have h_step_12144 : ((ϖ * aux_sym_4323 (aux_sym_1160 0)) •
      aux_sym_86.nnrealDef_5 (r := m) (aux_sym_8906 k (aux_sym_1160 0)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) () : aux_decl_584 m) =
      ϖ • aux_sym_305.auxDef_9918 (m := m) (fun i => 4 * (m - i + k)) (finsetSumDef_115 g f) := by
    have hcu : aux_sym_4323 (aux_sym_1160 0) = 4 ∧ aux_sym_8906 k (aux_sym_1160 0) = k := ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [aux_sym_86.nnrealDef_5, Pi.smul_apply, smul_eq_mul, aux_sym_305.auxDef_9918, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, aux_eq_lem_1110]
    push_cast
    try simp only [aux_eq_lem_1110]
    ring
  have hT : ∀ u : Fin 3, auxDef_3059 n
      (aux_sym_86.nnrealDef_5 (r := m) (aux_sym_8906 k (aux_sym_1160 u)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) ()) :=
    fun u i => of_nnreal_lem_244 (aux_lem_2760 g aux_sym_875) _
  have h_step_26068 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_step_5657, aux_sym_2202, aux_sym_86.zmod_lem_157 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h_step_18726]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [AuxNs269.aux_sym_205], aux_sym_9320 2, ← eq_of_nnreal_lem_439 (w.sys P h7) (hT 2) _ aux_sym_5944, h_step_41249 2 (by decide)]
    unfold aux_sym_305.aux_sym_8347
    simp [AuxNs269.aux_sym_205, h_step_26068]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [AuxNs269.aux_sym_205], aux_sym_9320 1, ← eq_of_nnreal_lem_439 (w.sys P h7) (hT 1) _ aux_sym_5944, h_step_41249 1 (by decide)]
    unfold aux_sym_305.aux_sym_8347
    simp [AuxNs269.aux_sym_205]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [AuxNs269.aux_sym_205], aux_sym_9320 0, ← eq_of_nnreal_lem_439 (w.sys P h7) (hT 0) _ aux_sym_5944, h_step_12144]
    unfold aux_sym_305.aux_sym_8347
    simp [AuxNs269.aux_sym_205]
    rfl

end aux_sym_10207.aux_sym_142.AuxNs1394
