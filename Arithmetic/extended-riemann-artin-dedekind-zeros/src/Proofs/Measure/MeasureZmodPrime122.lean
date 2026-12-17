module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Matrix.MatrixDetAlgHomEq4
public import Proofs.Measure.MeasurableMeasureMatrix17
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.MeasureZmodNs45
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

def nnrealDef_184 (g : aux_sym_6503) (f : ℕ → ℕ) (r m k : ℕ) : Fin 3 → Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  Fin.cons (fun α => nnrealDef_209 g f r m α) fun _ => fun α => nnrealDef_126 g f r k α

theorem aux_eq_lem_1358 (g : aux_sym_6503) (f : ℕ → ℕ) (r m k : ℕ) :
    nnrealDef_184 g f r m k 0 = fun α => nnrealDef_209 g f r m α := rfl

theorem aux_eq_lem_8838 (g : aux_sym_6503) (f : ℕ → ℕ) (r m k : ℕ) :
    nnrealDef_184 g f r m k 1 = fun α => nnrealDef_126 g f r k α := rfl

theorem aux_eq_lem_11875 (g : aux_sym_6503) (f : ℕ → ℕ) (r m k : ℕ) :
    nnrealDef_184 g f r m k 2 = fun α => nnrealDef_126 g f r k α := rfl

theorem eq_of_zmod_lem_6 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem of_nnreal_lem_252 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := ha
  refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_,
    fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
  · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]

open Classical in
theorem nnreal_finset_eq_of_zmod_lem_4 {w : aux_sym_9833.AuxNs1686} {g : aux_sym_6503} {f : ℕ → ℕ} {n r m k : ℕ} (aux_sym_1068 : m + k = r) (hn : 1 ≤ n)
    {ϖ : ℝ≥0} (hϖ : ϖ ≠ 0) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_step_29253 : r < (P : ℕ))
    (h_step_44527 : aux_sym_305.AuxNs3906 (P : ℕ) n ϖ (finsetSumDef_115 g f)) (h_step_30031 : ∀ j μ, nnrealFinsetIndicatorDef_6 g f j μ = aux_sym_305.aux_sym_294 (finsetSumDef_115 g f) j μ)
    (hst : ∀ i α, AuxNs5949 n (nnrealDef_184 g f r m k i α))
    (E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 E) :
    aux_sym_10693 n ϖ m k g f P (zmodDef_229 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
            aux_sym_312 (P : ℕ) (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
              (aux_sym_86.zmodNnrealDef_27 (w := w) P n ![0, 1, 2] aux_sym_1160 ϖ (fun i => aux_sym_4323 (aux_sym_1160 i)) 0 (nnrealDef_184 g f r m k) E)
              (aux_sym_86.zmodDef_273 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set Z : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (r + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold aux_sym_10693
  rw [dif_pos h7]
  have hsub := aux_sym_305.le_of_zmod_nnreal_lem_17 (w.sys P h7) w.aux_sym_545 h_step_29253 hn h_step_44527 aux_sym_1068 aux_sym_5944 (ϖ := ϖ)
  rw [show (fun o (i : Fin (m + 1)) => zmodDef_229 k m E o ((), i)) = fun ω => aux_sym_305.aux_sym_60 r k m (Z ω) from rfl, hsub]
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_step_5657 : (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)), ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, AuxNs269.aux_sym_205, eq_comm]
  have aux_sym_2202 : aux_sym_86.zmodDef_273 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [aux_sym_86.zmodDef_273]
  have hn3 : aux_sym_305.auxDef_8627 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold aux_sym_305.auxDef_8627
    simp [AuxNs269.aux_sym_205]
  have h0 : AuxNs269.aux_sym_205 (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [AuxNs269.aux_sym_205]
  have hch : ∀ j u : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [AuxNs269.aux_sym_205, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := eq_of_zmod_lem_6 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have aux_sym_9320 : ∀ u : Fin 3, aux_sym_86.zmodNnrealDef_27 (w := w) P n ![0, 1, 2] aux_sym_1160 ϖ (fun i => aux_sym_4323 (aux_sym_1160 i)) 0
      (nnrealDef_184 g f r m k) E (AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * aux_sym_4323 (aux_sym_1160 u)) • zmodDef_159 (w.sys P h7) n (aux_sym_86.nnrealDef_5 0 (nnrealDef_184 g f r m k u) ()) Z (aux_sym_1160 u) := by
    intro u
    have hex : ∃ i, AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold aux_sym_86.zmodNnrealDef_27
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    simp only [Pi.zero_apply]
    unfold aux_sym_86.aux_sym_8110
    rw [dif_pos h7, Finset.univ_unique, aux_eq_lem_1467]
  have h_step_1002 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * aux_sym_4323 (aux_sym_1160 u)) • aux_sym_86.nnrealDef_5 (r := r) 0 (nnrealDef_184 g f r m k u) () :
      aux_decl_584 r) = aux_sym_305.aux_decl_837 r k (ϖ • aux_sym_305.auxDef_9918 (m := m) (fun i => 3 * (m - i)) (finsetSumDef_115 g f)) := by
    intro u hu
    funext i j μ
    have hi := i.isLt
    have hu' : nnrealDef_184 g f r m k u = fun α => nnrealDef_126 g f r k α := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    have hcu : aux_sym_4323 (aux_sym_1160 u) = 3 := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    rw [hu', hcu]
    · by_cases hik : (i : ℕ) < k
      · have h1 : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m) := fun h => by omega
        simp only [aux_sym_86.nnrealDef_5, Pi.smul_apply, smul_eq_mul, nnrealDef_126, if_pos hik, aux_sym_305.aux_decl_837, dif_neg h1,
          Pi.zero_apply, mul_zero]
      · have h1 : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m := ⟨by omega, by omega⟩
        simp only [aux_sym_86.nnrealDef_5, Pi.smul_apply, smul_eq_mul, nnrealDef_126, if_neg hik, aux_sym_305.aux_decl_837, dif_pos h1,
          aux_sym_305.auxDef_9918, nsmul_eq_mul, h_step_30031, add_zero]
        rw [show m - ((i : ℕ) - k) = r - (i : ℕ) by omega]
        simp
        push_cast
        ring
  have h_step_12144 : ((ϖ * aux_sym_4323 (aux_sym_1160 0)) • aux_sym_86.nnrealDef_5 (r := r) 0 (nnrealDef_184 g f r m k 0) () : aux_decl_584 r) =
      ϖ • aux_sym_305.auxDef_9918 (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) (finsetSumDef_115 g f) := by
    funext i j μ
    simp only [aux_eq_lem_1358]
    by_cases aux_sym_6739 : (i : ℕ) ≤ m
    · simp only [aux_sym_86.nnrealDef_5, Pi.smul_apply, smul_eq_mul, nnrealDef_209, if_neg (not_lt.mpr aux_sym_6739), if_pos aux_sym_6739,
        aux_sym_305.auxDef_9918, nsmul_eq_mul, h_step_30031, add_zero, aux_sym_4323, aux_sym_1160]
      simp
      push_cast
      ring
    · have hmi : m < (i : ℕ) := by omega
      simp only [aux_sym_86.nnrealDef_5, Pi.smul_apply, smul_eq_mul, nnrealDef_209, if_pos hmi, if_neg aux_sym_6739,
        aux_sym_305.auxDef_9918, Pi.zero_apply, mul_zero, zero_smul]
  have hT : ∀ u : Fin 3, auxDef_3059 n (aux_sym_86.nnrealDef_5 (r := r) 0 (nnrealDef_184 g f r m k u) ()) :=
    fun u i => of_nnreal_lem_252 (hst u ((), i)) _
  have h_step_26068 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_step_5657, aux_sym_2202, aux_sym_86.zmod_lem_157 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h0]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [AuxNs269.aux_sym_205], aux_sym_9320 2, ← eq_of_nnreal_lem_439 (w.sys P h7) (hT 2) _ aux_sym_5944, h_step_1002 2 (by decide)]
    unfold aux_sym_305.aux_sym_8347
    simp [AuxNs269.aux_sym_205, h_step_26068]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [AuxNs269.aux_sym_205], aux_sym_9320 1, ← eq_of_nnreal_lem_439 (w.sys P h7) (hT 1) _ aux_sym_5944, h_step_1002 1 (by decide)]
    unfold aux_sym_305.aux_sym_8347
    simp [AuxNs269.aux_sym_205]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [AuxNs269.aux_sym_205], aux_sym_9320 0, ← eq_of_nnreal_lem_439 (w.sys P h7) (hT 0) _ aux_sym_5944, h_step_12144]
    unfold aux_sym_305.aux_sym_8347
    simp [AuxNs269.aux_sym_205]
    rfl


theorem aux_le_lem_7529 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (h : Θ ^ 3000 ≤ T) : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h1 : (Θ ^ 3) ^ (1000 : ℕ) ≤ T := by rw [← pow_mul]; simpa using h
  calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = T ^ (1 / 1000 : ℝ) := by norm_num

theorem aux_le_lem_7609 (sc : AuxStruct286) (h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 / 2 := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hsplit : aux_sym_7357.aux_decl_302 sc 5 = aux_sym_7357.aux_decl_302 sc 6 * (sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6))⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]
    congr 1
    ring
  have h_step_34892 : 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have aux_sym_10106 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by unfold aux_sym_7357.aux_decl_302; positivity
  rw [hsplit, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ aux_sym_10106
  exact inv_anti₀ (by norm_num) h_step_34892

theorem aux_le_lem_6929 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (h : Θ ^ 3000 ≤ T) : 10000 * Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h3 := aux_le_lem_7529 (by linarith) h
  have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := by nlinarith
  have h4 : Θ ^ 3 = Θ ^ 2 * Θ := by ring
  nlinarith

theorem aux_lem_646 (g : aux_sym_6503) {i j : ℕ} (h : i ≠ j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro μ h1 h2
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h1 h2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    apply mul_le_mul_of_nonneg_left _ g.fld_2271.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hij' g.fld_2681.le
  linarith [h1.2, h2.1]

theorem aux_eq_lem_10246 (g : aux_sym_6503) (f : ℕ → ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.aux_sym_2084 i₀) : finsetSumDef_115 g f μ = f i₀ := by
  classical
  unfold finsetSumDef_115
  rw [Finset.sum_eq_single i₀ (fun i _ aux_sym_8036 => by
      have hni : μ ∉ g.aux_sym_2084 i := fun h => Set.disjoint_left.mp (aux_lem_646 g aux_sym_8036) h hμ
      simp [hni])
    (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
  simp [hμ]

theorem aux_eq_zero_lem_1510 (g : aux_sym_6503) (f : ℕ → ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    finsetSumDef_115 g f μ = 0 := by
  classical
  unfold finsetSumDef_115
  exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem aux_eq_lem_14154 (g : aux_sym_6503) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    nnrealFinsetIndicatorDef_6 g f j μ = aux_sym_305.aux_sym_294 (finsetSumDef_115 g f) j μ := by
  classical
  by_cases h : ∃ i₀ < g.K, μ ∈ g.aux_sym_2084 i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [aux_sym_305.aux_sym_294, aux_eq_lem_10246 g f hi₀ hμ]
    unfold nnrealFinsetIndicatorDef_6
    rw [Finset.sum_eq_single i₀ (fun i _ aux_sym_8036 => by
        have hni : μ ∉ g.aux_sym_2084 i := fun h => Set.disjoint_left.mp (aux_lem_646 g aux_sym_8036) h hμ
        simp [hni])
      (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
    simp [hμ]
  · simp only [not_exists, not_and] at h
    rw [aux_sym_305.aux_sym_294, aux_eq_zero_lem_1510 g f h]
    unfold nnrealFinsetIndicatorDef_6
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem aux_le_lem_6706 (g : aux_sym_6503) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) (μ : ℝ) :
    finsetSumDef_115 g f μ ≤ N := by
  by_cases h : ∃ i₀ < g.K, μ ∈ g.aux_sym_2084 i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [aux_eq_lem_10246 g f hi₀ hμ]
    exact hf i₀
  · simp only [not_exists, not_and] at h
    rw [aux_eq_zero_lem_1510 g f h]
    exact Nat.zero_le _

theorem aux_lem_1722 (g : aux_sym_6503) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) : AuxNs5949 N (nnrealFinsetIndicatorDef_6 g f) := by
  classical
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold nnrealFinsetIndicatorDef_6
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < f i
    · simp only [hc, ↓reduceIte]
      exact measurable_one.indicator measurableSet_Ioc
    · simp only [hc, ↓reduceIte]
      exact measurable_const
  · rw [aux_eq_lem_14154]
    unfold aux_sym_305.aux_sym_294
    split_ifs <;> simp
  · rw [aux_eq_lem_14154, aux_eq_lem_14154]
    unfold aux_sym_305.aux_sym_294
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · funext μ
    rw [aux_eq_lem_14154]
    unfold aux_sym_305.aux_sym_294
    have := aux_le_lem_6706 g f hf μ
    simp [show ¬ j < finsetSumDef_115 g f μ by omega]

theorem aux_sym_5327 (g : aux_sym_6503) (f : ℕ → ℕ) (r m k : ℕ) (i : Fin 3) (α : Unit × Fin (r + 1)) :
    nnrealDef_184 g f r m k i α = 0 ∨ nnrealDef_184 g f r m k i α = nnrealFinsetIndicatorDef_6 g f := by
  fin_cases i
  · show nnrealDef_209 g f r m α = 0 ∨ nnrealDef_209 g f r m α = nnrealFinsetIndicatorDef_6 g f
    unfold nnrealDef_209
    split_ifs <;> simp
  · show nnrealDef_126 g f r k α = 0 ∨ nnrealDef_126 g f r k α = nnrealFinsetIndicatorDef_6 g f
    unfold nnrealDef_126
    split_ifs <;> simp
  · show nnrealDef_126 g f r k α = 0 ∨ nnrealDef_126 g f r k α = nnrealFinsetIndicatorDef_6 g f
    unfold nnrealDef_126
    split_ifs <;> simp

end aux_sym_10207.MeasureZmodNs45
