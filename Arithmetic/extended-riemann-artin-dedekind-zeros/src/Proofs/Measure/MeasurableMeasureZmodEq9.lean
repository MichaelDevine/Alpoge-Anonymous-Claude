module

public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Matrix.MatrixDetAlgHomEq4
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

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

private lemma aux_eq_lem_16434 (g : aux_sym_6503) (f : ℕ → ℕ) : aux_sym_305.aux_sym_294 (finsetSumDef_115 g f) = nnrealFinsetIndicatorDef_6 g f := by
  funext j μ
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [aux_lt_lem_137 hi₀ hμ, aux_sym_305.aux_sym_294, aux_eq_lem_13627 hi₀ hμ]
  · push Not at h
    rw [aux_eq_zero_lem_1754 h, aux_sym_305.aux_sym_294, aux_eq_zero_lem_1747 h]
    simp

private lemma aux_le_lem_3636 (g : aux_sym_6503) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : nnrealFinsetIndicatorDef_6 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [aux_lt_lem_137 hi₀ hμ]
    split_ifs <;> simp
  · push Not at h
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

private lemma of_zmod_nnreal_lem_42 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {sc : AuxStruct286} {τ' : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp h_step_5950 : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    {e e' : ℝ} (c : ℝ≥0) (h : auxDef_258 sc τ' y yp e) (hc : 1 ≤ c) (he : 0 ≤ e) (hee : (c : ℝ) * e ≤ e')
    (hyp : ∀ P ∈ sc.ω.S, ∀ E : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E → c • yp P E = h_step_5950 P E) :
    auxDef_258 sc τ' (AuxStruct302.smul c y) h_step_5950 e' := by
  intro X hX
  have hM := h X hX
  unfold AuxNs26.AuxNs6603 at hM ⊢
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hee' : e ≤ e' := le_trans (by nlinarith) hee
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hee')
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE hτ
    have hd := hQ E hE hτ
    rw [← hyp P hP.1 E hE]
    show dist (w.A.auxDef_6224 P (c • y.Y X)) ((w.core P).aux_decl_62 (c • yp P E)) ≤ e'
    rw [aux_sym_279.eq_of_nnreal_lem_449, Core.eq_of_nnreal_lem_250, aux_sym_10020.dist_eq_of_nnreal_lem]
    exact le_trans (mul_le_mul_of_nonneg_left hd c.2) hee
  · intro P _ _
    exact sc.ω.nonneg P

private lemma aux_le_lem_2753 {sc : AuxStruct286} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 30 * aux_sym_7357.aux_decl_302 sc 5 ≤ 17 * aux_sym_7357.aux_decl_302 sc 6 := by
  unfold aux_sym_7357.aux_decl_302
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  set x : ℝ := sc.T ^ (((729 : ℕ) : ℝ)⁻¹) with h_step_5469
  have hx0 : 0 < x := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_14262 : x ^ 729 = sc.T := Real.rpow_inv_natCast_pow aux_sym_4786.le (by norm_num)
  have aux_sym_10106 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = x⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le, h_step_5469]
    norm_num
  have h5 : sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le, h_step_5469, ← Real.rpow_mul_natCast aux_sym_4786.le]
    norm_num
  rw [h5, aux_sym_10106]
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 729 < 2 ^ 729 := pow_lt_pow_left₀ hlt hx0.le (by norm_num)
    rw [h_step_14262] at h1
    have h2 : (2 : ℝ) ^ 729 < 10 ^ 5000 :=
      calc (2 : ℝ) ^ 729 ≤ 10 ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ < 10 ^ 5000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_lt_of_le (h1.trans h2) hT) (lt_irrefl _)
  have h_step_28230 : 4 ≤ x ^ 2 := by nlinarith
  have key : 30 * x ≤ 17 * x ^ 3 := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    nlinarith [mul_le_mul_of_nonneg_left h_step_28230 hx0.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx0]
  linarith

private lemma zmod_ne_lem_11 {P : ℕ} (hP : 7 ≤ P) {a b : ℤ} (hab : a ≠ b) (h : |a - b| ≤ 2) :
    (a : ZMod P) ≠ (b : ZMod P) := by
  intro he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have aux_sym_8036 : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hle := Int.le_of_dvd aux_sym_8036 ((dvd_abs _ _).mpr he)
  rw [abs_sub_comm] at hle
  have : (7 : ℤ) ≤ P := by exact_mod_cast hP
  omega

private lemma aux_eq_lem_2876 {P : ℕ} (hP : 7 ≤ P) (a b : Fin 3)
    (h : AuxNs269.aux_sym_205 P (some ((![0, 1, 2] : Fin 3 → ℤ) a)) = AuxNs269.aux_sym_205 P (some ((![0, 1, 2] : Fin 3 → ℤ) b))) :
    a = b := by
  have h' := OnePoint.coe_injective h
  by_contra hab
  refine zmod_ne_lem_11 hP (aux_sym_11033.ne hab) ?_ h'
  fin_cases a <;> fin_cases b <;> simp

open Classical in
private lemma nnreal_finset_eq_of_zmod_lem_3 {w : aux_sym_9833.AuxNs1686} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : aux_sym_6503) (f : ℕ → ℕ)
    (aux_sym_875 : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 E) :
    (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      aux_sym_312 (P : ℕ) (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (aux_sym_86.zmodNnrealDef_27 (w := w) P n ![0, 1, 2] aux_sym_1160 ϖ (fun i => aux_sym_4323 (aux_sym_1160 i)) (fun i => aux_sym_8906 k (aux_sym_1160 i))
          (fun _ _ => nnrealFinsetIndicatorDef_6 g f) E) (aux_sym_86.zmodDef_273 (P : ℕ) (1, 0))) = aux_sym_10693 (w := w) n ϖ m k g f P E := by
  have aux_sym_5944 : AuxNs2909 (fun o (i : Fin (m + 1)) => E o ((), i)) := by
    let e : (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun x i => x ((), i), invFun := fun y a => y a.2,
        left_inv := fun x => by funext a; rfl, right_inv := fun y => rfl }
    exact hE.comp (aux_lem_18682 e)
  have aux_sym_9320 : ∀ i : Fin 3, aux_sym_86.zmodNnrealDef_27 (w := w) P n ![0, 1, 2] aux_sym_1160 ϖ (fun i => aux_sym_4323 (aux_sym_1160 i))
      (fun i => aux_sym_8906 k (aux_sym_1160 i)) (fun _ _ => nnrealFinsetIndicatorDef_6 g f) E
        (AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      zmodDef_159 (w.sys P hP) n ((ϖ * aux_sym_4323 (aux_sym_1160 i)) • aux_sym_86.nnrealDef_5 (aux_sym_8906 k (aux_sym_1160 i)) (fun _ => nnrealFinsetIndicatorDef_6 g f) ())
        (fun o l => E o ((), l)) (aux_sym_1160 i) := by
    intro i
    have hex : ∃ j, AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
        AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) := ⟨i, rfl⟩
    unfold aux_sym_86.zmodNnrealDef_27
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [aux_eq_lem_2876 hP _ _ hex.choose_spec]
    unfold aux_sym_86.aux_sym_8110
    rw [dite_eq_left_of_eq_true (eq_true hP), Finset.univ_unique, aux_eq_lem_1467]
    have hT : auxDef_3059 n (aux_sym_86.nnrealDef_5 (aux_sym_8906 k (aux_sym_1160 i)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) ()) :=
      fun l => of_nnreal_lem_244 (aux_lem_2760 g aux_sym_875) _
    rw [AuxNs829.eq_of_nnreal_lem_439 (w.sys P hP) hT _ aux_sym_5944]
  have h3 : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    norm_num
  rw [smul_smul, h3]
  unfold aux_sym_10693
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  unfold aux_sym_305.aux_decl_212
  refine congrArg (fun x => ϖ⁻¹ • x) ?_
  have h_step_10179 : (Finset.univ.image fun i : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext x
    simp [AuxNs269.aux_sym_205, Fin.exists_fin_succ, eq_comm]
  have aux_sym_2202 : aux_sym_86.zmodDef_273 (P : ℕ) (1, 0) = OnePoint.infty := by simp [aux_sym_86.zmodDef_273]
  have hn3 : aux_sym_305.auxDef_8627 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    simp [aux_sym_305.auxDef_8627, AuxNs269.aux_sym_205]
  have h0 : AuxNs269.aux_sym_205 (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by simp [AuxNs269.aux_sym_205]
  rw [h_step_10179, aux_sym_2202, hn3, h0]
  refine aux_sym_86.zmod_lem_157 (P : ℕ) (by omega) _ _ ?_ ?_ ?_
  · have e2 : ((2 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) := by simp [AuxNs269.aux_sym_205]
    have n1 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ AuxNs269.aux_sym_205 (P : ℕ) none := OnePoint.coe_ne_infty _
    have aux_sym_6544 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ AuxNs269.aux_sym_205 (P : ℕ) (some (-2)) := by
      intro h
      have h' := OnePoint.coe_injective h
      exact zmod_ne_lem_11 hP (a := -1) (b := -2) (by norm_num) (by norm_num) (by simpa using h')
    rw [e2, aux_sym_9320 2]
    simp only [aux_sym_305.aux_sym_8347, n1, aux_sym_6544, ↓reduceIte]
    have h_step_24489 : (ϖ * aux_sym_4323 (aux_sym_1160 2)) • aux_sym_86.nnrealDef_5 (aux_sym_8906 k (aux_sym_1160 2)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) () =
        ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (finsetSumDef_115 g f) := by
      funext l j μ
      simp [aux_sym_86.nnrealDef_5, aux_sym_305.auxDef_9918, aux_eq_lem_16434, aux_sym_1160, aux_sym_4323, aux_sym_8906, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_step_24489 ▸ rfl
  · have e1 : ((1 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) := by simp [AuxNs269.aux_sym_205]
    have n1 : AuxNs269.aux_sym_205 (P : ℕ) (some (-2)) ≠ AuxNs269.aux_sym_205 (P : ℕ) none := OnePoint.coe_ne_infty _
    have aux_sym_6544 : ((-2 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some (-2)) := by simp [AuxNs269.aux_sym_205]
    rw [e1, aux_sym_9320 1]
    simp only [aux_sym_305.aux_sym_8347, n1, aux_sym_6544, ↓reduceIte]
    have h_step_24489 : (ϖ * aux_sym_4323 (aux_sym_1160 1)) • aux_sym_86.nnrealDef_5 (aux_sym_8906 k (aux_sym_1160 1)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) () =
        ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (finsetSumDef_115 g f) := by
      funext l j μ
      simp [aux_sym_86.nnrealDef_5, aux_sym_305.auxDef_9918, aux_eq_lem_16434, aux_sym_1160, aux_sym_4323, aux_sym_8906, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_step_24489 ▸ rfl
  · have e0 : ((0 : ZMod P) : OnePoint (ZMod P)) = AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) := by simp [AuxNs269.aux_sym_205]
    rw [e0, aux_sym_9320 0]
    simp only [aux_sym_305.aux_sym_8347, AuxNs269.aux_sym_205, ↓reduceIte]
    have h_step_24489 : (ϖ * aux_sym_4323 (aux_sym_1160 0)) • aux_sym_86.nnrealDef_5 (aux_sym_8906 k (aux_sym_1160 0)) (fun _ : Unit × Fin (m + 1) => nnrealFinsetIndicatorDef_6 g f) () =
        ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) (finsetSumDef_115 g f) := by
      funext l j μ
      simp [aux_sym_86.nnrealDef_5, aux_sym_305.auxDef_9918, aux_eq_lem_16434, aux_sym_1160, aux_sym_4323, aux_sym_8906, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_step_24489 ▸ rfl

theorem exp_log_ne_zero_lem_11 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ J : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g f),
      auxDef_258 sc (sc.τ / sc.T) (zmodNnrealDef m k J q' ϖ R) (aux_sym_10693 sc.n ϖ m k g f) (20 * aux_sym_7357.aux_decl_302 sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g h_step_5876 h_step_26254 aux_sym_9897 h_step_29810 Θ r m k hm aux_sym_1068 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 h_step_45884 hη ϖ i₀ hi₀ hϖ f aux_sym_875 hf R h_step_13195 h_step_42408
    q q' _ _ h_step_55426 aux_sym_5417 hq' J
  obtain ⟨-, hK, h_step_34463, h_step_49283, -⟩ := h_step_5876
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T :=
      calc (Θ ^ 2) ^ 1000 = Θ ^ 2000 := by ring
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_step_36657 (by norm_num)
        _ ≤ sc.T := aux_sym_7601
    have h2 : ((Θ ^ 2) ^ 1000) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h_step_29495 : (m : ℝ) + k = r := by exact_mod_cast aux_sym_1068
  have hrs : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3s : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hβ : sc.T ^ 2 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) h_step_49283
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_18296 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.fld_2271.le h_step_34010
  have h_step_24165 : sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have h_step_23329 : sc.T ≤ 2 / 5 * sc.T ^ 2 := by nlinarith
    linarith
  have h_step_2318 : (0 : ℝ) < ϖ := by linarith
  have h_step_19059 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hi₀)
  have h_step_48790 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_19059 g.fld_2681.le)) h_step_34463
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_27148 : (ϖ : ℝ) ≤ sc.G := by
    rw [hϖ]
    calc 2 / 5 * (g.β * Real.exp (i₀ * g.η)) ≤ g.β * sc.T := by
          have := mul_le_mul_of_nonneg_left h_step_48790 g.fld_2271.le
          have : 0 ≤ g.β * Real.exp (i₀ * g.η) := by positivity
          linarith
      _ ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_step_17974 (by norm_num)
      _ ≤ sc.G := h_step_26254
  have h_step_49105 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ h_step_2318]
    linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := le_trans aux_sym_9572 sc.aux_sym_10381
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) h_step_29810
  have h_step_37784 : m ≤ r := by omega
  have hQ : (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h1 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_step_37784
    have h2 : (m : ℝ) + 1 ≤ r + 1 := by linarith [(Nat.cast_le.mpr h_step_37784 : (m : ℝ) ≤ r)]
    have h3 : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q' : ℝ) * sc.T ^ 10)
    calc (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 = (3 ^ m * (m + 1)) * ((q' : ℝ) * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * ((q' : ℝ) * sc.T ^ 10) := h4
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_55426
  have h_step_7959 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hc : ∀ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) + m + aux_sym_8906 k (aux_sym_1160 i) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    fin_cases i <;> simp [aux_sym_1160, aux_sym_4323, aux_sym_8906] <;> linarith
  have hnd : ∀ (i : Fin 3) (u : ℤ), aux_sym_1160 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [aux_sym_1160] at h <;> subst h <;> norm_num
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have aux_sym_2965 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    all_goals simp; linarith
  have ho : ∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') (aux_sym_1160 i)
      (aux_sym_8906 k (aux_sym_1160 i)) (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k (aux_sym_1160 i)) fun _ => J)))
      ((R : ℝ) / (ϖ : ℝ)) (aux_sym_7357.aux_decl_302 sc 5) := fun i =>
    aux_sym_10207.AuxNs200.MeasureNnrealNs5.aux_lem_6665 (aux_sym_86.of_log_nnreal_lem_12 aux_sym_9897 (aux_sym_1160 i) (hnd i) (aux_sym_8906 k (aux_sym_1160 i)) (aux_sym_4323 (aux_sym_1160 i))
      (hc i) (fun _ => J) (fun _ => hq') (fun _ => aux_sym_5417) hnm) h_step_49105
  have h5 := aux_sym_86.nnreal_finset_of_log_lem (w := w) (Φ := Unit) (r := m) aux_sym_9897 aux_sym_11033 (by norm_num) h3s aux_sym_2202 aux_sym_2965 ϖ h_step_24165 h_step_27148
    R h_step_42408 hΛ aux_sym_1160 hnd (fun i => aux_sym_4323 (aux_sym_1160 i)) (fun i => aux_sym_8906 k (aux_sym_1160 i)) hc
    (g := fun _ _ => nnrealFinsetIndicatorDef_6 g f) (fun _ _ => aux_lem_2760 g aux_sym_875) (fun _ _ => aux_le_lem_3636 g f) hnm
    (Q := fun _ _ => q) (fun _ _ => h_step_7959) (Q' := fun _ => q') (fun _ _ => J) (fun _ _ _ => hQ) (fun _ => hq') ho
  have aux_sym_10106 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 ∧ 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; constructor <;> positivity
  refine of_zmod_nnreal_lem_42 3 h5 (by norm_num) (by linarith [aux_sym_10106.1, aux_sym_10106.2]) ?_ ?_
  · have := aux_le_lem_2753 aux_sym_9897.1
    push_cast
    linarith [aux_sym_10106.1]
  · intro P h_step_32314 E hE
    exact nnreal_finset_eq_of_zmod_lem_3 sc.n ϖ m k g f aux_sym_875 P (sc.ω.aux_sym_9979 P h_step_32314) E hE

end aux_sym_10207.aux_sym_142
