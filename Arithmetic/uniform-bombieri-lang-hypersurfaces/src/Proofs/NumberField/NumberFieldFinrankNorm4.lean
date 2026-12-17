module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790

variable {F : Type} [Field F] [NumberField F]

open Classical in
def logDef_105 {ι : Type} (κ : ι → F) (φ : F) (c : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (h : T → F) (R : ℕ+)
    (w : aux_sym_9762 F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - (if w ∈ T then w.aux_sym_4393 else 0) -
    Real.log (w.bound R)

theorem norm_log_of_finset_lem_2 (hPL : AuxNs1230) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F) (hφ : φ ≠ 0)
    (c : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (h : T → F) (hh : ∀ w, h w ≠ 0) (R : ℕ+) :
    (logDef_105 κ φ c T h R).support.Finite ∧ ∑ᶠ w, logDef_105 κ φ c T h R w =
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.aux_sym_4393) -
        2 * finrank ℚ F * Real.log (R : ℕ) := by
  classical
  obtain ⟨hm, hb, hp, hN, -⟩ := hPL F
  have hpos : ∀ (w : aux_sym_9762 F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  set A : aux_sym_9762 F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : aux_sym_9762 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : aux_sym_9762 F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.aux_sym_4393 else 0 with hC
  set D : aux_sym_9762 F → ℝ := fun w => Real.log (w.bound R) with hD
  have aux_sym_2202 : ∀ w, logDef_105 κ φ c T h R w = -A w + B w - C w - D w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [logDef_105, hA, hB, hC, hD, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv,
        hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne',
        Real.log_inv]
      ring
    · simp only [logDef_105, hA, hB, hC, hD, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv,
        hinv, mul_one]
      rw [Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have h_step_24152 : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have h_step_275 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_step_24152 w (Finset.mem_coe.not.mp hT))
  have hDf : (Function.support D).Finite := (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [hD, aux_sym_9762.bound, h1, inv_one, max_self, Real.log_one])
  have h_step_11925 : (Function.support fun w => -A w).Finite := 
    h_step_275.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (h_step_11925.union hBf).subset (Function.support_add _ _)
  have h_step_26636 : (Function.support fun w => -A w + B w - C w).Finite :=
    (hAB.union hCf).subset (Function.support_sub _ _)
  have heq : logDef_105 κ φ c T h R = fun w => -A w + B w - C w - D w := funext aux_sym_2202
  refine ⟨heq ▸ (h_step_26636.union hDf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib h_step_26636 hDf, finsum_sub_distrib hAB hCf, finsum_add_distrib h_step_11925 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have h_step_33768 : ∑ᶠ w, D w = 2 * finrank ℚ F * Real.log (R : ℕ) := hN R
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.aux_sym_4393) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (h_step_24152 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have h_step_53037 : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.aux_sym_4393) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.aux_sym_4393) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, h_step_33768, hsC, h_step_53037]
  ring

theorem aux_le_lem_3410 (hPL : AuxNs1230) (w : aux_sym_9762 F) {a b : ℕ} (h : a ≤ b) :
    w.bound (aux_sym_5167.AuxNs416.aux_decl_18 a) ≤ w.bound (aux_sym_5167.AuxNs416.aux_decl_18 b) := by
  obtain ⟨-, hb, -⟩ := hPL F
  have hd : a.factorial ∣ b.factorial := Nat.factorial_dvd_factorial h
  set M : ℕ+ := ⟨b.factorial / a.factorial, Nat.div_pos (Nat.factorial_le h) a.factorial_pos⟩
  have hM : aux_sym_5167.AuxNs416.aux_decl_18 b = aux_sym_5167.AuxNs416.aux_decl_18 a * M :=
    PNat.eq (by rw [PNat.mul_coe]; exact (Nat.mul_div_cancel' hd).symm)
  rw [hM, (hb w _ M).2.1]
  have h1 := (hb w (aux_sym_5167.AuxNs416.aux_decl_18 a) M).1
  have h2 := (hb w M M).1
  nlinarith

theorem aux_le_lem_113 (hPL : AuxNs1230) {ι : Type} [Fintype ι] (x : ι → F) (i₀ : ι) (hx : x i₀ = 1) :
    0 ≤ logHeight x := by
  obtain ⟨hm, -, -, -, hH⟩ := hPL F
  have hx0 : x ≠ 0 := fun h0 => by simpa [hx] using congrFun h0 i₀
  rw [hH ι x hx0]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h1 : w.norm 1 = 1 := by
    have h := (hm w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
    rw [mul_one] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  calc (1 : ℝ) = w.norm (x i₀) := by rw [hx, h1]
    _ ≤ ⨆ i, w.norm (x i) :=
      le_ciSup (f := fun i => w.norm (x i)) (Set.finite_range _).bddAbove i₀

end aux_sym_5167.AuxNs416.AuxNs5360
