module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly45
public import Proofs.NumberField.NumberFieldPlacePolyLe5
public import Mathlib.Computability.Primrec.Basic

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField NumberField.InfinitePlace Height Module ComplexConjugate
open aux_sym_5167.AuxNs191.AuxNs380 (aux_decl_688 aux_lem_24958)

variable {L : Type} [Field L] [NumberField L]

private def placeDef_12 (w : InfinitePlace L) : ℕ :=
  (Fintype.equivFin (InfinitePlace L) w : ℕ)

open Classical in
private def placeComplexDef_3 (R : ℝ) (w : InfinitePlace L) : ℂ :=
  (R : ℂ) * ((placeDef_12 w : ℂ) + if w.IsReal then 0 else Complex.I)

open Classical in
private def ringHomComplexDef_33 (R : ℝ) (φ : L →+* ℂ) : ℂ :=
  if (mk φ).embedding = φ then placeComplexDef_3 R (mk φ) else conj (placeComplexDef_3 R (mk φ))

private lemma finrank_le_of_place_lem_2 (w : InfinitePlace L) :
    (placeDef_12 w : ℝ) + 1 ≤ finrank ℚ L := by
  have h1 : placeDef_12 w < Fintype.card (InfinitePlace L) := (Fintype.equivFin _ w).isLt
  have h2 : Fintype.card (InfinitePlace L) ≤ Fintype.card (L →+* ℂ) :=
    Fintype.card_le_of_surjective _ fun w => ⟨w.embedding, mk_embedding w⟩
  rw [Embeddings.card L ℂ] at h2
  exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le h1 h2))

private lemma eq_of_place_lem_27 (R : ℝ) (w : InfinitePlace L) :
    (placeComplexDef_3 R w).re = R * placeDef_12 w := by
  unfold placeComplexDef_3
  split_ifs <;> simp

private lemma eq_zero_of_place_lem (R : ℝ) {w : InfinitePlace L} (hw : w.IsReal) :
    (placeComplexDef_3 R w).im = 0 := by
  unfold placeComplexDef_3
  simp [hw]

private lemma eq_of_place_lem_40 (R : ℝ) {w : InfinitePlace L} (hw : ¬ w.IsReal) :
    (placeComplexDef_3 R w).im = R := by
  unfold placeComplexDef_3
  simp [hw]

open Classical in
private lemma finrank_norm_le_of_place_lem {R : ℝ} (hR : 0 ≤ R) (w : InfinitePlace L) :
    ‖placeComplexDef_3 R w‖ ≤ R * finrank ℚ L := by
  have h1 : ‖(placeDef_12 w : ℂ) + (if w.IsReal then 0 else Complex.I)‖ ≤
      (placeDef_12 w : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  unfold placeComplexDef_3
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (h1.trans (finrank_le_of_place_lem_2 w)) hR

private lemma eq_of_ring_hom_complex_lem_82 (R : ℝ) (φ : L →+* ℂ) :
    (ringHomComplexDef_33 R φ).re = R * placeDef_12 (mk φ) := by
  unfold ringHomComplexDef_33
  split_ifs <;> simp [eq_of_place_lem_27]

private lemma finrank_norm_le_of_ring_hom_lem_5 {R : ℝ} (hR : 0 ≤ R) (φ : L →+* ℂ) :
    ‖ringHomComplexDef_33 R φ‖ ≤ R * finrank ℚ L := by
  unfold ringHomComplexDef_33
  split_ifs
  · exact finrank_norm_le_of_place_lem hR _
  · rw [Complex.norm_conj]
    exact finrank_norm_le_of_place_lem hR _

private lemma norm_le_of_place_ring_hom_lem {R ρ : ℝ} {a : L}
    (hap : ∀ w : InfinitePlace L, ‖placeComplexDef_3 R w - w.embedding a‖ ≤ ρ) (φ : L →+* ℂ) :
    ‖ringHomComplexDef_33 R φ - φ a‖ ≤ ρ := by
  unfold ringHomComplexDef_33
  split_ifs with he
  · have h := hap (mk φ)
    rwa [he] at h
  · have aux_sym_7719 : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
      (embedding_mk_eq φ).resolve_left he
    have h := hap (mk φ)
    rw [aux_sym_7719, ComplexEmbedding.conjugate_coe_eq] at h
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h

private lemma norm_le_of_complex_lem_154 {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z.im = R) :
    R ≤ ‖z - conj z‖ := by
  have e : (z - conj z).im = 2 * R := by
    simp [hz]
    ring
  calc R ≤ |2 * R| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = |(z - conj z).im| := by rw [e]
    _ ≤ ‖z - conj z‖ := Complex.abs_im_le_norm _

private lemma aux_le_lem_2308 {m m' : ℕ} (h : m ≠ m') : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma norm_le_of_ring_hom_complex_lem_9 {R : ℝ} (hR : 0 ≤ R) {φ ψ : L →+* ℂ} (hφψ : φ ≠ ψ) :
    R ≤ ‖ringHomComplexDef_33 R φ - ringHomComplexDef_33 R ψ‖ := by
  by_cases h : mk φ = mk ψ
  · have hc : ComplexEmbedding.conjugate φ = ψ := (mk_eq_iff.mp h).resolve_left hφψ
    have hnr : ¬ (mk φ).IsReal := by
      intro hr
      have := ComplexEmbedding.isReal_iff.mp (isReal_mk_iff.mp hr)
      exact hφψ (this.symm.trans hc)
    have aux_sym_6739 := eq_of_place_lem_40 R hnr
    unfold ringHomComplexDef_33
    rw [← h]
    rcases embedding_mk_eq φ with he | he
    · have aux_sym_8036 : (mk φ).embedding ≠ ψ := by rw [he]; exact hφψ
      simp only [he, hφψ, ↓reduceIte]
      exact norm_le_of_complex_lem_154 hR aux_sym_6739
    · have hψ : (mk φ).embedding = ψ := he.trans hc
      have aux_sym_8036 : (mk φ).embedding ≠ φ := by rw [hψ]; exact fun e => hφψ e.symm
      simp only [hψ, Ne.symm hφψ, ↓reduceIte]
      rw [norm_sub_rev]
      exact norm_le_of_complex_lem_154 hR aux_sym_6739
  · have hk : placeDef_12 (mk φ) ≠ placeDef_12 (mk ψ) := fun e =>
      h ((Fintype.equivFin _).injective (Fin.ext e))
    have aux_sym_8919 : (ringHomComplexDef_33 R φ - ringHomComplexDef_33 R ψ).re =
        R * ((placeDef_12 (mk φ) : ℝ) - placeDef_12 (mk ψ)) := by
      rw [Complex.sub_re, eq_of_ring_hom_complex_lem_82, eq_of_ring_hom_complex_lem_82]
      ring
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * |(placeDef_12 (mk φ) : ℝ) - placeDef_12 (mk ψ)| :=
        mul_le_mul_of_nonneg_left (aux_le_lem_2308 hk) hR
      _ = |(ringHomComplexDef_33 R φ - ringHomComplexDef_33 R ψ).re| := by
        rw [aux_sym_8919, abs_mul, abs_of_nonneg hR]
      _ ≤ _ := Complex.abs_re_le_norm _

public theorem aux_lem_16611 : computableDef_42 := by
  refine ⟨fun N => aux_decl_688 N + N + 3, ?_, ?_⟩
  · change Computable fun N : ℕ => 2 * N * (N + 1) + N + 3
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) Primrec.id)
      (Primrec.const 3)).to_comp
  intro N d₀ h_step_27621 L _ _ h_step_39855 H hH
  have hL : finrank ℚ L ≤ N := h_step_39855.trans h_step_27621
  have hF : (((aux_decl_688 N + N + 3 : ℕ)) : ℝ) = (aux_decl_688 N : ℝ) + N + 3 := by push_cast; ring
  beta_reduce at hH ⊢
  rw [hF] at hH ⊢
  set C : ℝ := (aux_decl_688 N : ℝ) + N + 3 with h_step_29206
  set n := finrank ℚ L
  set x := Real.log |(discr L : ℝ)|
  have hD : 0 ≤ x := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hnd : (n : ℝ) ≤ N := by exact_mod_cast hL
  have hcov : (aux_decl_688 n : ℝ) ≤ aux_decl_688 N := by
    unfold aux_decl_688
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.succ_le_succ hL)
  have h_step_6707 : (0 : ℝ) ≤ aux_decl_688 N := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have aux_sym_9176 : 3 ≤ C := by rw [h_step_29206]; linarith
  have hsplit : C * (x + 1) = (aux_decl_688 N : ℝ) * (x + 1) + (N + 3) * (x + 1) := by
    rw [h_step_29206]; ring
  have h3 : (3 : ℝ) ≤ (N + 3) * (x + 1) := by nlinarith
  have hcx : (aux_decl_688 n : ℝ) * (1 + x) ≤
      (aux_decl_688 N : ℝ) * (x + 1) := by
    rw [add_comm 1 x]; exact mul_le_mul_of_nonneg_right hcov (by linarith)
  have h_step_2822 : 3 ≤ H := by
    have := mul_nonneg h_step_6707 (show (0 : ℝ) ≤ x + 1 by linarith)
    linarith
  set R := Real.exp H
  have h_step_12408 : 0 ≤ R := (Real.exp_pos H).le
  have h_step_8789 : 0 < R / 2 := by positivity
  obtain ⟨a, ha, hap⟩ := aux_lem_24958 n L rfl
    (placeComplexDef_3 R) (fun w hw => eq_zero_of_place_lem R hw)
  set ρ := Real.exp ((aux_decl_688 n : ℝ) * (1 + x))
  have hρ : 4 * ρ ≤ R := by
    have h_step_25706 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have aux_sym_4200 : 4 * ρ = Real.exp (Real.log 4 + (aux_decl_688 n : ℝ) * (1 + x)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [aux_sym_4200]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_step_18966 := norm_le_of_place_ring_hom_lem hap
  have hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → R / 2 ≤ ‖φ a - ψ a‖ := by
    intro φ ψ h
    have h1 := norm_le_of_ring_hom_complex_lem_9 h_step_12408 h
    have h2 := h_step_18966 φ
    have h3 := h_step_18966 ψ
    have e : ringHomComplexDef_33 R φ - ringHomComplexDef_33 R ψ =
        (ringHomComplexDef_33 R φ - φ a) - (ringHomComplexDef_33 R ψ - ψ a) + (φ a - ψ a) := by ring
    have h4 := norm_add_le ((ringHomComplexDef_33 R φ - φ a) - (ringHomComplexDef_33 R ψ - ψ a)) (φ a - ψ a)
    have h5 := norm_sub_le (ringHomComplexDef_33 R φ - φ a) (ringHomComplexDef_33 R ψ - ψ a)
    rw [← e] at h4
    linarith
  have hsize : ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Real.exp (H + C) := by
    intro φ
    have h1 := finrank_norm_le_of_ring_hom_lem_5 h_step_12408 φ
    have h2 := h_step_18966 φ
    have h3 : ‖φ a‖ ≤ ‖ringHomComplexDef_33 R φ‖ + ‖ringHomComplexDef_33 R φ - φ a‖ := by
      have := norm_sub_le (ringHomComplexDef_33 R φ) (ringHomComplexDef_33 R φ - φ a)
      rwa [sub_sub_cancel] at this
    have h4 : (N : ℝ) + 1 ≤ Real.exp C := by have := Real.add_one_le_exp C; linarith
    have h5 : R * n ≤ R * N := mul_le_mul_of_nonneg_left hnd h_step_12408
    have aux_sym_10106 : R * (N + 1) ≤ R * Real.exp C := mul_le_mul_of_nonneg_left h4 h_step_12408
    rw [Real.exp_add]
    linarith
  have h_step_52275 : ∀ φ : L →+* ℂ, Real.log ‖φ a‖ ≤ H + C := by
    intro φ
    rcases (norm_nonneg (φ a)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp hpos).mpr (hsize φ)
  have h_step_9743 : logHeight ![(1 : L), a] ≤ n * (H + C) := by
    rw [logHeight_swap, logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight,
      ← logHeight₁_eq_log_mulHeight₁, NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, (v a).posLog = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have aux_sym_10642 : 0 ≤ v a := by rw [FinitePlace.coe_apply]; exact v.1.nonneg a
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg aux_sym_10642]
      have h := FinitePlace.norm_le_one (K := L) (FinitePlace.maximalIdeal v) (⟨a, ha⟩ : 𝓞 L)
      rwa [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
    rw [hfin, add_zero]
    calc ∑ w : InfinitePlace L, (w.mult : ℝ) * (w a).posLog
        ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (H + C) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          change max 0 (Real.log (w a)) ≤ H + C
          refine max_le (by linarith) ?_
          rw [← norm_embedding_eq w a]
          exact h_step_52275 _
      _ = n * (H + C) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast sum_mult_eq
  have hprim : IntermediateField.adjoin ℚ {a} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun y => IsAlgClosed.splits _) a).mpr ?_
    intro f g hfg
    by_contra aux_sym_8036
    have hne' : (f : L →+* ℂ) ≠ (g : L →+* ℂ) := fun e => aux_sym_8036 (AlgHom.coe_ringHom_injective e)
    have h := hsep _ _ hne'
    have hfg' : (f : L →+* ℂ) a = (g : L →+* ℂ) a := hfg
    rw [hfg', sub_self, norm_zero] at h
    linarith
  refine ⟨⟨a, ha⟩, hprim, fun φ => h_step_52275 φ, fun φ ψ h => ?_, h_step_9743⟩
  have h := hsep φ ψ h
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc H - C ≤ H - Real.log 2 := by linarith
    _ = Real.log (R / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    _ ≤ Real.log ‖φ a - ψ a‖ := Real.log_le_log h_step_8789 h

end aux_sym_5167.aux_sym_6953
