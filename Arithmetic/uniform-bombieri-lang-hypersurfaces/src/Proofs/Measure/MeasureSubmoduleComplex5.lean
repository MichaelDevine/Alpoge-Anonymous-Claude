import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma aux_lem_9344 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {B : X → ℝ}
    (hB : U.AuxNs670 B) (k : ℕ) : U.AuxNs670 ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, aux_sym_1264, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact aux_sym_1264 _ _ ih hB

private lemma aux_lem_18799 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ}
    (hφ : U.AuxNs179 φ) (hψ : U.AuxNs179 ψ) : U.AuxNs179 (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, aux_sym_1264, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', aux_sym_1264 _ _ hB hC, aux_sym_1264 _ _ hB' hC', by abel⟩

private lemma aux_lem_7567 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs179 φ) (k : ℕ) : U.AuxNs179 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', aux_lem_9344 hM hU hB k, aux_lem_9344 hM hU hB' k,
    smul_sub _ _ _⟩

private lemma aux_lem_22261 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs179 φ) (k : ℤ) : U.AuxNs179 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', aux_lem_9344 hM hU hB j, aux_lem_9344 hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, aux_lem_9344 hM hU hB' j, aux_lem_9344 hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma aux_lem_23556 {U : aux_sym_2191 X n} {φ : X → ℝ} (hφ : U.AuxNs179 φ) : U.AuxNs627 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma aux_lem_8258 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {ψ κ : X → ℝ}
    (hψ : U.AuxNs179 ψ) (hκ : U.AuxNs179 κ) (v : ℤ × ℤ × ℤ) : U.AuxNs179 (U.aux_sym_4646 ψ κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.AuxNs179 U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  exact aux_lem_18799 hM hU (aux_lem_18799 hM hU (aux_lem_22261 hM hU hα' _)
    (aux_lem_22261 hM hU hψ _)) (aux_lem_22261 hM hU hκ _)

end Weights

private lemma aux_eq_lem_9242 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) (k : ℕ) :
    U.aux_sym_4646 ψ κ ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) = (k : ℝ) • U.aux_sym_4646 ψ κ v := by
  simp only [aux_sym_2191.aux_sym_4646, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]

private lemma aux_eq_lem_15431 (f : ℕ → ℤ) (c : ℝ) (n k : ℕ) :
    (fwdDiff 1)^[n] (fun i => (f i : ℝ) / c) k = (((fwdDiff 1)^[n] f k : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma le_of_submodule_complex_lem_5 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem aux_lem_26127 : auxDef_13464 := by
  intro l aux_sym_4293 aux_sym_5141 aux_sym_6226 deep aux_sym_1944 n m M X _ A U V ψ κ θ v hD h_step_26655 η hη
  obtain ⟨⟨J, hUV⟩, h, hh, aux_sym_8602⟩ := h_step_26655
  have h_step_37011 : U.auxDef_10289 := hD.aux_sym_645
  have hUs : U.mvpolyEvalDef_9 := h_step_37011.1
  obtain ⟨-, -, -, -, -, h_step_28804, h_step_4069, -, h_step_48956⟩ := l.aux_sym_11016 (n + 1) X U hUs
  obtain ⟨c, h_step_15435, h_step_34678⟩ := hD.free
  have h_step_45747 : U.AuxNs670 ((c : ℝ) • U.α) := aux_lem_9344 l.aux_sym_11016 hUs h_step_4069 c
  have hκ : U.AuxNs179 κ := ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_step_15435, h_step_45747, (add_sub_cancel_right _ _).symm⟩
  have h_step_31453 : U.AuxNs179 ((m : ℝ) • ψ) :=
    ⟨(m : ℝ) • ψ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_step_34678, h_step_45747, (add_sub_cancel_right _ _).symm⟩
  have hψ : U.AuxNs627 ψ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hD.pos.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ (aux_lem_23556 h_step_31453)
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
  have h_step_50466 : U.AuxNs179 (U.aux_sym_4646 ((m : ℝ) • ψ) κ v) := aux_lem_8258 l.aux_sym_11016 hUs h_step_31453 hκ v
  obtain ⟨h_step_32125, h_step_43005, h_step_6745, h_step_31439⟩ := l.change (n + 1) X U V J h_step_37011 hUV
  have hVs : V.mvpolyEvalDef_9 := h_step_32125.1
  obtain ⟨-, -, -, -, -, -, h_step_47508, -, h_step_41595⟩ := l.aux_sym_11016 (n + 1) X V hVs
  obtain ⟨T, I, -, h_step_18917, h_step_43910, -⟩ := aux_sym_5141.common (n + 1) X U V V J J h_step_37011 hUV hUV
  obtain ⟨-, -, h_step_22845, h_step_467⟩ := l.change (n + 1) X V T I h_step_32125 h_step_43910
  have h_step_47722 : ∀ i : Fin (M + 1), ∀ᶠ j in atTop, ((n + 1).factorial *
      dim ((U.pull (A.proj j)).aux_decl_379 ((κ + ((i : ℕ) : ℝ) • U.aux_sym_4646 ((m : ℝ) • ψ) κ v) ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.aux_sym_10069 (κ + ((i : ℕ) : ℝ) • U.aux_sym_4646 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) := fun i =>
    deep n X A U ψ _ h_step_37011 hD.bound hD.fld_2996 hψ
      (aux_lem_18799 l.aux_sym_11016 hUs hκ (aux_lem_7567 l.aux_sym_11016 hUs h_step_50466 i)) η hη
  have h_step_16681 := aux_sym_1944 n X A U V J κ θ h_step_37011 hκ hD.boundary.1 hD.aux_sym_9253 hD.finite hUV η hη
  obtain ⟨j, hdj, h_step_30242⟩ := ((Filter.eventually_all.2 h_step_47722).and h_step_16681).exists
  obtain ⟨h_step_1284, h_step_40280, -⟩ := aux_sym_6226 X A j
  set π := A.proj j with hπ
  set e := (A.N j).index with he
  have hcov : U.AuxNs151 π e := h_step_40280 (n + 1) U
  obtain ⟨h_step_46223, -, -, -, h_step_47029⟩ := h_step_31439 _ π e hcov
  obtain ⟨h_step_34608, -, -, -, h_step_13957⟩ := h_step_467 _ π e h_step_46223
  obtain ⟨hWs, h_step_16, -⟩ := l.cover (n + 1) X _ V π e hVs h_step_46223
  have aux_sym_7719 : (0 : ℝ) < e := by exact_mod_cast h_step_1284
  refine ⟨fun k => (((dim ((V.pull π).aux_decl_76 ((k : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨aux_sym_8036, -, -, -, -, h_step_42306⟩ := l.line n
    obtain ⟨-, -, -, -, -, h_step_52757, -, -, -⟩ := l.aux_sym_11016 (n + 1) _ (V.pull π) hWs
    have h_step_52494 := aux_sym_4293.aux_sym_5551 n _ (V.pull π) 0 hWs h_step_52757
    obtain ⟨L, aux_sym_9303, hL2, aux_sym_7299⟩ := (h_step_52494.and ((h_step_42306 _ (V.pull π) hWs).and h_step_30242)).exists
    obtain ⟨hCs, h_step_40226, -⟩ := hL2
    obtain ⟨-, -, -, -, -, h_step_30659, -, -, -⟩ := l.aux_sym_11016 1 _ ((V.pull π).aux_sym_215 L) hCs
    have aux_sym_9176 : ((V.pull π).aux_sym_215 L).aux_sym_327 0 = 0 := by
      have := ((l.degree _ _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    intro k hk
    have h_step_37675 := aux_sym_9303 k hk
    simp only [zero_add] at h_step_37675
    have h_step_10213 := aux_sym_4293.aux_sym_3234 _ ((V.pull π).aux_sym_215 L) 0 k hCs h_step_30659 hk
    simp only [zero_add] at h_step_10213
    rw [aux_eq_lem_15431 (fun i => (dim ((V.pull π).aux_decl_76 ((i : ℝ) • (V.pull π).α)) : ℤ)), h_step_37675,
      Int.cast_natCast, h_step_10213, aux_sym_9176, h_step_40226, h_step_16, le_div_iff₀ aux_sym_7719]
    have h_step_744 := aux_sym_7299
    push_cast at h_step_744 ⊢
    nlinarith
  · intro k hk
    have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℝ := -(2 * n + 4) / k with ht
    have h_step_56122 : V.AuxNs670 U.α := h_step_43005 _ h_step_4069
    have hφ : V.AuxNs627 (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span h_step_47508) (Submodule.smul_mem _ t (Submodule.subset_span h_step_56122))
    have h_step_6366 := (aux_sym_5141.aux_sym_10674 n X V h_step_32125).2.2 U.α h_step_56122 t
    have hhom := (aux_sym_5141.aux_sym_1624 n X V _ h_step_32125 hφ).2.1 k aux_sym_6142
    have h_step_49534 := (aux_sym_5141.aux_sym_6452 n X V T I _ h_step_32125 h_step_43910 (Submodule.smul_mem _ (k : ℝ) hφ)).1
    have h_step_20838 : T.α = U.α := by
      funext x
      simp only [aux_sym_2191.α, h_step_18917]
    have h_step_33441 : V.AuxNs627 ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_47508)
    have h_step_27821 := aux_sym_5141.lowerBound n e X _ T π ((k : ℝ) • V.α) (h_step_43910.1) h_step_34608 (h_step_22845 _ h_step_33441)
    have hcont : ContinuousOn (((k : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((h_step_41595 _ h_step_33441).1.comp h_step_46223.1.continuousOn fun _ hx => hx)
    rw [(h_step_13957 _ hcont).2.2.1] at h_step_27821
    have hsplit : (k : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (k : ℝ) • (V.α + t • U.α) := by
      rw [h_step_20838, smul_add, smul_smul, ht, mul_div_cancel₀ _ aux_sym_6142.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, h_step_49534, hhom] at h_step_27821
    have key : (k : ℝ) ^ (n + 1) * (V.aux_sym_377 + t * ((n + 1) * V.aux_sym_8850 U.α)) =
        (k : ℝ) ^ (n + 1) * V.aux_sym_377 - (2 * n + 4) * k ^ n * ((n + 1) * V.aux_sym_8850 U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have aux_sym_5406 : (0 : ℝ) ≤ (k : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ aux_sym_7719, ← key]
    have := mul_le_mul_of_nonneg_left h_step_6366 aux_sym_5406
    have hdim : (((V.pull π).aux_decl_76 (((k : ℝ) • V.α) ∘ π))) = (V.pull π).aux_decl_76 ((k : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at h_step_27821
    nlinarith
  · intro k h_step_24474
    beta_reduce
    have hb := hdj ⟨k, by omega⟩
    simp only at hb
    have h_step_39744 : U.AuxNs627 (U.aux_sym_4646 ((m : ℝ) • ψ) κ v) := aux_lem_23556 h_step_50466
    have h_step_33441 : V.AuxNs627 ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_47508)
    have hβ : V.AuxNs627 (U.aux_sym_4646 ((m : ℝ) • ψ) κ v - V.α) :=
      Submodule.sub_mem _ (h_step_6745 _ h_step_39744) (Submodule.subset_span h_step_47508)
    have hmul := (aux_sym_5141.aux_sym_4992 (n + 1) X _ V π e ((k : ℝ) • V.α) (U.aux_sym_4646 ((m : ℝ) • ψ) κ v - V.α) h k h_step_32125
      h_step_46223 h_step_33441 hβ hh aux_sym_8602).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((k : ℝ) • U.aux_sym_4646 ((m : ℝ) • ψ) κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((h_step_48956 _ (Submodule.smul_mem _ _ h_step_39744)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(h_step_47029 _ hcont).2.2.1] at hmul
    have hsub := hD.aux_sym_889 ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) j
    rw [aux_eq_lem_9242] at hsub
    obtain ⟨h_step_51653, -, -, -, -, h_step_29620, -⟩ := l.cover (n + 1) X _ U π e hUs hcov
    have h_step_31849 : U.AuxNs627 (κ + (k : ℝ) • U.aux_sym_4646 ((m : ℝ) • ψ) κ v) :=
      Submodule.add_mem _ (aux_lem_23556 hκ) (Submodule.smul_mem _ _ h_step_39744)
    have := ((l.fld_1041 (n + 1) _ (U.pull π) h_step_51653).2 _ (h_step_29620 _ h_step_31849)).2.1
    have hle : dim ((V.pull π).aux_decl_76 ((k : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).aux_decl_379 ((κ + (k : ℝ) • U.aux_sym_4646 ((m : ℝ) • ψ) κ v) ∘ π)) :=
      hmul.trans (le_of_submodule_complex_lem_5 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).aux_decl_76 ((k : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.aux_sym_10069 (κ + (k : ℝ) • U.aux_sym_4646 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ aux_sym_7719]
    linarith

end aux_sym_5167.aux_sym_7962.Core
