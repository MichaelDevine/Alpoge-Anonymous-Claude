import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.ArtinGaloisNs1992

open IntermediateField Polynomial
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem log_le_lem_1622 {x : ℝ≥0} (h : matrixLinearDef_900 x < 0) : 1 < x := by
  by_contra hx
  have : Real.log x ≤ 0 := Real.log_nonpos x.2 (by exact_mod_cast not_lt.1 hx)
  simp only [matrixLinearDef_900] at h
  linarith

theorem log_le_lem_1002 {x : ℝ≥0} (h : 0 < matrixLinearDef_900 x) : x < 1 := by
  by_contra hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast not_lt.1 hx)
  simp only [matrixLinearDef_900] at h
  linarith

theorem artin_galois_mem_lem_1250 (N : CoreArithmeticNs172 L t) {x : Ω} (hx : x ∈ L⟮t⟯) : x ∈ N.1 :=
  N.1.algebraMap_mem ⟨x, hx⟩

theorem artin_galois_mem_lem_348 {x : Ω} (hx : x ∈ (⊥ : IntermediateField L⟮t⟯ Ω)) : x ∈ L⟮t⟯ := by
  obtain ⟨y, rfl⟩ := mem_bot.1 hx
  exact y.2

theorem artin_galois_eq_zero_lem_714 (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes ⟨x, hx⟩

theorem artin_galois_exists_lem_4 (b : ArtinGaloisDefsNs6 L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (b.2.1 a h).le

theorem abs_lt_lem_378 (b : ArtinGaloisDefsNs6 L t) (a : L) : ∃ n : ℤ, matrixLinearDef_900 (b.1 (t - algebraMap L Ω a)) = n := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨-1, ?_⟩
    have hlt : b.1 (algebraMap L Ω a) < b.1 t :=
      lt_of_le_of_lt (artin_galois_exists_lem_4 b a) (log_le_lem_1622 (by rw [h]; norm_num))
    have e : b.1 (t - algebraMap L Ω a) = b.1 t := by
      apply Valuation.map_eq_of_sub_lt
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact hlt
    rw [e, h]
    norm_num
  · by_cases hac : a = c
    · exact ⟨1, by rw [hac, hc]; norm_num⟩
    · refine ⟨0, ?_⟩
      have h1 : b.1 (algebraMap L Ω (c - a)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hac))
      have hlt : b.1 (t - algebraMap L Ω c) < 1 := log_le_lem_1002 (by rw [hc]; norm_num)
      have e : b.1 (t - algebraMap L Ω a) = b.1 (algebraMap L Ω (c - a)) := by
        apply Valuation.map_eq_of_sub_lt
        rw [h1]
        convert hlt using 2
        rw [map_sub]
        ring
      rw [e, h1, matrix_linear_eq_zero_lem_146]
      norm_num

theorem artin_galois_eq_lem_5728 (hB : CoreArithmeticValuesNs L t) (b : ArtinGaloisDefsNs6 L t) (p : L[X]) :
    ∃ n : ℤ, matrixLinearDef_900 (b.1 (aeval t p)) = n := by
  have := hB.val_fld_5836
  have ht : ∀ a : L, t - algebraMap L Ω a ≠ 0 := fun a h =>
    hB.trans (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hp : aeval t p = algebraMap L Ω p.leadingCoeff *
      (p.roots.map fun a => t - algebraMap L Ω a).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
    simp [map_multiset_prod, Multiset.map_map]
  have hs : ∀ s : Multiset L, (s.map fun a => t - algebraMap L Ω a).prod ≠ 0 ∧
      ∃ n : ℤ, matrixLinearDef_900 (b.1 (s.map fun a => t - algebraMap L Ω a).prod) = n := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, 0, by simp [matrix_linear_eq_zero_lem_146]⟩
    | cons a s ih =>
      obtain ⟨h0, n, hn⟩ := ih
      obtain ⟨k, hk⟩ := abs_lt_lem_378 b a
      refine ⟨by simpa using mul_ne_zero (ht a) h0, k + n, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
        artin_galois_le_lem_1172 ((Valuation.ne_zero_iff _).2 (ht a)) ((Valuation.ne_zero_iff _).2 h0), hk, hn]
      push_cast
      ring
  obtain ⟨h0, n, hn⟩ := hs p.roots
  by_cases hl : p.leadingCoeff = 0
  · exact ⟨0, by rw [hp, hl, map_zero, zero_mul, map_zero, matrix_linear_eq_zero_lem_502]; simp⟩
  · refine ⟨n, ?_⟩
    rw [hp, map_mul, b.2.1 _ hl, one_mul, hn]

theorem artin_galois_eq_lem_3106 (hB : CoreArithmeticValuesNs L t) (b : ArtinGaloisDefsNs6 L t) {x : Ω} (hx : x ∈ L⟮t⟯) :
    ∃ n : ℤ, matrixLinearDef_900 (b.1 x) = n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff L x).1 hx
  obtain ⟨m, hm⟩ := artin_galois_eq_lem_5728 hB b r
  obtain ⟨n, hn⟩ := artin_galois_eq_lem_5728 hB b s
  by_cases hr : aeval t r = 0
  · exact ⟨0, by simp [hr, matrix_linear_eq_zero_lem_502]⟩
  by_cases hs : aeval t s = 0
  · exact ⟨0, by simp [hs, matrix_linear_eq_zero_lem_502]⟩
  refine ⟨m - n, ?_⟩
  rw [div_eq_mul_inv, map_mul, map_inv₀,
    artin_galois_le_lem_1172 ((Valuation.ne_zero_iff _).2 hr) (inv_ne_zero ((Valuation.ne_zero_iff _).2 hs)), log_le_lem_40, hm, hn]
  push_cast
  ring

theorem artin_galois_le_lem_2832 (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) : b.tensor_liouville_prop_lem_2 N ≤ 1 := by
  have ht : t ∈ L⟮t⟯ := mem_adjoin_simple_self L t
  have hmem : ∃ w ∈ N.1, matrixLinearDef_900 (b.1 w) = 1 := by
    rcases b.2.2 with h | ⟨c, hc⟩
    · exact ⟨t⁻¹, artin_galois_mem_lem_1250 N (inv_mem ht), by rw [map_inv₀, log_le_lem_40, h]; norm_num⟩
    · exact ⟨t - algebraMap L Ω c, artin_galois_mem_lem_1250 N (sub_mem ht (IntermediateField.algebraMap_mem _ c)), hc⟩
  obtain ⟨w, hw, h1⟩ := hmem
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨one_pos, w, hw, h1⟩

theorem artin_galois_eq_lem_6012 (N : CoreArithmeticNs172 L t) {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  have e : ∀ w ∈ N.1, matrixLinearDef_900 (b.1 w) = matrixLinearDef_900 (b'.1 w) := fun w hw => by rw [h w hw]
  simp only [ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2]
  congr 1
  ext s
  exact and_congr_right fun _ =>
    ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).symm.trans hs⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).trans hs⟩⟩

theorem artin_galois_eq_lem_528 (hB : CoreArithmeticValuesNs L t) (hM : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) (hN : N.1 = ⊥)
    (b : ArtinGaloisDefsNs6 L t) : b.tensor_liouville_prop_lem_2 N = 1 := by
  obtain ⟨hpos, ⟨w, hw, h_log_height_eq_hyp_10⟩, -⟩ := hM.deriv_norm_eventually_lem N b
  obtain ⟨n, hn⟩ := artin_galois_eq_lem_3106 hB b (artin_galois_mem_lem_348 (hN ▸ hw))
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by rw [← hn, h_log_height_eq_hyp_10]; exact hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast core_arithmetic_le_lem_1142)
  exact le_antisymm (artin_galois_le_lem_2832 N b) (by rw [← h_log_height_eq_hyp_10, hn]; exact hn1)

theorem artin_galois_eq_lem_7590 : Module.IsTorsionFree L⟮t⟯ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero _).1 h) id

theorem mvpoly_poly_abs_eq_lem (hB : CoreArithmeticValuesNs L t) : Normal L⟮t⟯ Ω := by
  have := artin_galois_eq_lem_7590 (L := L) (t := t)
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hB.closed, hB.alg⟩
  exact IsAlgClosure.normal _ _

theorem artin_galois_mem_of_galois_lem_2 (hB : CoreArithmeticValuesNs L t) (M : CoreArithmeticNs172 L t) (hG : IsGalois L⟮t⟯ M.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ M.1) : σ x ∈ M.1 := by
  have := mvpoly_poly_abs_eq_lem hB
  exact (normal_iff_forall_map_le'.1 hG.to_normal σ) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem matrix_linear_eq_lem_8412 (hM : ArtinGaloisStruct332 L t) {ι : Type} (s : Finset ι) (p : ι → ArtinGaloisDefsNs6 L t → Prop)
    (h : ∀ i ∈ s, WittSubspaceNs266 (p i)) : WittSubspaceNs266 fun b => ∀ i ∈ s, p i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨c, hc, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(hp b hb).1, (hp b hb).2 i hi]

theorem artin_galois_eq_lem_4252 (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : ArtinGaloisDefsNs6 L t}
    (h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) : IsMatrixLinearMemPred78 N σ b = b.tensor_liouville_prop_lem_2 N := by
  classical
  rw [IsMatrixLinearMemPred78, ite_eq_left_iff]
  exact fun hn => absurd h hn

theorem artin_galois_eq_zero_lem_902 (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : ArtinGaloisDefsNs6 L t}
    (h : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) : IsMatrixLinearMemPred78 N σ b = 0 := by
  classical
  rw [IsMatrixLinearMemPred78, ite_eq_right_iff]
  exact fun hp => absurd hp h

theorem artin_galois_eq_zero_lem_24 (hM : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : WittSubspaceNs266 fun b => IsMatrixLinearMemPred78 N σ b = 0 := by
  obtain ⟨c, hc, coeff_ne_zero_of_val_lem⟩ := hσ
  have hc0 : c ≠ 0 := by rintro rfl; exact coeff_ne_zero_of_val_lem (map_zero σ)
  obtain ⟨a, ha, hp⟩ := hM.both (fun b => b.1 c ≤ 1) (fun b => b.1 (σ c - c) = 1)
    ⟨c, hc0, fun b hb => hb.le⟩ ⟨σ c - c, sub_ne_zero.mpr coeff_ne_zero_of_val_lem, fun b hb => hb⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp b hb
  refine artin_galois_eq_zero_lem_902 N σ fun core_arithmetic_eq_lem_7230 => ?_
  obtain ⟨l, hl⟩ := hM.residue b c h1
  have hlt : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have h3 : b.1 (σ c - algebraMap L Ω l) < 1 := by
    rw [← artin_galois_eq_zero_lem_714 σ hlt, ← map_sub, core_arithmetic_eq_lem_7230 _ (sub_mem hc (artin_galois_mem_lem_1250 N hlt))]
    exact hl
  have e : σ c - c = (σ c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by ring
  have h4 : b.1 (σ c - c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 hl)
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem artin_galois_eq_lem_8134 (hB : CoreArithmeticValuesNs L t) (hM : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) :
    ∃ N' : CoreArithmeticNs172 L t, ∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N' b b' → IsMatrixLinearMemPred78 N σ b = IsMatrixLinearMemPred78 N σ b' := by
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  refine ⟨M, fun b b' hs => ?_⟩
  have key : (∀ c ∈ N.1, b.1 (σ c) = b.1 c) ↔ ∀ c ∈ N.1, b'.1 (σ c) = b'.1 c :=
    forall₂_congr fun c hc => by rw [hs c (hNM hc), hs _ (artin_galois_mem_of_galois_lem_2 hB M hG σ (hNM hc))]
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [artin_galois_eq_lem_4252 N σ h, artin_galois_eq_lem_4252 N σ (key.1 h)]
    exact artin_galois_eq_lem_6012 N fun a ha => hs a (hNM ha)
  · rw [artin_galois_eq_zero_lem_902 N σ h, artin_galois_eq_zero_lem_902 N σ (mt key.2 h)]

theorem artin_galois_prop_lem_2912 (hB : CoreArithmeticValuesNs L t) (hM : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : ConvexMeasureNs18 (IsMatrixLinearMemPred78 N σ) :=
  ⟨artin_galois_eq_lem_8134 hB hM N σ, artin_galois_eq_zero_lem_24 hM N σ hσ⟩

theorem artin_galois_le_lem_416 (hM : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ArtinGaloisDefsNs6 L t) :
    0 ≤ IsMatrixLinearMemPred78 N σ b := by
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [artin_galois_eq_lem_4252 N σ h]
    exact (hM.deriv_norm_eventually_lem N b).1.le
  · rw [artin_galois_eq_zero_lem_902 N σ h]

end Arithmetic2.CoreArithmeticNs3662.Pair.ArtinGaloisNs1992
