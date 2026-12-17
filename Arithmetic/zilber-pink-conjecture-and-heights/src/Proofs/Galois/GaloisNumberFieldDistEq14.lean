module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldExists22
public import Proofs.Galois.GaloisNumberFieldMatrix34
public import Proofs.Galois.GaloisNumberFieldNnreal22
public import Proofs.Galois.GaloisNumberFieldLog8
public import Proofs.Galois.GaloisNumberFieldDistLe42
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq50

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs2229
open aux_sym_4249 aux_sym_10020 AuxNs355

namespace GaloisNumberFieldNs83
open aux_sym_4249.aux_sym_1256
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_1852 (h : Ext L) : aux_sym_127 (h.W.M.Sub Unit) = 1 := by
  rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass

theorem aux_lem_4672 (h : Ext L) (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} {δ R : ℝ} (hy : AuxNs3783 y δ R) :
    AuxNs3783 (h.W.aux_sym_192 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [AuxStruct53.aux_sym_4406, AuxStruct53.aux_sym_4406, h1 a]
  · rw [AuxStruct53.aux_sym_4406, h2, map_top]
  · rw [AuxStruct53.aux_sym_4406, h3 a ha, map_bot]

theorem eq_of_nnreal_lem_174 (h : Ext L) (g : aux_sym_4202 aux_sym_247) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.aux_sym_192 g (y.aux_decl_133 A) = (h.W.aux_sym_192 g y).aux_decl_133 A := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [AuxStruct53.aux_sym_4406, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525, AuxStruct53.aux_sym_4406]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem of_nnreal_finset_lem_5 {h : Ext L} {K : Finset aux_sym_247} {y : h.W.M.F} (hy : AuxNs6681 K y) (A : ℝ≥0) :
    AuxNs6681 K (y.aux_decl_133 A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  rw [eq_of_nnreal_lem_174, e]

theorem of_finset_lem_323 {h : Ext L} {K K' : Finset aux_sym_247} {x x' : h.W.M.F} (hx : AuxNs6681 K x)
    (hx' : AuxNs6681 K' x') : AuxNs6681 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [AuxStruct53.aux_eq_lem_22] at e e' ⊢
  rw [AuxStruct53.aux_eq_lem_10995, e, e']

theorem aux_iff_lem_674 {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

theorem of_nnreal_lem_293 {L' : Type} [aux_sym_7861 L'] {w : aux_sym_6440 L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : AuxNs3783 w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (h_step_10155 : (A : ℝ) ≤ R) : AuxNs3783 (w.aux_decl_133 A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := aux_iff_lem_674 hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact aux_iff_lem_674 hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525]
    by_cases aux_sym_4153 : a ≤ -(A : ℝ)
    · rw [if_pos aux_sym_4153, if_pos ((e1 a).1 aux_sym_4153)]
    · rw [if_neg aux_sym_4153, if_neg (mt (e1 a).2 aux_sym_4153)]
      by_cases aux_sym_2090 : a ≤ (A : ℝ)
      · rw [if_pos aux_sym_2090, if_pos ((e2 a).1 aux_sym_2090)]
        exact h1 a
      · rw [if_neg aux_sym_2090, if_neg (mt (e2 a).2 aux_sym_2090)]
  · rw [aux_sym_6440.aux_sym_7525, if_pos (by linarith)]
  · have h_step_37854 : (0 : ℝ) ≤ A := A.2
    rw [aux_sym_6440.aux_sym_7525, if_neg (by linarith), if_neg (by linarith)]

theorem eq_of_nnreal_lem_261 {L' : Type} [aux_sym_7861 L'] {y : aux_sym_6440 L'} {δ R : ℝ} (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.aux_decl_133 A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply aux_sym_740.aux_eq_lem_10710
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have h_step_46257 : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have h_step_21241 : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast h_step_46257
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h_step_256 := (div_lt_iff₀ hδ).1 (h7.trans_le h_step_21241)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

theorem aux_le_lem_465 (h : AuxStruct6 L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (aux_sym_4990 v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset aux_sym_247), h.AuxNs1526 aux_sym_4990 → AuxNs3783 aux_sym_4990 δ (R + 1) →
    aux_sym_1256.AuxNs6681 J' aux_sym_4990 → h.AuxNs1526 v₀ → AuxNs3783 v₀ δ R → aux_sym_1256.AuxNs6681 K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset aux_sym_247), h.AuxNs1526 v ∧ AuxNs3783 v (δ / 2 ^ j) R ∧
      aux_sym_1256.AuxNs6681 K v ∧ Disjoint K (J' ∪ I') ∧ aux_sym_1256.aux_sym_10645 v = aux_sym_1256.aux_sym_10645 v₀ ∧
      aux_sym_2804 v ^ 2 - aux_sym_2804 (aux_sym_1256.aux_sym_10645 v₀) ^ 2 = (aux_sym_2804 v₀ ^ 2 - aux_sym_2804 (aux_sym_1256.aux_sym_10645 v₀) ^ 2) / 2 ^ j ∧
      h.aux_decl_136 (aux_sym_4990 ⊞₂ v) ≤ h.aux_decl_136 (aux_sym_4990 ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := aux_sym_4168 h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro aux_sym_4990 v₀ R δ J' K₀ I' h_step_54772 h_step_15499 h_step_17649 h_step_10575 h_step_18333 h_step_32525 h_step_27762 hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, h_step_10575, by simpa using h_step_18333, h_step_32525, h_step_27762, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, h_step_28090, h_step_12914, h_step_14786, h_step_50115, aux_sym_10642, h_step_48820, h_step_738⟩ := ih
    have h_step_13601 : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', h_step_51736, hn', h_step_47210⟩ :=
      hC₁ aux_sym_4990 v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' h_step_54772 h_step_15499 h_step_17649 h_step_28090 h_step_12914 h_step_14786 h_step_50115
        Nat.one_le_two_pow h_step_13601 (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', h_step_51736.trans aux_sym_10642, ?_, ?_⟩
    · have e : aux_sym_2804 v ^ 2 = aux_sym_2804 (aux_sym_1256.aux_sym_10645 v₀) ^ 2 +
          (aux_sym_2804 v₀ ^ 2 - aux_sym_2804 (aux_sym_1256.aux_sym_10645 v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', aux_sym_10642, e, pow_succ]
      ring
    · have h_step_21392 : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [h_step_21392] at h_step_47210
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have h_step_14704 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have h_step_9496 : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) h_step_14704
      have h1 := mul_le_mul_of_nonneg_left h_step_9496 hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

theorem log_le_lem_315 {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (h_step_9775 : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have h_step_15305 : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have h_step_47870 : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at h_step_47870
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have aux_sym_6640 : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have aux_sym_969 : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_13769 : 0 < R / δ := by positivity
  have h_step_10441 : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log h_step_13769 (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have h_step_23600 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have h_step_48636 : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have aux_sym_7858 : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [aux_sym_7858]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have aux_sym_8910 : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨h_step_10441, h_step_23600, ?_⟩
  have := mul_le_mul aux_sym_969 h_step_48636 h_step_23600 (by linarith)
  linarith

theorem aux_le_lem_6722 {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (h_step_353 : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (h_step_23102 : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h_step_46268 : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have h_step_33922 : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) h_step_353
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end GaloisNumberFieldNs83

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

set_option maxHeartbeats 800000 in
theorem dist_log_le_lem_23 : ∃ C : ℝ, ∀ (aux_sym_4990 : h.W.M.F) (R s δ : ℝ) (J' I' : Finset aux_sym_247), h.AuxNs1526 aux_sym_4990 →
    AuxNs3783 aux_sym_4990 δ (R + 1) → aux_sym_1256.AuxNs6681 J' aux_sym_4990 → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.AuxNs1526 u → AuxNs3783 u δ (R + 1) → (∃ K : Finset aux_sym_247, aux_sym_1256.AuxNs6681 K u ∧ Disjoint K I') →
      h.aux_decl_136 aux_sym_4990 - 1 - s * dist u aux_sym_4990 ≤ h.aux_decl_136 u) →
    ∀ x : h.W.M.F, h.AuxNs1526 x → AuxNs3783 x δ R → aux_sym_1256.AuxNs6681 I' x → aux_sym_2804 (aux_sym_1256.aux_sym_10645 x) ≤ 1 / s →
      h.aux_decl_136 aux_sym_4990 - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.aux_decl_136 (aux_sym_4990 ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := GaloisNumberFieldNs83.aux_le_lem_465 h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro aux_sym_4990 R s δ J' I' h_step_54772 h_step_15499 h_step_17649 hJI hR hs hδ h_step_353 aux_sym_2099 x hxF h_step_42628 hxI hx0
  have hm := GaloisNumberFieldNs83.aux_sym_1852 h.toExt
  have hs0 : 0 < s := by linarith
  have h_step_46123 : δ * s ≤ 1 := (le_div_iff₀ hs0).1 h_step_353
  have h_step_9775 : δ ≤ 1 / 3 := h_step_353.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, aux_sym_1681, hc, h_step_35628⟩ := aux_sym_1256.aux_lem_8330 (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.aux_sym_8974 0
  have h_step_2469 : σ 0 • aux_sym_4990 = aux_sym_4990 := h_step_17649 (σ 0) (I' ∪ aux_sym_1681 0) (aux_sym_1256.AuxNs4454.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (h_step_35628 0).symm⟩)
  have h_step_25882 : h.W.aux_sym_192 (σ 0) aux_sym_4990 = aux_sym_4990 := by rw [← AuxStruct53.aux_eq_lem_22]; exact h_step_2469
  have h_step_10575 : h.AuxNs1526 (h.W.aux_sym_192 (σ 0) x) := h.aux_lem_31271 (σ 0) hxF
  have h_step_18333 : AuxNs3783 (h.W.aux_sym_192 (σ 0) x) δ R := GaloisNumberFieldNs83.aux_lem_4672 h.toExt (σ 0) h_step_42628
  have h_step_32525 : aux_sym_1256.AuxNs6681 (aux_sym_1681 0) (h.W.aux_sym_192 (σ 0) x) := by
    have e := aux_sym_1256.AuxNs6681.aux_sym_8974 (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, AuxStruct53.aux_eq_lem_22] at e
    exact e
  have h_step_27762 : Disjoint (aux_sym_1681 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨h_step_35628 0, by simpa using hc.aux_sym_2695 0⟩
  have h_step_265 : h.aux_decl_136 (aux_sym_4990 ⊞₂ h.W.aux_sym_192 (σ 0) x) = h.aux_decl_136 (aux_sym_4990 ⊞₂ x) := by
    conv_lhs => rw [← h_step_25882, ← AuxStruct53.aux_eq_lem_10995]
    exact h.aux_eq_lem_13898 (σ 0) (h.aux_lem_31526 h_step_54772 hxF)
  have hp0 : aux_sym_1256.aux_sym_10645 (h.W.aux_sym_192 (σ 0) x) = aux_sym_1256.aux_sym_10645 x := by
    rw [← AuxStruct53.aux_eq_lem_22]
    exact (aux_sym_1256.aux_eq_lem_6955 (σ 0) x).1
  have h_step_34147 : aux_sym_2804 (h.W.aux_sym_192 (σ 0) x) ≤ R := (aux_sym_1256.aux_sym_740.aux_sym_9458 ⟨h_step_18333.2.1, h_step_18333.2.2⟩ hm).1
  have hp : aux_sym_2804 (aux_sym_1256.aux_sym_10645 (h.W.aux_sym_192 (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.aux_sym_192 (σ 0) x = v₀ at h_step_10575 h_step_18333 h_step_32525 h_step_27762 h_step_265 h_step_34147 hp
  obtain ⟨k, h_step_10441, h_step_23600, aux_sym_8200⟩ := GaloisNumberFieldNs83.log_le_lem_315 hR hδ h_step_9775
  obtain ⟨aux_sym_10083, aux_sym_5781, h_step_10240, h_step_24474, h_step_22207, h_step_19852, -, aux_sym_11025, h_step_6777⟩ :=
    hC₁ aux_sym_4990 v₀ R δ J' (aux_sym_1681 0) I' h_step_54772 h_step_15499 h_step_17649 h_step_10575 h_step_18333 h_step_32525 h_step_27762 hδ hδ1 hR k
  have h_step_2433 : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at h_step_10441
    exact h_step_10441
  have h_step_44572 : s * aux_sym_2804 aux_sym_10083 ≤ 3 / 2 :=
    GaloisNumberFieldNs83.aux_le_lem_6722 hs0 (aux_sym_6881 _) ((le_div_iff₀ hs0).1 hp) hδ h_step_46123 (aux_sym_6881 _) h_step_34147
      (aux_sym_6881 _) h_step_2433 aux_sym_11025
  obtain ⟨w, h_step_35565, h_step_43837, h_step_10583, hwH, h_step_40688⟩ :=
    GaloisNumberFieldNs55.dist_le_of_finset_lem_3 h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.aux_lem_31526 h_step_54772 h_step_10240)
      (aux_sym_1256.aux_sym_740.box ⟨h_step_15499.2.1, h_step_15499.2.2⟩ ⟨h_step_24474.2.1, h_step_24474.2.2⟩) le_rfl (GaloisNumberFieldNs83.of_finset_lem_323 h_step_17649 h_step_22207)
  have aux_sym_1930 : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le aux_sym_1930⟩, rfl⟩
  have h_step_10155 : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have h_step_51465 : Disjoint (J' ∪ aux_sym_5781) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp h_step_19852).2⟩
  have h_step_48220 := aux_sym_2099 (w.aux_decl_133 A) (h.of_nnreal_lem_326 A h_step_35565) (GaloisNumberFieldNs83.of_nnreal_lem_293 hδ h_step_43837 _ A hA h_step_10155)
    ⟨J' ∪ aux_sym_5781, GaloisNumberFieldNs83.of_nnreal_finset_lem_5 h_step_10583 A, h_step_51465⟩
  have huH : h.aux_decl_136 (w.aux_decl_133 A) ≤ h.aux_decl_136 (aux_sym_4990 ⊞₂ aux_sym_10083) := (h.le_of_nnreal_lem_106 h_step_35565 A).trans hwH
  have hud : dist (w.aux_decl_133 A) aux_sym_4990 ≤ 2 * δ + aux_sym_2804 aux_sym_10083 := by
    have e1 : dist (w.aux_decl_133 A) (aux_sym_4990.aux_decl_133 A) ≤ dist w aux_sym_4990 := by
      have := (aux_sym_6440.of_nnreal_lem_366 A).dist_le_mul w aux_sym_4990
      simpa using this
    rw [GaloisNumberFieldNs83.eq_of_nnreal_lem_261 hδ h_step_15499 A hA] at e1
    have e2 : dist (aux_sym_4990 ⊞₂ aux_sym_10083) aux_sym_4990 = aux_sym_2804 aux_sym_10083 := by rw [dist_comm]; exact dist_eq_lem_127 aux_sym_4990 aux_sym_10083
    calc dist (w.aux_decl_133 A) aux_sym_4990 ≤ dist w aux_sym_4990 := e1
      _ ≤ dist w (aux_sym_4990 ⊞₂ aux_sym_10083) + dist (aux_sym_4990 ⊞₂ aux_sym_10083) aux_sym_4990 := dist_triangle _ _ _
      _ ≤ 2 * δ + aux_sym_2804 aux_sym_10083 := add_le_add h_step_40688 e2.le
  generalize dist (w.aux_decl_133 A) aux_sym_4990 = d at hud h_step_48220
  generalize h.aux_decl_136 (w.aux_decl_133 A) = aux_sym_8618 at h_step_48220 huH
  generalize aux_sym_2804 aux_sym_10083 = aux_sym_2375 at hud h_step_44572
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = aux_sym_6097 at h_step_23600 aux_sym_8200 h_step_6777
  generalize Real.log (2 * R / δ) = ℓ at aux_sym_8200 ⊢
  have aux_sym_4289 : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + aux_sym_2375) = 2 * (δ * s) + s * aux_sym_2375 := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left aux_sym_8200 (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have aux_sym_7858 := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have aux_sym_755 : (k : ℝ) * (c₁ * (2 * R + 1) * aux_sym_6097) = c₁ * (2 * R + 1) * ((k : ℝ) * aux_sym_6097) := by ring
  have h_step_24145 : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end aux_sym_9833.Field.AuxNs2229

