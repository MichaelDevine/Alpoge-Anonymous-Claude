module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldDistEq16
public import Proofs.Measure.MeasureIntegrableIntegralLe53

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem dist_log_le_of_finset_lem_2 {σ : Type} (s : Finset σ) {N : ℕ} (hs : s.card ≤ N) (p : σ → w.W.M.F)
    (hp0 : ∀ i ∈ s, (p i).aux_sym_181 = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.aux_sym_49 (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (∑ i ∈ s, B i + N * w.aux_sym_9065 * S * Real.log (2 * S / δ)) ∧
      dist v (aux_sym_4518 s p) ≤ E ∧ ∀ ν : w.AuxNs3,
        w.aux_sym_7532 ν v ≤ ∑ i ∈ s, (B i - aux_sym_2836 ν (p i)) + N * w.aux_sym_9065 * S * Real.log (2 * S / δ) +
          E * w.distSumDef ν := by
  classical
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h_step_4308 : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  let h_step_20693 : w.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun q => (w.aux_sym_195 q).aux_eq_zero_lem_1065⟩
  have h_step_24295 : ∀ y : w.W.M.F, w.aux_sym_7532 h_step_20693 y = w.aux_decl_136 y := fun y => by simp [AuxStruct6.aux_sym_7532, h_step_20693]
  rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
  · have hK : 0 ≤ (N : ℝ) * w.aux_sym_9065 * S * Real.log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have aux_sym_6639 : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [Finset.sum_empty] at h_step_4308 ⊢
    refine ⟨0, (Ext.IsRat.aux_sym_256 (h := w.toExt)).mono (by linarith) (by linarith), ?_, fun ν => ?_⟩
    · simp [aux_sym_4518]
      linarith
    · rw [aux_eq_zero_lem_1596]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (aux_le_lem_9430 ν)
      linarith
  · have hN1 : 1 ≤ N := le_trans (Finset.card_pos.mpr aux_sym_8036) hs
    have aux_sym_3331 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have aux_sym_6639 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ w.aux_sym_9065 * S * Real.log (2 * S / δ) :=
      mul_nonneg (mul_nonneg aux_sym_10160 hS0) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.W.M.F, w.AuxNs1526 q ∧ AuxNs3783 q δ (R + 2) ∧ w.aux_decl_136 q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.aux_sym_181| ≤ 2 * δ := fun i hi => dist_le_lem_91 w (hp i hi) hδ hδ1
    choose! q hq using key
    have h_step_23863 := log_list_le_lem w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.W.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f => by
      rw [List.map_map]
      exact Finset.sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using aux_sym_8036.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = aux_sym_4518 s q := rfl
    rw [hy, hlen] at h_step_23863
    obtain ⟨hfin, h_step_6298, h_step_16403⟩ := h_step_23863
    have h_step_47938 : |(aux_sym_4518 s q).aux_sym_181| ≤ 2 * N * δ := by
      rw [of_finset_lem_230]
      calc |∑ i ∈ s, (q i).aux_sym_181| ≤ ∑ i ∈ s, |(q i).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have h_step_49406 : dist (aux_sym_4518 s q) (aux_sym_4518 s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (aux_sym_4518 s q) (aux_sym_4518 s p) ≤ ∑ i ∈ s, dist (q i) (p i) := dist_sum_le_of_finset_lem_2 s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have h_step_29087 : ∀ ν : w.AuxNs3, ∀ i ∈ s,
        w.aux_sym_7532 ν (q i) ≤ B i - aux_sym_2836 ν (p i) + (e i + 2 * δ) * w.distSumDef ν := by
      intro ν i hi
      have h1 := (abs_le.mp (dist_le_lem_314 ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (aux_le_lem_9430 ν)
      have h3 := (hq i hi).2.2.1
      rw [aux_eq_lem_11219]
      linarith
    have hm := h_step_6298 hne'
    have hr : aux_sym_740 (aux_sym_4518 s q) S := aux_sym_740.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
    have h_step_16116 : 2 * N * δ ≤ S := by rw [hS]; nlinarith
    have h4 : (s.card : ℝ) * (w.aux_sym_9065 * S * Real.log (2 * S / δ)) ≤ N * (w.aux_sym_9065 * S * Real.log (2 * S / δ)) :=
      mul_le_mul_of_nonneg_right hcard hK
    refine ⟨(aux_sym_4518 s q).aux_sym_2728, (Ext.IsRat.aux_sym_2728 hfin hr).mono (by linarith) ?_, ?_, fun ν => ?_⟩
    · have h := h_step_16403 h_step_20693
      rw [hsum] at h
      simp only [h_step_24295] at h
      have h2 : ∑ i ∈ s, w.aux_decl_136 (q i) ≤ ∑ i ∈ s, B i := Finset.sum_le_sum fun i hi => (hq i hi).2.2.1
      nlinarith
    · calc dist (aux_sym_4518 s q).aux_sym_2728 (aux_sym_4518 s p) ≤ dist (aux_sym_4518 s q).aux_sym_2728 (aux_sym_4518 s q) + dist (aux_sym_4518 s q) (aux_sym_4518 s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [dist_eq_lem_156, hE]
          nlinarith
    · rw [aux_eq_lem_16173]
      have h := h_step_16403 ν
      rw [hsum] at h
      have h2 : ∑ i ∈ s, w.aux_sym_7532 ν (q i) ≤
          ∑ i ∈ s, (B i - aux_sym_2836 ν (p i) + (e i + 2 * δ) * w.distSumDef ν) :=
        Finset.sum_le_sum fun i hi => h_step_29087 ν i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
      have aux_sym_1270 := aux_le_lem_9430 ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * w.distSumDef ν ≤ E * w.distSumDef ν := by
        refine mul_le_mul_of_nonneg_right ?_ aux_sym_1270
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE]
        nlinarith
      nlinarith

theorem dist_log_le_lem_46 {w₁ p : w.W.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : w.IsRat w₁ R₁ B₁) (hp0 : p.aux_sym_181 = 0)
    (hp : w.aux_sym_49 p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (B₁ + B + w.aux_sym_9065 * S * Real.log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : w.AuxNs3,
        w.aux_sym_7532 ν v ≤ w.aux_sym_7532 ν w₁ + B - aux_sym_2836 ν p + w.aux_sym_9065 * S * Real.log (2 * S / δ) + E * w.distSumDef ν := by
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  let h_step_20693 : w.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun q => (w.aux_sym_195 q).aux_eq_zero_lem_1065⟩
  have h_step_24295 : ∀ y : w.W.M.F, w.aux_sym_7532 h_step_20693 y = w.aux_decl_136 y := fun y => by simp [AuxStruct6.aux_sym_7532, h_step_20693]
  have hw₁ : w.aux_sym_49 w₁ R₁ (w.aux_decl_136 w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, h_step_11217, aux_sym_5150, h_step_37366⟩ := dist_le_lem_91 w hw₁ hδ hδ1
  obtain ⟨b, hb, aux_sym_4348, h_step_34884, aux_sym_7917, h_step_54060⟩ := dist_le_lem_91 w hp hδ hδ1
  have h_step_49188 : R₁ + 2 ≤ S := by linarith
  have h_step_43592 : R + 2 ≤ S := by linarith
  have hK : 0 ≤ w.aux_sym_9065 * S * Real.log (2 * S / δ) :=
    mul_nonneg (mul_nonneg aux_sym_10160 (by linarith)) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have aux_sym_903 : ∀ ν : w.AuxNs3, w.aux_sym_7532 ν (a ⊞₂ b) ≤
      w.aux_sym_7532 ν a + w.aux_sym_7532 ν b + w.aux_sym_9065 * S * Real.log (2 * S / δ) := fun ν => by
    have h := w.fld_2853.box a b δ S hδ (by linarith) ha hb (AuxNs3783.mono' ham h_step_49188) (AuxNs3783.mono' aux_sym_4348 h_step_43592) ν ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero] at h
    exact h
  have h_step_47938 : |(a ⊞₂ b).aux_sym_181| ≤ 4 * δ := by
    rw [aux_sym_6440.aux_eq_lem_2289]
    calc |a.aux_sym_181 + b.aux_sym_181| ≤ |a.aux_sym_181| + |b.aux_sym_181| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have h_step_41229 : w.aux_decl_136 w₁ ≤ B₁ := h₁.ht
  have hm := AuxNs3783.box hδ ham aux_sym_4348
  have hr : aux_sym_740 (a ⊞₂ b) S := aux_sym_740.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
  refine ⟨(a ⊞₂ b).aux_sym_2728, (Ext.IsRat.aux_sym_2728 (w.aux_lem_31526 ha hb) hr).mono (by linarith) ?_, ?_, fun ν => ?_⟩
  · have h := aux_sym_903 h_step_20693
    simp only [h_step_24295] at h
    linarith
  · calc dist (a ⊞₂ b).aux_sym_2728 (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).aux_sym_2728 (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [dist_eq_lem_156]
          exact add_le_add h_step_47938 (dist_lem_19 a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [aux_eq_lem_16173]
    have h := aux_sym_903 ν
    have aux_sym_1270 := aux_le_lem_9430 ν
    have aux_sym_4153 := (abs_le.mp (dist_le_lem_314 ν a w₁)).1
    have hb1 := (abs_le.mp (dist_le_lem_314 ν b p)).1
    have aux_sym_2090 := mul_le_mul_of_nonneg_right aux_sym_5150 aux_sym_1270
    have hb2 := mul_le_mul_of_nonneg_right aux_sym_7917 aux_sym_1270
    have aux_sym_2947 : (0 + 2 * δ + (e + 2 * δ)) * w.distSumDef ν ≤ E * w.distSumDef ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) aux_sym_1270
    simp only [aux_eq_lem_11219] at h ⊢
    linarith

end aux_sym_9833.Field.AuxNs305
