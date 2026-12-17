module

public import Proofs.Measure.MeasureZmodPrimeEq8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {G B L Z : AuxNs112 a} {w η : aux_sym_3096 p M}

structure AuxNs4581 (L G : AuxNs112 a) (η : aux_sym_3096 p M) : Prop where
  fin : η.AuxNs1207
  aux_sym_9005 : aux_sym_2804 η ^ 2 = aux_sym_1324 G G / 2
  full : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (G.aux_sym_9018 s) η = aux_sym_1324 G G / 2
  con : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (L.aux_sym_9018 s) η = aux_sym_1324 L G / 2
  dg : η.aux_sym_92 = aux_sym_1324 L G

namespace AuxNs4581

theorem aux_sym_288 (h : AuxNs4581 L G η) {s t u} (hst : s ≠ t) (aux_sym_10045 : s ≠ u) (htu : t ≠ u) :
    Frame η (aux_sym_138 p s) (aux_sym_138 p t) (aux_sym_138 p u) (L.aux_sym_9018 s) (L.aux_sym_9018 t) (G.aux_sym_9018 u) where
  aux_sym_1303 := (aux_sym_138 p).injective.ne hst
  ac := (aux_sym_138 p).injective.ne aux_sym_10045
  aux_sym_10091 := (aux_sym_138 p).injective.ne htu
  aux_sym_2786 := L.aux_lem_15396 hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [aux_eq_lem_3986, h.aux_sym_9005, h.full, two_mul]

theorem aux_sym_347 (h : AuxNs4581 L G η) (s) : η.aux_sym_347 (aux_sym_138 p s) = G.aux_sym_9018 s :=
  aux_eq_lem_1502 (by rw [aux_eq_lem_3986, h.aux_sym_9005, h.full, two_mul])

theorem aux_sym_9200 (h : AuxNs4581 L G η) (aux_sym_5944 : AuxNs415 Z L) (s) :
    AuxNs4528.aux_sym_281 (aux_sym_138 p s) (Z.aux_sym_9018 s) η = aux_sym_1324 L G / 2 - aux_sym_2739 Z L G := by
  obtain ⟨t, u, hst, aux_sym_10045, htu⟩ := aux_lem_12694 s
  rw [(h.aux_sym_288 hst aux_sym_10045 htu).aux_sym_9200 (aux_lem_21263 aux_sym_5944 hst), h.con, aux_eq_lem_13921 Z L G hst aux_sym_10045 htu]
  ring

theorem aux_lem_15331 (h : AuxNs4581 L G η) (aux_sym_5944 : AuxNs415 Z L) :
    aux_sym_377 Z η = (p - 1) * aux_sym_1324 L G / 2 - (p + 1) * aux_sym_2739 Z L G := by
  simp only [aux_sym_6479.aux_lem_15331, h.aux_sym_9200 aux_sym_5944, sum_eq_lem_539, h.dg]
  ring
end AuxNs4581

theorem eq_of_zmod_sum_lem {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, aux_sym_10045, htu⟩ := aux_lem_12694 s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, aux_sym_10045]), Finset.sum_pair htu, Finset.sum_sub_distrib, sum_eq_lem_539] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := aux_lem_12694 (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, sum_eq_lem_539] at h h₃
  exact ⟨h₁, by linarith⟩

theorem aux_lem_20816 (hL : L.AuxNs5483) : ∃ w : aux_sym_3096 p M, AuxNs4581 L L w ∧ ((p : ℝ≥0) - 1) • w = aux_sym_5632 L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : aux_sym_3096 p M := ((p : ℝ≥0) - 1)⁻¹ • aux_sym_5632 L with hw
  have hS : L.S = (p - 1) * aux_sym_2804 (L.aux_sym_9018 OnePoint.infty) := hL
  have hfin : w.AuxNs1207 := (finset_lem_58 L).fin.smul _
  have h_step_14260 : aux_sym_2804 w ^ 2 = aux_sym_1324 L L / 2 := by
    rw [hw, aux_eq_lem_14871, aux_lem_17049, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', aux_eq_lem_3986]
  have aux_sym_8921 : aux_sym_377 L w = (p - 1) * (aux_sym_1324 L L / 2) := by
    have h₁ : aux_sym_377 L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * aux_sym_377 L (aux_sym_5632 L) := AuxNs4528.eq_of_nnreal_lem_238 _ _ _ _
    rw [h₁, aux_eq_lem_6322, hS, mul_pow, aux_eq_lem_3986, NNReal.coe_inv, hm']
    field_simp
  rw [aux_lem_15331] at aux_sym_8921
  obtain ⟨h₁, h₂⟩ := eq_of_zmod_sum_lem (x := fun s => AuxNs4528.aux_sym_281 (aux_sym_138 p s) (L.aux_sym_9018 s) w) (n := aux_sym_1324 L L / 2) (D := w.aux_sym_92)
    (fun s => by
      have := aux_le_lem_357 (aux_sym_138 p s) (L.aux_sym_9018 s) w
      rw [aux_eq_lem_3986, h_step_14260] at this
      linarith)
    (fun s t hst => aux_le_lem_10328 ((aux_sym_138 p).injective.ne hst) (L.aux_lem_15396 hst) hfin) aux_sym_8921.ge
  exact ⟨w, ⟨hfin, h_step_14260, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : AuxNs4581 L L w) (h : AuxNs3724 G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_1440 : aux_sym_1324 L G = aux_sym_1324 G G + aux_sym_1324 B G ∧ aux_sym_1324 L B = aux_sym_1324 B G + aux_sym_1324 B B ∧ aux_sym_1324 L L = aux_sym_1324 L G + aux_sym_1324 L B := by
  have hG := h.aux_sym_1324 G.aux_sym_9629 h.1.symm
  have hB := h.aux_sym_1324 h.1 B.aux_sym_9629
  have hL := h.aux_sym_1324 (h.aux_sym_258 G.aux_sym_9629 h.1.symm).symm (h.aux_sym_258 h.1 B.aux_sym_9629).symm
  exact ⟨hG, by rw [hB, aux_eq_lem_15095 G], by rw [hL, aux_eq_lem_15095 G, aux_eq_lem_15095 B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_5818 {c e} (hce : c ≠ e) : G.aux_sym_9018 c = L.aux_sym_9018 c ⊞₂ B.aux_sym_9018 e := by
  rw [h.aux_sym_9018, aux_sym_5591.aux_lem_114 (B.aux_lem_15396 hce) (aux_lem_21263 h.1 hce)]

include hw

theorem aux_eq_lem_1720 (e) : aux_sym_6129 w (AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) = -aux_sym_1324 L B / 2 := by
  have hB : AuxNs415 L B := h.aux_sym_258 h.1 B.aux_sym_9629
  obtain ⟨t, u, het, h_step_8547, htu⟩ := aux_lem_12694 e
  rw [(hw.aux_sym_288 het h_step_8547 htu).aux_eq_lem_8995 (aux_lem_21263 hB.symm het), aux_eq_lem_16243 hB h_step_8547.symm]

theorem aux_eq_lem_13053 (e) : aux_sym_2804 (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) ^ 2 = aux_sym_1324 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := aux_eq_lem_1440 h
  rw [aux_eq_lem_15214, hw.aux_sym_9005, ← aux_sym_2604, AuxNs4528.aux_eq_lem_8995, aux_eq_lem_4898 B.aux_sym_9629, aux_eq_lem_1720 hw h]
  linarith

theorem aux_lem_17695 {s e c} (aux_sym_7598 : s ≠ e) (aux_sym_9897 : s ≠ c) (aux_sym_7728 : e ≠ c) :
    Frame (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) (aux_sym_138 p s) (aux_sym_138 p e) (aux_sym_138 p c) (L.aux_sym_9018 s) (L.aux_sym_9018 e) (G.aux_sym_9018 c) := by
  obtain ⟨h₁, h₂, h₃⟩ := aux_eq_lem_1440 h
  have hB : AuxNs415 L B := h.aux_sym_258 h.1 B.aux_sym_9629
  have hfin : AuxNs4528.AuxNs1207 (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) := hw.fin.box (aux_lem_25337 _)
  have aux_sym_8921 := aux_le_lem_7620 ((aux_sym_138 p).injective.ne aux_sym_7598) ((aux_sym_138 p).injective.ne aux_sym_9897) ((aux_sym_138 p).injective.ne aux_sym_7728)
    (L.aux_sym_9018 s) (L.aux_sym_9018 e) (G.aux_sym_9018 c) (B.aux_sym_9018 e) hw.fin
  rw [hw.con, hw.con, hw.dg, aux_eq_lem_16243 hB aux_sym_7598, aux_eq_lem_4898 hB, aux_eq_lem_16243 h.1 aux_sym_7728.symm, aux_eq_lem_15095 G B] at aux_sym_8921
  have hcon := AuxNs4528.aux_le_lem_10053 w (aux_sym_138 p c) (L.aux_sym_9018 c) (B.aux_sym_9018 e)
  rw [← aux_eq_lem_5818 h aux_sym_7728.symm, hw.con, aux_sym_876, aux_eq_lem_1720 hw h] at hcon
  have htwo := aux_le_lem_10328 ((aux_sym_138 p).injective.ne aux_sym_7598) (L.aux_lem_15396 aux_sym_7598) hfin
  have hle := aux_le_lem_357 (aux_sym_138 p c) (G.aux_sym_9018 c) (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e))
  rw [aux_eq_lem_3986, aux_eq_lem_13053 hw h] at hle
  refine ⟨(aux_sym_138 p).injective.ne aux_sym_7598, (aux_sym_138 p).injective.ne aux_sym_9897, (aux_sym_138 p).injective.ne aux_sym_7728, L.aux_lem_15396 aux_sym_7598, hfin, ?_, ?_⟩
  · linarith
  · rw [aux_eq_lem_3986, aux_eq_lem_13053 hw h]
    linarith

theorem aux_le_lem_9597 (e) : aux_sym_1324 L G / 2 ≤ aux_sym_6129 w (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) := by
  obtain ⟨-, -, h₃⟩ := aux_eq_lem_1440 h
  have h₄ := aux_lem_27896 w w (AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e))
  rw [aux_sym_2604, hw.aux_sym_9005, aux_eq_lem_1720 hw h] at h₄
  linarith

theorem aux_eq_lem_2905 (s e) : w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 s) = w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e) := by
  by_cases aux_sym_7598 : s = e
  · rw [aux_sym_7598]
  obtain ⟨h₁, h₂, h₃⟩ := aux_eq_lem_1440 h
  have hB : AuxNs415 L B := h.aux_sym_258 h.1 B.aux_sym_9629
  obtain ⟨c, aux_sym_9897, aux_sym_7728⟩ := ne_of_zmod_lem_6 s e
  have h₄ := (aux_lem_17695 hw h aux_sym_7598 aux_sym_9897 aux_sym_7728).aux_eq_lem_8995 (aux_lem_21263 hB.symm aux_sym_7598)
  rw [aux_eq_lem_16243 h.1 aux_sym_9897.symm, aux_eq_lem_15095 G B] at h₄
  have h₅ := aux_lem_27896 (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) w (AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 s))
  have h₆ := aux_le_lem_9597 hw h e
  rw [aux_sym_876] at h₆
  refine (aux_eq_lem_10541 ?_).symm
  rw [aux_eq_lem_13053 hw h, aux_eq_lem_13053 hw h]
  linarith

theorem aux_lem_12485 (e) : AuxNs4581 L G (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) := by
  have hG : AuxNs415 L G := h.aux_sym_258 G.aux_sym_9629 h.1.symm
  have hfin : AuxNs4528.AuxNs1207 (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) := hw.fin.box (aux_lem_25337 _)
  have h_step_27684 : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (G.aux_sym_9018 s) (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) = aux_sym_1324 G G / 2 := fun s => by
    obtain ⟨t, u, hst, aux_sym_10045, htu⟩ := aux_lem_12694 s
    have h₁ := (aux_lem_17695 hw h htu hst.symm aux_sym_10045.symm).full
    have h₂ := aux_le_lem_357 (aux_sym_138 p s) (G.aux_sym_9018 s) (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 u))
    rw [aux_eq_lem_3986, aux_eq_lem_13053 hw h, aux_eq_lem_2905 hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (L.aux_sym_9018 s) (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) = aux_sym_1324 L G / 2 := fun s => by
    have h₁ := AuxNs4528.aux_le_lem_9326 (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) (aux_sym_138 p s) (L.aux_sym_9018 s)
    rw [aux_eq_lem_1502 (z := G.aux_sym_9018 s) (by rw [aux_eq_lem_3986, aux_eq_lem_13053 hw h, h_step_27684, two_mul]), aux_eq_lem_4898 hG] at h₁
    have h₂ := AuxNs4528.dist_le_lem_173 w (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) (aux_sym_138 p s) 0 (L.aux_sym_9018 s)
    have h₃ : dist (0 : M.F) (L.aux_sym_9018 s) ^ 2 = aux_sym_1324 L L / 2 := by rw [dist_comm]; exact aux_eq_lem_3986 L s
    rw [h₃, hw.aux_sym_9005, hw.con, AuxNs4528.aux_eq_zero_lem_1836, AuxNs4528.aux_eq_zero_lem_1836] at h₂
    rw [show aux_sym_1324 L L / 2 + aux_sym_1324 L L / 2 - 2 * (aux_sym_1324 L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [aux_le_lem_9597 hw h e]
  refine ⟨hfin, aux_eq_lem_13053 hw h e, h_step_27684, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, h_step_8547, htu⟩ := aux_lem_12694 e
    have h₁ := (aux_lem_17695 hw h het.symm htu h_step_8547).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := ne_of_zmod_lem_6 e e
    have h₁ := aux_le_lem_10328 ((aux_sym_138 p).injective.ne het) (L.aux_lem_15396 het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end aux_sym_4249.aux_sym_1256.aux_sym_6479
