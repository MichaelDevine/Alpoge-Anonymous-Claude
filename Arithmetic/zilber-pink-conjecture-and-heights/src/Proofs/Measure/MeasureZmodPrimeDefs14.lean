module

public import Proofs.Measure.MeasureZmodPrimeEq33

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {G B L Z : AuxNs112 a} {w η : aux_sym_3096 p M}
structure AuxNs4581 (L G : AuxNs112 a) (η : aux_sym_3096 p M) : Prop where
  fin : η.AuxNs1207
  aux_sym_9005 : aux_sym_2804 η ^ 2 = aux_sym_1324 G G / 2
  full : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (G.aux_sym_9018 s) η = aux_sym_1324 G G / 2
  con : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (L.aux_sym_9018 s) η = aux_sym_1324 L G / 2
  dg : η.aux_sym_92 = aux_sym_1324 L G
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem ne_of_zmod_lem_15 {s t : OnePoint (ZMod p)} (h : s ≠ t) : aux_sym_138 (K := K) p s ≠ aux_sym_138 p t :=
  (aux_sym_138 p).injective.ne h
namespace AuxNs4581
theorem aux_sym_288 (h : AuxNs4581 L G η) {s t u} (hst : s ≠ t) (aux_sym_10045 : s ≠ u) (htu : t ≠ u) :
    Frame η (aux_sym_138 p s) (aux_sym_138 p t) (aux_sym_138 p u) (L.aux_sym_9018 s) (L.aux_sym_9018 t) (G.aux_sym_9018 u) :=
  ⟨ne_of_zmod_lem_15 hst, ne_of_zmod_lem_15 aux_sym_10045, ne_of_zmod_lem_15 htu, L.aux_lem_15396 hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [aux_eq_lem_3986 G u, h.aux_sym_9005, h.full u]⟩
theorem aux_sym_347 (h : AuxNs4581 L G η) (s) : η.aux_sym_347 (aux_sym_138 p s) = G.aux_sym_9018 s :=
  aux_eq_lem_1502 (by linarith [aux_eq_lem_3986 G s, h.aux_sym_9005, h.full s])
theorem aux_sym_9200 (h : AuxNs4581 L G η) (aux_sym_5944 : AuxNs415 Z L) (s) :
    AuxNs4528.aux_sym_281 (aux_sym_138 p s) (Z.aux_sym_9018 s) η = aux_sym_1324 L G / 2 - aux_sym_2739 Z L G := by
  obtain ⟨t, u, hst, aux_sym_10045, htu⟩ := aux_lem_12694 s
  rw [(h.aux_sym_288 hst aux_sym_10045 htu).aux_sym_9200 (aux_lem_21263 aux_sym_5944 hst), h.con, aux_eq_lem_13921 Z L G hst aux_sym_10045 htu]
  ring
theorem aux_lem_15331 (h : AuxNs4581 L G η) (aux_sym_5944 : AuxNs415 Z L) :
    aux_sym_377 Z η = (p - 1) * aux_sym_1324 L G / 2 - (p + 1) * aux_sym_2739 Z L G := by
  rw [aux_sym_6479.aux_lem_15331, Finset.sum_congr rfl fun s _ => h.aux_sym_9200 aux_sym_5944 s, sum_eq_lem_539, h.dg]
  ring
end AuxNs4581
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem eq_of_zmod_sum_lem {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have aux_sym_3246 : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, aux_sym_1417, hst⟩ := aux_lem_12694 r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, aux_sym_1417]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, card_eq_lem_126, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := aux_lem_12694 (OnePoint.infty : OnePoint (ZMod p))
  rw [Finset.sum_congr rfl fun s _ => aux_sym_3246 s, sum_eq_lem_539] at h
  exact ⟨aux_sym_3246, by linarith [hD s t hst, aux_sym_3246 s, aux_sym_3246 t]⟩
theorem aux_lem_20816 (hL : L.AuxNs5483) :
    ∃ w : aux_sym_3096 p M, AuxNs4581 L L w ∧ ((p : ℝ≥0) - 1) • w = aux_sym_5632 L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le), NNReal.coe_natCast,
      NNReal.coe_one]
  have hc0 : (p : ℝ≥0) - 1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    exact ne_of_gt (by linarith [aux_le_lem_5593 (p := p)])
  set w := ((p : ℝ≥0) - 1)⁻¹ • aux_sym_5632 L
  have hU := (aux_iff_lem_1399 L).1 hL
  have hfin : w.AuxNs1207 := (finset_lem_58 L).fin.smul _
  have h_step_36821 : aux_sym_2804 w ^ 2 = aux_sym_1324 L L / 2 := by
    rw [aux_eq_lem_14871, aux_lem_17049, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [aux_le_lem_5593 (p := p)]), one_mul, aux_eq_lem_3986]
  have hd : w.aux_sym_92 = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * (aux_sym_5632 L).aux_sym_92 := by
    simp only [w, AuxNs4528.aux_sym_92, AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have aux_sym_8921 := aux_eq_lem_6322 L
  rw [aux_lem_15331, hU, mul_pow, aux_eq_lem_3986] at aux_sym_8921
  have hx : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (L.aux_sym_9018 s) w ≤ aux_sym_1324 L L / 2 := fun s => by
    linarith [aux_le_lem_357 (aux_sym_138 p s) (L.aux_sym_9018 s) w, aux_eq_lem_3986 L s]
  obtain ⟨aux_sym_3246, hD⟩ := eq_of_zmod_sum_lem hx
    (fun s t hst => aux_le_lem_10328 (ne_of_zmod_lem_15 hst) (L.aux_lem_15396 hst) hfin) (by
    simp only [w, AuxNs4528.eq_of_nnreal_lem_86, ← Finset.mul_sum, hd, ← mul_sub, aux_sym_8921, NNReal.coe_inv, hc]
    field_simp
    rfl)
  refine ⟨w, ⟨hfin, h_step_36821, aux_sym_3246, aux_sym_3246, by rw [hD]; ring⟩, ?_⟩
  rw [_root_.smul_smul, mul_inv_cancel₀ hc0, _root_.one_smul]
section
variable (hw : AuxNs4581 L L w) (h : AuxNs3724 G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_1440 :
    aux_sym_1324 L G = aux_sym_1324 G G + aux_sym_1324 B G ∧ aux_sym_1324 L B = aux_sym_1324 B G + aux_sym_1324 B B ∧ aux_sym_1324 L L = aux_sym_1324 L G + aux_sym_1324 L B := by
  have h_step_52494 : AuxNs415 G L := Le.aux_sym_258 ⟨B, h⟩
  have h_step_27164 : AuxNs415 B L := Le.aux_sym_258 ⟨G, h.symm⟩
  refine ⟨h.aux_sym_1324 G.aux_sym_9629 h.1.symm, ?_, ?_⟩
  · rw [h.aux_sym_1324 h.1 B.aux_sym_9629, aux_eq_lem_15095 G B]
  · rw [h.aux_sym_1324 h_step_52494 h_step_27164, aux_eq_lem_15095 G L, aux_eq_lem_15095 B L]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_5818 {c e} (hce : c ≠ e) : G.aux_sym_9018 c = L.aux_sym_9018 c ⊞₂ B.aux_sym_9018 e := by
  obtain ⟨h₁, h₂, h₃⟩ := aux_eq_lem_1440 h
  have hsq : aux_sym_2804 (L.aux_sym_9018 c ⊞₂ B.aux_sym_9018 e) ^ 2 = aux_sym_1324 G G / 2 := by
    rw [aux_eq_lem_15214, aux_eq_lem_3986, aux_eq_lem_3986, aux_eq_lem_16243 (Le.aux_sym_258 ⟨G, h.symm⟩).symm hce]
    linarith
  refine aux_eq_lem_16131 (le_of_eq ((sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1
    (by rw [hsq, aux_eq_lem_3986]))) ?_
  rw [hsq, aux_eq_lem_4898 (Le.aux_sym_258 ⟨B, h⟩), aux_eq_lem_16243 h.1 hce, aux_eq_lem_15095 G L, aux_eq_lem_15095 G B]
  linarith
include hw
theorem aux_eq_lem_1720 (e) : aux_sym_6129 w (AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) = -aux_sym_1324 L B / 2 := by
  obtain ⟨t, u, het, h_step_8547, htu⟩ := aux_lem_12694 e
  rw [(hw.aux_sym_288 het h_step_8547 htu).aux_eq_lem_8995 (aux_lem_21263 (Le.aux_sym_258 ⟨G, h.symm⟩) het),
    aux_eq_lem_16243 (Le.aux_sym_258 ⟨G, h.symm⟩).symm h_step_8547.symm]
theorem aux_eq_lem_13053 (e) : aux_sym_2804 (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) ^ 2 = aux_sym_1324 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := aux_eq_lem_1440 h
  rw [aux_eq_lem_15214, ← aux_sym_2604 (AuxNs4528.aux_sym_2745 _ _), AuxNs4528.aux_eq_lem_8995, aux_sym_2604, aux_eq_lem_1720 hw h, hw.aux_sym_9005,
    aux_eq_lem_3986]
  linarith
theorem aux_lem_17695 {s e c} (aux_sym_7598 : s ≠ e) (aux_sym_9897 : s ≠ c) (aux_sym_7728 : e ≠ c) :
    Frame (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) (aux_sym_138 p s) (aux_sym_138 p e) (aux_sym_138 p c) (L.aux_sym_9018 s) (L.aux_sym_9018 e)
      (G.aux_sym_9018 c) := by
  obtain ⟨h₁, h₂, h₃⟩ := aux_eq_lem_1440 h
  have h_step_27821 := (Le.aux_sym_258 ⟨G, h.symm⟩).symm
  have h_step_16681 := aux_eq_lem_15095 G B
  have hfin := hw.fin.box (aux_lem_25337 (B.aux_sym_9018 e))
  have key := aux_le_lem_7620 (ne_of_zmod_lem_15 aux_sym_7598) (ne_of_zmod_lem_15 aux_sym_9897) (ne_of_zmod_lem_15 aux_sym_7728) (L.aux_sym_9018 s) (L.aux_sym_9018 e) (G.aux_sym_9018 c)
    (B.aux_sym_9018 e) hw.fin
  have hc := AuxNs4528.aux_le_lem_10053 w (aux_sym_138 p c) (L.aux_sym_9018 c) (B.aux_sym_9018 e)
  rw [← aux_eq_lem_5818 h aux_sym_7728.symm, hw.con, aux_sym_876, aux_eq_lem_1720 hw h] at hc
  rw [hw.con, hw.con, hw.dg, aux_eq_lem_16243 h_step_27821 aux_sym_7598, aux_eq_lem_4898 h_step_27821, aux_eq_lem_16243 h.1 aux_sym_7728.symm] at key
  have two := aux_le_lem_10328 (ne_of_zmod_lem_15 aux_sym_7598) (L.aux_lem_15396 aux_sym_7598) hfin
  have up := aux_le_lem_357 (aux_sym_138 p c) (G.aux_sym_9018 c) (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e))
  rw [aux_eq_lem_3986, aux_eq_lem_13053 hw h] at up
  refine ⟨ne_of_zmod_lem_15 aux_sym_7598, ne_of_zmod_lem_15 aux_sym_9897, ne_of_zmod_lem_15 aux_sym_7728, L.aux_lem_15396 aux_sym_7598, hfin, by linarith, ?_⟩
  rw [aux_eq_lem_3986, aux_eq_lem_13053 hw h]
  linarith
theorem aux_le_lem_9597 (e) : aux_sym_1324 L G / 2 ≤ aux_sym_6129 w (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := aux_eq_lem_1440 h
  linarith [aux_lem_27896 w w (AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)), aux_sym_2604 w, hw.aux_sym_9005, aux_eq_lem_1720 hw h e]
theorem aux_eq_lem_2905 (s e) : w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 s) = w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e) := by
  rcases eq_or_ne s e with rfl | aux_sym_7598
  · rfl
  obtain ⟨c, aux_sym_9897, aux_sym_7728⟩ := ne_of_zmod_lem_6 s e
  have hcst := (aux_lem_17695 hw h aux_sym_7598 aux_sym_9897 aux_sym_7728).aux_eq_lem_8995 (aux_lem_21263 (Le.aux_sym_258 ⟨G, h.symm⟩) aux_sym_7598)
  rw [aux_eq_lem_16243 h.1 aux_sym_9897.symm] at hcst
  have := aux_lem_27896 (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) w (AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 s))
  refine aux_eq_lem_10541 ?_
  rw [aux_eq_lem_13053 hw h, aux_eq_lem_13053 hw h, aux_sym_876]
  linarith [aux_le_lem_9597 hw h e, aux_sym_876 w (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)), (aux_eq_lem_1440 h).1,
    aux_eq_lem_15095 G B]
theorem aux_lem_12485 (e) : AuxNs4581 L G (w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)) := by
  set ξ := w ⊞₂ AuxNs4528.aux_sym_2745 _ (B.aux_sym_9018 e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (aux_sym_138 p s) (aux_sym_138 p t) (aux_sym_138 p u) (L.aux_sym_9018 s) (L.aux_sym_9018 t) (G.aux_sym_9018 u) :=
    fun hst aux_sym_10045 htu => by have := aux_lem_17695 hw h hst aux_sym_10045 htu; rwa [aux_eq_lem_2905 hw h _ e] at this
  have full : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (G.aux_sym_9018 s) ξ = aux_sym_1324 G G / 2 := fun s => by
    obtain ⟨t, u, hst, aux_sym_10045, htu⟩ := aux_lem_12694 s
    have := (fr htu hst.symm aux_sym_10045.symm).full
    have up := aux_le_lem_357 (aux_sym_138 p s) (G.aux_sym_9018 s) ξ
    rw [aux_eq_lem_3986, aux_eq_lem_13053 hw h] at this up
    linarith
  have con : ∀ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (L.aux_sym_9018 s) ξ = aux_sym_1324 L G / 2 := fun s => by
    obtain ⟨t, u, hst, aux_sym_10045, htu⟩ := aux_lem_12694 s
    have := (fr hst aux_sym_10045 htu).aux_sym_9200 (aux_lem_21263 (Le.aux_sym_258 ⟨B, h⟩) hst)
    rw [full, ← neg_neg (aux_sym_6129 _ _), ← aux_eq_lem_13921 G L G hst aux_sym_10045 htu, aux_eq_lem_5881, aux_eq_lem_13723 h h.1.symm] at this
    linarith [(aux_eq_lem_1440 h).1]
  obtain ⟨t, u, hst, aux_sym_10045, htu⟩ := aux_lem_12694 (OnePoint.infty : OnePoint (ZMod p))
  have := (fr hst aux_sym_10045 htu).dg
  have two := aux_le_lem_10328 (ne_of_zmod_lem_15 hst) (L.aux_lem_15396 hst) (fr hst aux_sym_10045 htu).fin
  exact ⟨(fr hst aux_sym_10045 htu).fin, aux_eq_lem_13053 hw h e, full, con, by linarith [con OnePoint.infty, con t]⟩
end
end aux_sym_4249.aux_sym_1256.aux_sym_6479
