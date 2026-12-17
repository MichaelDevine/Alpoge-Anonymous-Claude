module

public import Proofs.Measure.MeasureZmodPrimeDefs14
public import Proofs.Measure.MeasureZmodPrime138

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X G L P R T T' W : AuxNs112 a} {η : aux_sym_3096 p M}

structure aux_sym_5497 (L G : AuxNs112 a) (η : aux_sym_3096 p M) : Prop where
  fin : η.AuxNs1207
  aux_sym_9005 : aux_sym_2804 η ^ 2 = aux_sym_1324 G G / 2
  fib : ∀ s, η.aux_sym_347 (aux_sym_138 p s) = G.aux_sym_9018 s
  deg : ∀ Z, AuxNs415 Z L → aux_sym_377 Z η = (p - 1) * aux_sym_1324 L G / 2 - (p + 1) * aux_sym_2739 Z L G

theorem AuxNs4581.aux_sym_4678 (h : AuxNs4581 L G η) : aux_sym_5497 L G η :=
  ⟨h.fin, h.aux_sym_9005, h.aux_sym_347, fun _ aux_sym_5944 => h.aux_lem_15331 aux_sym_5944⟩

theorem aux_sym_5497.smul (h : aux_sym_5497 L G η) (t : ℝ≥0) : aux_sym_5497 L (t • G) (t • η) where
  fin := h.fin.smul t
  aux_sym_9005 := by rw [aux_eq_lem_14871, eq_of_nnreal_lem_351, mul_pow, h.aux_sym_9005]; ring
  fib s := by rw [AuxNs4528.aux_eq_lem_6979, h.fib, eq_of_nnreal_lem_429]
  deg Z aux_sym_5944 := by
    rw [show aux_sym_6479.aux_sym_377 Z (t • η) = t * aux_sym_6479.aux_sym_377 Z η from AuxNs4528.eq_of_nnreal_lem_238 _ _ _ _, h.deg Z aux_sym_5944,
      eq_of_nnreal_lem_357, eq_of_nnreal_lem_169]
    ring

theorem aux_exists_lem_401 (hL : L.AuxNs5483) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : aux_sym_3096 p M, aux_sym_5497 L G η := by
  obtain ⟨w, hw, -⟩ := aux_lem_20816 hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    have := of_nnreal_lem_12 (aux_sym_7147 hG) (c + 1)
    simpa only [AuxNs112.eq_of_nnreal_lem_3, inv_mul_cancel₀ hc, AuxNs112.nnreal_eq_lem] using
      (hG.trans (aux_lem_6993 L (by simp : c ≤ c + 1)) this).smul (c + 1)⁻¹
  have := ((aux_lem_12485 hw hB OnePoint.infty).aux_sym_4678).smul (c + 1)
  exact ⟨_, by rwa [eq_of_nnreal_lem_4 hc] at this⟩

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM

theorem nnreal_le_lem_36 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (hPR : AuxNs415 P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * aux_sym_1324 R G / 2 ≤ aux_sym_2739 ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := aux_exists_lem_401 hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (aux_le_lem_2748 η (aux_sym_5632 Q))).2
  rw [aux_lem_17049, hP.nnreal_eq_zero_lem_10 hM, mul_zero] at hip
  have hQ : (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q := by
    rw [AuxNs112.eq_of_nnreal_lem_3, mul_div_cancel₀ _ (by positivity)]
  rw [hQ, eq_of_nnreal_lem_455]
  push_cast
  linarith [hη.deg Q (of_nnreal_lem_451 hPR _), aux_sym_2988 Q hη.fin]

omit [IsAlgClosed K] hM in
theorem dist_le_lem_144 (hR : R.AuxNs5483) (h : AuxNs415 X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * aux_sym_2739 X R R +
      2 * ((p + 1) * dist (X.aux_sym_9018 OnePoint.infty) (R.aux_sym_9018 OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, h_step_25907⟩ := aux_lem_20816 hR
  have hd : ∀ Z : AuxNs112 a, aux_sym_6479.aux_sym_377 Z (aux_sym_5632 R) = ((p : ℝ) - 1) * aux_sym_6479.aux_sym_377 Z w := fun Z => by
    rw [← h_step_25907, show aux_sym_6479.aux_sym_377 Z (((p : ℝ≥0) - 1) • w) = _ from AuxNs4528.eq_of_nnreal_lem_238 _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), aux_sym_6479.aux_sym_377]
  have h0 : aux_sym_2739 R R R = 0 := by simpa [AuxNs112.nnreal_eq_lem] using eq_of_nnreal_lem_93 R.aux_sym_9629 1 1
  have he := aux_decl_410 h
  rw [hd, hd, hw.aux_lem_15331 h, hw.aux_lem_15331 R.aux_sym_9629, h0] at he
  linear_combination he

section AuxNs5072
variable (hc : AuxNs415 T T') (hW : AuxNs3724 (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : AuxNs3724 ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem aux_lem_33028 : AuxNs415 G T ∧ AuxNs415 G T' := by
  have hp : ((p : ℝ≥0) + 1) ≠ 0 := by positivity
  exact ⟨of_nnreal_lem_259 hp (hW.symm.aux_lem_25335 hc.symm (aux_lem_4233 hW')),
    of_nnreal_lem_259 hp hW.1⟩

omit hc in
theorem aux_eq_lem_9878 {Z : AuxNs112 a} (hG : AuxNs415 G Z) (hL : AuxNs415 L Z) (hT : AuxNs415 T Z)
    (hT' : AuxNs415 T' Z) :
    (p + 1) * aux_sym_1324 G Z + aux_sym_1324 T' Z = 2 * aux_sym_1324 L Z + aux_sym_1324 T Z := by
  have h₁ := hW.aux_sym_1324 (of_nnreal_lem_451 hG _) hT'
  have h₂ := hW'.aux_sym_1324 (of_nnreal_lem_451 hL _) hT
  rw [eq_of_nnreal_lem_153] at h₁ h₂
  push_cast at h₁ h₂
  linarith

end AuxNs5072

theorem eq_of_nnreal_lem_493 (hL : L.AuxNs5483) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0}
    (hT : Le T (c • L)) (hT' : Le T' (c • L)) (hc : AuxNs415 T T') (h0 : aux_sym_1324 T T' = 0)
    (hW : AuxNs3724 (((p : ℝ≥0) + 1) • G) T' W) (hW' : AuxNs3724 ((2 : ℝ≥0) • L) T W) (s) :
    G.star 1 (aux_sym_138 p s) = T.aux_sym_9018 s ⊞₂ T'.aux_sym_9018 s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨h_step_13020, h_step_16548⟩ := aux_lem_33028 hc hW hW'
  obtain ⟨h_step_52494, h_step_43054, h_step_14104⟩ :=
    And.intro h₁.aux_sym_258 (And.intro (aux_sym_7147 hT) (aux_sym_7147 hT'))
  have h_step_37178 := aux_eq_lem_9878 hW hW' G.aux_sym_9629 h_step_52494.symm h_step_13020.symm h_step_16548.symm
  have eL := aux_eq_lem_9878 hW hW' h_step_52494 L.aux_sym_9629 h_step_43054 h_step_14104
  have eT := aux_eq_lem_9878 hW hW' h_step_13020 h_step_43054.symm T.aux_sym_9629 hc.symm
  have h_step_53801 := aux_eq_lem_9878 hW hW' h_step_16548 h_step_14104.symm hc T'.aux_sym_9629
  rw [aux_eq_lem_15095 T' G, aux_eq_lem_15095 L G, aux_eq_lem_15095 T G] at h_step_37178
  rw [aux_eq_lem_15095 T' L, aux_eq_lem_15095 T L] at eL
  rw [aux_eq_lem_15095 T' T, h0] at eT
  rw [h0] at h_step_53801
  obtain ⟨ξ, hξ⟩ := aux_exists_lem_401 hL hT
  have h_step_9706 : aux_sym_6479.aux_sym_377 G ξ = aux_sym_1324 T T / 2 := by
    rw [hξ.deg G h_step_52494, aux_eq_lem_5881, aux_eq_lem_11770 h₁ h_step_13020 h_step_43054.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [AuxNs112.eq_of_nnreal_lem_3, inv_mul_cancel₀ hp0, AuxNs112.nnreal_eq_lem] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨aux_sym_444, h_step_26704⟩ := aux_exists_lem_401 (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.nnreal_lem_42 hM (-1)) (c := c * p)
    (by rwa [AuxNs112.eq_of_nnreal_lem_3, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : aux_sym_1324 L T' = p * aux_sym_1324 ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [eq_of_nnreal_lem_153, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_mul]
  have h_step_2680 : aux_sym_6479.aux_sym_377 G aux_sym_444 = aux_sym_1324 T' T' / 2 := by
    rw [h_step_26704.deg G hL'.aux_sym_258.symm, aux_eq_lem_11770 hL' (of_nnreal_lem_451 h_step_14104.symm _) h_step_16548]
    linear_combination -h_step_53801 / 2 - iL
  have hf : aux_sym_6129 (ξ.aux_sym_347 (aux_sym_138 p s)) (aux_sym_444.aux_sym_347 (aux_sym_138 p s)) = 0 := by
    rw [hξ.fib, h_step_26704.fib, aux_eq_lem_4898 hc, h0, zero_div]
  have hS : aux_sym_2804 (aux_sym_5632 G) ^ 2 ≤ aux_sym_10411 G L ^ 2 := by
    rw [aux_lem_17049]; exact pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_7613 hM G hL) 2
  have hg := aux_lem_21209 h_step_52494
  rw [← aux_lem_31733, ← aux_lem_31733] at hg
  have hg' : aux_sym_10411 G L ^ 2 = aux_sym_1324 T T / 2 + aux_sym_1324 T' T' / 2 := by
    linear_combination hg + ((p + 1) * h_step_37178 - 2 * eL + eT - h_step_53801) / 2
  have hn := aux_eq_lem_15214 ξ aux_sym_444
  rw [hξ.aux_sym_9005, h_step_26704.aux_sym_9005] at hn
  have hD : aux_sym_6479.aux_sym_377 G ξ + aux_sym_6479.aux_sym_377 G aux_sym_444 ≤ aux_sym_6479.aux_sym_377 G (ξ ⊞₂ aux_sym_444) :=
    AuxNs4528.aux_le_lem_7187 _ _ hξ.fin h_step_26704.fin
  have hi := AuxNs4528.aux_le_lem_412 ξ aux_sym_444 (aux_sym_138 p s)
  have heq : ξ ⊞₂ aux_sym_444 = aux_sym_5632 G := (finset_lem_58 G).aux_eq_lem_154 (hξ.fin.box h_step_26704.fin) (by
    change aux_sym_2804 (aux_sym_5632 G) ^ 2 ≤ 2 * aux_sym_6479.aux_sym_377 G (ξ ⊞₂ aux_sym_444) - aux_sym_2804 (ξ ⊞₂ aux_sym_444) ^ 2
    linarith)
  have hd := aux_eq_lem_6322 G
  rw [← aux_lem_17049, ← heq] at hd
  rw [← aux_eq_lem_6962, ← heq, AuxNs4528.aux_eq_lem_11007 ξ aux_sym_444 (aux_sym_138 p s) (by linarith), hξ.fib, h_step_26704.fib]

end aux_sym_4249.aux_sym_1256.aux_sym_6479
