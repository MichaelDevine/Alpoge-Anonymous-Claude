import Proofs.Valuation.ValuationDerivationMatrix5
import Proofs.Valuation.ValuationDerivationLocalRingIff

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426 AuxNs1900

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {S : aux_sym_348 2 K F D} {f g : F}
theorem aux_sym_6940 (a : f ∈ S.aux_sym_6643.valuationSubring) (b : g ∈ S.aux_sym_6643.valuationSubring) : aux_sym_4713 S (f + g) = aux_sym_4713 S f + aux_sym_4713 S g := aux_eq_lem_9732 a b
theorem aux_eq_lem_567 (a : f ∈ S.aux_sym_6643.valuationSubring) (b : g ∈ S.aux_sym_6643.valuationSubring) : aux_sym_4713 S (f - g) = aux_sym_4713 S f - aux_sym_4713 S g := aux_eq_lem_5745 a b
theorem aux_eq_lem_16047 (a : f ∈ S.aux_sym_6643.valuationSubring) (b : g ∈ S.aux_sym_6643.valuationSubring) : aux_sym_4713 S (f * g) = aux_sym_4713 S f * aux_sym_4713 S g := aux_eq_lem_8291 a b
theorem aux_decl_461 (a : f ∈ S.aux_sym_6643.valuationSubring) (n : ℕ) : aux_sym_4713 S (f ^ n) = aux_sym_4713 S f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, aux_eq_lem_8509]
  | succ n ih => rw [pow_succ, pow_succ, aux_eq_lem_16047 (pow_mem a n) a, ih]
theorem aux_eq_zero_lem_328 : aux_sym_4713 S 2 = 0 := aux_eq_zero_lem_1636 aux_sym_7395
theorem aux_sym_9309 : aux_sym_4713 S 0 = 0 := aux_eq_zero_lem_1636 (by simp)
theorem aux_lem_13768 : (2 : AuxNs3910 S) = 0 := by
  rw [← one_add_one_eq_two, ← aux_eq_lem_8509, ← aux_sym_6940 (one_mem _) (one_mem _), one_add_one_eq_two, aux_eq_zero_lem_328]
theorem aux_lem_23187 {w : Valuation F Γ} (a : w (f ^ 2) ≤ 1) : f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q : F → F} (ap : aux_sym_49 2 S.aux_sym_6643 δ) (fr : AuxStruct248 S.aux_sym_6643 δ q)
omit [CharZero F] in
include fr in
theorem aux_sym_2538 (a : f ∈ S.aux_sym_6643.valuationSubring) : q f ∈ S.aux_sym_6643.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem aux_sym_3418 (a : f ∈ S.aux_sym_6643.valuationSubring) (b : g ∈ S.aux_sym_6643.valuationSubring) : ∃ r ∈ S.aux_sym_6643.valuationSubring,
    δ (f + g) = δ f + δ g + 2 * r ∧ aux_sym_4713 S r ^ 2 = aux_sym_4713 S (q (f + g)) + aux_sym_4713 S (q f) + aux_sym_4713 S (q g) + aux_sym_4713 S f * aux_sym_4713 S g := by
  obtain ⟨r, hr, e⟩ := aux_lem_22624 ap (z := 1) (a.trans_eq S.aux_sym_6643.map_one.symm) (b.trans_eq S.aux_sym_6643.map_one.symm)
  have h := aux_eq_zero_lem_1636 ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le aux_sym_7395 (pow_le_one' (max_le a b) 2)))
  have := aux_sym_2538 fr a; have := aux_sym_2538 fr b; have := aux_sym_2538 fr (add_mem a b)
  rw [show (δ (f + g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509] at h
  exact ⟨r, hr, by linear_combination e, by c2 (aux_lem_13768 (S := S)), h⟩
theorem aux_sym_3805 (a : f ∈ S.aux_sym_6643.valuationSubring) (b : g ∈ S.aux_sym_6643.valuationSubring) : ∃ r ∈ S.aux_sym_6643.valuationSubring,
    δ (f * g) = f * δ g + g * δ f + 2 * r ∧
      aux_sym_4713 S r ^ 2 = aux_sym_4713 S (q (f * g)) + aux_sym_4713 S f ^ 2 * aux_sym_4713 S (q g) + aux_sym_4713 S g ^ 2 * aux_sym_4713 S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.aux_sym_6643.valuationSubring, δ (f * g) = f * δ g + g * δ f + 2 * r := by
    obtain ⟨r, hr, e⟩ := aux_lem_23233 ap f g
    exact ⟨f * g * r, by vr, by linear_combination e⟩
  have h := aux_eq_zero_lem_1636 ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le aux_sym_7395 (pow_le_one' (mul_le_one' a b) 2)))
  have := aux_sym_2538 fr a; have := aux_sym_2538 fr b; have := aux_sym_2538 fr (mul_mem a b)
  rw [show (δ (f * g) - f * δ g - g * δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509] at h
  exact ⟨r, hr, e, by c2 (aux_lem_13768 (S := S)), h⟩
theorem aux_eq_lem_8154 {s t n k : F} (a : g ∈ S.aux_sym_6643.valuationSubring) (b : t ∈ S.aux_sym_6643.valuationSubring)
    (c : k ∈ S.aux_sym_6643.valuationSubring) (hs : s * s = t) (hk : 2 * s * δ s = n + 2 * k) : ∃ r ∈ S.aux_sym_6643.valuationSubring,
    δ (g * t) = g * n + t * δ g + 2 * r ∧
      aux_sym_4713 S r ^ 2 = aux_sym_4713 S (q (g * t)) + aux_sym_4713 S t ^ 2 * aux_sym_4713 S (q g) + aux_sym_4713 S g ^ 2 * aux_sym_4713 S k ^ 2 := by
  have aux_sym_2887 : s ∈ S.aux_sym_6643.valuationSubring := aux_lem_23187 (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := aux_sym_3805 ap fr a b
  obtain ⟨r', hr', aux_sym_7858, aux_sym_755⟩ := aux_sym_3805 ap fr aux_sym_2887 aux_sym_2887
  rw [hs] at aux_sym_7858 aux_sym_755
  refine ⟨r + g * (k + r'), by vr, by linear_combination e1 + g * aux_sym_7858 + g * hk, ?_⟩
  simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509]
  c2 (aux_lem_13768 (S := S)), e2 + aux_sym_4713 S g ^ 2 * aux_sym_755
variable {u θ η s k : Fin 4 → F} (h : aux_sym_3628 E u θ η S.aux_sym_6643 1) (hz : S.aux_sym_6643 (1 ^ 7 * aux_sym_1100 E u θ) ≤ S.aux_sym_6643 8)
  (hs : ∀ i, s i * s i = θ i - θ 3 ∧ 2 * s i * δ (s i) = η i - η 3 + 2 * k i ∧ k i ∈ S.aux_sym_6643.valuationSubring)
  (hH : S.aux_sym_6643 (aux_sym_198 E δ q (aux_sym_157 u 0) (aux_sym_157 u 1)) < 1 ∧ S.aux_sym_6643 (aux_sym_198 E δ q (aux_sym_157 u 1) (aux_sym_157 u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem aux_sym_112 : (∀ i, S.aux_sym_6643 (aux_sym_157 u i) = 1) ∧ ∀ i, i ≠ 3 → S.aux_sym_6643 (aux_sym_6886 E u θ i 3) ≤ S.aux_sym_6643 2 ∧ S.aux_sym_6643 (aux_sym_2701 E u i 3) = 1 ∧
    aux_sym_4713 S (aux_sym_2701 E u i 3) = aux_sym_4713 S (θ i - θ 3) := by
  refine ⟨aux_decl_324 (by simpa using h.aux_sym_5889) h.g1 h.g2 (by simp [aux_sym_157, h.ne]), fun i hi => ?_⟩
  have a : S.aux_sym_6643 (aux_sym_6886 E u θ i 3) ≤ S.aux_sym_6643 2 := aux_decl_324 (P := fun i => S.aux_sym_6643 (aux_sym_6886 E u θ i 3) ≤ S.aux_sym_6643 2) (by simpa using h.aux_decl_421)
    h.p1 h.p2 (by simp [aux_sym_6886, aux_sym_2701]) i
  have b := aux_lem_16503 h.two (h.un i 3 hi) a
  exact ⟨a, b, (aux_iff_lem_1374 b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem aux_eq_lem_12848 {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (H : S.aux_sym_6643 (aux_sym_198 E δ q (aux_sym_157 u i) (aux_sym_157 u j)) < 1) :
    ∃ r ∈ S.aux_sym_6643.valuationSubring, aux_sym_7019 E u θ η δ i * aux_sym_2701 E u j 3 - aux_sym_7019 E u θ η δ j * aux_sym_2701 E u i 3 = 2 * r ∧
      aux_sym_4713 S r ^ 2 = aux_sym_4713 S (q (aux_sym_157 u i) * (aux_sym_157 u i)⁻¹ ^ 2) * aux_sym_4713 S (θ j - θ 3) ^ 2 +
        aux_sym_4713 S (q (aux_sym_157 u j) * (aux_sym_157 u j)⁻¹ ^ 2) * aux_sym_4713 S (θ i - θ 3) ^ 2 + aux_sym_4713 S (θ i - θ 3) * aux_sym_4713 S (θ j - θ 3) := by
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_112 h
  have a : ∀ i, q (aux_sym_157 u i) * (aux_sym_157 u i)⁻¹ ^ 2 ∈ S.aux_sym_6643.valuationSubring := fun i =>
    mul_mem (aux_sym_2538 fr (u1 i).le) (pow_mem (aux_lem_26548 (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have aux_sym_8407 : aux_sym_2701 E u i 3 ∈ S.aux_sym_6643.valuationSubring := (aux_sym_8753 i hi).2.1.le
  have aux_sym_6691 : aux_sym_2701 E u j 3 ∈ S.aux_sym_6643.valuationSubring := (aux_sym_8753 j hj).2.1.le
  rw [aux_sym_198, h.toAuxStruct54.aux_sym_3928, h.toAuxStruct54.aux_sym_3928, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (aux_sym_8753 i hi).2.2, ← (aux_sym_8753 j hj).2.2]
  generalize q (aux_sym_157 u i) * (aux_sym_157 u i)⁻¹ ^ 2 = x at *
  generalize q (aux_sym_157 u j) * (aux_sym_157 u j)⁻¹ ^ 2 = y at *
  have h_step_21965 : aux_sym_4775 E δ (aux_sym_157 u i) (aux_sym_157 u j) ∈ S.aux_sym_6643.valuationSubring := aux_lem_23187 (by
    exact (congrArg S.aux_sym_6643 (by ring)).trans_le (S.aux_sym_6643.map_sub_le H.le
      (show x * aux_sym_2701 E u j 3 ^ 2 + y * aux_sym_2701 E u i 3 ^ 2 + aux_sym_2701 E u i 3 * aux_sym_2701 E u j 3 ∈ S.aux_sym_6643.valuationSubring by vr)))
  have H' := aux_eq_zero_lem_1636 H
  simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509] at H'
  refine ⟨_, h_step_21965, ?_, by c2 (aux_lem_13768 (S := S)), H'⟩
  have := h.toAuxStruct54.aux_sym_6713 i; have := h.toAuxStruct54.aux_sym_6713 j
  simp only [aux_sym_4775, symbol, aux_sym_7019, h.toAuxStruct54.aux_sym_4126]
  generalize aux_sym_9659 E u θ η δ / aux_sym_10006 E u = ρ
  field_simp; ring
include h hz hs
theorem aux_lem_537 : ∃ r ∈ S.aux_sym_6643.valuationSubring, aux_sym_157 u 0 * AuxStruct291 E u θ η δ * (aux_sym_10006 E u)⁻¹ +
    aux_sym_2701 E u 0 3 * aux_sym_157 u 0 * aux_sym_7019 E u θ η δ 0 + aux_sym_2701 E u 1 3 * aux_sym_157 u 1 * aux_sym_7019 E u θ η δ 1 + aux_sym_2701 E u 2 3 * aux_sym_157 u 2 * aux_sym_7019 E u θ η δ 2 = 2 * r ∧
    aux_sym_4713 S r ^ 2 = aux_sym_4713 S (aux_sym_157 u 0) * aux_sym_4713 S (θ 0 - θ 3) * (aux_sym_4713 S (aux_sym_157 u 1) * aux_sym_4713 S (θ 1 - θ 3)) +
      (aux_sym_4713 S (aux_sym_157 u 0) * aux_sym_4713 S (θ 0 - θ 3) + aux_sym_4713 S (aux_sym_157 u 1) * aux_sym_4713 S (θ 1 - θ 3)) * (aux_sym_4713 S (aux_sym_157 u 2) * aux_sym_4713 S (θ 2 - θ 3)) +
      aux_sym_4713 S (θ 0 - θ 3) ^ 2 * aux_sym_4713 S (q (aux_sym_157 u 0)) + aux_sym_4713 S (θ 1 - θ 3) ^ 2 * aux_sym_4713 S (q (aux_sym_157 u 1)) +
      aux_sym_4713 S (θ 2 - θ 3) ^ 2 * aux_sym_4713 S (q (aux_sym_157 u 2)) + aux_sym_4713 S (aux_sym_157 u 0) ^ 2 * aux_sym_4713 S (k 0) ^ 2 + aux_sym_4713 S (aux_sym_157 u 1) ^ 2 * aux_sym_4713 S (k 1) ^ 2 +
      aux_sym_4713 S (aux_sym_157 u 2) ^ 2 * aux_sym_4713 S (k 2) ^ 2 := by
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_112 h
  have aux_sym_6713 : aux_sym_157 u 0 ∈ S.aux_sym_6643.valuationSubring := (u1 0).le
  have g1 : aux_sym_157 u 1 ∈ S.aux_sym_6643.valuationSubring := (u1 1).le
  have g2 : aux_sym_157 u 2 ∈ S.aux_sym_6643.valuationSubring := (u1 2).le
  have t0 : θ 0 - θ 3 ∈ S.aux_sym_6643.valuationSubring := (h.un 0 3 (by decide)).le
  have t1 : θ 1 - θ 3 ∈ S.aux_sym_6643.valuationSubring := (h.un 1 3 (by decide)).le
  have t2 : θ 2 - θ 3 ∈ S.aux_sym_6643.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨aux_sym_6612, _, a0, aux_sym_3389⟩ := aux_eq_lem_8154 ap fr aux_sym_6713 t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, aux_sym_8407⟩ := aux_eq_lem_8154 ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, aux_sym_6691⟩ := aux_eq_lem_8154 ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨aux_sym_1252, _, a3, aux_sym_5404⟩ := aux_sym_3418 ap fr (mul_mem aux_sym_6713 t0) (mul_mem g1 t1)
  obtain ⟨aux_sym_8663, _, aux_sym_6438, aux_sym_9087⟩ := aux_sym_3418 ap fr (add_mem (mul_mem aux_sym_6713 t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p : ∀ i, i ≠ 3 → S.aux_sym_6643 (aux_sym_157 u i * aux_sym_6886 E u θ i 3) ≤ S.aux_sym_6643 2 ∧ ∃ r ∈ S.aux_sym_6643.valuationSubring, δ (aux_sym_157 u i * aux_sym_6886 E u θ i 3) =
      aux_sym_157 u i * δ (aux_sym_6886 E u θ i 3) + aux_sym_6886 E u θ i 3 * δ (aux_sym_157 u i) + 4 * r := fun i hi => by
    have c : S.aux_sym_6643 (aux_sym_157 u i * aux_sym_6886 E u θ i 3) ≤ S.aux_sym_6643 2 := by rw [map_mul, u1, one_mul]; exact (aux_sym_8753 i hi).1
    obtain ⟨r, hr, e⟩ := aux_lem_23233 ap (aux_sym_157 u i) (aux_sym_6886 E u θ i 3)
    obtain ⟨r', hr', e'⟩ := aux_lem_13051 c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e + 2 * r * e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, h_step_50428⟩ := p 2 (by decide)
  have aux_sym_838 := S.aux_sym_6643.map_add_le p0 p1
  have aux_sym_2364 := S.aux_sym_6643.map_add_le aux_sym_838 p2
  have aux_sym_6909 : S.aux_sym_6643 (aux_decl_181 E u) ≤ S.aux_sym_6643 2 := by simpa using h.aux_sym_6909
  obtain ⟨aux_sym_7098, _, aux_sym_10146⟩ := aux_lem_22624 ap p0 p1
  obtain ⟨aux_sym_9858, _, aux_sym_10046⟩ := aux_lem_22624 ap aux_sym_838 p2
  obtain ⟨aux_sym_4813, _, aux_sym_4544⟩ := aux_lem_22092 ap aux_sym_2364
  obtain ⟨aux_sym_2697, _, aux_sym_6327⟩ := aux_lem_22624 ap aux_sym_6909 h.p1
  obtain ⟨aux_sym_6329, _, aux_sym_6317⟩ := aux_lem_7426 ap (S.aux_sym_6643.map_add_le aux_sym_6909 h.p1) h.p2
  rw [← h.toAuxStruct54.aux_sym_1061] at aux_sym_6317
  have h_step_37178 : -(aux_sym_157 u 0 * aux_sym_6886 E u θ 0 3 + aux_sym_157 u 1 * aux_sym_6886 E u θ 1 3 + aux_sym_157 u 2 * aux_sym_6886 E u θ 2 3) =
      aux_sym_157 u 0 * (θ 0 - θ 3) + aux_sym_157 u 1 * (θ 1 - θ 3) + aux_sym_157 u 2 * (θ 2 - θ 3) := by
    simp only [aux_sym_6886]; linear_combination -h.toAuxStruct54.aux_decl_167
  rw [← Valuation.map_neg, h_step_37178] at aux_sym_2364
  rw [h_step_37178] at aux_sym_4544
  rw [aux_eq_zero_lem_1636 ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (aux_sym_2364.trans_lt h.two) two_ne_zero))] at aux_sym_9087
  have M0 : aux_sym_10006 E u ≠ 0 := fun z => by simpa [z] using h.aux_sym_1090 hz
  refine ⟨2 * (aux_sym_4813 - aux_sym_9858 - aux_sym_7098 - s0 - s1 - s2 - aux_sym_157 u 0 * (aux_sym_2697 + aux_sym_6329)) - (aux_sym_6612 + r1 + r2 + aux_sym_1252 + aux_sym_8663), by vr, ?_, ?_⟩
  · have e : aux_sym_157 u 0 * (δ (aux_decl_181 E u) + aux_sym_4711 E u θ η δ 1 3 - aux_sym_4711 E u θ η δ 2 3) + aux_sym_157 u 1 * aux_sym_4711 E u θ η δ 1 3 +
        aux_sym_157 u 2 * aux_sym_4711 E u θ η δ 2 3 + aux_sym_2701 E u 0 3 * δ (aux_sym_157 u 0) + aux_sym_2701 E u 1 3 * δ (aux_sym_157 u 1) + aux_sym_2701 E u 2 3 * δ (aux_sym_157 u 2) =
        2 * (2 * (aux_sym_4813 - aux_sym_9858 - aux_sym_7098 - s0 - s1 - s2 - aux_sym_157 u 0 * (aux_sym_2697 + aux_sym_6329)) - (aux_sym_6612 + r1 + r2 + aux_sym_1252 + aux_sym_8663)) := by
      have o : ∀ i, aux_sym_2701 E u i 3 = aux_sym_6886 E u θ i 3 + (θ i - θ 3) := fun i => by rw [aux_sym_6886]; ring
      simp only [aux_sym_4711, o]
      linear_combination aux_sym_4544 - aux_sym_10046 - aux_sym_10146 - c0 - c1 - h_step_50428 - aux_sym_157 u 0 * (aux_sym_6327 + aux_sym_6317 + h.aux_sym_4369) - (a0 + a1 + a2 + a3 + aux_sym_6438)
    have aux_sym_10896 : ∀ i, aux_sym_157 u i * aux_sym_7019 E u θ η δ i = δ (aux_sym_157 u i) - aux_sym_9659 E u θ η δ * (aux_sym_10006 E u)⁻¹ * aux_sym_2701 E u i 3 * aux_sym_157 u i := fun i => by
      have := h.toAuxStruct54.aux_sym_6713 i
      rw [aux_sym_7019]; field_simp
    have eL : aux_sym_10006 E u * (aux_sym_157 u 0 * (δ (aux_decl_181 E u) + aux_sym_4711 E u θ η δ 1 3 - aux_sym_4711 E u θ η δ 2 3) + aux_sym_157 u 1 * aux_sym_4711 E u θ η δ 1 3 +
        aux_sym_157 u 2 * aux_sym_4711 E u θ η δ 2 3) = aux_sym_157 u 0 * AuxStruct291 E u θ η δ - aux_sym_9659 E u θ η δ *
        (aux_sym_157 u 0 * aux_sym_2701 E u 0 3 ^ 2 + aux_sym_157 u 1 * aux_sym_2701 E u 1 3 ^ 2 + aux_sym_157 u 2 * aux_sym_2701 E u 2 3 ^ 2) := by
      rw [AuxStruct291]
      generalize δ (aux_decl_181 E u) = dg
      simp only [aux_sym_9659, aux_sym_10006, aux_sym_1028, aux_decl_181, map_add, map_sub]
      linear_combination (aux_sym_2701 E u 1 3 * aux_sym_4711 E u θ η δ 2 3 - aux_sym_2701 E u 2 3 * aux_sym_4711 E u θ η δ 1 3) * h.toAuxStruct54.aux_lem_50 +
        (aux_sym_4711 E u θ η δ 1 3 * E (aux_sym_2701 E u 2 3) - aux_sym_4711 E u θ η δ 2 3 * E (aux_sym_2701 E u 1 3)) * h.toAuxStruct54.aux_decl_167
    linear_combination e + aux_sym_2701 E u 0 3 * aux_sym_10896 0 + aux_sym_2701 E u 1 3 * aux_sym_10896 1 + aux_sym_2701 E u 2 3 * aux_sym_10896 2 - (aux_sym_10006 E u)⁻¹ * eL +
      (aux_sym_157 u 0 * (δ (aux_decl_181 E u) + aux_sym_4711 E u θ η δ 1 3 - aux_sym_4711 E u θ η δ 2 3) + aux_sym_157 u 1 * aux_sym_4711 E u θ η δ 1 3 +
        aux_sym_157 u 2 * aux_sym_4711 E u θ η δ 2 3) * mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = aux_sym_9368 at *
    simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509] at aux_sym_5404 aux_sym_9087 ⊢
    c2 (aux_lem_13768 (S := S)), aux_sym_3389 + aux_sym_8407 + aux_sym_6691 + aux_sym_5404 + aux_sym_9087
omit ap fr hz hs [CharZero F] in
theorem aux_sym_215 : ∃ z, aux_sym_4713 S (θ 0 - θ 3) = aux_sym_4713 S (θ 1 - θ 3) + aux_sym_4713 S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → aux_sym_4713 S (θ i - θ 3) ≠ 0 ∧ aux_sym_4713 S (aux_sym_157 u i) = 1 + aux_sym_4713 S (θ i - θ 3) * z := by
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_112 h
  have two := aux_lem_13768 (S := S)
  have n : ∀ i, i ≠ 3 → aux_sym_4713 S (θ i - θ 3) ≠ 0 := fun i hi z => ((aux_lem_12473 (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have aux_sym_6713 : aux_sym_157 u 0 ∈ S.aux_sym_6643.valuationSubring := (u1 0).le
  have g1 : aux_sym_157 u 1 ∈ S.aux_sym_6643.valuationSubring := (u1 1).le
  have g2 : aux_sym_157 u 2 ∈ S.aux_sym_6643.valuationSubring := (u1 2).le
  have aux_sym_543 : aux_sym_2701 E u 0 3 ∈ S.aux_sym_6643.valuationSubring := (aux_sym_8753 0 (by decide)).2.1.le
  have aux_sym_9003 : aux_sym_2701 E u 1 3 ∈ S.aux_sym_6643.valuationSubring := h.aux_decl_362.le
  have aux_sym_6212 : aux_sym_2701 E u 2 3 ∈ S.aux_sym_6643.valuationSubring := h.aux_sym_8407.le
  have a0 := congrArg (aux_sym_4713 S) h.toAuxStruct54.aux_sym_6612
  have a1 := congrArg (aux_sym_4713 S) h.toAuxStruct54.aux_decl_167
  have a2 := aux_eq_lem_5745 (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.aux_sym_5344] at a2
  simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509] at a0 a1
  rw [(aux_sym_8753 0 (by decide)).2.2, (aux_sym_8753 1 (by decide)).2.2, (aux_sym_8753 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, aux_sym_4713 S (aux_sym_157 u 1) = 1 + aux_sym_4713 S (θ 1 - θ 3) * z :=
    ⟨(aux_sym_4713 S (aux_sym_157 u 1) - 1) / aux_sym_4713 S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2 : aux_sym_4713 S (aux_sym_157 u 2) = 1 + aux_sym_4713 S (θ 2 - θ 3) * z := mul_left_cancel₀ (n 1 (by decide)) (by
    c2 two, a1 + aux_sym_4713 S (aux_sym_157 u 0) * a2 + (aux_sym_4713 S (θ 1 - θ 3) + aux_sym_4713 S (θ 2 - θ 3)) * a0 + aux_sym_4713 S (θ 2 - θ 3) * hz)
  exact ⟨z, by c2 two, a2, fun i hi => ⟨n i hi, aux_decl_324 (P := fun i => i ≠ 3 → aux_sym_4713 S (aux_sym_157 u i) = 1 + aux_sym_4713 S (θ i - θ 3) * z)
    (fun _ => by c2 two, a0 + hz + e2 + z * a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem aux_sym_9348 {y : F} {z : AuxNs3910 S} (e0 : aux_sym_4713 S (θ 0 - θ 3) = aux_sym_4713 S (θ 1 - θ 3) + aux_sym_4713 S (θ 2 - θ 3))
    (aux_sym_3994 : ∀ i, i ≠ 3 → aux_sym_4713 S (θ i - θ 3) ≠ 0 ∧ aux_sym_4713 S (aux_sym_157 u i) = 1 + aux_sym_4713 S (θ i - θ 3) * z)
    (h2 : 2 * y ∈ S.aux_sym_6643.valuationSubring) (hL : AuxStruct291 E u θ η δ * y ∈ S.aux_sym_6643.valuationSubring)
    (hA : aux_sym_7019 E u θ η δ 1 * y ∈ S.aux_sym_6643.valuationSubring) :
    (aux_sym_4713 S (θ 1 - θ 3) * aux_sym_4713 S (aux_sym_157 u 0) * aux_sym_4713 S (AuxStruct291 E u θ η δ * y) * aux_sym_4713 S (aux_sym_10006 E u)⁻¹) ^ 2 =
      z ^ 2 * ((aux_sym_4713 S (θ 0 - θ 3) * aux_sym_4713 S (θ 1 - θ 3) * aux_sym_4713 S (θ 2 - θ 3)) ^ 2 *
        (aux_sym_4713 S (aux_sym_7019 E u θ η δ 1 * y) ^ 2 + aux_sym_4713 S (2 * y) ^ 2 * aux_sym_4713 S (q (aux_sym_157 u 1) * (aux_sym_157 u 1)⁻¹ ^ 2))) +
      (aux_sym_4713 S (2 * y) * aux_sym_4713 S (θ 1 - θ 3)) ^ 2 * (aux_sym_4713 S (θ 0 - θ 3) * aux_sym_4713 S (θ 1 - θ 3) * aux_sym_4713 S (θ 2 - θ 3) *
        (z + aux_sym_4713 S (θ 1 - θ 3) * z ^ 2) + (aux_sym_4713 S (k 0) * aux_sym_4713 S (aux_sym_157 u 0) + aux_sym_4713 S (k 1) * aux_sym_4713 S (aux_sym_157 u 1) +
          aux_sym_4713 S (k 2) * aux_sym_4713 S (aux_sym_157 u 2)) ^ 2) := by
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_112 h
  obtain ⟨r, _, a, b⟩ := aux_lem_537 ap fr h hz hs
  obtain ⟨r1, _, a1, aux_sym_8407⟩ := aux_eq_lem_12848 (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, aux_sym_6691⟩ := aux_eq_lem_12848 (η := η) fr h (by decide) (by decide) hH.2
  have eq : ∀ i, aux_sym_4713 S (q (aux_sym_157 u i)) = aux_sym_4713 S (aux_sym_157 u i) ^ 2 * aux_sym_4713 S (q (aux_sym_157 u i) * (aux_sym_157 u i)⁻¹ ^ 2) := fun i => by
    have := h.toAuxStruct54.aux_sym_6713 i
    rw [← aux_decl_461 (u1 i).le, ← aux_eq_lem_16047 (pow_mem (u1 i).le 2) (mul_mem (aux_sym_2538 fr (u1 i).le) (pow_mem (aux_lem_26548 (u1 i)) 2))]
    congr 1; field_simp
  have aux_sym_6713 : aux_sym_157 u 0 ∈ S.aux_sym_6643.valuationSubring := (u1 0).le
  have g1 : aux_sym_157 u 1 ∈ S.aux_sym_6643.valuationSubring := (u1 1).le
  have g2 : aux_sym_157 u 2 ∈ S.aux_sym_6643.valuationSubring := (u1 2).le
  have aux_sym_543 : aux_sym_2701 E u 0 3 ∈ S.aux_sym_6643.valuationSubring := (aux_sym_8753 0 (by decide)).2.1.le
  have aux_sym_9003 : aux_sym_2701 E u 1 3 ∈ S.aux_sym_6643.valuationSubring := h.aux_decl_362.le
  have aux_sym_6212 : aux_sym_2701 E u 2 3 ∈ S.aux_sym_6643.valuationSubring := h.aux_sym_8407.le
  have h_step_53953 := aux_lem_26548 (h.aux_sym_1090 hz)
  have c := congrArg (aux_sym_4713 S) (show aux_sym_2701 E u 1 3 * aux_sym_157 u 0 * (AuxStruct291 E u θ η δ * y) * (aux_sym_10006 E u)⁻¹ =
    2 * y * (aux_sym_2701 E u 1 3 * r - aux_sym_2701 E u 0 3 * aux_sym_157 u 0 * r1 + aux_sym_2701 E u 2 3 * aux_sym_157 u 2 * r2) - aux_sym_7019 E u θ η δ 1 * y *
      (aux_sym_2701 E u 0 3 ^ 2 * aux_sym_157 u 0 + aux_sym_2701 E u 1 3 ^ 2 * aux_sym_157 u 1 + aux_sym_2701 E u 2 3 ^ 2 * aux_sym_157 u 2) by
    linear_combination y * (aux_sym_2701 E u 1 3 * a - aux_sym_2701 E u 0 3 * aux_sym_157 u 0 * a1 + aux_sym_2701 E u 2 3 * aux_sym_157 u 2 * a2))
  generalize 2 * y = x1, AuxStruct291 E u θ η δ * y = aux_sym_9368, aux_sym_7019 E u θ η δ 1 * y = aux_sym_9616 at *
  simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509] at c
  rw [(aux_sym_8753 0 (by decide)).2.2, (aux_sym_8753 1 (by decide)).2.2, (aux_sym_8753 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(aux_sym_3994 0 (by decide)).2, (aux_sym_3994 1 (by decide)).2, (aux_sym_3994 2 (by decide)).2, e0] at *
  generalize aux_sym_4713 S (θ 1 - θ 3) = t1, aux_sym_4713 S (θ 2 - θ 3) = t2 at *
  c2 (aux_lem_13768 (S := S)), aux_sym_4713 S x1 ^ 2 * (t1 ^ 2 * b + ((t1 + t2) * (1 + (t1 + t2) * z)) ^ 2 * aux_sym_8407 + (t2 * (1 + t2 * z)) ^ 2 * aux_sym_6691)

end aux_sym_5167.AuxNs1603
