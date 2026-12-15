module

public import Proofs.MatrixLinear.CurvesDerivCoeffNatDeg

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CoreArithmeticNs2480

open Polynomial ArtinGaloisDualNs CoreArithmeticNs2262 MatrixLinearDerivNs

section MatrixLinearNs364

variable {L : Type} [Field L]

def MatrixLinearNs364 (c : L[X]) (d N : ℕ) : Prop := c = 0 ∨ c.natDegree + d ≤ N

theorem core_arithmetic_le_lem_804 (d N : ℕ) : MatrixLinearNs364 (0 : L[X]) d N := Or.inl rfl

theorem MatrixLinearNs364.mono {c : L[X]} {d d' N N' : ℕ} (h : MatrixLinearNs364 c d N) (hd : d' ≤ d) (hN : N ≤ N') : MatrixLinearNs364 c d' N' :=
  h.imp id fun h => by omega

theorem MatrixLinearNs364.add {a b : L[X]} {d N : ℕ} (ha : MatrixLinearNs364 a d N) (hb : MatrixLinearNs364 b d N) : MatrixLinearNs364 (a + b) d N := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  have := (natDegree_add_le a b).trans (max_le (Nat.le_sub_of_add_le ha) (Nat.le_sub_of_add_le hb))
  omega

theorem MatrixLinearNs364.mvpoly_poly_eq_lem_14 {a : L[X]} {d N : ℕ} (ha : MatrixLinearNs364 a d N) : MatrixLinearNs364 (-a) d N := by
  rcases ha with rfl | ha
  · simp [core_arithmetic_le_lem_804]
  · exact Or.inr (by rwa [natDegree_neg])

theorem MatrixLinearNs364.core_arithmetic_prop_lem_12 {a b : L[X]} {d N : ℕ} (ha : MatrixLinearNs364 a d N) (hb : MatrixLinearNs364 b d N) : MatrixLinearNs364 (a - b) d N := by
  rw [sub_eq_add_neg]; exact ha.add hb.mvpoly_poly_eq_lem_14

theorem MatrixLinearNs364.core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) (f : α → L[X]) {d N : ℕ} (h : ∀ i ∈ s, MatrixLinearNs364 (f i) d N) :
    MatrixLinearNs364 (∑ i ∈ s, f i) d N :=
  Finset.sum_induction _ (fun c => MatrixLinearNs364 c d N) (fun _ _ => MatrixLinearNs364.add) (core_arithmetic_le_lem_804 d N) h

theorem MatrixLinearNs364.polynomial_rings_eq_lem_82 {c : L[X]} {d N : ℕ} (Q : L[X]) (h : MatrixLinearNs364 c d N) : MatrixLinearNs364 (Q * c) d (Q.natDegree + N) := by
  rcases h with rfl | h
  · simp [core_arithmetic_le_lem_804]
  · exact Or.inr (by have := natDegree_mul_le (p := Q) (q := c); omega)

theorem MatrixLinearNs364.mul {a b : L[X]} {d₁ d₂ N₁ N₂ d : ℕ} (ha : MatrixLinearNs364 a d₁ N₁) (hb : MatrixLinearNs364 b d₂ N₂) (r : L[X])
    (hr : r = 0 ∨ r.natDegree + d ≤ d₁ + d₂) : MatrixLinearNs364 (a * b * r) d (N₁ + N₂) := by
  rcases ha with rfl | ha
  · simp [core_arithmetic_le_lem_804]
  rcases hb with rfl | hb
  · simp [core_arithmetic_le_lem_804]
  rcases hr with rfl | hr
  · simp [core_arithmetic_le_lem_804]
  right
  have h1 := natDegree_mul_le (p := a * b) (q := r)
  have h2 := natDegree_mul_le (p := a) (q := b)
  omega

theorem MatrixLinearNs364.core_arithmetic_prop_of_nat_deg_lem {c Q : L[X]} {d N : ℕ} (hQ : Q ≠ 0) (h : MatrixLinearNs364 (Q * c) d (Q.natDegree + N)) :
    MatrixLinearNs364 c d N := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact core_arithmetic_le_lem_804 d N
  rcases h with h | h
  · exact absurd h (mul_ne_zero hQ hc)
  · rw [natDegree_mul hQ hc] at h
    exact Or.inr (by omega)

end MatrixLinearNs364

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

theorem core_arithmetic_prop_lem_3352 {a b : Fin (𝓑.m + 1) → P.L[X]} {N N' : ℕ} (ha : ∀ l, MatrixLinearNs364 (a l) (𝓑.d l) N)
    (hb : ∀ l, MatrixLinearNs364 (b l) (𝓑.d l) N') (c : Fin (𝓑.m + 1)) : MatrixLinearNs364 (artinGaloisDef_750 𝓑 a b c) (𝓑.d c) (N + N') := by
  refine MatrixLinearNs364.core_arithmetic_prop_lem_8 _ _ fun l _ => MatrixLinearNs364.core_arithmetic_prop_lem_8 _ _ fun l' _ => MatrixLinearNs364.mul (ha l) (hb l') _ ?_
  by_cases h : 𝓑.table l l' c = 0
  · left; simp [h]
  · right
    rw [natDegree_map_eq_of_injective (algebraMap k P.L).injective]
    exact 𝓑.nat_deg_ne_zero_fld l l' c h

def coreArithmeticDef_860 : Subalgebra P.L Y.E where
  carrier := {f | ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, MatrixLinearNs364 (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = polynomial_rings_mem_lem_2 𝓑 Y.y c}
  mul_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', artinGaloisDef_750 𝓑 c c', fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']; exact core_arithmetic_prop_lem_3352 hc hc' l
    · rw [← matrix_linear_prop_of_matrix_det_lem_28, ← hf, ← hg, map_mul]; ring
  add_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun l => Q' * c l + Q * c' l, fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']
      exact (((hc l).polynomial_rings_eq_lem_82 Q').add (((hc' l).polynomial_rings_eq_lem_82 Q).mono le_rfl (by omega))).mono le_rfl (by omega)
    · rw [show (fun l => Q' * c l + Q * c' l) = (fun l => Q' * c l) + (fun l => Q * c' l) from rfl, combinatorics_graph_eq_lem_6112,
        matrix_linear_eq_lem_2698, matrix_linear_eq_lem_2698, ← hf, ← hg, map_mul]
      ring
  algebraMap_mem' c := ⟨1, one_ne_zero, fun l => if l = 0 then C c else 0, fun l => by
      by_cases h : l = 0
      · subst h; right; simp [𝓑.d_zero]
      · left; simp [h],
    by rw [artin_galois_eq_zero_lem_342, map_one, one_mul]⟩

theorem nat_deg_eq_lem_116 {f : Y.E} : f ∈ coreArithmeticDef_860 Y ↔ ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, MatrixLinearNs364 (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = polynomial_rings_mem_lem_2 𝓑 Y.y c := Iff.rfl

theorem core_arithmetic_mem_lem_618 (j : 𝓑.WittSubspaceNs16 ⊕ ι) {f : Y.E} (hf : f ∈ coreArithmeticDef_860 Y) : Y.pd j f ∈ coreArithmeticDef_860 Y := by
  obtain ⟨Q, hQ, c, hc, hf⟩ := hf
  refine ⟨Q * Q, mul_ne_zero hQ hQ, fun l => Q * coeffNatDegSumDef (P.pd j) (c l) - coeffNatDegSumDef (P.pd j) Q * c l,
    fun l => ?_, ?_⟩
  · rw [natDegree_mul hQ hQ]
    refine MatrixLinearNs364.core_arithmetic_prop_lem_12 (MatrixLinearNs364.polynomial_rings_eq_lem_82 Q ?_) (((hc l).polynomial_rings_eq_lem_82 _).mono le_rfl ?_)
    · rcases hc l with h | h
      · left; rw [h]; ext n; simp [coeff_nat_deg_le_lem_92]
      · right; have := coeff_nat_deg_eq_zero_lem_24 (P.pd j) (c l); omega
    · have := coeff_nat_deg_eq_zero_lem_24 (P.pd j) Q; omega
  · have e := congrArg (Y.pd j) hf
    rw [Derivation.leibniz, matrix_linear_eq_lem_5644, poly_abs_eq_lem_10, smul_eq_mul, smul_eq_mul] at e
    rw [show (fun l => Q * coeffNatDegSumDef (P.pd j) (c l) - coeffNatDegSumDef (P.pd j) Q * c l) =
      (fun l => Q * coeffNatDegSumDef (P.pd j) (c l)) - (fun l => coeffNatDegSumDef (P.pd j) Q * c l) from rfl, convex_measure_eq_lem_164,
      matrix_linear_eq_lem_2698, matrix_linear_eq_lem_2698, ← e, ← hf, map_mul]
    ring

end CoreArithmeticNs2480
end Corollaries.Curves
