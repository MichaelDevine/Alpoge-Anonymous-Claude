module
public import Proofs.Derivation.DerivationMvpolyLog
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs6472

namespace AuxNs3139

theorem mvpoly_lem_89 {σ : Type} {N L : ℕ} (hN : 2 ≤ N) (i : σ) (Q : MvPolynomial σ ℤ)
    (hd : Q.totalDegree ≤ 1) (hn : mvpolyCoeffSumDef_18 Q ≤ 1) : aux_sym_270 N (size L) (MvPolynomial.X i - Q) := by
  have h1 : 1 ≤ size L := Nat.one_le_two_pow
  have h_step_18435 : mvpolyCoeffSumDef_18 (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
    rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      MvpolyFinsetNs4.aux_lem_10125]
    rfl
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X]
    exact (max_le le_rfl hd).trans h1
  · rw [sub_eq_add_neg]
    refine (MvpolyFinsetNs4.le_of_mvpoly_lem_32 _ _).trans ?_
    rw [MvpolyFinsetNs4.eq_of_mvpoly_lem_133, h_step_18435]
    calc 1 + mvpolyCoeffSumDef_18 Q ≤ N := by omega
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ size L := Nat.pow_le_pow_right (by omega) h1

theorem aux_lem_32779 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (n : ℤ) (hn : n.natAbs ≤ 1) : AuxNs302 N L T (n : K) := by
  refine ⟨MvPolynomial.X none - C n, fun h => ?_, mvpoly_lem_89 hN none (C n) ?_ ?_, ?_⟩
  · have := congrArg (eval fun _ => (n + 1 : ℤ)) h
    simp at this
  · rw [totalDegree_C]; exact Nat.zero_le 1
  · rw [show (C n : MvPolynomial (Option (Fin s)) ℤ) = monomial 0 n from rfl,
      MvpolyFinsetNs4.aux_lem_10125]
    exact hn
  · simp

theorem aux_lem_5654 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (i : Fin s) : AuxNs302 N L T (T i) := by
  classical
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some i), fun h => ?_, mvpoly_lem_89 hN none _ ?_ ?_, ?_⟩
  · have := congrArg (eval fun o : Option (Fin s) => if o = none then (1 : ℤ) else 0) h
    simp at this
  · rw [totalDegree_X]
  · rw [show (MvPolynomial.X (some i) : MvPolynomial (Option (Fin s)) ℤ) = monomial (Finsupp.single (some i) 1) 1
      from rfl, MvpolyFinsetNs4.aux_lem_10125]
    rfl
  · simp

end AuxNs3139

open AuxNs3139 in
theorem aux_sym_8563 : AuxNs3139 := by
  intro F _ 𝒢 X L hX
  refine ⟨⟨?_, fun a i => ?_⟩, fun i => ⟨𝒢.mem i, aux_lem_5654 hX 𝒢.T i⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => Derivation.coeFnAddMonoidHom d (𝒢.T j)) hg
    simpa [map_sum, Finset.sum_apply, 𝒢.dual] using this
  · rw [𝒢.dual]
    split_ifs
    · exact ⟨𝒢.z.A.one_mem, by exact_mod_cast aux_lem_32779 hX 𝒢.T 1 le_rfl⟩
    · exact ⟨𝒢.z.A.zero_mem, by exact_mod_cast aux_lem_32779 hX 𝒢.T 0 (Nat.zero_le 1)⟩

end aux_sym_5167.V.AuxNs1303
