module
public import Proofs.PolynomialRings.SharpFormMvpolyPolySum
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

namespace PolynomialRingsNs1046

theorem mvpoly_poly_prop_lem_116 {σ : Type} {N L : ℕ} (hN : 2 ≤ N) (i : σ) (Q : MvPolynomial σ ℤ)
    (hd : Q.totalDegree ≤ 1) (hn : mvpolyPolySuppDef_48 Q ≤ 1) : ConvexMeasurePermNs N (size L) (MvPolynomial.X i - Q) := by
  have h1 : 1 ≤ size L := Nat.one_le_two_pow
  have h_step_hyp_20834 : mvpolyPolySuppDef_48 (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
    rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]
    rfl
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X]
    exact (max_le le_rfl hd).trans h1
  · rw [sub_eq_add_neg]
    refine (PolynomialRingsNs506.mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    rw [PolynomialRingsNs506.mvpoly_poly_supp_le_lem_90, h_step_hyp_20834]
    calc 1 + mvpolyPolySuppDef_48 Q ≤ N := by omega
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ size L := Nat.pow_le_pow_right (by omega) h1

theorem polynomial_rings_prop_lem_2006 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (n : ℤ) (hn : n.natAbs ≤ 1) : Sized2 N L T (n : K) := by
  refine ⟨MvPolynomial.X none - C n, fun h => ?_, mvpoly_poly_prop_lem_116 hN none (C n) ?_ ?_, ?_⟩
  · have := congrArg (eval fun _ => (n + 1 : ℤ)) h
    simp at this
  · rw [totalDegree_C]; exact Nat.zero_le 1
  · rw [show (C n : MvPolynomial (Option (Fin s)) ℤ) = monomial 0 n from rfl,
      PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]
    exact hn
  · simp

theorem polynomial_rings_prop_lem_338 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (i : Fin s) : Sized2 N L T (T i) := by
  classical
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some i), fun h => ?_, mvpoly_poly_prop_lem_116 hN none _ ?_ ?_, ?_⟩
  · have := congrArg (eval fun o : Option (Fin s) => if o = none then (1 : ℤ) else 0) h
    simp at this
  · rw [totalDegree_X]
  · rw [show (MvPolynomial.X (some i) : MvPolynomial (Option (Fin s)) ℤ) = monomial (Finsupp.single (some i) 1) 1
      from rfl, PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]
    rfl
  · simp

end PolynomialRingsNs1046

open PolynomialRingsNs1046 in
theorem polynomial_rings_eq_lem_5772 : PolynomialRingsNs1046 := by
  intro F _ 𝒢 X L hX
  refine ⟨⟨?_, fun a i => ?_⟩, fun i => ⟨𝒢.mem i, polynomial_rings_prop_lem_338 hX 𝒢.T i⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => Derivation.coeFnAddMonoidHom d (𝒢.T j)) hg
    simpa [map_sum, Finset.sum_apply, 𝒢.dual] using this
  · rw [𝒢.dual]
    split_ifs
    · exact ⟨𝒢.z.A.one_mem, by exact_mod_cast polynomial_rings_prop_lem_2006 hX 𝒢.T 1 le_rfl⟩
    · exact ⟨𝒢.z.A.zero_mem, by exact_mod_cast polynomial_rings_prop_lem_2006 hX 𝒢.T 0 (Nat.zero_le 1)⟩

end Arithmetic2.V.SharpForm
