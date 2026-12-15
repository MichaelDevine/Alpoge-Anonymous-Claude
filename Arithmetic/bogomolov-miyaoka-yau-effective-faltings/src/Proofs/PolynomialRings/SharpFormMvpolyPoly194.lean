module
public import Proofs.PolynomialRings.SharpFormMvpolyPolySum
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)

private def mvpolyPolyDef_194 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)

private def mvpolyPolyMvpolyDef_242 {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (mvpolyPolyDef_194 N m) (P.coeff m)

private theorem polynomial_rings_eq_lem_4504 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    mvpolyPolyDef_194 N m none = N - m none := by
  classical
  simp [mvpolyPolyDef_194, Finsupp.update_apply]

private theorem polynomial_rings_eq_lem_3968 {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : mvpolyPolyDef_194 N m = mvpolyPolyDef_194 N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [polynomial_rings_eq_lem_4504] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [mvpolyPolyDef_194, Finsupp.update_apply] using this

private theorem polynomial_rings_le_lem_670 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((mvpolyPolyDef_194 N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [polynomial_rings_eq_lem_4504]
  simp only [mvpolyPolyDef_194, Finsupp.some_update_none]
  omega

private theorem polynomial_rings_eq_lem_2072 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((mvpolyPolyDef_194 N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [polynomial_rings_eq_lem_4504]
  simp only [mvpolyPolyDef_194, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1188 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (mvpolyPolyMvpolyDef_242 N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [mvpolyPolyMvpolyDef_242, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    polynomial_rings_eq_lem_2072 f hf y m ((Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.tot_deg_le_of_mvpoly_poly_lem_256 P hm none).trans hP)]

private theorem coeff_eq_of_mvpoly_poly_lem_376 {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (mvpolyPolyMvpolyDef_242 N P).coeff (mvpolyPolyDef_194 N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.tot_deg_le_of_mvpoly_poly_lem_256 P hm' none).trans hP
  rw [mvpolyPolyMvpolyDef_242, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' coeff_ne_zero_of_val_lem
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_3968 (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_84 {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : mvpolyPolyMvpolyDef_242 N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := coeff_eq_of_mvpoly_poly_lem_376 P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)

private theorem matrix_linear_le_lem_1226 (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := polynomial_rings_le_lem_734 L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_174 {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : ConvexMeasurePermNs X (size L) P) : ConvexMeasurePermNs X (size (L + 1)) (mvpolyPolyMvpolyDef_242 (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((polynomial_rings_le_lem_670 _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := matrix_linear_le_lem_1226 L
    omega
  · refine (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    simp only [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]
    exact hP.2.trans (Nat.pow_le_pow_right hX (polynomial_rings_le_lem_1326 (Nat.le_succ L)))

theorem polynomial_rings_eq_lem_6796 : PolynomialRingsStruct362 := by
  intro F _ 𝒢 X L f hX hf zmodDef_48
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      core_arithmetic_le_lem_6308 hX le_rfl (Nat.one_le_iff_ne_zero.mpr (mvpoly_poly_le_lem_124 _).ne') (mvpoly_poly_prop_lem_50 hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (zmodDef_48 h0), mvpolyPolyMvpolyDef_242 (size L) P, polynomial_rings_ne_zero_of_mvpoly_poly_lem_84 hPs.1 hP0,
      polynomial_rings_prop_of_mvpoly_poly_lem_174 hX hPs, ?_⟩
    have := polynomial_rings_eq_of_mvpoly_poly_lem_1188 f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)

end Arithmetic2.V.SharpForm
