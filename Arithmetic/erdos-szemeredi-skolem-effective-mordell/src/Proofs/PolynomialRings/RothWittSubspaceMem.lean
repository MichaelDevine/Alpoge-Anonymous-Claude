module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem witt_subspace_mem_lem_562 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : CoreArithmeticNs16 K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (wittSubspaceDef_172 p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := (WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h) a ha
  rw [WittJetPolynomials.supp_sum_mem_lem_52 (w := IsWittSubspaceLePred124 p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := by funext l; simp [wittSubspaceDef_564]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0

private theorem witt_subspace_prop_lem_24 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) K n Finset.univ) 1 i (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) := by
  have h := witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h

theorem coeff_mem_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l) ^ e * threeSiteGhzOrWittVar p (fun _ : ι => n) K l').coeff i ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((witt_subspace_prop_lem_24 (K := K) (p := p) n l i).pow e).mul (witt_subspace_prop_lem_24 (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert witt_subspace_mem_lem_562 hx using 2
  push_cast; ring

theorem coeff_mem_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (threeSiteGhzOrWittVar p (fun _ : ι => n) K l₀ - (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) ^ e * threeSiteGhzOrWittVar p (fun _ : ι => n) K l').coeff i ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((witt_subspace_prop_lem_24 (K := K) (p := p) n l i).pow e).mul (witt_subspace_prop_lem_24 (K := K) (p := p) n l' i)
  have h0 := (witt_subspace_prop_lem_24 (K := K) (p := p) n l₀ i).mono (WittJetPolynomials.mono_mem_lem_14 _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.mvpoly_poly_eq_lem_14) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert witt_subspace_mem_lem_562 hx using 2
  push_cast; ring

theorem polynomial_rings_mem_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : CombinatoricsGraphNs4 dep} {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  refine supp_iff_lem_50.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := supp_iff_lem_50.1 h _ hab
  rw [witt_subspace_le_lem_1044 (p := p)] at h1
  linarith [witt_subspace_le_lem_98 (p := p) hω a]

end Arithmetic2.Roth
