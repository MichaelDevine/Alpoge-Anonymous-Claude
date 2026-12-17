module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem mem_of_finset_lem_101 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : AuxStruct4 K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (auxDef_1737 p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ submoduleDef_45 p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := (aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h) a ha
  rw [aux_sym_6310.finsupp_eq_lem_164 (w := aux_sym_6278 p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : aux_sym_5845 (Finset.univ : Finset ι) = 1 := by funext l; simp [aux_sym_5845]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0

private theorem finset_lem_4 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) K n Finset.univ) 1 i (aux_sym_3790 p (fun _ : ι => n) K l) := by
  have h := mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h

theorem coeff_mem_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((aux_sym_3790 p (fun _ : ι => n) K l) ^ e * aux_sym_3790 p (fun _ : ι => n) K l').coeff i ∈
      submoduleDef_45 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((finset_lem_4 (K := K) (p := p) n l i).pow e).mul (finset_lem_4 (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert mem_of_finset_lem_101 hx using 2
  push_cast; ring

theorem coeff_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (aux_sym_3790 p (fun _ : ι => n) K l₀ - (aux_sym_3790 p (fun _ : ι => n) K l) ^ e * aux_sym_3790 p (fun _ : ι => n) K l').coeff i ∈
      submoduleDef_45 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((finset_lem_4 (K := K) (p := p) n l i).pow e).mul (finset_lem_4 (K := K) (p := p) n l' i)
  have h0 := (finset_lem_4 (K := K) (p := p) n l₀ i).mono (aux_sym_6310.aux_mono_lem_153 _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.aux_sym_191) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert mem_of_finset_lem_101 hx using 2
  push_cast; ring

theorem mem_of_prime_lem_53 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : aux_sym_87 dep} {Q : AuxStruct4 K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ submoduleDef_45 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ := by
  refine aux_sym_6919.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := aux_sym_6919.1 h _ hab
  rw [aux_lem_25787 (p := p)] at h1
  linarith [aux_le_lem_931 (p := p) hω a]

end aux_sym_5167.AuxNs191
