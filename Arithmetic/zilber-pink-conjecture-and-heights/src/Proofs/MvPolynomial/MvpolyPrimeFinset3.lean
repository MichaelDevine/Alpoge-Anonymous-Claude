import Proofs.WittVector.WittMvpolyPrime11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_decl_148)

private theorem coeff_finsupp_of_prime_lem {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : auxDef_1121 ι Unit s → AuxNs265 p) (hx : (x aux_sym_6521).coeff 0 = 1) (b : aux_sym_87 (fun _ : auxDef_1121 ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (aux_decl_148 n hn) e).prod fun (i : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := aux_decl_148 n hn) (b := e) (pow_zero ((x aux_sym_6521).coeff 0))
    (h := fun (i : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (aux_decl_148 (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff (aux_decl_148 (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem aux_lem_1811 : primeCoeffDef := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (aux_decl_148 n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact coeff_finsupp_of_prime_lem hn x hx a _

end aux_sym_5167.aux_sym_10058.AuxNs5223
