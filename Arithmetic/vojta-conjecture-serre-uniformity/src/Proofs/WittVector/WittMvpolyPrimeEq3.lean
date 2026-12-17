import Proofs.WittVector.WittMvpolyPrime11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6459 aux_sym_6278 submoduleDef_14)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem witt_coeff_lem_12 (k : ℕ) (τ : ι → ℝ) (x : auxDef_1121 ι Unit s → AuxNs265 p)
    (c : aux_sym_1256.aux_sym_7932 p) (l : auxDef_1121 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ aux_sym_6459 n k τ l) * x l).coeff j = c ^ (aux_sym_6459 n k τ l * p ^ j) * (x l).coeff j := by
  rw [aux_sym_6310.witt_coeff_eq_lem_31, ← pow_mul]

private theorem witt_lem_3 (k : ℕ) (τ : ι → ℝ) (x : auxDef_1121 ι Unit s → AuxNs265 p) (c : aux_sym_1256.aux_sym_7932 p)
    (a : aux_sym_87 (fun _ : auxDef_1121 ι Unit s => n)) (r : aux_sym_1256.aux_sym_7932 p) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ aux_sym_6459 n k τ l) * x l) (monomial a r) =
      c ^ aux_sym_6278 p n k τ a * ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, witt_coeff_lem_12, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (aux_sym_6459 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ aux_sym_6278 p n k τ a := by
    simp only [aux_sym_5167.E.AuxNs5223.aux_sym_6278, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem aux_lem_18621 : wittPrimeDef_14 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, aux_sym_6278 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [witt_lem_3, hsupp a ha]

end aux_sym_5167.aux_sym_10058.AuxNs5223
