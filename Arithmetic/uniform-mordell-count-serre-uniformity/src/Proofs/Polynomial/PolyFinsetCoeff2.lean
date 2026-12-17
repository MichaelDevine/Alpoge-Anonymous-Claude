module

public import Proofs.Topology.SubringFilterLog
public import Proofs.Polynomial.PolyFilterLog3

@[expose] public section

open Finset Polynomial

namespace aux_sym_4249.AuxNs2246

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

noncomputable def polySumProdDef_2 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def aux_sym_377 (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem poly_le_lem_136 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (polySumProdDef_2 A T x).natDegree ≤ aux_sym_377 A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun v _ => ?_)
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem eval_eq_of_poly_lem_8 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (polySumProdDef_2 A T x).eval t = aux_decl_727 (fun v a b => (A v a b).eval t) T x := by
  simp only [polySumProdDef_2, aux_decl_727, eval_finsetSum, eval_mul, eval_prod, eval_C]

theorem coeff_prod_eq_of_poly_lem_2 {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose r hr using fun i => X_pow_dvd_iff.2 (hp i)
  have h0 : ∀ i, (p i).coeff e = (r i).coeff 0 := fun i => by
    rw [hr i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp only [h0]
  simp only [hr, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_prod]

omit [∀ v, Fintype (X v)] in
theorem aux_eq_lem_8137 (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    aux_decl_727 (fun v a b => (if v = o then c else 1) * B v a b) T x = c * aux_decl_727 B T x := by
  simp only [aux_decl_727, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]

theorem coeff_eval_eq_of_poly_lem_17 {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : IsTensorDegenerationAt A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    aux_sym_9569 n S x = ∑ j : Fin (aux_sym_377 A * n + 1), (aux_sym_9907 j).coeff (e * n) *
      aux_decl_727 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (aux_sym_118 j)) (aux_sym_9569 n T) x := by
  have aux_sym_8976 : ∀ i : Fin n, ∀ d < e, (polySumProdDef_2 A T fun v => x v i).coeff d = 0 := fun i d hd =>
    (h _ d hd.le).trans (ite_eq_right hd.ne)
  have htop : ∀ i : Fin n, (polySumProdDef_2 A T fun v => x v i).coeff e = S fun v => x v i := fun i =>
    (h _ e le_rfl).trans (ite_eq_left rfl)
  have aux_sym_8921 : (∏ i : Fin n, polySumProdDef_2 A T fun v => x v i).natDegree < aux_sym_377 A * n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ => poly_le_lem_136 A T _).trans ?_
    simp [mul_comm]
  have hcoeff := coeff_eval_eq_of_poly_lem_18 _ aux_sym_8921 (e * n)
  rw [coeff_prod_eq_of_poly_lem_2 _ aux_sym_8976] at hcoeff
  simp only [htop, eval_prod, eval_eq_of_poly_lem_8] at hcoeff
  refine hcoeff.trans (sum_congr rfl fun j _ => ?_)
  rw [aux_eq_lem_10077, ← prod_eq_lem_158 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (aux_sym_118 j))]
  rfl

end aux_sym_4249.AuxNs2246
