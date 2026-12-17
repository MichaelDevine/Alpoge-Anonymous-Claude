module

public import Proofs.Topology.PrimeTendstoEventuallyLe
import Proofs.Topology.TendstoNhdsFilterLe4
import Proofs.Polynomial.PolyFinsetCoeff2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : AuxStruct18 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def poly_aux (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (polySumProdDef A t x).coeff k

private theorem coeff_sum_eq_of_poly_lem_14 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    poly_aux A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [poly_aux, polySumProdDef, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem log_le_of_poly_prod_lem (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (aux_sym_2072 (poly_aux A k t) y) ≤ F.val (aux_sym_2072 t y) + F.g y * Real.log (N + 1) := by
  have aux_sym_5417 : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.aux_sym_342 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.aux_sym_10984 _ y fun u => hV.elim u, F.aux_sym_10984 t y fun u => hV.elim u]
    simpa using aux_sym_5417
  by_cases h0 : poly_aux A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.aux_sym_189 _) aux_sym_5417
  have hsum : poly_aux A k t = ∑ j : Fin (N + 1), (AuxNs2246.aux_sym_9907 j).coeff k •
      aux_decl_727 (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (AuxNs2246.aux_sym_118 j)) t := funext fun x => by
    have aux_sym_8921 : (polySumProdDef A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [poly_aux, AuxNs2246.coeff_eval_eq_of_poly_lem_18 _ aux_sym_8921, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (AuxNs2246.eval_eq_of_poly_lem_8 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.aux_lem_504 _ y (s := F.val (aux_sym_2072 t y)) (fun j _ => F.aux_sym_81 ((AuxNs451.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (h_step_41509 : 0 < G)
include hG h_step_41509

private theorem AuxNs6338.poly_aux (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : AuxNs6338 F ℓ G y T r) :
    AuxNs6338 F ℓ G y (poly_aux A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map h_step_41509 (AuxNs65.poly_aux A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.of_sum_lem_10 _ (coeff_sum_eq_of_poly_lem_14 A k t)) fun t => ?_).mono h_step_41509 (by simp)
  · simp only [coeff_sum_eq_of_poly_lem_14, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (log_le_of_poly_prod_lem A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem AuxNs6338.le_of_poly_lem_63 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : AuxNs6087 A e S T) (h0 : S ≠ 0)
    (h : AuxNs6338 F ℓ G y T r) : aux_decl_224 F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine le_of_log_lem_67 (C := G) (n := D) fun n _ => AuxNs6338.aux_le_lem_4604 h_step_41509 ?_ h0
  have hn := (h.aux_sym_9569 h_step_41509 n).poly_aux hG h_step_41509 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.aux_sym_9569 n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG h_step_41509 in
theorem AuxNs6087.poly_exists_lem {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : AuxNs6087 A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, AuxNs6087 B e (aux_sym_6806 S U) (aux_sym_6806 T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, poly_coeff_iff_lem_3.2 fun x => ?_⟩
  obtain ⟨q, hq, aux_sym_2439⟩ := poly_coeff_iff_lem_3.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [aux_sym_2439, aux_sym_6806]⟩
  rw [← mul_assoc, ← hq, polySumProdDef, polySumProdDef, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, aux_sym_6589⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [aux_sym_6589]), zero_mul]
  · simp [aux_sym_6806, mul_assoc]

end aux_sym_4249.AuxNs65
