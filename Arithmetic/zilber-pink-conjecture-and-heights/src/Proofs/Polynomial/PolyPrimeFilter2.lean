module

public import Proofs.Topology.PrimeTendstoEventuallyLt
import Proofs.Topology.TendstoNhdsFilterLe21
import Proofs.Polynomial.PolyFinsetCoeff14

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : AuxStruct18 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def poly_aux (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (polySumProdDef A t x).coeff k

private theorem coeff_sum_eq_of_poly_lem_14 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    poly_aux A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [poly_aux, polySumProdDef, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem log_le_of_poly_prod_lem (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (aux_sym_2072 (poly_aux A k t) y) ≤ F.val (aux_sym_2072 t y) + F.g y * Real.log (N + 1) := by
  have aux_sym_5417 : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.aux_sym_342 y) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.aux_sym_10984 _ y isEmptyElim, F.aux_sym_10984 t y isEmptyElim, zero_add]
    exact aux_sym_5417
  by_cases h0 : poly_aux A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.aux_sym_189 _) aux_sym_5417
  have he : poly_aux A k t =
      ∑ ρ : Fin (N + 1), (AuxNs2246.aux_sym_9907 ρ).coeff k • fun x => (polySumProdDef A t x).eval (AuxNs2246.aux_sym_118 ρ) := by
    funext x
    rw [Finset.sum_apply, poly_aux, AuxNs2246.coeff_eval_eq_of_poly_lem_18 (polySumProdDef A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.aux_lem_504 _ y (s := F.val (aux_sym_2072 t y)) (fun ρ _ => F.aux_sym_81 ((AuxNs451.smul _ _).trans
    ⟨_, fun x => AuxNs2246.eval_eq_of_poly_lem_8 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

variable (hG : F.g y ≤ G) (h_step_41509 : 0 < G)
include hG h_step_41509

private theorem AuxNs6338.poly_aux (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : AuxNs6338 F ℓ G y T r) :
    AuxNs6338 F ℓ G y (poly_aux A k T) (r + G * Real.log (N + 1)) := by
  simpa using AuxNs6338.map h_step_41509 (aux_sym_4249.AuxNs65.poly_aux A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [coeff_sum_eq_of_poly_lem_14, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm)
    (fun m s hs => by simpa using hs.of_sum_lem_10 _ (coeff_sum_eq_of_poly_lem_14 A k s))
    (fun t => (log_le_of_poly_prod_lem A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))) _)) h

theorem AuxNs6338.le_of_poly_lem_63 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : AuxNs6087 A e S T)
    (h0 : S ≠ 0) (h : AuxNs6338 F ℓ G y T r) : aux_decl_224 F ℓ G S y ≤ r := by
  set D := ∑ v, Finset.univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine le_of_log_lem_67 (C := G) (n := D) fun m _ => AuxNs6338.aux_le_lem_4604 h_step_41509 ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : aux_sym_4249.AuxNs65.poly_aux B (e * m) (aux_sym_9569 m T) = aux_sym_9569 m S := by
    funext x
    obtain ⟨q, hq, aux_sym_2439⟩ := poly_coeff_iff_lem_3.1 (hA.aux_sym_9569 m) x
    rw [aux_sym_4249.AuxNs65.poly_aux, hq, Polynomial.coeff_X_pow_mul']
    simp [aux_sym_2439]
  rw [← hS]
  refine AuxNs6338.poly_aux hG h_step_41509 B (e * m) (fun a b => ?_) (h.aux_sym_9569 h_step_41509 m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (Finset.mem_univ (a v i, b v i))).trans ?_
  simp

omit hG h_step_41509 in
theorem AuxNs6087.poly_exists_lem {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : AuxNs6087 A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, AuxNs6087 B e (aux_sym_6806 S U) (aux_sym_6806 T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, poly_coeff_iff_lem_3.2 fun x => ?_⟩
  obtain ⟨q, hq, aux_sym_2439⟩ := poly_coeff_iff_lem_3.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, aux_sym_2439]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [polySumProdDef, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [aux_sym_6806, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [aux_sym_6589]), zero_mul]

end aux_sym_4249.AuxNs65
