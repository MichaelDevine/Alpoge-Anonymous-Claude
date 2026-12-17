import Proofs.Matrix.MatrixTraceFinrank

set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def AuxNs283 {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ aux_sym_5049 x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (aux_sym_5049 x) (aux_sym_5049 y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (aux_sym_5049 x)) (i, j)

omit [DecidableEq ι] in
theorem eq_of_matrix_lem_357 (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : aux_sym_5049 (aux_sym_4062 (AuxNs283 P x)) = aux_sym_4062 P *ᵥ aux_sym_5049 (aux_sym_4062 x) := by
  ext p
  simp [aux_sym_5049, aux_sym_4062, AuxNs283, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem eq_of_matrix_lem_607 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : aux_sym_3395 (AuxNs283 P x) = AuxNs283 (aux_sym_3395 P) (aux_sym_3395 x) := by
  ext i j
  simp [aux_sym_5049, aux_sym_3395, AuxNs283, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem aux_eq_lem_1749 (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : AuxNs283 (c • P) x = c • AuxNs283 P x := by
  ext i j
  exact congrFun (smul_mulVec c P (aux_sym_5049 x)) (i, j)

omit [DecidableEq ι] in
theorem aux_lem_18546 (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = aux_sym_3395 z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def aux_sym_3452 {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem sum_eq_of_matrix_lem_62 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    AuxNs283 P x i' j' = ∑ j, (aux_sym_3452 P j' j * x) i' j := by
  simp only [AuxNs283, aux_sym_3452, aux_sym_5049, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem eq_of_matrix_lem_351 {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : aux_sym_2926 J * P = P * aux_sym_2926 J) (j' j : ι) :
    J * aux_sym_3452 P j' j = aux_sym_3452 P j' j * J := by
  ext i' i
  simpa [aux_sym_2926, aux_sym_3452, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem aux_sym_755 (aux_sym_6133 : aux_sym_8961) (r1 : aux_sym_6736) (e1 : aux_sym_10280) : aux_sym_6929 := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C aux_sym_5331 hE aux_sym_2679 aux_sym_5952 env => ?_⟩
  obtain ⟨W, ⟨⟨aux_sym_3055, aux_sym_2416, -⟩, -⟩, h_step_35953⟩ := env.least
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := e1 _ _ W X ((aux_sym_6133 ι E J 0).2.1 aux_sym_5331) ((aux_sym_6133 ι E J 0).2.2.1 hE) (fun p q => by
    rw [aux_sym_2926, blockDiagonal_apply]
    split_ifs
    exacts [aux_sym_5952 _ _, abs_zero.trans_le aux_sym_2679]) aux_sym_3055 aux_sym_2416
  obtain ⟨e, Q, e0, hQ⟩ := aux_lem_18546 P
  have fix : ∀ x ∈ C, AuxNs283 P x = x := fun x hx => aux_lem_5426 (Matrix.ext fun i j =>
    congrFun ((eq_of_matrix_lem_357 P x).trans (p2 _ ((h_step_35953 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • AuxNs283 P (aux_sym_3395 z) = aux_sym_3395 (AuxNs283 Q z) := fun z => by rw [eq_of_matrix_lem_607, ← hQ, aux_eq_lem_1749]
  refine ⟨AuxNs283 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((h_step_35953 _).1 (eq_of_matrix_lem_357 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := aux_sym_838 (aux_sym_5049 (aux_sym_4062 x)) (aux_sym_5049 (aux_sym_4062 y))
    rw [← eq_of_matrix_lem_357, ← eq_of_matrix_lem_357, trace_eq_of_matrix_lem_18 aux_sym_6133, trace_eq_of_matrix_lem_18 aux_sym_6133] at this
    exact_mod_cast this
  · convert aux_sym_7726 (a, b) (i, j)
    simp [AuxNs283, aux_sym_5049, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : aux_sym_2926 J * aux_sym_4062 (aux_sym_3395 Q) = aux_sym_4062 (aux_sym_3395 Q) * aux_sym_2926 J := by
      have : aux_sym_4062 (aux_sym_3395 Q) = (e : ℝ) • aux_sym_4062 P := by
        rw [← hQ]
        ext p q
        simp [aux_sym_4062]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show aux_sym_2926 J * aux_sym_4062 P = _ from aux_sym_2364]
    have aux_sym_1323 : AuxNs283 Q 1 = (e : ℤ) • 1 := aux_lem_3805 (by rw [← int, aux_sym_7850, aux_sym_1308, fix 1 C.one_mem, Int.cast_natCast])
    have aux_sym_3308 : ∀ i j, (e : ℤ) * N ∣ (AuxNs283 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * aux_sym_3452 Q j l) i l := by
        rw [show (e : ℤ) • u = u * AuxNs283 Q 1 by rw [aux_sym_1323, Matrix.mul_smul, mul_one], mul_apply]
        simp only [sum_eq_of_matrix_lem_62, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, sum_eq_of_matrix_lem_62, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (aux_sym_3452 Q j l) (eq_of_matrix_lem_351 c1 j l) i l)
    choose m hm using aux_sym_3308
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← aux_sym_7850]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end aux_sym_2859
