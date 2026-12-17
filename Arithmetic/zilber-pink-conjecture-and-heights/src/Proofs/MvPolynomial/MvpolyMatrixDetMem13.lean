import Proofs.Matrix.MatrixFinrankPrime
import Proofs.MvPolynomial.MvpolyPolyMatrixLt6
import Proofs.Matrix.MatrixSubmoduleFinsetIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5415.AuxNs3986
open aux_sym_6671 aux_sym_6671.aux_sym_2639 aux_sym_6671.aux_sym_2639.AuxNs4391 Matrix

theorem aux_decl_279 {m n N : ℕ} (aux_sym_6281 : m ≤ n) (n0 : 0 < n) {V : Set (Fin m → ℤ)} (hV : ∀ x ∈ V, ∀ k, |x k| ≤ n) {w u : Fin m → ℤ}
    (hw : ∀ k, |w k| ≤ n) (hN : n.factorial * n ^ n < N) (h : w - (N.factorial : ℤ) • u ∈ Submodule.span ℤ V) :
    w ∈ Submodule.span ℤ V := by
  classical
  have b (M : Matrix (Fin m) (Fin m) ℤ) (h : ∀ i j, |M i j| ≤ n) : M.det.natAbs < N := by
    have a := det_le (abv := AbsoluteValue.abs) (x := (n : ℤ)) h
    rw [Fintype.card_fin, AbsoluteValue.abs_apply, nsmul_eq_mul, ← Int.natCast_natAbs] at a
    replace a : M.det.natAbs ≤ m.factorial * n ^ m := by exact_mod_cast a
    exact a.trans_lt ((Nat.mul_le_mul (Nat.factorial_le aux_sym_6281) (Nat.pow_le_pow_right n0 aux_sym_6281)).trans_lt hN)
  have up (M : Matrix (Fin m) (Fin m) ℤ) (h : ∀ i j, |M i j| ≤ n) (k) (x : Fin m → ℤ) (hx : ∀ k, |x k| ≤ n) (i j) :
      |M.updateRow k x i j| ≤ n := by
    rw [updateRow_apply]; split_ifs; exacts [hx j, h i j]
  obtain ⟨M, ⟨m1, aux_sym_1112⟩, aux_sym_4537⟩ := (measure fun M : Matrix (Fin m) (Fin m) ℤ =>
    (Finset.univ.filter fun k => M k ∉ Submodule.span ℤ V).card).wf.has_min {M | (∀ i j, |M i j| ≤ n) ∧ M.det ≠ 0}
      ⟨1, fun i j => by rw [one_apply]; split_ifs <;> simp; omega, by simp⟩
  have z (k) (hk : M k ∉ Submodule.span ℤ V) (x) (hx : x ∈ Submodule.span ℤ V) : cramer Mᵀ x k = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      by_contra c
      rw [cramer_transpose_apply] at c
      refine aux_sym_4537 _ ⟨up M m1 k x (hV x hx), c⟩ (Finset.card_lt_card ⟨fun j => ?_, fun s => ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases eq_or_ne j k with rfl | e
        · exact fun _ => hk
        · rw [updateRow_ne e]; exact id
      · have := (Finset.mem_filter.1 (s (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩))).2
        rw [updateRow_self] at this
        exact this (Submodule.subset_span hx)
    | zero => rw [map_zero]; rfl
    | add x y _ _ a b => rw [map_add, Pi.add_apply, a, b, add_zero]
    | smul a x _ b => rw [map_smul, Pi.smul_apply, b, smul_zero]
  have c (k) (hk : M k ∉ Submodule.span ℤ V) : cramer Mᵀ u k = 0 := by
    have e := z k hk _ h
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_eq_zero, smul_eq_mul] at e
    have l := (b _ (up M m1 k w hw)).trans_le N.self_le_factorial
    rw [← cramer_transpose_apply, e, Int.natAbs_mul, Int.natAbs_natCast] at l
    by_contra o
    exact l.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 o))
  have d : M.det • u ∈ Submodule.span ℤ V := by
    rw [← det_transpose, ← mulVec_cramer, mulVec_transpose, vecMul_eq_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : M k ∈ Submodule.span ℤ V
    · exact Submodule.smul_mem _ _ hk
    · rw [c k hk, zero_smul]; exact Submodule.zero_mem _
  obtain ⟨t, e⟩ : M.det ∣ (N.factorial : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 aux_sym_1112) (b M m1).le))
  rw [← sub_add_cancel w ((N.factorial : ℤ) • u)]
  refine Submodule.add_mem _ h ?_
  rw [e, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ d

theorem aux_sym_6144 : auxDef_5484 := fun n => ⟨Nat.factorial_pos _, fun m aux_sym_6281 v S i aux_sym_6589 hi => by
  classical
  have n0 : 0 < n := i.pos.trans_le aux_sym_6281
  have hN : n.factorial * n ^ n < n.factorial * (n + 1) ^ (n + 1) := Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_le_pow_left n.le_succ n).trans_lt (Nat.pow_lt_pow_right (by omega) n.lt_succ_self)) n.factorial_pos
  generalize n.factorial * (n + 1) ^ (n + 1) = N at hN ⊢
  obtain ⟨q, q0, ν, a, b⟩ := lt_of_submodule_lem_3 (Submodule.span ℤ (v '' S) ⊔
      LinearMap.range ((N.factorial : ℤ) • LinearMap.id (R := ℤ) (M := Fin m → ℤ))) (v i) fun h => by
    obtain ⟨x, hx, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 h
    exact hi (aux_decl_279 aux_sym_6281 n0 (Set.forall_mem_image.2 fun j _ => aux_sym_6589 j) (aux_sym_6589 i) hN (u := u) (by rw [← e]; simpa using hx))
  choose μ e using fun k => b _ (Submodule.mem_sup_right ⟨Pi.single k 1, rfl⟩)
  have aux_sym_1323 : (q : ℤ) ≠ 0 := by exact_mod_cast q0.ne'
  have aux_sym_1305 : (N.factorial : ℤ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have k (x) : (N.factorial : ℤ) ∣ μ ⬝ᵥ x ↔ (q : ℤ) ∣ ν ⬝ᵥ x := by
    have : (q : ℤ) • μ = (N.factorial : ℤ) • ν := funext fun k => (e k).symm.trans (by
      rw [LinearMap.smul_apply, LinearMap.id_apply, dotProduct_smul, dotProduct_single, mul_one]; rfl)
    rw [← mul_dvd_mul_iff_left aux_sym_1323, ← smul_eq_mul (q : ℤ) (μ ⬝ᵥ x), ← smul_dotProduct, this, smul_dotProduct, smul_eq_mul, mul_comm,
      mul_dvd_mul_iff_left aux_sym_1305]
  exact ⟨μ, mt (k _).1 a, fun j s => (k _).2 (b _ (Submodule.mem_sup_left (Submodule.subset_span ⟨j, s, rfl⟩)))⟩⟩

open MvPolynomial in
theorem aux_lem_12308 : auxDef_8014 := fun D a => by
  have e (a : aux_sym_3583 D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℤ) :
      eval a (aeval (fun i => ad D.L (MvPolynomial (Fin D.n) ℚ) X i.1 i.2) Q) = 0 ↔
        aeval (fun i => ad D.L ℂ (aux_sym_3836 a) i.1 i.2) Q = 0 := by
    rw [← Rat.cast_eq_zero (α := ℂ), show aux_sym_3836 a = (Rat.castHom ℂ).comp (eval a) ∘ X from funext fun i => by simp, ← aux_sym_6929.aux_sym_4990.aux_decl_282]
    exact Eq.congr_left (comp_aeval_apply _ ((Rat.castHom ℂ).comp (eval a)).toIntAlgHom Q)
  rcases k : aux_decl_579 (ad D.L ℂ (aux_sym_3836 a)) with _ | m
  · exact ⟨1, by simp, by simp, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, s, h⟩ := aux_sym_7725.mvpoly_matrix_iff_lem D.n m
  obtain ⟨Q, p⟩ := not_forall.1 fun p => (k.ge.trans ((h ℂ _).2 p)).not_gt m.lt_succ_self
  rw [Classical.not_imp] at p
  refine ⟨_, (aux_sym_7725.mvpoly_aeval_le_lem_28 (fun i => ?_) Q).trans ((s Q p.1).trans ?_), mt (e a Q).1 p.2,
    fun t n => not_le.1 fun l => n ((e t Q).2 ((h ℂ _).1 l Q p.1))⟩
  · rw [ad, Matrix.sum_apply]
    refine totalDegree_finsetSum_le fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, map_apply, ← map_intCast (C : ℚ →+* MvPolynomial (Fin D.n) ℚ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (k.ge.trans (aux_sym_7725.aux_le_lem_3046 _)))
end aux_sym_4729.AuxNs5415.AuxNs3986
