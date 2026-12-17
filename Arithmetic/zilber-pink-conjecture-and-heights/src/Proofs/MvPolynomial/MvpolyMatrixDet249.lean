import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K.aux_sym_6424
open Matrix MvPolynomial AuxNs924

variable {N : ℕ} {a ι : Type} [Fintype ι] {V : ValuationSubring ℂ}
theorem det_lem_22 [DecidableEq ι] (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {M : Matrix ι ι ℂ} (h : ∀ i j, aux_sym_1701 N (M i j)) : aux_sym_1701 (aux_sym_9569^[12] N) M.det := by
  rw [det_apply', Function.iterate_add_apply aux_sym_9569 4 8]
  refine sum_mem_of_card_lem_2 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (c.trans (Nat.le_add_right N 2))).trans ((Nat.factorial_le_pow _).trans (aux_lem_25700 (by norm_num : 1 ≤ 8) N))
  · have := t.trans (aux_sym_2349 4 N)
    rw [Function.iterate_add_apply aux_sym_9569 4 4]
    exact aux_lem_24486 (aux_lem_17504 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; omega) (by omega)) (prod_lem_103 c fun i _ => h _ i) this
theorem small (aux_sym_1298 : ringHomComplexNormDef) (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {T : Matrix a ι ℂ} (h : ∀ i j, aux_sym_1701 N (T i j))
    (hV : ∀ z, aux_sym_1701 (aux_sym_9569^[20] N) z → z ∈ V) (v : ι → ℂ) (l : ∀ i, V.valuation ((T *ᵥ v) i) < 1) :
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1 := by
  obtain ⟨κ, _, _, f, k, e⟩ := aux_decl_156 T
  have s : ∀ i j, aux_sym_1701 N ((T.submatrix f id)ᴴ i j) := fun i j => (aux_sym_1298 N _ (h (f j) i)).2.2.2.1 starRingAut
  have g : ∀ i j, aux_sym_1701 (aux_sym_9569^[8] N) ((T.submatrix f id * (T.submatrix f id)ᴴ) i j) := fun i j => by
    rw [Function.iterate_add_apply aux_sym_9569 4 4]
    exact sum_mem_of_card_lem_2 (c.trans (aux_sym_2349 4 N)) fun x _ => aux_lem_24486 (h (f i) x) (s x j) t
  refine ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) e), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine lt_of_matrix_lem_14 (fun i j => hV _ (aux_sym_8505 (s i j) (aux_sym_2349 20 N))) (lt_of_matrix_lem_14 (fun i j => ?_) fun i => l (f i))
  generalize T.submatrix f id * (T.submatrix f id)ᴴ = G at g
  have t' := t.trans (aux_sym_2349 8 N)
  have d := fun {M : Matrix κ κ ℂ} => det_lem_22 t' (k.trans (c.trans (aux_sym_2349 8 N))) (M := M)
  rw [Function.iterate_add_apply aux_sym_9569 12 8] at hV
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine mul_mem (hV _ (aux_lem_4805 (d g))) (hV _ (d fun x y => ?_))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using aux_lem_17504 (K := ℂ) (c := 1) (by rw [abs_one]; omega) (one_le_two.trans t'), aux_sym_738 (one_le_two.trans t'), g x y]
theorem flat (he : mvpolyMatrixSubmoduleDef_3) (aux_sym_1298 : ringHomComplexNormDef) : complexDef_177 := fun σ μ ν _ _ R M g c c' h p pp l V aux_sym_6589 => by
  have g' : 65536 ≤ R := g
  have d1 : R + 1 < A 1 (R + 1) := lt_ack_right 6 _
  have d2 : aux_sym_9569^[20] (aux_sym_9569 (A 1 (R + 1))) ≤ A 3 R := (aux_le_lem_5047 (k := 21) (R := A 1 (R + 1)) (le_trans (by omega) d1.le)).trans
    (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R)))
  have hV : ∀ z, aux_sym_1701 (aux_sym_9569^[20] (aux_sym_9569 (A 1 (R + 1)))) z → z ∈ V := fun z a => (aux_sym_1298 _ z a).2.2.2.2.2.1 p pp (d2.trans_lt l) V aux_sym_6589
  replace he := fun N d => (he (IsLocalRing.ResidueField V) (Option σ) μ ν (R + 1) N (g'.trans R.le_succ)
    (by rw [Fintype.card_option]; omega) (by omega) d).1
  generalize A 1 (R + 1) = D at d1 hV he
  have r : R ≤ aux_sym_9569 D := le_trans (by omega) (aux_sym_2349 1 D)
  refine aux_lem_31467 (P := aux_sym_1701 R) (aux_sym_738 (by omega)) h fun N hN => lift (fun i j => ⟨(hN i j).1, fun m =>
    hV _ (aux_sym_8505 ((hN i j).2 m) (r.trans (aux_sym_2349 20 _)))⟩) (fun N d => he N fun i j => (d i j).trans R.le_succ) fun v v1 v2 => ?_
  obtain ⟨s, s1, s2⟩ := box (K := ℂ) (Option σ) D
  obtain ⟨v, rfl⟩ := eq_of_mvpoly_coeff_lem_5 fun j => s2 _ (v1 j)
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := small aux_sym_1298 (T := aux_decl_176 N s) (by omega) (by
    rw [Fintype.card_prod, Fintype.card_coe, aux_sym_9569, pow_succ' _ (D + 1)]
    rw [Fintype.card_option] at s1
    exact Nat.mul_le_mul (by omega) (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
    (fun i j => aux_sym_8505 (by
      classical
      rw [aux_decl_176, of_apply, coeff_mul_monomial', mul_one]
      split_ifs
      exacts [(hN _ _).2 _, aux_sym_738 (by omega)]) r) hV v fun i => coeff_eq_lem_71 v i ▸ v2 _ _
  exact ⟨_, aux_iff_lem_783.1 aux_sym_3055, (aux_iff_lem_1708 (P := (V.valuation · < 1)) (by simp)).2 aux_sym_2416⟩

end aux_sym_4729.K.aux_sym_6424
