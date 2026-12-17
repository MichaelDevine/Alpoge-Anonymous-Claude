import Proofs.MvPolynomial.MvpolyMatrixDetEq78
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.Q
open Matrix Complex aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.L (aux_lem_25823 aux_lem_31058 aux_lem_8125)
open aux_sym_6671.aux_sym_2902 (aux_decl_357 aux_sym_8701)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739)
variable {D : AuxStruct54} {α β : aux_sym_5046 D.n ℚ}

theorem det_lem_54 (h : D.AuxNs199 D α) : IsUnit α.det := Ne.isUnit fun z =>
  (aux_sym_5026 h).1.1.ne_zero (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem aux_lem_32542 (u : IsUnit α.det) (h : L.aux_sym_10576 D.L α) (m : ∀ y ∈ D.X, aux_sym_192 D α y ∈ D.X) : D.AuxNs199 D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem aux_lem_25809 (h : D.AuxNs199 D α) (y : aux_sym_3583 D.n ℝ) : aux_sym_192 D α⁻¹ (aux_sym_192 D α y) = y := by
  rw [← aux_lem_29333, nonsing_inv_mul _ (det_lem_54 h)]
  exact (congrArg (· *ᵥ y) L.aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_lem_28435 (h : D.AuxNs199 D α) (h' : D.AuxNs199 D β) : D.AuxNs199 D (α * β) :=
  aux_lem_32542 (by rw [det_mul]; exact (det_lem_54 h).mul (det_lem_54 h')) (L.aux_sym_10576.mul h.2.2.1 h'.2.2.1) fun y m => by
    rw [aux_lem_29333]; exact aux_decl_812 h (aux_decl_812 h' m)
theorem aux_lem_29732 (h : D.AuxNs199 D α) : D.AuxNs199 D α⁻¹ :=
  aux_lem_32542 (isUnit_nonsing_inv_det _ (det_lem_54 h)) (L.aux_sym_10576.aux_decl_130 h.2.2.1 (mul_nonsing_inv _ (det_lem_54 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (L.matrix_subset_lem h).2 m
    exact Set.mem_of_eq_of_mem (aux_lem_25809 h z) a
theorem aux_eq_lem_361 (C : D.AuxNs171) {δ : aux_sym_5527 D.n} (d : δ ∈ D.aux_sym_5807 3) {a : aux_sym_3583 D.n ℚ} (h : ∀ x ∈ D.X, aux_sym_8701 D x a) : aux_sym_5088 δ *ᵥ a = a := by
  obtain ⟨n, A, -, n0, e, -⟩ := aux_sym_2902.aux_lt_lem_566 a a
  have k : δ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (((C.wf _ _ _ _ ((aux_sym_2902.auxDef_13783 C).one' aux_sym_4150 d)).2.2.2.2 (((δ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x m => by
      rw [e, show aux_sym_8218 ((n : ℚ) • a) = (n : ℝ) • aux_sym_8218 a from funext fun i => by simp [aux_sym_8218], mulVec_smul, h x m, smul_zero]) i)
    (Nat.lt_succ_self _))
  have := aux_sym_2902.aux_eq_lem_11509 δ.1 A
  rw [k, e, mulVec_smul] at this
  exact ((aux_sym_2902.aux_decl_336 n0).1 this).symm
theorem eq_of_det_complex_lem_6 {n : ℕ} {J : aux_sym_5046 n ℂ} (h : J.det ≠ 0) {u v : Fin n → ℂ}
    (e : ∀ p, (J.updateRow p u).det = (J.updateRow p v).det) : u = v := by
  have k := mulVec_cramer Jᵀ u
  rw [show cramer Jᵀ u = cramer Jᵀ v from funext fun p => by rw [cramer_transpose_apply, cramer_transpose_apply, e],
    mulVec_cramer, det_transpose] at k
  exact (smul_right_injective _ h k).symm

theorem aux_lem_25596 (cn : auxDef_10560) (wn : aux_sym_2902.auxDef_628) (sp : aux_sym_2902.auxDef_11408) : auxDef_13919 := by
  intro D C c k w q α β ⟨⟨a, _⟩, _, a'⟩ ⟨⟨b, _⟩, _, b'⟩ x m e
  have B := (C.base 3 three_pos dvd_rfl).1
  have W := wn D 3 _ _ _ three_pos dvd_rfl B c
  have ho : ∀ i, D.aux_sym_8435 (aux_sym_5344 C i) := fun i => (B.aux_sym_5811 i).1
  obtain ⟨I, hI⟩ := (W x m).2
  have up : ∀ p f, aux_decl_357 c (Function.update (aux_sym_5344 C ∘ I) p f) x =
      ((of fun i => aux_sym_7230 c (aux_sym_5344 C (I i)) x).updateRow p (aux_sym_7230 c f x)).det := fun p f =>
    congrArg det (funext fun i => Function.apply_update (fun _ f => aux_sym_7230 c f x) (aux_sym_5344 C ∘ I) p f i)
  have aux_sym_7167 : ∀ i, aux_sym_7230 c (aux_sym_7103.aux_sym_273 α k (aux_sym_5344 C i)) x = aux_sym_7230 c (aux_sym_7103.aux_sym_273 β k (aux_sym_5344 C i)) x := fun i => eq_of_det_complex_lem_6 hI fun p =>
    (up p _).symm.trans ((mul_right_cancel₀ (pow_ne_zero _ hI) (e (I, p, i))).trans (up p _))
  obtain ⟨δ, d, hδ⟩ := (B.sep _ (aux_decl_812 a m) _ (aux_decl_812 b m)).1 ⟨D.aux_sym_9256 (aux_decl_38 β) x ^ k / D.aux_sym_9256 (aux_decl_38 α) x ^ k,
    div_ne_zero (pow_ne_zero _ (aux_sym_6258 cn b m)) (pow_ne_zero _ (aux_sym_6258 cn a m)), funext fun i =>
      ((eq_div_iff (pow_ne_zero _ (aux_sym_6258 cn b m))).1 (congrFun (aux_sym_7167 i) 0)).symm.trans (by
        change C.θ 3 (aux_sym_192 D α x) i / _ * _ = _ / _ * C.θ 3 (aux_sym_192 D α x) i
        ring)⟩
  have h_step_43585 : ∀ y, aux_sym_192 D (aux_sym_5088 δ) y = aux_sym_47 δ y := congrFun (aux_sym_122.aux_eq_lem_9447 δ)
  obtain ⟨s, S, hs, aux_sym_10903⟩ : ∃ s, D.AuxNs199 D s ∧ β * s = aux_sym_5088 δ * α ∧ aux_sym_192 D s x = x :=
    ⟨_, aux_lem_28435 (aux_lem_29732 b) (aux_lem_28435 ((aux_lem_8125 D 3).2 δ (((aux_lem_8125 D 3).1 δ).1 d).1) a),
      mul_nonsing_inv_cancel_left _ _ (det_lem_54 b), by rw [aux_lem_29333, aux_lem_29333, h_step_43585, ← hδ, aux_lem_25809 b]⟩
  refine ⟨δ, d, (mul_one β).symm.trans ((congrArg (β * ·) ?_).trans hs)⟩
  obtain ⟨T, -, t1, t2⟩ := det_complex_eq_lem_12 c aux_lem_25823 aux_lem_31058 (aux_sym_5026 S) m
  obtain ⟨r, t2⟩ := t2 _ (aux_lem_29863 cn S k)
  rw [show aux_sym_4062 s *ᵥ x = x from aux_sym_10903] at t1 t2
  have aux_sym_4350 : ∀ i, aux_sym_7230 c (aux_sym_7103.aux_sym_273 β k (aux_sym_5344 C i)) x = aux_sym_7230 c (aux_sym_7103.aux_sym_273 β k (aux_sym_5344 C i)) x ᵥ* aux_sym_7739 _ r _ := fun i =>
    (aux_sym_7167 i).symm.trans ((aux_lem_29521 c (fun y n => by
      have e1 := aux_eq_lem_482 cn (α := aux_sym_5088 δ) (k := k) (f := aux_sym_5344 C i) a n
      rw [← hs, aux_eq_lem_482 cn S n, aux_eq_lem_767] at e1
      refine Eq.trans ?_ (e1.symm.trans ((div_eq_mul_one_div _ _).trans (mul_comm _ _)))
      exact congrArg (· / _) (aux_eq_lem_11283 cn (of_complex_lem_817 w i) d (aux_decl_812 a n)).symm) m).trans (t2 _ (aux_lem_2751
        (aux_mem_lem_987 c aux_lem_25823 aux_lem_31058 (aux_sym_5026 b) (B.aux_sym_5811 i)).1 (mem_of_complex_lem_2 cn _).1 (fun y n => aux_sym_6258 cn b n) k)))
  obtain ⟨J, aux_sym_5952⟩ := (W _ (aux_decl_812 b m)).2
  have n0 : (of fun i => aux_sym_7230 c (aux_sym_7103.aux_sym_273 β k (aux_sym_5344 C (J i))) x).det ≠ 0 :=
    (aux_eq_lem_2836 c aux_lem_25823 aux_lem_31058 cn b m fun i => ho (J i)).trans_ne (div_ne_zero aux_sym_5952 (pow_ne_zero _ (aux_sym_6258 cn b m)))
  have o := ((isUnit_iff_isUnit_det _).2 n0.isUnit).mul_left_cancel ((mul_one _).trans (funext fun i => aux_sym_4350 (J i) :
    (of fun i => aux_sym_7230 c (aux_sym_7103.aux_sym_273 β k (aux_sym_5344 C (J i))) x) = (of fun i => aux_sym_7230 c (aux_sym_7103.aux_sym_273 β k (aux_sym_5344 C (J i))) x) * aux_sym_7739 _ r _))
  generalize 1 / D.aux_sym_9256 (aux_decl_38 s) x ^ k = z at o
  obtain rfl : 1 = z := (one_apply_eq _).symm.trans (congrFun₂ o 0 0)
  obtain rfl : 1 = T := Matrix.ext fun i j => by simpa [aux_sym_7739, one_apply] using congrFun₂ o i.succ j.succ
  obtain ⟨G, -, g2⟩ := aux_sym_53 c aux_lem_25823 aux_lem_31058 m
  have p1 : D.pm x = (aux_sym_4062 s).map ofReal * D.pm x := by
    rw [Matrix.mul_one] at t1
    exact g2.symm.trans ((congrArg (· * G) t1).trans (by rw [Matrix.mul_assoc, g2]))
  have p2 : aux_sym_4062 s * ad D.L ℝ x = ad D.L ℝ x := Matrix.ext fun i j => by
    have aux_sym_9701 : ∀ A B : aux_sym_5046 D.n ℝ, A.map ofReal * B.map ofReal = (A * B).map ofReal := fun A B =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [AuxStruct54.pm, AuxStruct54.aux_sym_905, L.complex_eq_lem_106, pow_two, mul_smul_comm, mul_sub, mul_smul_comm, aux_sym_9701, aux_sym_9701, aux_sym_9701] at p1
    have := congrArg im (congrFun₂ (smul_right_injective _ (inv_ne_zero two_ne_zero) p1) i j)
    generalize aux_sym_4062 s * (ad D.L ℝ x * ad D.L ℝ x) = A₁, ad D.L ℝ x * ad D.L ℝ x = A₂, aux_sym_4062 s * ad D.L ℝ x = A₃ at this
    simpa using this.symm
  obtain ⟨⟨U, u1, aux_sym_8753, aux_sym_10939⟩, -⟩ := sp D
  have le : U ⊔ D.aux_sym_5619 U ≤ LinearMap.eqLocus s.mulVecLin .id := sup_le ((aux_sym_10939 x m).1.2 _
    (fun v (h : s *ᵥ v = v) v' (h' : s *ᵥ v' = v') => show s *ᵥ _ = _ from (L.aux_sym_10576.aux_sym_1028 S.2.2.1 v v').trans (by rw [h, h']; rfl))
    fun y ⟨_, v, h⟩ => L.aux_lem_33201.2 fun φ => (L.eq_of_matrix_linear_map_lem_13 φ s y).symm.trans (congrArg (φ ∘ ·) (by
      rw [← h]; exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) p2)))) fun v h =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_lem_54 b)) (show β *ᵥ s *ᵥ v = β *ᵥ v by
      rw [mulVec_mulVec, hs, ← mulVec_mulVec, a' v ((aux_sym_8753 v).1 h), b' v ((aux_sym_8753 v).1 h), aux_eq_lem_361 C d ((aux_sym_8753 v).1 h)])
  rw [u1.sup_eq_top] at le
  exact ext_iff_mulVec.2 fun v => (one_mulVec v).trans (le Submodule.mem_top).symm

end aux_sym_6671.aux_sym_7103.Q
