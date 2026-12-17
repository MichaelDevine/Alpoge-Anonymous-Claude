module
public import Proofs.MvPolynomial.MvpolyMatrixDet143
public import Proofs.Derivation.DerivationMvpolyAlgHom8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private def mvpolyMatrixFinsetDef_4 {ι : Type} (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) :
    Matrix {i : ι // i ∉ T} {i : ι // i ∉ T} (MvPolynomial ι ℤ) :=
  fun i j => pderiv (j : ι) (aux_sym_6104 i)

private def mvpolyMatrixDetDef_21 {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (t : T) (j : ι) : MvPolynomial ι ℤ :=
  if hj : j ∈ T then (if j = (t : ι) then (mvpolyMatrixFinsetDef_4 T aux_sym_6104).det else 0)
  else ∑ i, (mvpolyMatrixFinsetDef_4 T aux_sym_6104).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (aux_sym_6104 i)

private theorem matrix_card_of_mvpoly_lem {σ n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
    (M : Matrix n n (MvPolynomial σ ℤ)) (h : ∀ i j, aux_sym_388 g (M i j)) (i j : n) :
    aux_sym_388 (Fintype.card n * (g + Fintype.card n)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  apply aux_sym_388.det
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using mvpoly_lem_66 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
    · exact mvpoly_lem_83 g
  · exact h a b

theorem mvpoly_aeval_ne_zero_of_alg_hom_lem_3 {ι F : Type} [Fintype ι] [Field F]
    (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (m : ℕ)
    (hm : ∀ i ∉ T, aux_sym_388 m (aux_sym_6104 i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → MvPowerSeries T F)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) :
    ∃ (aux_sym_4818 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ), aux_sym_388 (4 * (m + 1) ^ 2) aux_sym_4818 ∧
      (∀ t j, aux_sym_388 (4 * (m + 1) ^ 2) (N t j)) ∧ aeval x aux_sym_4818 ≠ 0 ∧
      ∀ t j, aeval w aux_sym_4818 * MvPowerSeries.pderiv t (w j) = aeval w (N t j) := by
  classical
  set k := Fintype.card {i : ι // i ∉ T}
  have hk : k ≤ m := (Fintype.card_subtype_le _).trans hcard
  have hnum : k * (2 * m + k) + 2 * m + k ≤ 4 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add_left hk (2 * m))
    nlinarith
  have aux_sym_5952 : ∀ i j, aux_sym_388 (2 * m) (mvpolyMatrixFinsetDef_4 T aux_sym_6104 i j) :=
    fun i j => aux_sym_388.aux_decl_121 _ (hm i i.2)
  have aux_sym_6395 : aux_sym_388 (k * (2 * m + k)) (mvpolyMatrixFinsetDef_4 T aux_sym_6104).det := aux_sym_388.det _ aux_sym_5952
  refine ⟨(mvpolyMatrixFinsetDef_4 T aux_sym_6104).det, mvpolyMatrixDetDef_21 T aux_sym_6104, aux_sym_388.mono (by omega) aux_sym_6395, ?_, ?_, ?_⟩
  · intro t j
    unfold mvpolyMatrixDetDef_21
    split_ifs with hj h_step_15035
    · exact aux_sym_388.mono (by omega) aux_sym_6395
    · exact mvpoly_lem_83 _
    · have := aux_sym_388.aux_sym_39 (Finset.univ : Finset {i : ι // i ∉ T})
        (fun i => (mvpolyMatrixFinsetDef_4 T aux_sym_6104).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (aux_sym_6104 i))
        (fun i _ => aux_sym_388.mul (matrix_card_of_mvpoly_lem _ aux_sym_5952 _ _)
          (aux_sym_388.aux_sym_191 (aux_sym_388.aux_decl_121 _ (hm i i.2))))
      rw [Finset.card_univ] at this
      exact aux_sym_388.mono (by omega) this
  · intro h0
    rw [AlgHom.map_det] at h0
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply aux_sym_10642
    let u : ι → F := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
    have hu : u = 0 := by
      refine hx.2 u (fun l hl => by simp [u, hl]) (fun i hi => ?_)
      have h_step_41242 := congrFun aux_sym_6589 ⟨i, hi⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply,
        mvpolyMatrixFinsetDef_4, Pi.zero_apply] at h_step_41242
      simp only [u, Finset.coe_mem, dite_true, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← h_step_41242]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.2, mul_comm]
    funext j
    simpa [u, j.2] using congrFun hu j
  · intro t j
    set J' := (aeval w).mapMatrix (mvpolyMatrixFinsetDef_4 T aux_sym_6104) with hJ'
    have h_step_53920 : ∀ l : T, MvPowerSeries.pderiv t (w l) = if l = t then 1 else 0 := by
      intro l
      rw [h_step_41654 l, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X,
        Pi.single_apply]
    unfold mvpolyMatrixDetDef_21
    split_ifs with hj h_step_15035
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_step_53920]
      simp [h_step_15035]
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_step_53920]
      simp [Subtype.ext_iff, h_step_15035]
    have h_step_17762 : Matrix.mulVec J' (fun j : {i : ι // i ∉ T} => MvPowerSeries.pderiv t (w j)) =
        fun i : {i : ι // i ∉ T} => -aeval w (pderiv (t : ι) (aux_sym_6104 i)) := by
      funext i
      have hc := mvpoly_aeval_lem_20 (aux_sym_6104 i) w t
      rw [hw i i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at hc
      simp only [h_step_53920, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hc
      rw [eq_neg_iff_add_eq_zero, add_comm, hc]
      rfl
    have h_step_36781 := congrFun (congrArg (fun v => Matrix.mulVec J'.adjugate v) h_step_17762) ⟨j, hj⟩
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at h_step_36781
    rw [AlgHom.map_det, ← hJ', h_step_36781, map_sum, hJ', ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul,
      map_neg]

end AuxNs3019.AuxNs4389.AuxNs5524
