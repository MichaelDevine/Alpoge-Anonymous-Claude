import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

variable {R : Type} [CommRing R] {g : ℕ}

private theorem ideal_le_lem_6 {I : Ideal R} (hI : I ^ 2 = ⊥) :
    I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.radical_le_jacobson
  refine ⟨2, ?_⟩
  rw [← hI, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem coeff_sum_eq_lem_31 {C : AuxStruct209 R g} (hC : C.AuxNs91) (v : Fin (2 * g) → R)
    (aux_sym_6589 : ∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → v h = 0) (k : Fin (2 * g)) (hk : k.1 ∉ C.aux_sym_7455) :
    (∑ h, v h • C.f h).coeff (-(k.1 : ℤ)) = v k := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [hC.aux_sym_8234 k hk k hk]
  · intro h _ aux_sym_8036
    by_cases hh : h.1 ∈ C.aux_sym_7455
    · rw [aux_sym_6589 h hh, zero_mul]
    · have h_step_22961 : (k : ℕ) ≠ h := fun e => aux_sym_8036 (Fin.ext e.symm)
      simp [hC.aux_sym_8234 h hh k hk, h_step_22961]
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem eq_zero_of_sum_lem_20 {C : AuxStruct209 R g} (hC : C.AuxNs91) (v : Fin (2 * g) → R)
    (aux_sym_6589 : ∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → v h = 0) (hsum : ∑ h, v h • C.f h = 0) : v = 0 := by
  funext k
  by_cases hk : k.1 ∈ C.aux_sym_7455
  · exact aux_sym_6589 k hk
  · rw [← coeff_sum_eq_lem_31 hC v aux_sym_6589 k hk, hsum]
    rfl

private theorem sum_eq_lem_365 (C : AuxStruct209 R g) (b b' : Fin (2 * g) → R) :
    C.aux_sym_262 b' = C.aux_sym_262 b + ∑ h, (b' h - b h) • C.f h := by
  simp only [AuxStruct209.aux_sym_262, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem eq_zero_of_matrix_det_lem_12 {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T R} (hM : IsUnit M.det) {v : T → R} (aux_sym_6589 : M.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => M⁻¹.mulVec w) aux_sym_6589
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem AuxNs2184 : auxDef_403 := by
  intro hS aux_sym_9614 hN R _ g C C' C'' S I b b' hg h_step_41736 hC hI hbb' h_step_23541 h_step_17887
  obtain ⟨⟨aux_sym_989, h_step_23189, h_step_25089, Φ, hΦ, h_step_10210⟩, h_step_20681, h_step_41410⟩ := h_step_23541
  obtain ⟨⟨h_step_49532, h_step_22421, h_step_25091, Ψ, hΨ, h_step_19255⟩, h_step_4876, -⟩ := h_step_17887
  have h_step_6588 : auxDef_8378 1 (Φ.symm.trans Ψ) := by
    have h1 := (((hS.aux_sym_7914 R).2 1).2 Φ hΦ.1).1
    have h2 := (((hS.aux_sym_7914 R).2 1⁻¹).2 Φ.symm h1).2.1 1 Ψ hΨ.1
    simpa using h2
  have hiso : C'.AuxNs199 C'' 1 (Φ.symm.trans Ψ) := by
    refine ⟨h_step_6588, ?_⟩
    have hcomp : ((Φ.symm.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩).comp
        (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) :=
      AlgHom.ext fun y => by simp
    rw [← hΦ.2, ← hΨ.2, Subalgebra.map_map, hcomp]
  have h_step_32007 := aux_sym_9614 R g C' hg h_step_41736 h_step_23189
  obtain ⟨b'', h_step_33749, h_step_4271⟩ := h_step_32007.2 C'' (Φ.symm.trans Ψ) h_step_22421 hiso h_step_4876.1
  rw [h_step_25091] at h_step_33749
  have aux_sym_875 : C'.aux_sym_262 b'' = Φ (C.aux_sym_262 b') := by
    have h1 : Ψ (Φ.symm (C'.aux_sym_262 b'')) = Ψ (C.aux_sym_262 b') := by
      rw [h_step_19255]
      simpa using h_step_4271
    rw [← Ψ.injective h1, AlgEquiv.apply_symm_apply]
  have hdiff : ∑ h, b'' h • C'.f h = Φ (∑ h, (b' h - b h) • C.f h) := by
    have e1 : C'.aux_sym_262 b'' = single (-(2 * g : ℕ) : ℤ) 1 + ∑ h, b'' h • C'.f h := by
      rw [AuxStruct209.aux_sym_262, h_step_20681.1]
    rw [e1, sum_eq_lem_365 C b b', map_add, h_step_10210] at aux_sym_875
    exact add_left_cancel aux_sym_875
  have h_step_3206 : ∀ h : Fin (2 * g), h.1 ∈ C'.aux_sym_7455 → b'' h = 0 := h_step_33749.1
  have h_step_13464 : ∀ h, b'' h ∈ I := by
    intro k
    by_cases hk : k.1 ∈ C'.aux_sym_7455
    · rw [h_step_3206 k hk]
      exact I.zero_mem
    · rw [← coeff_sum_eq_lem_31 h_step_23189 b'' h_step_3206 k hk, hdiff, map_sum, HahnSeries.coeff_sum]
      refine I.sum_mem fun h _ => ?_
      rw [eq_of_laurent_alg_hom_lem_27, HahnSeries.coeff_smul, smul_eq_mul]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem (hbb' h)
  obtain ⟨C''', h_step_7888, -, aux_sym_8385⟩ :=
    hN R g C' I b'' hg h_step_41736 h_step_23189 h_step_20681.1 (ideal_le_lem_6 hI) h_step_13464 h_step_3206
  rw [h_step_25089] at h_step_7888
  have h_step_41991 : C''' = C'' := (h_step_32007.1 S b'' C'' h_step_33749).2.1 C''' h_step_7888
  subst h_step_41991
  have h_step_12634 : ∀ k : Fin (2 * g), k.1 ∉ C'.aux_sym_7455 → ∑ h', b'' h' * C'.aux_sym_71 C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - k.1))) = 0 := by
    intro k hk
    have hk'' : k.1 ∉ C'''.aux_sym_7455 := by rwa [h_step_25091, ← h_step_25089]
    have hmem := aux_sym_8385 k.1 k.2
    rw [hI] at hmem
    have e1 : C'''.aux_decl_124 k.1 = 0 := h_step_4876.2 k.1 k.2 hk''
    have e2 : C'.aux_decl_124 k.1 = 0 := h_step_20681.2 k.1 k.2 hk
    rw [e1, e2, sub_self, mul_zero, zero_sub, Ideal.mem_bot, neg_eq_zero] at hmem
    exact hmem
  have aux_sym_6589 : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C'.aux_sym_7455} => C'.aux_sym_71 C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - h.1)))).mulVec (fun h => b'' h.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← h_step_12634 k.1 k.2, Matrix.mulVec, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin (2 * g) => h.1 ∉ C'.aux_sym_7455)]
    have hz : ∀ h : {h : Fin (2 * g) // ¬ h.1 ∉ C'.aux_sym_7455}, b'' h.1 = 0 :=
      fun h => h_step_3206 h.1 (not_not.mp h.2)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.of_apply, mul_comm]
  have aux_sym_6647 := eq_zero_of_matrix_det_lem_12 h_step_41410 aux_sym_6589
  have h_step_30975 : b'' = 0 := by
    funext k
    by_cases hk : k.1 ∈ C'.aux_sym_7455
    · exact h_step_3206 k hk
    · exact congrFun aux_sym_6647 ⟨k, hk⟩
  have hsum : ∑ h, (b' h - b h) • C.f h = 0 := by
    apply Φ.injective
    rw [← hdiff, map_zero, h_step_30975]
    simp
  have hvb := eq_zero_of_sum_lem_20 hC (fun h => b' h - b h)
    (fun h hh => by simp [aux_sym_989 h hh, h_step_49532 h hh]) hsum
  funext k
  exact (sub_eq_zero.mp (congrFun hvb k)).symm

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
