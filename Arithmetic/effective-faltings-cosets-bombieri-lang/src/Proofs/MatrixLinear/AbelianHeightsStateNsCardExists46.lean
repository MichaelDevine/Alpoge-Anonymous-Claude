import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open Height

namespace MatrixLinearNs2148

variable {κ τ F : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]

theorem card_exists_lem_46 {α : Type} [Fintype α] (a : α) : ∃ (q : ℕ) (s : Fin (q + 1) ≃ α), s 0 = a := by
  have hc : Fintype.card α = Fintype.card α - 1 + 1 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let e : Fin (Fintype.card α - 1 + 1) ≃ α := (finCongr hc.symm).trans (Fintype.equivFin α).symm
  exact ⟨Fintype.card α - 1, (Equiv.swap 0 (e.symm a)).trans e, by simp⟩

theorem matrix_linear_prop_of_sum_lem_76 (D : Finset (κ ⊕ τ)) (f : κ ⊕ τ → F) :
    ∑ s ∈ Finset.univ.filter (fun s => s ∉ D ∧ Sum.isLeft s = false), f s =
      ∑ t : {t : τ // Sum.inr t ∉ D}, f (Sum.inr t.1) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, and_false, and_true, ite_false,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

variable {c : κ → F} {z : τ → F} {n : ℕ} {v : κ ⊕ τ → κ ⊕ τ → F}

theorem matrix_linear_prop_of_sum_lem_18 (h_step_hyp_23160 : WittSubspaceNs472) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v) (t : τ) :
    z t = ∑ a : {t : τ // Sum.inr t ∉ S.D}, z a * v (Sum.inr a) (Sum.inr t) := by
  have h := (h_step_hyp_23160 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v core_arithmetic_eq_lem_15176).2 (Sum.inr t) rfl
  rw [matrix_linear_prop_of_sum_lem_76] at h
  simpa using h

theorem matrix_linear_eq_zero_lem_842 (h_step_hyp_23160 : WittSubspaceNs472) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v)
    (a : {t : τ // Sum.inr t ∉ S.D}) (k : κ) : v (Sum.inr a) (Sum.inl k) = 0 :=
  (h_step_hyp_23160 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v core_arithmetic_eq_lem_15176).1 _ a.2 rfl _ rfl

theorem matrix_linear_ne_zero_lem_344 (h_step_hyp_23160 : WittSubspaceNs472) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v)
    (hz : z ≠ 0) : ∃ a : {t : τ // Sum.inr t ∉ S.D}, z a ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  funext t
  rw [matrix_linear_prop_of_sum_lem_18 h_step_hyp_23160 S core_arithmetic_eq_lem_15176 t]
  simp [h]

theorem matrix_linear_eq_lem_3960 (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (a b : Fin (q + 1)) :
    v (Sum.inr (s a)) (Sum.inr (s b)) = if a = b then 1 else 0 := by
  rw [(core_arithmetic_eq_lem_15176 _ (s a).2).1 _ (s b).2]
  simp [Subtype.ext_iff.symm, s.injective.eq_iff]

theorem lin_indep_eq_lem_82 (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (h0 : z (s 0) ≠ 0) :
    LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ b, g 0 * z (s b) + ∑ j : Fin q, g j.succ * (if j.succ = b then 1 else 0) = 0 := by
    intro b
    have h := congrFun hg (s b)
    simpa [Fin.sum_univ_succ, matrix_linear_eq_lem_3960 S core_arithmetic_eq_lem_15176 s] using h
  have hg0 : g 0 = 0 := by
    have h := matrix_linear_eq_of_mvpoly_poly_lem_12 0
    simp only [Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h0
  intro i
  refine Fin.cases hg0 (fun k => ?_) i
  have h := matrix_linear_eq_of_mvpoly_poly_lem_12 k.succ
  simpa [hg0, Fin.succ_inj] using h

variable {D : Finset (κ ⊕ τ)} {q : ℕ}

def linIndepCardDef (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) :
    {l // l ∉ D} ≃ {k : κ // Sum.inl k ∉ D} ⊕ Fin (q + 1) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) s.symm)

def extend_2 (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (l : {l // l ∉ D}) : κ ⊕ τ :=
  Sum.elim (fun k => Sum.inl k.1) (fun a => Sum.inr (I a)) (linIndepCardDef D s l)

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem matrix_linear_eq_lem_4298 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (k : {k : κ // Sum.inl k ∉ D}) :
    ((linIndepCardDef D s).symm (Sum.inl k)).1 = Sum.inl k.1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem matrix_linear_eq_lem_13176 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (a : Fin (q + 1)) :
    ((linIndepCardDef D s).symm (Sum.inr a)).1 = Sum.inr (s a).1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem matrix_linear_eq_lem_4028 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (k : {k : κ // Sum.inl k ∉ D}) : extend_2 D s I ((linIndepCardDef D s).symm (Sum.inl k)) = Sum.inl k.1 := by
  simp [extend_2]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem matrix_linear_eq_lem_3556 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) (a : Fin (q + 1)) :
    extend_2 D s I ((linIndepCardDef D s).symm (Sum.inr a)) = Sum.inr (I a) := by
  simp [extend_2]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem matrix_linear_eq_lem_4928 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) :
    Sum.isLeft ∘ extend_2 D s I = Sum.isLeft ∘ Subtype.val := by
  funext l
  obtain ⟨l | l, h⟩ := l <;> rfl

theorem matrix_det_eq_lem_278 (h_step_hyp_23160 : WittSubspaceNs472) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (extend_2 S.D s I b)).det =
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  rw [← Matrix.det_submatrix_equiv_self (linIndepCardDef S.D s).symm]
  set M := (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (extend_2 S.D s I b)).submatrix
    (linIndepCardDef S.D s).symm (linIndepCardDef S.D s).symm with hM
  have h_sum_hyp_6 : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))) := by
    ext (i | i) (j | j)
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, matrix_linear_eq_lem_4298, matrix_linear_eq_lem_4028,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [(core_arithmetic_eq_lem_15176 _ i.2).1 _ j.2]
      simp [Subtype.ext_iff]
    · rfl
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, matrix_linear_eq_lem_13176, matrix_linear_eq_lem_4028,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact matrix_linear_eq_zero_lem_842 h_step_hyp_23160 S core_arithmetic_eq_lem_15176 (s i) j
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, matrix_linear_eq_lem_13176, matrix_linear_eq_lem_3556,
        Matrix.fromBlocks_apply₂₂]
  rw [h_sum_hyp_6, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

open Classical in
theorem prod_eq_lem_426 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I J : Fin (q + 1) → τ) (Λ : Set τ) :
    (∏ b : {l // l ∉ D}, if extend_2 D s I b ∈ Sum.inr '' Λ then
        Sum.elim c z (extend_2 D s J b) / Sum.elim c z (extend_2 D s I b) else 1) =
      ∏ b : Fin (q + 1), if I b ∈ Λ then z (J b) / z (I b) else 1 := by
  rw [← (linIndepCardDef D s).symm.prod_comp, Fintype.prod_sum_type]
  simp [matrix_linear_eq_lem_4028, matrix_linear_eq_lem_3556]

theorem matrix_det_eq_lem_184 (h_step_hyp_23160 : WittSubspaceNs472) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) a
        (I b)).det = z (s 0) * (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) F :=
    Matrix.of (Fin.cons (fun b => z (s b)) fun j b => if j.succ = b then 1 else 0) with hA
  have hmul : (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr :
      Fin (q + 1) → τ → F) a (I b)) = A * Matrix.of fun a b => v (Sum.inr (s a)) (Sum.inr (I b)) := by
    ext a b
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [hA, Matrix.of_apply, Fin.cons_zero]
      rw [matrix_linear_prop_of_sum_lem_18 h_step_hyp_23160 S core_arithmetic_eq_lem_15176 (I b)]
      exact (s.sum_comp fun a => z a * v (Sum.inr a) (Sum.inr (I b))).symm
    · simp [hA]
  have diff_det_eq_of_matrix_lem_6 : A.det = z (s 0) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_succ, hA]
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ k => simp [hA, (show j < k.succ from hij).ne']
  rw [hmul, Matrix.det_mul, diff_det_eq_of_matrix_lem_6]

theorem matrix_linear_eq_lem_3428 (h_step_hyp_23160 : WittSubspaceNs472) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (core_arithmetic_eq_lem_15176 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (Λ : Set τ) (I J : Fin (q + 1) → τ) :
    abelianHeightsDef_496 Λ z (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) I J =
      z (s 0) * abelianHeightsDef_496 (Sum.inr '' Λ) (Sum.elim c z) (fun l : {l // l ∉ S.D} => v l.1)
        (extend_2 S.D s I) (extend_2 S.D s J) := by
  unfold abelianHeightsDef_496
  rw [matrix_det_eq_lem_278 h_step_hyp_23160 S core_arithmetic_eq_lem_15176 s I, prod_eq_lem_426 s I J Λ, matrix_det_eq_lem_184 h_step_hyp_23160 S core_arithmetic_eq_lem_15176 s I, mul_assoc]

end MatrixLinearNs2148

theorem matrix_linear_eq_lem_10752 : MatrixLinearNs2148 := by
  intro h_step_hyp_23160 κ τ F _ _ _ _ _ _ c z n S v Λ core_arithmetic_eq_lem_15176 hz
  obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := MatrixLinearNs2148.matrix_linear_ne_zero_lem_344 h_step_hyp_23160 S core_arithmetic_eq_lem_15176 hz
  obtain ⟨q, s, hs0⟩ := MatrixLinearNs2148.card_exists_lem_46 t0
  have h0 : z (s 0) ≠ 0 := hs0 ▸ matrix_linear_exists_lem_1318
  refine ⟨q, s, h0, MatrixLinearNs2148.lin_indep_eq_lem_82 S core_arithmetic_eq_lem_15176 s h0, ?_⟩
  refine le_trans (le_of_eq ?_) (logHeight_comp_le (fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    (⟨(MatrixLinearNs2148.extend_2 S.D s p.1, MatrixLinearNs2148.extend_2 S.D s p.2), MatrixLinearNs2148.matrix_linear_eq_lem_4928 s p.1,
      MatrixLinearNs2148.matrix_linear_eq_lem_4928 s p.2⟩ : {p : ({l // l ∉ S.D} → κ ⊕ τ) × ({l // l ∉ S.D} → κ ⊕ τ) //
        Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val})) _)
  refine Eq.trans ?_ (logHeight_smul_eq_logHeight _ h0)
  unfold logHeightDef_8
  congr 1
  funext p
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  exact MatrixLinearNs2148.matrix_linear_eq_lem_3428 h_step_hyp_23160 S core_arithmetic_eq_lem_15176 s Λ p.1 p.2

end Arithmetic2.AbelianHeightsStateNs
