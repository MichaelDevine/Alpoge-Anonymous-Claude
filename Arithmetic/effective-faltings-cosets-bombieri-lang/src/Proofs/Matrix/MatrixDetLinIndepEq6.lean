import Proofs.NumberField.NumberFieldMvpolyPoly8

noncomputable section
namespace aux_sym_5167.AuxNs409
open Height

namespace AuxNs5234

variable {κ τ F : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]

theorem aux_eq_lem_5503 {α : Type} [Fintype α] (a : α) : ∃ (q : ℕ) (s : Fin (q + 1) ≃ α), s 0 = a := by
  have hc : Fintype.card α = Fintype.card α - 1 + 1 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let e : Fin (Fintype.card α - 1 + 1) ≃ α := (finCongr hc.symm).trans (Fintype.equivFin α).symm
  exact ⟨Fintype.card α - 1, (Equiv.swap 0 (e.symm a)).trans e, by simp⟩

theorem finset_sum_eq_lem_104 (D : Finset (κ ⊕ τ)) (f : κ ⊕ τ → F) :
    ∑ s ∈ Finset.univ.filter (fun s => s ∉ D ∧ Sum.isLeft s = false), f s =
      ∑ t : {t : τ // Sum.inr t ∉ D}, f (Sum.inr t.1) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, and_false, and_true, ite_false,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

variable {c : κ → F} {z : τ → F} {n : ℕ} {v : κ ⊕ τ → κ ⊕ τ → F}

theorem sum_eq_lem_149 (h_step_20501 : AuxNs2879) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v) (t : τ) :
    z t = ∑ a : {t : τ // Sum.inr t ∉ S.D}, z a * v (Sum.inr a) (Sum.inr t) := by
  have h := (h_step_20501 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v aux_sym_6589).2 (Sum.inr t) rfl
  rw [finset_sum_eq_lem_104] at h
  simpa using h

theorem aux_eq_zero_lem_1095 (h_step_20501 : AuxNs2879) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v)
    (a : {t : τ // Sum.inr t ∉ S.D}) (k : κ) : v (Sum.inr a) (Sum.inl k) = 0 :=
  (h_step_20501 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v aux_sym_6589).1 _ a.2 rfl _ rfl

theorem aux_ne_zero_lem_454 (h_step_20501 : AuxNs2879) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v)
    (hz : z ≠ 0) : ∃ a : {t : τ // Sum.inr t ∉ S.D}, z a ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  funext t
  rw [sum_eq_lem_149 h_step_20501 S aux_sym_6589 t]
  simp [h]

theorem aux_eq_lem_4763 (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (a b : Fin (q + 1)) :
    v (Sum.inr (s a)) (Sum.inr (s b)) = if a = b then 1 else 0 := by
  rw [(aux_sym_6589 _ (s a).2).1 _ (s b).2]
  simp [Subtype.ext_iff.symm, s.injective.eq_iff]

theorem lin_indep_lem_63 (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (h0 : z (s 0) ≠ 0) :
    LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have aux_sym_398 : ∀ b, g 0 * z (s b) + ∑ j : Fin q, g j.succ * (if j.succ = b then 1 else 0) = 0 := by
    intro b
    have h := congrFun hg (s b)
    simpa [Fin.sum_univ_succ, aux_eq_lem_4763 S aux_sym_6589 s] using h
  have hg0 : g 0 = 0 := by
    have h := aux_sym_398 0
    simp only [Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h0
  intro i
  refine Fin.cases hg0 (fun k => ?_) i
  have h := aux_sym_398 k.succ
  simpa [hg0, Fin.succ_inj] using h

variable {D : Finset (κ ⊕ τ)} {q : ℕ}

def auxDef_11058 (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) :
    {l // l ∉ D} ≃ {k : κ // Sum.inl k ∉ D} ⊕ Fin (q + 1) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) s.symm)

def aux_sym_383 (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (l : {l // l ∉ D}) : κ ⊕ τ :=
  Sum.elim (fun k => Sum.inl k.1) (fun a => Sum.inr (I a)) (auxDef_11058 D s l)

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem aux_eq_lem_5147 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (k : {k : κ // Sum.inl k ∉ D}) :
    ((auxDef_11058 D s).symm (Sum.inl k)).1 = Sum.inl k.1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem aux_eq_lem_15570 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (a : Fin (q + 1)) :
    ((auxDef_11058 D s).symm (Sum.inr a)).1 = Sum.inr (s a).1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem aux_eq_lem_4814 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (k : {k : κ // Sum.inl k ∉ D}) : aux_sym_383 D s I ((auxDef_11058 D s).symm (Sum.inl k)) = Sum.inl k.1 := by
  simp [aux_sym_383]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem aux_eq_lem_4293 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) (a : Fin (q + 1)) :
    aux_sym_383 D s I ((auxDef_11058 D s).symm (Sum.inr a)) = Sum.inr (I a) := by
  simp [aux_sym_383]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem aux_eq_lem_5858 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) :
    Sum.isLeft ∘ aux_sym_383 D s I = Sum.isLeft ∘ Subtype.val := by
  funext l
  obtain ⟨l | l, h⟩ := l <;> rfl

theorem matrix_det_lem_36 (h_step_20501 : AuxNs2879) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (aux_sym_383 S.D s I b)).det =
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  rw [← Matrix.det_submatrix_equiv_self (auxDef_11058 S.D s).symm]
  set M := (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (aux_sym_383 S.D s I b)).submatrix
    (auxDef_11058 S.D s).symm (auxDef_11058 S.D s).symm with hM
  have h_step_1782 : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))) := by
    ext (i | i) (j | j)
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, aux_eq_lem_5147, aux_eq_lem_4814,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [(aux_sym_6589 _ i.2).1 _ j.2]
      simp [Subtype.ext_iff]
    · rfl
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, aux_eq_lem_15570, aux_eq_lem_4814,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact aux_eq_zero_lem_1095 h_step_20501 S aux_sym_6589 (s i) j
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, aux_eq_lem_15570, aux_eq_lem_4293,
        Matrix.fromBlocks_apply₂₂]
  rw [h_step_1782, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

open Classical in
theorem prod_lem_86 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I J : Fin (q + 1) → τ) (Λ : Set τ) :
    (∏ b : {l // l ∉ D}, if aux_sym_383 D s I b ∈ Sum.inr '' Λ then
        Sum.elim c z (aux_sym_383 D s J b) / Sum.elim c z (aux_sym_383 D s I b) else 1) =
      ∏ b : Fin (q + 1), if I b ∈ Λ then z (J b) / z (I b) else 1 := by
  rw [← (auxDef_11058 D s).symm.prod_comp, Fintype.prod_sum_type]
  simp [aux_eq_lem_4814, aux_eq_lem_4293]

theorem matrix_det_eq_lem_68 (h_step_20501 : AuxNs2879) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v)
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
      rw [sum_eq_lem_149 h_step_20501 S aux_sym_6589 (I b)]
      exact (s.sum_comp fun a => z a * v (Sum.inr a) (Sum.inr (I b))).symm
    · simp [hA]
  have aux_sym_6395 : A.det = z (s 0) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_succ, hA]
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ k => simp [hA, (show j < k.succ from hij).ne']
  rw [hmul, Matrix.det_mul, aux_sym_6395]

theorem aux_lem_8098 (h_step_20501 : AuxNs2879) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (aux_sym_6589 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (Λ : Set τ) (I J : Fin (q + 1) → τ) :
    matrixDef_211 Λ z (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) I J =
      z (s 0) * matrixDef_211 (Sum.inr '' Λ) (Sum.elim c z) (fun l : {l // l ∉ S.D} => v l.1)
        (aux_sym_383 S.D s I) (aux_sym_383 S.D s J) := by
  unfold matrixDef_211
  rw [matrix_det_lem_36 h_step_20501 S aux_sym_6589 s I, prod_lem_86 s I J Λ, matrix_det_eq_lem_68 h_step_20501 S aux_sym_6589 s I, mul_assoc]

end AuxNs5234

theorem aux_lem_25365 : AuxNs5234 := by
  intro h_step_20501 κ τ F _ _ _ _ _ _ c z n S v Λ aux_sym_6589 hz
  obtain ⟨t0, aux_sym_9449⟩ := AuxNs5234.aux_ne_zero_lem_454 h_step_20501 S aux_sym_6589 hz
  obtain ⟨q, s, hs0⟩ := AuxNs5234.aux_eq_lem_5503 t0
  have h0 : z (s 0) ≠ 0 := hs0 ▸ aux_sym_9449
  refine ⟨q, s, h0, AuxNs5234.lin_indep_lem_63 S aux_sym_6589 s h0, ?_⟩
  refine le_trans (le_of_eq ?_) (logHeight_comp_le (fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    (⟨(AuxNs5234.aux_sym_383 S.D s p.1, AuxNs5234.aux_sym_383 S.D s p.2), AuxNs5234.aux_eq_lem_5858 s p.1,
      AuxNs5234.aux_eq_lem_5858 s p.2⟩ : {p : ({l // l ∉ S.D} → κ ⊕ τ) × ({l // l ∉ S.D} → κ ⊕ τ) //
        Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val})) _)
  refine Eq.trans ?_ (logHeight_smul_eq_logHeight _ h0)
  unfold auxDef_12036
  congr 1
  funext p
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  exact AuxNs5234.aux_lem_8098 h_step_20501 S aux_sym_6589 s Λ p.1 p.2

end aux_sym_5167.AuxNs409
