import Proofs.IntermediateField.IntermediateFieldPolyFinrank3

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs779
open AuxNs
variable {k E ν : Type} [Field k] [Field E] [Algebra k E]

theorem eq_of_alg_hom_lem_29 {v : aux_sym_9762 k E} {a : E} {x y : k} (h : v.aux_sym_10637 (a - algebraMap k E x) 1) (h' : v.aux_sym_10637 (a - algebraMap k E y) 1) : x = y := by
  have := h'.aux_sym_60 h
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (v.alg_hom_iff_lem_12.1 this)

theorem aux_lem_585 {v : aux_sym_9762 k E} {a b : E} {x y : k} (h : v.aux_sym_10637 (a - algebraMap k E x) 1) (h' : v.aux_sym_10637 (b - algebraMap k E y) 1) :
    v.aux_sym_10637 (a * b - algebraMap k E (x * y)) 1 := by
  have aux_sym_3389 : v.aux_sym_10637 b 0 := by simpa using (h'.mono zero_le_one).add (v.aux_sym_1816 y)
  have := (h.mul aux_sym_3389).add ((v.aux_sym_1816 x).mul h')
  rw [add_zero] at this
  convert this using 1
  rw [map_mul]; ring

theorem ne_of_alg_hom_lem_8 {v : aux_sym_9762 k E} {α : ν → E} {e : E} {T t : ν → k} (h : ∀ j, v.aux_sym_10637 (α j - algebraMap k E (T j)) 1) (h' : ∀ j, v.aux_sym_10637 ((e • α) j - algebraMap k E (t j)) 1)
    (aux_sym_8380 : T ≠ 0) (t0 : t ≠ 0) : ∃ c ≠ (0 : k), t = c • T := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_8380
  have q : t = (t j / T j) • T := funext fun l => by
    have a := aux_lem_585 (h j) (h' l)
    rw [show α j * (e • α) l = α l * (e • α) j by simp only [Pi.smul_apply, smul_eq_mul]; ring] at a
    have b := eq_of_alg_hom_lem_29 a (aux_lem_585 (h l) (h' j))
    have hj' : T j ≠ 0 := hj
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination b
  exact ⟨_, fun z => t0 (by rw [q, z, zero_smul]), q⟩

open MvPolynomial in
theorem mvpoly_alg_hom_lem_16 {τ : Type} (β : ν → MvPolynomial τ E) (c : k) (R : MvPolynomial (Option ν) k) :
    aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (aeval (fun o : Option ν => o.elim (X none) fun l => rename some (β l)) R : MvPolynomial (Option τ) E) =
      aeval β (aeval (fun o : Option ν => o.elim (C c) X) R : MvPolynomial ν k) := by
  have e (f : MvPolynomial τ E) : aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (rename some f) = f := (aeval_rename _ _ _).trans (aeval_X_left_apply f)
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add P Q p q => simp only [map_add, p, q]
  | mul_X P o p =>
    simp only [map_mul, p, aeval_X]
    cases o
    · simp [MvPolynomial.algebraMap_apply]
    · exact congrArg _ ((e _).trans (aeval_X β _).symm)

variable [IsAlgClosed k] [CharZero k] [AuxNs699 k E]

theorem aux_lem_3287 {v : aux_sym_9762 k E} {ζ : E} (h : v.aux_sym_61 ζ < 0) : Infinite (aux_sym_9762 k E) := by
  have z (c : k) : ∃ w : aux_sym_9762 k E, w.aux_sym_10637 (ζ - algebraMap k E c) 1 := by
    by_contra! n
    have o (w : aux_sym_9762 k E) : w.aux_sym_61 (ζ - algebraMap k E c) ≤ 0 := by
      by_contra! p
      exact n w ((w.aux_lem_9524 _).mono p)
    have s := (sum_eq_lem_668 (k := k) (ζ - algebraMap k E c)).trans (sum_eq_lem_78 _).symm
    simp only [fun w => max_eq_right (o w), finsum_zero] at s
    have l := single_le_finsum v (aux_lem_2900 (ζ - algebraMap k E c)) fun _ => le_max_right _ _
    rw [s] at l
    have g : v.aux_sym_10637 (ζ - algebraMap k E c) 0 := (v.aux_lem_9524 _).mono (by have := le_max_left (-v.aux_sym_61 (ζ - algebraMap k E c)) 0; omega)
    have g' : v.aux_sym_10637 ζ 0 := by simpa using g.add (v.aux_sym_1816 c)
    rcases v.aux_sym_6017.1 g' with e | e
    · simp [e] at h
    · omega
  choose w hw using z
  exact .of_injective w fun c c' e => eq_of_alg_hom_lem_29 (hw c) (e ▸ hw c')

theorem aux_sym_4076 {g : ℕ} (aux_sym_9317 : ∀ D D' : aux_sym_9762 k E →₀ ℕ, g + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : aux_sym_9762 k E, v.aux_sym_10637 f (D' v - D v))
    (P : aux_sym_9762 k E) (Z : Finset (aux_sym_9762 k E)) (ne : Z.Nonempty) (hP : P ∉ Z) : ∃ χ : E, Transcendental k χ ∧ aux_sym_377 k χ ≤ g + Z.card ∧
      (∀ w : aux_sym_9762 k E, w.aux_sym_10637 (χ - algebraMap k E 0) 1 → w = P) ∧ ∀ w ∈ Z, w.aux_sym_10637 (χ - algebraMap k E 1) 1 := by
  classical
  obtain ⟨ψ, aux_sym_2052, h⟩ := aux_sym_9317 (.single P (g + Z.card)) (∑ w ∈ Z, .single w 1) (by simp [map_sum])
  have aux_sym_5944 (w) (hw : w ∈ Z) : w.val ψ < 1 := by
    have n : P ≠ w := fun e => hP (e ▸ hw)
    refine w.aux_iff_lem_631.1 ((h w).mono ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hw, n]
  have h0 (w) (n : w ≠ P) : w.aux_sym_10637 (1 + ψ) 0 := w.aux_sym_6020.add ((h w).mono (by simp [Finsupp.single_apply, n.symm]; positivity))
  have h1 : P.aux_sym_10637 (1 + ψ) (-((g + Z.card : ℕ) : ℤ)) := (P.aux_sym_6020.mono (by omega)).add ((h P).mono (by rw [Finsupp.single_eq_same]; omega))
  have u1 (w) (hw : w ∈ Z) : w.val (1 + ψ) = 1 := w.val.map_one_add_of_lt (aux_sym_5944 w hw)
  obtain ⟨aux_sym_6643, hw0⟩ := ne
  have u0 : 1 + ψ ≠ 0 := fun e => by simpa [e] using u1 aux_sym_6643 hw0
  have e1 : (1 + ψ)⁻¹ - algebraMap k E 1 = -ψ * (1 + ψ)⁻¹ := by rw [map_one]; field_simp; ring
  have f1 (w) (hw : w ∈ Z) : w.aux_sym_10637 ((1 + ψ)⁻¹ - algebraMap k E 1) 1 := by
    rw [e1, w.aux_iff_lem_631, map_mul, map_inv₀, u1 w hw, Valuation.map_neg]; simpa using aux_sym_5944 w hw
  have aux_sym_1305 (w : aux_sym_9762 k E) (hw : w.aux_sym_10637 (1 + ψ)⁻¹ 1) : w = P := by
    by_contra n
    have := (h0 w n).mul hw
    rw [mul_inv_cancel₀ u0, zero_add, w.aux_iff_lem_631] at this
    simp at this
  refine ⟨(1 + ψ)⁻¹, AuxNs.aux_iff_lem_63.2 fun c e => ?_, ?_, fun w hw => aux_sym_1305 w (by simpa using hw), f1⟩
  · have c1 : c = 1 := eq_of_alg_hom_lem_29 (v := aux_sym_6643) (a := (1 + ψ)⁻¹) (by simp [e]) (f1 aux_sym_6643 hw0)
    subst c1
    exact mul_ne_zero (neg_ne_zero.2 aux_sym_2052) (inv_ne_zero u0) (e1.symm.trans (by simp [e]))
  · obtain ⟨T, t1, t2⟩ := finset_sum_lem_13 (k := k) (1 + ψ)⁻¹
    have := (P.aux_sym_6017.1 h1).resolve_left u0
    rcases Finset.subset_singleton_iff.1 (fun w hw => Finset.mem_singleton.2 (aux_sym_1305 w ((w.aux_lem_9524 _).mono ((t1 w).1 hw))) : T ⊆ {P}) with e | e
    · rw [e, Finset.sum_empty] at t2; omega
    · rw [e, Finset.sum_singleton, aux_sym_9762.aux_eq_lem_15486] at t2; omega

theorem aux_lem_31828 [Finite ν] (α : ν → E) : {w : aux_sym_9762 k E | ¬ ∃ t : ν → k, ∀ j, w.aux_sym_10637 (α j - algebraMap k E (t j)) 1}.Finite := by
  refine (Set.finite_iUnion fun j => aux_ne_zero_lem_172 (k := k) (α j)).subset fun w hw => ?_
  by_contra n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at n
  choose t ht using fun j => w.aux_lem_9818 (n j ▸ w.aux_lem_9524 (α j))
  exact hw ⟨t, ht⟩

end AuxNs2186.AuxNs779
