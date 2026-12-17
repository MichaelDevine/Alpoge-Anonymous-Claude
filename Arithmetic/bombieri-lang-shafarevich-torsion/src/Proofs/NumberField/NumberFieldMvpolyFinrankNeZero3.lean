import Proofs.Galois.GaloisIntermediateFieldNumberField18
import Proofs.General.AuxLeLemmas4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero6
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module aux_sym_7646.B aux_sym_7646.C

namespace aux_sym_7646.L

open Classical aux_sym_7646.C.aux_sym_7683 in
theorem aux_sym_2948.aux_decl_297 {K Ω : Type} [Field K] [Field Ω] (φ : K →+* Ω) (T : Finset K) {m c r σ : ℕ} {u : ℝ} (u1 : 1 ≤ u) (hm : m ≤ σ)
    (hT : (T.card : ℝ) ≤ Real.exp (16 * r ^ 2 * ((c + 1) * u))) : ∃ F : Finset (Ideal (MvPolynomial (Fin m) Ω)),
      (F.card : ℝ) ≤ Real.exp ((16 * r ^ 2 * (c + 1) * (c + 1) ^ σ + c : ℕ) * u) ∧ ∀ χ : MvPolynomial (Fin m) K, χ ≠ 0 → χ.totalDegree ≤ c →
        (∀ α, χ.coeff α ∈ T) → ∀ P ∈ (Ideal.span {map φ χ}).minimalPrimes, P ∈ F := by
  obtain ⟨A, a1, a2⟩ := mvpoly_finset_aux T m c
  choose F f1 f2 using mvpoly_ideal_ne_zero_of_ring_hom_lem_2 (σ := Fin m) φ
  refine ⟨(A.filter fun χ => χ.totalDegree ≤ c).biUnion F, ?_, fun χ c0 h k P p =>
    Finset.mem_biUnion.2 ⟨χ, Finset.mem_filter.2 ⟨a2 χ h k, h⟩, f2 χ c0 P p⟩⟩
  refine (Nat.cast_le.2 ((Finset.card_biUnion_le_card_mul _ _ c fun χ h => (f1 χ).trans (Finset.mem_filter.1 h).2).trans
    (Nat.mul_le_mul_right c ((Finset.card_filter_le _ _).trans a1)))).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, add_mul, Real.exp_add]
  refine mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) hT _).trans ?_) ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (c + 1) ^ m * (16 * r ^ 2 * (c + 1)) ≤ 16 * r ^ 2 * (c + 1) * (c + 1) ^ σ := by
      rw [mul_comm]
      exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right c.succ_pos hm)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (zero_le_one.trans u1))
    push_cast
    ring
  · have := Real.add_one_le_exp (c * u)
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem aux_lem_6820 : AuxStruct259 → finrankIdealDef → finrankIdealExpDef_2 := by
  rintro o ⟨c, cc, hc⟩
  classical
  have ad := fun f g a b => ((o.fld_1204 f g).2 a b).1
  have mu := fun f g a b => ((o.fld_1204 f g).2 a b).2.1
  have c1 := ad _ _ (ad _ _ cc (Computable.const 1)) (Computable.const 1)
  refine ⟨fun σ => 16 + 1 * 2 + (c σ + 1 + 1) + (c σ + 1 + 1) * σ + c σ + 1, ad _ _ (ad _ _ (ad _ _ (ad _ _ (Computable.const _) c1)
    (mu _ _ c1 Computable.id)) cc) (Computable.const 1), fun σ N n d K _ _ S l => ?_⟩
  beta_reduce
  have k := fun I g => C.aux_sym_7683.aux_sym_110 o.sat o.gen o.field o.aux_sym_9916 o.fld_2073 o.fld_577 g (hc σ N n d K S l I g)
  by_cases nN : n + 1 ≤ N
  swap
  · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le, fun I g => (nN (k I g).1).elim⟩
  have u1 : 1 ≤ aux_sym_4033.AuxNs954.aux_decl_449 S := by
    have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have b := Real.log_intCast_nonneg (discr K)
    rw [aux_sym_4033.AuxNs954.aux_decl_449, Real.log_abs]
    linarith
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  have nb := AuxNs49.ad r2 (AuxNs49.aux_sym_255 (AuxNs49.aux_sym_255 (AuxNs49.aux_sym_255 (AuxNs49.aux_sym_13 r2 16) (AuxNs49.aux_sym_9569 (AuxNs49.aux_sym_74 _) 2)) (AuxNs49.ad r2 (le_refl (_ ^ c σ)) (AuxNs49.aux_sym_13 r2 1)))
    (AuxNs49.aux_sym_9569 (AuxNs49.ad r2 (le_refl (_ ^ c σ)) (AuxNs49.aux_sym_13 r2 1)) σ)) (le_refl (_ ^ c σ))
  have h_step_54949 : ((2 * finrank ℚ K : ℝ)) ^ c σ = ((2 * finrank ℚ K) ^ c σ : ℕ) := by push_cast; rfl
  rw [h_step_54949] at k
  generalize (2 * finrank ℚ K) ^ c σ = κ at k nb
  have c0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  obtain ⟨T, t1, t2⟩ := o.fld_200 K ((κ + 1) * aux_sym_4033.AuxNs954.aux_decl_449 S) (by nlinarith)
  obtain ⟨F, f1, f2⟩ := aux_sym_2948.aux_decl_297 (algebraMap K (AlgebraicClosure K)) T (m := n + 1) (σ := σ) u1 (by omega) t1
  refine ⟨F.image fun P => Classical.epsilon fun J => BirationalCaseInternal.AuxNs168 n d S J ∧ C.aux_sym_7683.Q P J, (Nat.cast_le.2
    Finset.card_image_le).trans (f1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast nb)
      (zero_le_one.trans u1)))), fun I g => ?_⟩
  obtain ⟨-, χ, x0, aux_sym_7769, ht, P, m, q⟩ := k I g
  obtain ⟨g₁, R₁, _, _, x₁, t₁, f₁, a₁, k₁⟩ := Classical.epsilon_spec (p := fun J => BirationalCaseInternal.AuxNs168 n d S J ∧ C.aux_sym_7683.Q P J) ⟨I, g, q⟩
  obtain ⟨R, _, _, x, t, f, a, e⟩ := q
  obtain ⟨η, w⟩ := AuxNs6787.aux_sym_369 t₁ t a₁ a (k₁.trans e.symm)
  exact ⟨_, Finset.mem_image_of_mem _ (f2 χ x0 aux_sym_7769 (fun α => t2 _ ((ht α).trans (by nlinarith))) P m), g₁, R, _, _, _, _, f, AuxNs6787.aux_sym_8472 f₁ η w⟩

end aux_sym_7646.L
