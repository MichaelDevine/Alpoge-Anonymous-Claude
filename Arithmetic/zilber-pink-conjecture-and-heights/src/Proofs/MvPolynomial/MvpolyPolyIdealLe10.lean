import Proofs.NumberField.NumberFieldDerivationMvpoly66
import Proofs.General.AuxLeLemmas209
import Proofs.MvPolynomial.MvpolyMatrixDetIff4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z
open aux_sym_6671 aux_sym_6671.Z MvPolynomial Filter Topology
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
variable {a b j k R R' s : ℕ} {F : ℕ → ℕ} {κ : Type}
theorem aux_sym_4865 (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.aux_sym_302 b).trans (N.aux_sym_7269 b)
theorem aux_eq_lem_3028 (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _
theorem aux_eq_lem_9196 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_lem_23026 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem aux_le_lem_6523 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem aux_le_lem_2368 (j R : ℕ) : R ≤ A j R := aux_le_lem_6523 j.zero_le R
theorem aux_sym_1134 (h : a ≤ (b + 3) ^ 3) : a ≤ A 1 b := h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (aux_sym_4865 b))
theorem aux_sym_9569 (h : a ≤ b + 3) (h' : k ≤ b + 3) : a ^ k ≤ A 1 b :=
  (Nat.pow_le_pow_left h k).trans ((Nat.pow_le_pow_right (by omega) h').trans (aux_sym_4865 b))
theorem aux_le_lem_302 (g : AuxStruct114 F) (h : j ≤ 9) (R : ℕ) : A j R ≤ F R := (aux_le_lem_6523 h R).trans (g.le R)
theorem aux_lem_14776 (g : AuxStruct114 F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (aux_le_lem_302 g (Nat.zero_le 9)) h R
theorem aux_le_lem_8945 (g : AuxStruct114 F) (h : a ≤ A 9 (F^[j] R)) : a ≤ F^[j + 1] R := h.trans ((g.le _).trans_eq (Function.iterate_succ_apply' _ _ _).symm)
theorem aux_lem_12693 (h : aux_sym_6058 R) (l : R ≤ R') : aux_sym_6058 R' := le_trans h l
theorem aux_lem_7231 {K : Type} [CommRing K] {z : K} (h : aux_sym_1701 R z) (l : R ≤ R') : aux_sym_1701 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem of_mvpoly_lem_194 {K : Type} [CommRing K] {P : MvPolynomial κ K} (h : AuxNs30 R P) (l : R ≤ R') : AuxNs30 R' P := ⟨h.1.trans l, fun m => aux_lem_7231 (h.2 m) l⟩
theorem aux_lem_16257 {K α : Type} [Field K] [AuxNs165 K α] {T : aux_sym_4578 K} {S : T.W → α → Prop} (h : auxDef_1846 T R S) (l : R ≤ R') : auxDef_1846 T R' S :=
  fun _ _ _ _ e => h _ _ _ _ fun P Q p q => e P Q (of_mvpoly_lem_194 p l) (of_mvpoly_lem_194 q l)
theorem aux_lem_11134 {α β : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] {x : α} {y : β} (h : aux_sym_9152 ℂ R x y) (l : R ≤ R') : aux_sym_9152 ℂ R' x y :=
  fun j => (h j).imp fun _ h => ⟨of_mvpoly_lem_194 h.1 l, h.2⟩
theorem of_mvpoly_lem_247 {f : MvPolynomial κ ℤ} (h : aux_sym_9078.aux_sym_3096.aux_sym_4958 f R (2 ^ R)) (l : R ≤ R') : aux_sym_9078.aux_sym_3096.aux_sym_4958 f R' (2 ^ R') := fun t ρ p q =>
  (h t ρ p q).trans (mul_le_mul (pow_le_pow_right₀ one_le_two l) (pow_le_pow_right₀ p l) (by positivity) (by positivity))
theorem AuxNs4661.mono {K : Type} [Field K] {w : Fin s → K} {z : K} (h : AuxNs4661 R w z) (l : R ≤ R') : AuxNs4661 R' w z :=
  h.imp fun _ h => ⟨of_mvpoly_lem_247 h.1 l, h.2⟩
theorem aux_lem_27666 {K : Type} [Field K] {x : κ → K} (h : aux_sym_9078.aux_sym_3096.Indep x R') (l : R ≤ R') : aux_sym_9078.aux_sym_3096.Indep x R := fun f p => h f (of_mvpoly_lem_247 p l)
theorem AuxNs591.mono {D : AuxStruct54} {C : D.AuxNs171} {M : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ} (h : AuxNs591 C R M 𝒜) (l : R ≤ R') : AuxNs591 C R' M 𝒜 :=
  ⟨h.lv, ⟨h.sz.1.trans l, aux_lem_7231 h.sz.2.1 l, aux_lem_7231 h.sz.2.2 l⟩, fun i => aux_lem_16257 (h.aux_sym_3724.1 i) l, fun γ g => aux_lem_16257 (h.aux_sym_3724.2 γ g) l⟩
variable {η y : κ → ℂ} {I : Fin s → κ}
theorem AuxStruct28.mono (h : AuxStruct28 R η I) (l : R ≤ R') : AuxStruct28 R' η I := ⟨h.1, fun j => (h.2 j).mono l⟩
theorem aux_lem_343 (h : y ∈ aux_sym_3093 η) (h' : η ∈ aux_sym_3093 y) : mvpolyIdealComplexDef_8 aux_sym_4014 y = mvpolyIdealComplexDef_8 aux_sym_4014 η := congrArg Ideal.span (Set.ext fun P =>
  and_congr_right fun c => ⟨fun e => h' P (Ideal.subset_span ⟨c, e⟩), fun e => h P (Ideal.subset_span ⟨c, e⟩)⟩)
theorem gen (b : AuxNs2654 η I) (h : y ∈ aux_sym_3093 η) (i : AlgebraicIndependent ℚ (y ∘ I)) : η ∈ aux_sym_3093 y ∧ AuxNs2654 y I := by
  refine ⟨mvpoly_aeval_iff_lem_12.2 fun P e => by_contra fun ne => ?_, i, fun j => by_contra fun t => ?_⟩
  · have al : IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (aeval η P) := by
      clear e ne
      induction P using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact (mem_algebraicClosure_iff.1 a.2).extendScalars (algebraMap ℚ _).injective
      | add p q a b => rw [map_add]; exact a.add b
      | mul_X p j a => rw [map_mul, aeval_X]; exact a.mul (b.2 j)
    obtain ⟨t, m, r, aux_sym_6612, u⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
    have l : ∀ r : Algebra.adjoin ℚ (Set.range (η ∘ I)), ∃ Q : MvPolynomial (Fin s) ℚ, aeval (η ∘ I) Q = r := fun r =>
      (Algebra.adjoin_range_eq_range_aeval ℚ _).le r.2
    have f : ∀ (x : κ → ℂ) (Q : MvPolynomial (Fin s) ℚ), aeval x (map (algebraMap ℚ aux_sym_4014) (rename I Q)) = aeval (x ∘ I) Q := fun x Q => by
      rw [aeval_map_algebraMap, aeval_rename]
    obtain ⟨t', rfl⟩ : t ∈ (aeval η : MvPolynomial κ aux_sym_4014 →ₐ[aux_sym_4014] ℂ).range := by
      clear u
      induction m using Algebra.adjoin_induction with
      | mem x m => exact ⟨P, m.symm⟩
      | algebraMap r => exact (l r).elim fun Q q => ⟨_, (f η Q).trans q⟩
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨Q, q⟩ := l r
    have := mvpoly_aeval_iff_lem_12.1 h (P * t' - map (algebraMap ℚ aux_sym_4014) (rename I Q)) (by rw [map_sub, map_mul, f, q]; exact sub_eq_zero.2 u)
    rw [map_sub, map_mul, e, zero_mul, zero_sub, neg_eq_zero, f] at this
    exact aux_sym_6612 (Subtype.ext (q.symm.trans (by rw [algebraicIndependent_iff.1 i Q this, map_zero]; rfl)))
  · refine (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun Q e => ?_)).2 (b.2 j)
    refine algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨i, t⟩) Q ?_
    have f : ∀ x : κ → ℂ, aeval x (rename (fun o : Option (Fin s) => o.elim j I) Q) = aeval (fun o : Option _ => o.elim (x j) (x ∘ I)) Q :=
      fun x => (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
    exact (f y).symm.trans (aeval_eq_zero_of_mvpoly_lem_35 h _ ((f η).trans e))
theorem den {w q : aux_sym_8737 s} (i : AlgebraicIndependent ℚ w) {Φ : aux_sym_8737 s → Prop} (h : ∀ᶠ v in 𝓝 q, Φ v) : ∃ v, Φ v ∧ AlgebraicIndependent ℚ v := by
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 h
  choose a ha using fun j => exists_rat_near (q j - w j).re (half_pos p)
  choose b hb using fun j => exists_rat_near (q j - w j).im (half_pos p)
  have I : IsAlgebraic ℚ Complex.I := .of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  refine ⟨_, h ((dist_pi_lt_iff p).2 fun j => ?_), (i.algebraicClosure.polynomial_aeval_of_transcendental
    (f := fun j => .X + .C ⟨a j + b j * Complex.I, mem_algebraicClosure_iff.2 ((isAlgebraic_rat ℚ _).add ((isAlgebraic_rat ℚ _).mul I))⟩)
    fun j => Polynomial.transcendental _ (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_add_C]; exact one_mem _)).restrictScalars (algebraMap ℚ _).injective⟩
  rw [dist_eq_norm', map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← sub_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · simpa using ha j
  · simpa using hb j
end aux_sym_4729.Z
