module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private lemma aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 a P) (hab : a ≤ b) :
    aux_sym_388 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private lemma aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma coeff_of_mvpoly_lem_10 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (h : aux_sym_388 g R) (k : ℕ) :
    aux_sym_388 g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ R k).trans h.1, le_trans ?_ h.2⟩
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k := by
    intro d e hde
    ext i
    simpa using congrArg (fun m : Option σ →₀ ℕ => m (some i)) hde
  calc ∑ d ∈ ((optionEquivLeft ℤ σ R).coeff k).support, (((optionEquivLeft ℤ σ R).coeff k).coeff d).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ R).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (R.coeff m).natAbs := by
        rw [Finset.sum_image fun d _ e _ hde => hinj hde]
        simp [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hm
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hd

private lemma aeval_of_mvpoly_option_lem_3 {σ K : Type} [CommRing K] (x : K) (y : σ → K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n with
    | none => simp [hp, optionEquivLeft_X_none]
    | some i => simp [hp, optionEquivLeft_X_some]

private lemma aux_le_lem_5447 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have aux_sym_8526 : id ≤ G := fun c => by
    have h1 := hL.1.2 c
    have h2 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    show c ≤ G c
    omega
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hL.2 b

theorem aux_lem_13207 : auxDef_1486 := by
  intro G G' hL h_step_50180 E g ι w T h hT hw hh aux_sym_8036
  classical
  obtain ⟨R, h_step_12408, hRb, h_step_52087⟩ :=
    (h_step_50180 E g ι).1 w (aeval w h) hw ⟨h, 1, hh, aux_sym_413 g, by simp, by simp⟩
  set p := optionEquivLeft ℤ E.τ R with h_step_12248
  have hp : p ≠ 0 := (EmbeddingLike.map_ne_zero_iff).2 h_step_12408
  obtain ⟨k, hk⟩ : ∃ k, k = p.natTrailingDegree := ⟨_, rfl⟩
  have hpk : p.coeff k ≠ 0 := hk ▸ mt Polynomial.trailingCoeff_eq_zero.1 hp
  obtain ⟨q, hq⟩ : Polynomial.X ^ k ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : p.coeff k = q.coeff 0 := by
    rw [hq, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨p.coeff k, hpk,
    aux_sym_6714 (coeff_of_mvpoly_lem_10 hRb _) (aux_le_lem_5447 hL g), ?_⟩
  intro F _ w' hs hw'
  have aux_sym_2439 : q.eval₂ (aeval E.y).toRingHom (aeval w h) = 0 := by
    have h1 := h_step_52087
    rw [aeval_of_mvpoly_option_lem_3, ← h_step_12248, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ aux_sym_8036)
  have hcomp : ∀ (L : Type) [CommRing L] (v : ι → L),
      (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] L).toRingHom.comp (rename (R := ℤ) T).toRingHom =
        (aeval (v ∘ T)).toRingHom := by
    intro L _ v
    ext a <;> simp
  have hS : aeval w (q.eval₂ (rename T).toRingHom h) = 0 := by
    have := Polynomial.hom_eval₂ q (rename (R := ℤ) T).toRingHom (aeval w).toRingHom h
    rw [hcomp, hT] at this
    exact this.trans aux_sym_2439
  have h2 := hs _ hS
  have := Polynomial.hom_eval₂ q (rename (R := ℤ) T).toRingHom (aeval w').toRingHom h
  rw [hcomp] at this
  rw [hcoeff]
  simpa [hw', Polynomial.eval₂_at_zero] using this.symm.trans h2

end aux_sym_5167.V.aux_sym_7037.AuxNs32
