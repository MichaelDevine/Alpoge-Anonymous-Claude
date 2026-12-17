module
public import Proofs.NumberField.NumberFieldDerivationMvpoly6
public import Proofs.NumberField.NumberFieldDerivationMvpoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped Nat

private theorem aux_le_lem_4950 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem aux_le_lem_4351 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : ∀ n b, b ≤ G^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (aux_le_lem_4950 hG b).trans (aux_le_lem_4351 hG n (G b))

private theorem mvpoly_aeval_eq_lem_77 {σ K : Type} [DecidableEq σ] [CommRing K] (w : σ → K) (l i : σ) :
    aeval w (pderiv l (X i : MvPolynomial σ ℤ)) = if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp
  · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]

private theorem aeval_eq_of_derivation_lem_3 {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (w : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval w p) = ∑ l, aeval w (pderiv l p) * D (w l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, mvpoly_aeval_eq_lem_77, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]

private theorem mvpoly_aeval_eq_zero_of_derivation_lem_4 {s : ℕ} {E : AuxNs1828} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aux_sym_1508 : E.τ → Derivation ℚ E.K E.K} {x : ι → F}
    {v : E.τ → ι → F} (hgen : AuxNs4317 s E w a₀ T aux_sym_1508 x v) (t : E.τ) (P : MvPolynomial ι ℤ) (hP : aeval w P = 0) :
    ∑ l, v t l * aeval x (pderiv l P) = 0 := by
  have key := hgen.aux_sym_3745 (∑ l, rename Sum.inl (pderiv l P) * X (Sum.inr (t, l))) (by
    simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
    rw [← aeval_eq_of_derivation_lem_3, hP, map_zero])
  simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr] at key
  rw [← key]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem eq_zero_of_derivation_lem_78 {s : ℕ} {E : AuxNs1828} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aux_sym_1508 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : AuxNs4317 s E w a₀ T aux_sym_1508 x v) (t : E.τ) : v t a₀ = 0 := by
  have key := hgen.aux_sym_3745 (X (Sum.inr (t, a₀))) (by
    rw [aeval_X, Sum.elim_inr, hgen.one, Derivation.map_one_eq_zero])
  rwa [aeval_X, Sum.elim_inr] at key

private theorem eq_of_derivation_lem_627 {s : ℕ} {E : AuxNs1828} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aux_sym_1508 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : AuxNs4317 s E w a₀ T aux_sym_1508 x v) (t t' : E.τ) : v t (T t') = if t = t' then 1 else 0 := by
  have hy : w (T t') = E.y t' := congrFun hgen.free t'
  have hd := hgen.dual t t'
  rw [← hy] at hd
  by_cases h : t = t'
  · rw [if_pos h] at hd ⊢
    have key := hgen.aux_sym_3745 (X (Sum.inr (t, T t')) - 1) (by
      rw [map_sub, aeval_X, Sum.elim_inr, map_one, hd, sub_self])
    rwa [map_sub, aeval_X, Sum.elim_inr, map_one, sub_eq_zero] at key
  · rw [if_neg h] at hd ⊢
    have key := hgen.aux_sym_3745 (X (Sum.inr (t, T t'))) (by rw [aeval_X, Sum.elim_inr, hd])
    rwa [aeval_X, Sum.elim_inr] at key

private theorem aeval_eq_zero_of_mvpoly_ideal_lem_5 {ι K : Type} [Field K] [CharZero K] {s : ℕ} {I : Ideal (MvPolynomial ι ℤ)}
    {f : Fin s → MvPolynomial ι ℤ} (h_step_26873 : ∀ F ∈ I, ∃ a : ℕ, s ! ^ a • F ∈ Ideal.span (Set.range f))
    {w : ι → K} (aux_sym_706 : ∀ j, aeval w (f j) = 0) : ∀ P ∈ I, aeval w P = 0 := by
  have aux_sym_5181 : Ideal.span (Set.range f) ≤ RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (aux_sym_706 j))
  intro P hP
  obtain ⟨a, ha⟩ := h_step_26873 P hP
  have h0 := RingHom.mem_ker.mp (aux_sym_5181 ha)
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero s)))

public theorem aux_lem_17445 : derivationAevalDef := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T aux_sym_1508 x v E₀ f₀ hS aux_sym_7598 hgen hx hD hW
  have h_step_51424 : AuxNs32.auxDef_13 G := hT.1.1.2.2.2.2.2.2.2.2.1
  have aux_sym_2720 : AuxNs3351 w x := by
    have h := aux_lem_9164 Sum.inl hgen.aux_sym_3745
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h
  have aux_sym_8036 : ∀ p : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, aeval x p ≠ 0 → aeval w p ≠ 0 := fun p hp h => hp (aux_sym_2720 p h)
  obtain ⟨f, hf, h_step_26873⟩ := hS.generated
  by_cases aux_sym_706 : ∃ j, aeval w (f j) ≠ 0
  · left
    obtain ⟨j, hj⟩ := aux_sym_706
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := h_step_51424 E e (𝒞.θ ⊕ 𝒞.η) w (Sum.inl ∘ T) (f j) hgen.free
      (fun l => hgen.aux_sym_425.2.2 l) (aux_sym_6714 aux_sym_7598 (hf j).2) hj
    have hle : G e ≤ G^[9] e := by
      rw [Function.iterate_succ_apply]
      exact aux_le_lem_4351 hG 8 (G e)
    exact ⟨H, h_step_8519, aux_sym_6714 hle h_step_53716, h_step_21811 F x aux_sym_2720 (hx.1 _ (hf j).1)⟩
  · have hI := aeval_eq_zero_of_mvpoly_ideal_lem_5 h_step_26873 (w := w) (fun j => not_not.mp fun h => aux_sym_706 ⟨j, h⟩)
    refine Or.inr ⟨⟨hI, ?_⟩, aux_sym_8036 _ hD, aux_sym_8036 _ hW, fun t => ⟨fun P hP => mvpoly_aeval_eq_zero_of_derivation_lem_4 hgen t P (hI P hP),
      eq_zero_of_derivation_lem_78 hgen t, fun t' => eq_of_derivation_lem_627 hgen t t'⟩⟩
    obtain ⟨α, hα⟩ := hx.2
    exact ⟨α, (aux_sym_8036 _ hα.ne_zero).isUnit⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
