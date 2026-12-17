module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix117

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

variable {σ : Type}

private def aux_sym_9076 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem aeval_eval_eq_of_mvpoly_lem_18 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (aux_sym_9076 y H).eval x = aeval (fun o : Option σ => o.elim x y) H := by
  have key : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) = (aeval fun o : Option σ => o.elim x y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun key H

private theorem ne_zero_of_mvpoly_option_lem_5 {K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : aux_sym_9076 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro h
  apply hH
  apply (optionEquivLeft ℤ σ).injective
  rw [map_zero]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_zero]
  exact h

private theorem poly_le_of_mvpoly_option_lem_3 {K : Type} [Field K] (y : σ → K) {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : aux_sym_388 g H) : (aux_sym_9076 y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans (AuxNs3435.of_mvpoly_option_lem_19 hH).1

private def aux_sym_10904 (g : ℕ) (m : σ → Fin (g + 1)) [Finite σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

private theorem coeff_le_of_mvpoly_lem_32 {g : ℕ} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 g H) (d : σ →₀ ℕ) :
    (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.mp hd]
    simp

private theorem mvpoly_card_le_lem_3 (g : ℕ) [Fintype σ] [DecidableEq σ] :
    {H : MvPolynomial σ ℤ | aux_sym_388 g H}.Finite ∧
      {H : MvPolynomial σ ℤ | aux_sym_388 g H}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ card σ := by
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (aux_sym_10904 g m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | aux_sym_388 g H}, ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (aux_sym_10904 g m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast coeff_le_of_mvpoly_lem_32 hH (aux_sym_10904 g m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | aux_sym_388 g H} := by
    intro H hH H' h_step_47210 h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : aux_sym_10904 g (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [aux_sym_10904]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, aux_sym_388 g P → P.coeff d = 0 := by
        intro P hP
        apply notMem_support_iff.mp
        intro hmem
        have := (AuxNs3435.mvpoly_le_lem_232 P hmem i).trans hP.1
        omega
      rw [zero H hH, zero H' h_step_47210]
  have hT : (T : Set ((σ → Fin (g + 1)) → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr maps)) inj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn ψ maps inj hT).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    Fintype.card_fun, Fintype.card_fin]
  congr 1
  have h2 : (2 : ℤ) ^ g = ((2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  omega

private theorem le_of_card_lem_12 (E : AuxNs1828) (g : ℕ) (hτ : card E.τ ≤ g) :
    {f | aux_sym_9536 g E.y f}.Finite ∧ {f | aux_sym_9536 g E.y f}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
  classical
  obtain ⟨hB, hcard⟩ := mvpoly_card_le_lem_3 (σ := Option E.τ) g
  set R : Finset E.K := hB.toFinset.biUnion fun H => (aux_sym_9076 E.y H).roots.toFinset
  have sub : {f | aux_sym_9536 g E.y f} ⊆ R := by
    rintro f ⟨H, h_step_8519, hH, hf⟩
    simp only [R, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, exists_prop]
    refine ⟨H, hH, (Polynomial.mem_roots (ne_zero_of_mvpoly_option_lem_5 E.indep h_step_8519)).mpr ?_⟩
    rw [Polynomial.IsRoot.def, aeval_eval_eq_of_mvpoly_lem_18]
    exact hf
  refine ⟨R.finite_toSet.subset sub, ?_⟩
  calc {f | aux_sym_9536 g E.y f}.ncard ≤ R.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub R.finite_toSet
    _ ≤ ∑ H ∈ hB.toFinset, (aux_sym_9076 E.y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ hB.toFinset.card * g := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro H hH
        rw [Set.Finite.mem_toFinset] at hH
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (poly_le_of_mvpoly_option_lem_3 E.y hH))
    _ ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hB]
        refine hcard.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
        rw [Fintype.card_option]
        omega

private theorem aux_le_lem_100 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g ≤ G^[6] g := by
  have l1 : g ≤ G^[1] g := hG.aux_sym_582 1 g
  have aux_sym_9003 : 1 ≤ G^[1] g := by have := hG.aux_le_lem_9459 1 g; omega
  have t2 : 2 ≤ G^[2] g := by have := hG.aux_le_lem_9459 2 g; omega
  have p2 : 2 ^ g ≤ G^[2] g := hG.aux_sym_1341 l1
  have aux_sym_9946 : 2 * 2 ^ g ≤ G^[3] g := hG.aux_sym_351 t2 p2
  have aux_sym_6438 : 2 * 2 ^ g + 1 ≤ G^[4] g := hG.aux_sym_266 aux_sym_9946 (hG.up aux_sym_9003 (by norm_num))
  have s2 : g + 1 ≤ G^[2] g := hG.aux_sym_266 l1 aux_sym_9003
  have aux_sym_9620 : (g + 1) ^ (g + 1) ≤ G^[4] g := hG.up (hG.aux_sym_32 s2 s2) (by norm_num)
  exact hG.aux_sym_351 (hG.aux_sym_32 aux_sym_6438 aux_sym_9620) (hG.aux_sym_582 5 g)

theorem aux_lem_30814 : auxDef_8525 := fun _ _ hL E g hτ =>
  ⟨(le_of_card_lem_12 E g hτ).1, (le_of_card_lem_12 E g hτ).2.trans (hL.le (aux_le_lem_100 hL.1 g) (by norm_num))⟩

end aux_sym_5167.V.AuxNs1934.AuxNs228
