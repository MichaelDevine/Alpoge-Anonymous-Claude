module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

namespace ArtinGaloisNs148

open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48)

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

theorem deriv_tot_deg_lt_of_mvpoly_poly_lem_2 {R σ : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m, hm, IsPolyCoeffNatDegLePred6⟩ := Finset.exists_mem_eq_sup (pderiv i p).support (support_nonempty.mpr h)
    (fun m => m.sum fun _ e => e)
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply mem_support_iff.mp hm
    rw [coeff_pderiv, h0, zero_mul]
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  have : (pderiv i p).totalDegree = m.sum fun _ e => e := IsPolyCoeffNatDegLePred6
  omega

theorem coeff_eq_of_mvpoly_poly_lem_234 {K ι : Type} [Field K] [CharZero K] (F : MvPolynomial ι K)
    (h : ∀ i, pderiv i F = 0) : F = C (F.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun j => (hcon j).symm)
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have h1 : (pderiv i F).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      exact absurd h2 (Nat.cast_add_one_ne_zero _)

variable {K ι β : Type} [Field K] [CharZero K] (b : β → K) (z : ι → K)

omit [CharZero K] in
theorem mvpoly_poly_eq_lem_1934 (H : MvPolynomial (ι ⊕ β) ℤ) :
    aeval z (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = aeval (Sum.elim z b) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v h =>
    rw [map_mul, map_mul, map_mul, h, aeval_X, aeval_X]
    cases v <;> simp

theorem mvpoly_poly_inj_prop_lem_10 (hb : AlgebraicIndependent ℚ b) :
    Function.Injective (aeval (Sum.elim X (C ∘ b)) : MvPolynomial (ι ⊕ β) ℤ →ₐ[ℤ] MvPolynomial ι K) := by
  have h_step_hyp_47588 : Function.Injective (aeval b : MvPolynomial β ℤ →ₐ[ℤ] K) :=
    hb.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have heq : ∀ H : MvPolynomial (ι ⊕ β) ℤ,
      aeval (Sum.elim X (C ∘ b)) H = map (aeval b).toRingHom (sumRingEquiv ℤ ι β H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v h => cases v <;> simp [h, sumRingEquiv_X_inl, sumRingEquiv_X_inr]
  intro H H' hH
  rw [heq, heq] at hH
  exact (sumRingEquiv ℤ ι β).injective (map_injective _ h_step_hyp_47588 hH)

theorem mvpoly_poly_deriv_exists_lem_28 (H : MvPolynomial (ι ⊕ β) ℤ) (hψ : (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0)
    (hw : aeval (Sum.elim z b) H = 0) : (∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0) ∨
      ∃ i, (aeval (Sum.elim X (C ∘ b)) (pderiv (Sum.inl i) H) : MvPolynomial ι K) ≠ 0 ∧
        aeval (Sum.elim z b) (pderiv (Sum.inl i) H) = 0 := by
  by_cases hex : ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0
  · exact Or.inl hex
  push Not at hex
  right
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have hz : ∀ i, pderiv i (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = 0 := fun i => by
    rw [← aeval_sumElim_pderiv_inl]
    by_contra coeff_ne_zero_of_val_lem
    exact core_arithmetic_eq_lem_7230 i coeff_ne_zero_of_val_lem (hex i)
  have hC := coeff_eq_of_mvpoly_poly_lem_234 _ hz
  have hcomp := mvpoly_poly_eq_lem_1934 b z H
  rw [hw, hC, aeval_C] at hcomp
  apply hψ
  rw [hC]
  simpa using hcomp

theorem deriv_exists_of_mvpoly_poly_lem_8 (n : ℕ) : ∀ H : MvPolynomial (ι ⊕ β) ℤ, H.totalDegree ≤ n →
    (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0 → aeval (Sum.elim z b) H = 0 →
      ∃ Q : MvPolynomial (ι ⊕ β) ℤ, Q.totalDegree ≤ n ∧ mvpolyPolySuppDef_48 Q ≤ n ^ n * mvpolyPolySuppDef_48 H ∧
        aeval (Sum.elim z b) Q = 0 ∧ ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) Q) ≠ 0 := by
  induction n with
  | zero =>
    intro H IsPolyCoeffNatDegLePred6 hψ hw
    rcases mvpoly_poly_deriv_exists_lem_28 b z H hψ hw with hex | ⟨i, hψ', -⟩
    · exact ⟨H, IsPolyCoeffNatDegLePred6, by simp, hw, hex⟩
    · exfalso
      have coeff_ne_zero_of_val_lem : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have := deriv_tot_deg_lt_of_mvpoly_poly_lem_2 H _ coeff_ne_zero_of_val_lem
      omega
  | succ n ih =>
    intro H IsPolyCoeffNatDegLePred6 hψ hw
    rcases mvpoly_poly_deriv_exists_lem_28 b z H hψ hw with hex | ⟨i, hψ', hw'⟩
    · exact ⟨H, IsPolyCoeffNatDegLePred6, le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.succ_pos n)), hw, hex⟩
    · have coeff_ne_zero_of_val_lem : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have hlt := deriv_tot_deg_lt_of_mvpoly_poly_lem_2 H _ coeff_ne_zero_of_val_lem
      obtain ⟨Q, h_step_hyp_19510, h_nat_deg_hyp_20, h_mem_hyp_2872, hQi⟩ := ih _ (by omega) hψ' hw'
      refine ⟨Q, h_step_hyp_19510.trans (Nat.le_succ n), ?_, h_mem_hyp_2872, hQi⟩
      calc mvpolyPolySuppDef_48 Q ≤ n ^ n * mvpolyPolySuppDef_48 (pderiv (Sum.inl i) H) := h_nat_deg_hyp_20
        _ ≤ n ^ n * ((n + 1) * mvpolyPolySuppDef_48 H) := Nat.mul_le_mul_left _
            ((Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.deriv_tot_deg_le_of_mvpoly_poly_lem_8 H _).trans (Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6))
        _ ≤ (n + 1) ^ (n + 1) * mvpolyPolySuppDef_48 H := by
            rw [← mul_assoc, pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) n))

theorem supp_coeff_mem_of_mvpoly_poly_lem_152 {σ τ : Type} {φ : σ → τ} (hφ : Function.Injective φ) (Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename φ Q).support, ((rename φ Q).coeff a).natAbs = mvpolyPolySuppDef_48 Q := by
  classical
  rw [support_rename_of_injective hφ, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hφ h]
  simp only [coeff_rename_mapDomain φ hφ]
  rfl

theorem artin_galois_prop_lem_2700 {K ι γ : Type} [Field K] [CharZero K] (c : γ → K) (z : ι → K) (B : Set K)
    (hc : ∀ j, IsAlgebraic (Algebra.adjoin ℚ B) (c j)) (hz : AlgebraicIndependent (Algebra.adjoin ℚ B) z) :
    AlgebraicIndependent (gen c) z := by
  rw [gen, IntermediateField.algebraicIndependent_adjoin_iff]
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K) z :=
    hz.subalgebraAlgebraicClosure
  have hle : Algebra.adjoin ℚ (Set.range c) ≤
      (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K).restrictScalars ℚ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hc j
  rw [algebraicIndependent_iff] at hS ⊢
  intro p hp
  let φ : Algebra.adjoin ℚ (Set.range c) →+* Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K :=
    (Subalgebra.inclusion hle).toRingHom
  have hφ : Function.Injective φ := Subalgebra.inclusion_injective hle
  have h0 := hS (map φ p) (by rw [aeval_def, eval₂_map]; exact hp)
  exact map_injective φ hφ (by rw [h0, map_zero])

theorem polynomial_rings_le_lem_68 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ 2 ^ G' g := by
  obtain ⟨⟨hmono, h_finrank_le_hyp_142⟩, hlift⟩ := hL
  have hsq : ∀ x, (x + 2) ^ 2 ≤ G x := fun x =>
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ x + 2)).trans (h_finrank_le_hyp_142 x)
  have coreArithmeticDef_2274 : ∀ x, x ≤ G x := fun x => le_trans (by nlinarith) (hsq x)
  have h3 : G^[3] g ≤ G' g := by
    refine le_trans ?_ (hlift g)
    rw [show 99 = 3 + 96 from rfl, Function.iterate_add_apply]
    exact (hmono.iterate 3) (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 96 g)
  have he : G (G (2 * g)) ≤ G^[3] g := hmono (hmono (le_trans (by nlinarith) (hsq g)))
  have hee : G (2 * g) * G (2 * g) + G (2 * g) ≤ G (G (2 * g)) := le_trans (by nlinarith) (hsq _)
  refine ⟨(coreArithmeticDef_2274 _).trans (he.trans h3), ?_⟩
  calc G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ (2 ^ G (2 * g)) ^ G (2 * g) * 2 ^ G (2 * g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (G (2 * g) * G (2 * g) + G (2 * g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos (hee.trans (he.trans h3))

end ArtinGaloisNs148

open ArtinGaloisNs148 in
theorem artin_galois_eq_lem_1146 : IsArtinGaloisEqPred316 := by
  intro G G' hL hD E g γ ι _ _ c z hc hz h_lin_indep_not_hyp
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range c)
  obtain ⟨h_step_hyp_14088, h_subset_hyp_154, h_step_hyp_33780⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have : Finite B := ((Set.finite_range c).subset h_subset_hyp_154).to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  choose f hf using fun a : B => h_subset_hyp_154 a.2
  have hfinj : Function.Injective f := fun a a' h => Subtype.ext (by rw [← hf a, ← hf a', h])
  have hb : AlgebraicIndependent ℚ (Subtype.val : B → E.K) := h_step_hyp_14088
  have h_not_hyp_180 : ¬ AlgebraicIndependent ℚ (Sum.elim z (Subtype.val : B → E.K)) := by
    intro hw
    rw [AlgebraicIndependent.sumElim_iff, Subtype.range_coe] at hw
    exact h_lin_indep_not_hyp (artin_galois_prop_lem_2700 c z B (fun j => h_step_hyp_33780 _ ⟨j, rfl⟩) hw.2)
  have sumDef_588 : E.ConvexMeasureNs1988 (2 * g) (Sum.elim z (Subtype.val : B → E.K)) := by
    refine ⟨by have := hz.1; omega, ?_, fun l => ?_⟩
    · rw [Fintype.card_sum]
      have := Fintype.card_le_of_injective (α := {x // x ∈ B}) f hfinj
      have := hz.2.1
      have := hc.2.1
      omega
    · rcases l with i | a
      · exact artin_galois_prop_lem_3028 (by omega) (hz.2.2 i)
      · show AlgOfSize _ _ (a : E.K)
        rw [← hf a]
        exact artin_galois_prop_lem_3028 (by omega) (hc.2.2 (f a))
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_10776⟩ := hD E (2 * g) (ι ⊕ B) _ sumDef_588 h_not_hyp_180
  have hψ : (aeval (Sum.elim X (C ∘ (Subtype.val : B → E.K))) H : MvPolynomial ι E.K) ≠ 0 := fun h0 =>
    h_ne_zero_hyp_280 (mvpoly_poly_inj_prop_lem_10 _ hb (h0.trans (map_zero _).symm))
  obtain ⟨Q, h_step_hyp_19510, h_nat_deg_hyp_20, h_mem_hyp_2872, i, hQi⟩ := deriv_exists_of_mvpoly_poly_lem_8 _ z _ H h_step_hyp_60686.1 hψ h_step_hyp_10776
  set φ : ι ⊕ B → γ ⊕ ι := Sum.elim Sum.inr (Sum.inl ∘ f) with h_step_hyp_7710
  have hφ : Function.Injective φ :=
    Sum.inr_injective.sumElim (Sum.inl_injective.comp hfinj) fun _ _ => Sum.inr_ne_inl
  have hcomp : Sum.elim c z ∘ φ = Sum.elim z (Subtype.val : B → E.K) := by
    funext v
    cases v <;> simp [φ, hf]
  obtain ⟨IsPolyCoeffNatDegLePred6, hnorm⟩ := polynomial_rings_le_lem_68 hL g
  refine ⟨rename φ Q, ⟨(totalDegree_rename_le φ Q).trans (h_step_hyp_19510.trans IsPolyCoeffNatDegLePred6), ?_⟩, ?_, i, ?_⟩
  · rw [supp_coeff_mem_of_mvpoly_poly_lem_152 hφ]
    exact h_nat_deg_hyp_20.trans ((Nat.mul_le_mul_left _ h_step_hyp_60686.2).trans hnorm)
  · rw [aeval_rename, hcomp]
    exact h_mem_hyp_2872
  · rw [show (Sum.inr i : γ ⊕ ι) = φ (Sum.inl i) from rfl, pderiv_rename hφ, aeval_rename, hcomp]
    exact hQi

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
