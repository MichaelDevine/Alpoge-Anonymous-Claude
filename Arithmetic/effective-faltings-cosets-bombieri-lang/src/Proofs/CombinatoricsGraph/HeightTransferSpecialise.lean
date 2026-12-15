module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

variable {σ : Type}

private def specialise {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem artin_galois_eq_of_mvpoly_poly_lem_82 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (specialise y H).eval x = aeval (fun o : Option σ => o.elim x y) H := by
  have key : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) = (aeval fun o : Option σ => o.elim x y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun key H

private theorem combinatorics_graph_ne_zero_of_mvpoly_poly_lem_8 {K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : specialise y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro h
  apply hH
  apply (optionEquivLeft ℤ σ).injective
  rw [map_zero]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_zero]
  exact h

private theorem nat_deg_le_of_mvpoly_poly_lem_44 {K : Type} [Field K] (y : σ → K) {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded2 g H) : (specialise y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans (CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 hH).1

private def polynomialRingsDef_1234 (g : ℕ) (m : σ → Fin (g + 1)) [Finite σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

private theorem coeff_le_of_mvpoly_poly_lem_60 {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded2 g H) (d : σ →₀ ℕ) :
    (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.mp hd]
    simp

private theorem mvpoly_poly_ncard_le_lem_2 (g : ℕ) [Fintype σ] [DecidableEq σ] :
    {H : MvPolynomial σ ℤ | Bounded2 g H}.Finite ∧
      {H : MvPolynomial σ ℤ | Bounded2 g H}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ card σ := by
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (polynomialRingsDef_1234 g m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | Bounded2 g H}, ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (polynomialRingsDef_1234 g m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast coeff_le_of_mvpoly_poly_lem_60 hH (polynomialRingsDef_1234 g m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | Bounded2 g H} := by
    intro H hH H' h_lt_hyp_1960 h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : polynomialRingsDef_1234 g (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [polynomialRingsDef_1234]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, Bounded2 g P → P.coeff d = 0 := by
        intro P hP
        apply notMem_support_iff.mp
        intro hmem
        have := (CombinatoricsGraphNs518.tot_deg_le_of_mvpoly_poly_lem_256 P hmem i).trans hP.1
        omega
      rw [zero H hH, zero H' h_lt_hyp_1960]
  have hT : (T : Set ((σ → Fin (g + 1)) → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr maps)) inj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn ψ maps inj hT).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    Fintype.card_fun, Fintype.card_fin]
  congr 1
  have h2 : (2 : ℤ) ^ g = ((2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  omega

private theorem ncard_abs_le_lem_30 (E : ArtinGaloisNs758) (g : ℕ) (hτ : card E.τ ≤ g) :
    {f | AlgOfSize g E.y f}.Finite ∧ {f | AlgOfSize g E.y f}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
  classical
  obtain ⟨hB, hcard⟩ := mvpoly_poly_ncard_le_lem_2 (σ := Option E.τ) g
  set R : Finset E.K := hB.toFinset.biUnion fun H => (specialise E.y H).roots.toFinset
  have sub : {f | AlgOfSize g E.y f} ⊆ R := by
    rintro f ⟨H, h_ne_zero_hyp_280, hH, hf⟩
    simp only [R, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, exists_prop]
    refine ⟨H, hH, (Polynomial.mem_roots (combinatorics_graph_ne_zero_of_mvpoly_poly_lem_8 E.indep h_ne_zero_hyp_280)).mpr ?_⟩
    rw [Polynomial.IsRoot.def, artin_galois_eq_of_mvpoly_poly_lem_82]
    exact hf
  refine ⟨R.finite_toSet.subset sub, ?_⟩
  calc {f | AlgOfSize g E.y f}.ncard ≤ R.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub R.finite_toSet
    _ ≤ ∑ H ∈ hB.toFinset, (specialise E.y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ hB.toFinset.card * g := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro H hH
        rw [Set.Finite.mem_toFinset] at hH
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nat_deg_le_of_mvpoly_poly_lem_44 E.y hH))
    _ ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hB]
        refine hcard.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
        rw [Fintype.card_option]
        omega

private theorem matrix_linear_prop_of_poly_inj_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g ≤ G^[6] g := by
  have l1 : g ≤ G^[1] g := hG.core_arithmetic_le_lem_262 1 g
  have matrix_linear_le_lem_2040 : 1 ≤ G^[1] g := by have := hG.artin_galois_le_lem_3310 1 g; omega
  have t2 : 2 ≤ G^[2] g := by have := hG.artin_galois_le_lem_3310 2 g; omega
  have p2 : 2 ^ g ≤ G^[2] g := hG.core_arithmetic_le_lem_770 l1
  have abelian_heights_eq_lem_2914 : 2 * 2 ^ g ≤ G^[3] g := hG.tensor_liouville_le_lem_8 t2 p2
  have polynomial_rings_le_lem_1128 : 2 * 2 ^ g + 1 ≤ G^[4] g := hG.log_le_lem_14 abelian_heights_eq_lem_2914 (hG.up matrix_linear_le_lem_2040 (by norm_num))
  have s2 : g + 1 ≤ G^[2] g := hG.log_le_lem_14 l1 matrix_linear_le_lem_2040
  have core_arithmetic_exists_lem_1208 : (g + 1) ^ (g + 1) ≤ G^[4] g := hG.up (hG.artin_galois_le_of_nat_deg_lem s2 s2) (by norm_num)
  exact hG.tensor_liouville_le_lem_8 (hG.artin_galois_le_of_nat_deg_lem polynomial_rings_le_lem_1128 core_arithmetic_exists_lem_1208) (hG.core_arithmetic_le_lem_262 5 g)

theorem combinatorics_graph_eq_lem_5880 : IsPolynomialRingsEqPred992 := fun _ _ hL E g hτ =>
  ⟨(ncard_abs_le_lem_30 E g hτ).1, (ncard_abs_le_lem_30 E g hτ).2.trans (hL.le (matrix_linear_prop_of_poly_inj_lem hL.1 g) (by norm_num))⟩

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
