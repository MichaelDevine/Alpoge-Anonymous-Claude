module
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix32
public import Proofs.MvPolynomial.MvpolyPolySubmoduleEq10
public import Proofs.Derivation.DerivationMvpolyMatrixEq35
public import Proofs.Matrix.MatrixDetComplexEq23
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def subalgebraComplexDef_4 (g M : ℕ) : Subalgebra ℂ (aux_sym_765 g) := Algebra.adjoin ℂ (aux_sym_7552 g M : Set (aux_sym_765 g))

structure AuxNs5899 (g M : ℕ) where
  coeff : optionDef_95 g → aux_sym_10374 g M → ℚ
  aux_sym_2425 : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • aux_sym_3115 (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (optionDef_95 g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    aux_sym_3115 M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • aux_sym_3115 (g := g) M b) (Q (m - i)) * aux_sym_3115 M a ^ i = 0

def AuxNs5899.aux_sym_198 {M : ℕ} (N : AuxNs5899 g M) (i : optionDef_95 g) : aux_sym_765 g :=
  ∑ a, (N.coeff i a : ℂ) • aux_sym_3115 M a

private theorem mvpoly_aeval_lem_2 {σ : Type*} (y : σ → aux_sym_765 g) (hy : ∀ i, AuxNs6355 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : AuxNs6355 k (MvPolynomial.aeval y P) := by
  classical
  have aux_sym_5406 : ∀ i (e : ℕ), AuxNs6355 e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using alg_hom_complex_lem_23 (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have aux_sym_8200 : ∀ (m : σ →₀ ℕ) (s : Finset σ), AuxNs6355 (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using alg_hom_complex_lem_23 (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (aux_sym_5406 a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (AuxNs6355 k) (fun _ _ ha hb => ha.add hb) (aux_lem_19906 k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (alg_hom_complex_lem_23 (g := g) (P.coeff m)).mul (aux_sym_8200 m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem mvpoly_aeval_eq_zero_of_complex_lem (M : ℕ) (P : MvPolynomial (aux_sym_10374 g M) ℂ)
    (hP : MvPolynomial.aeval (aux_sym_3115 (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (aux_sym_3115 (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, AuxNs6355 d (MvPolynomial.aeval (aux_sym_3115 (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    mvpoly_aeval_lem_2 _ (aux_lem_8698 M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (aux_sym_3115 (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact eq_zero_of_finset_sum_lem_5 hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem card_le_of_mvpoly_complex_lem {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have aux_sym_1515 : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have h_step_6147 : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', aux_sym_1515]
  have aux_sym_3246 : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h_step_6147 j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem complex_exists_lem_18 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => aux_sym_3115 (g := g) M (f s) := by
  obtain ⟨K, -, aux_sym_8976⟩ := matrix_complex_le_lem_22 g hL.aux_lem_7816
  obtain ⟨C, hC, h_step_48674⟩ := aux_sym_8976 M hL.aux_sym_233 hL.aux_lem_2385
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.aux_lem_20195 le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (h_step_48674 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, auxDef_8630 M (Γ.act (matrixComplexSumDef_14 t)) f ≠ 0 := by
    by_contra! H
    have h0 : auxDef_8630 M (Γ.act (matrixComplexSumDef_14 t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := eq_of_matrix_complex_lem_290 hΓ.1 1
  have aux_sym_4336 : auxDef_10476 M f ≠ 0 := by
    intro h0
    have h := aux_eq_lem_10688 M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have h_step_4656 : AuxNs6910.aux_sym_343 (fun s => aux_sym_3115 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply aux_sym_4336
    rw [auxDef_10476, cardDef_99, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (aux_sym_1936 g : Set (optionDef_95 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_complex_lem hx hy ha hb hab
  exact ⟨f, AuxNs6910.complex_lem_362 hconv.isPreconnected h_step_4656⟩

theorem aux_nonempty_lem_73 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    Nonempty (AuxNs5899 g M) := by
  classical
  have aux_sym_6778 := aux_lem_30640 hL
  obtain ⟨f, hf⟩ := complex_exists_lem_18 hL
  obtain ⟨r, l, hind, hint⟩ :=
    mvpoly_complex_eq_zero_lem_14 (aux_sym_3115 (g := g) M) (mvpoly_aeval_eq_zero_of_complex_lem M)
  have hle : r ≤ Fintype.card (optionDef_95 g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • aux_sym_3115 (g := g) M a ∈ aux_sym_7552 g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (aux_sym_4061 M a) _
    let v : Fin r → aux_sym_7552 g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (aux_sym_7552 g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans aux_sym_6778
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have aux_sym_1561 : Fintype.card (optionDef_95 g) ≤ r := by
    refine card_le_of_mvpoly_complex_lem (aux_sym_3115 (g := g) M) (fun i => ∑ j, (l i j : ℂ) • aux_sym_3115 (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (optionDef_95 g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : optionDef_95 g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem aux_le_lem_5174 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (AuxNs5899 g M) := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => aux_nonempty_lem_73 (h_step_7816 M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
