import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section

namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma mvpoly_poly_eq_lem_864 {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_128 {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      mvpoly_poly_eq_lem_864 (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have witt_subspace_eq_zero_lem_174 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) witt_subspace_eq_zero_lem_174
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1320 {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have h_step_hyp_38134 : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := h_step_hyp_38134 P
  refine ⟨_, fun hS => h0 ?_, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  have core_arithmetic_eq_lem_7230 : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, hS, map_zero]
  have h_le_hyp_14620 : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, mvpoly_poly_eq_lem_864 hP, core_arithmetic_eq_lem_7230, mul_zero, mul_zero]
  rcases mul_eq_zero.mp h_le_hyp_14620 with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_78 {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', mvpoly_poly_eq_lem_864 (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := matrix_linear_eq_of_mvpoly_poly_lem_12 (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12 z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

private lemma polynomial_rings_mem_lem_90 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma polynomial_rings_subset_lem_26 (hL2 : ArtinGaloisNs94) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (X : Set (ArtinGaloisNs1088 g)) :
    X ⊆ abelian_heights_le_lem_94 Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have matrix_linear_le_lem_796 : combinatoricsGraphDef_32 ((1 : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = 1 := by
    simp [combinatoricsGraphDef_32]
  rw [h1, matrix_linear_le_lem_796, (h3 x).1]

private lemma polynomial_rings_eq_zero_lem_466 (hA2 : MatrixLinearNs2) (hL : ConvexMeasureCellNs8 g M 𝒯) {X : Set (ArtinGaloisNs1088 g)} (hX : X ⊆ absDef_314 g)
    {f : ArtinGaloisNs1088 g → ℂ} (hf : f ∈ artinGaloisDef_872 M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') P = 0 := h τ' hτ'
  change eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ')) P = 0
  rw [hs, mvpoly_poly_eq_lem_864 hP, h', mul_zero]

private lemma polynomial_rings_eq_zero_lem_86 (hA2 : MatrixLinearNs2) (val_fld_2980 : MatrixLinearNs2338) (val_fld_5760 : MatrixLinearNs224) (h_step_hyp_51472 : MatrixLinearNs2604) (hL : ConvexMeasureCellNs8 g M 𝒯)
    {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ) :
    ∀ f ∈ artinGaloisDef_872 M, ∀ f' ∈ artinGaloisDef_872 M, (∀ x ∈ submoduleAbsDef 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ submoduleAbsDef 𝔩 τ, f x = 0) ∨ ∀ x ∈ submoduleAbsDef 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' mvpoly_poly_tot_deg_le_lem_206
  obtain ⟨D, Φ, hΦ⟩ := val_fld_2980 g 𝔩 τ hN
  have hws : submoduleAbsDef 𝔩 τ ⊆ absDef_314 g := fun x hx => hx.1
  have h_dvd_hyp_98 := (h_step_hyp_51472 g M 𝒯 hL (submoduleAbsDef 𝔩 τ) τ (finrankDef_12 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ artinGaloisDef_872 M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact h_dvd_hyp_98 _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).artin_galois_prop_lem_1672
  have hmem : ∀ w ∈ D, Φ w ∈ submoduleAbsDef 𝔩 τ := fun w hw => hΦ.IsAbsExistsPred156 ▸ Set.mem_image_of_mem Φ hw
  have core_arithmetic_eq_lem_7230 : ∀ (h : ArtinGaloisNs1088 g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ submoduleAbsDef 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.IsAbsExistsPred156] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (val_fld_5760 (finrankDef_12 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => mvpoly_poly_tot_deg_le_lem_206 _ (hmem w hw)) with h | h
  · exact Or.inl (core_arithmetic_eq_lem_7230 f h)
  · exact Or.inr (core_arithmetic_eq_lem_7230 f' h)

private lemma polynomial_rings_prop_lem_252 (hL2 : ArtinGaloisNs94) (hA2 : MatrixLinearNs2) (h_step_hyp_46340 : IsDiffAbsExistsPred) (hL : ConvexMeasureCellNs8 g M 𝒯) {𝔩 : Lie g}
    {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ) : Closed2 (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) := by
  have hws : submoduleAbsDef 𝔩 τ ⊆ absDef_314 g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ artinGaloisDef_872 M ∧ ∀ x ∈ submoduleAbsDef 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨polynomial_rings_mem_lem_90 hL2 γ (hws hτ'),
      fun f hf => polynomial_rings_eq_zero_lem_466 hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := h_step_hyp_46340 g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := cone_2 (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) (fun e : Empty => e.elim)) (submoduleAbsDef 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : MatrixLinearNs1568 g M ⊕ Empty → ℂ := Sum.elim (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (MatrixLinearNs1568 g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have h_step_hyp_40060 : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have h_step_hyp_53132 : ∀ z : MatrixLinearNs1568 g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P) ∈ artinGaloisDef_872 M := ⟨k, P, h_step_hyp_40060, fun _ => Set.mem_univ _, rfl⟩
        have h_mem_hyp_1406 : ∀ x' ∈ submoduleAbsDef 𝔩 τ, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x') P = 0 := by
          intro x' hx'
          rw [h_step_hyp_53132]
          refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_128 A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, h_mem_hyp_1406⟩
        rw [h_step_hyp_53132] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, h_ne_zero_hyp_318⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using h_ne_zero_hyp_318⟩
    have coreArithmeticDef_1500 : ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, h_mem_hyp_1456⟩ := hB.sep τ' (hws hτ') x hx coreArithmeticDef_1500
    exact ⟨γ, hγ, τ', hτ', h_mem_hyp_1456⟩

private lemma polynomial_rings_prop_lem_642 (hL2 : ArtinGaloisNs94) (val_fld_5750 : MatrixLinearNs2856) (hA2 : MatrixLinearNs2) (val_fld_2980 : MatrixLinearNs2338) (val_fld_5760 : MatrixLinearNs224) (h_step_hyp_51472 : MatrixLinearNs2604)
    (h_step_hyp_46340 : IsDiffAbsExistsPred) (hL : ConvexMeasureCellNs8 g M 𝒯) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ) :
    Subvariety (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) := by
  have hws : submoduleAbsDef 𝔩 τ ⊆ absDef_314 g := fun x hx => hx.1
  have hsub := polynomial_rings_subset_lem_26 hL2 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)
  have h_mem_hyp_3038 : ∀ x ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ), x ∈ absDef_314 g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact polynomial_rings_mem_lem_90 hL2 γ (hws hτ')
  refine ⟨polynomial_rings_prop_lem_252 hL2 hA2 h_step_hyp_46340 hL hN, ⟨τ, hsub (val_fld_5750 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨IsPolynomialRingsEqPred130, hTY, rfl⟩ ⟨IsMeasurableAbsEqZeroPred2, h_le_hyp_10418, rfl⟩ h_step_hyp_5020
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, h_eq_hyp_6694⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at h_eq_hyp_6694 hx₂'
  obtain ⟨f, h_step_hyp_53186, hf₁⟩ := h_eq_hyp_6694 (h_mem_hyp_3038 x₁ hx₁)
  obtain ⟨f', h_lin_indep_hyp_18, hf₂⟩ := hx₂' (h_mem_hyp_3038 x₂ hx₂)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ x ∈ submoduleAbsDef 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases h_step_hyp_5020 (hsub hx) with h | h
    · rw [h.2 f h_step_hyp_53186, zero_mul]
    · rw [h.2 f' h_lin_indep_hyp_18, mul_zero]
  rcases polynomial_rings_eq_zero_lem_86 hA2 val_fld_2980 val_fld_5760 h_step_hyp_51472 hL hN f (hTY h_step_hyp_53186) f' (h_le_hyp_10418 h_lin_indep_hyp_18) mvpoly_poly_tot_deg_le_lem_206 with h | h
  · exact hf₁ (polynomial_rings_eq_zero_lem_466 hA2 hL hws (hTY h_step_hyp_53186) h x₁ hx₁)
  · exact hf₂ (polynomial_rings_eq_zero_lem_466 hA2 hL hws (h_le_hyp_10418 h_lin_indep_hyp_18) h x₂ hx₂)

private lemma polynomial_rings_not_lem_30 (hA2 : MatrixLinearNs2) (h_step_hyp_17852 : PolynomialRingsNs2220) (hL : ConvexMeasureCellNs8 g M 𝒯) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g}
    (hN : ArtinGaloisNs1668 𝔩 τ) (c₀ : MatrixLinearNs1568 g M) (j : Fin (finrankDef_12 𝔩 τ + 1) → MatrixLinearNs1568 g M) :
    ¬ F.MatrixLinearNs2376 (F.mvpolyPolyIdealDef_66 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have sumDef_264 : ∀ i : MatrixLinearNs1568 g M, NormStruct20 M 1 (fun x => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := h_step_hyp_17852 g M 𝒯 hL 𝔩 τ hN (MatrixLinearNs1568 g M) (fun _ => 1) (fun i x => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x i) sumDef_264
  let q : Fin (finrankDef_12 𝔩 τ + 1 + 1) → MvPolynomial (MatrixLinearNs1568 g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, h_step_hyp_14068, hR⟩ := hrel q
  let C' : Set (Fin (finrankDef_12 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' cone_2 (fun _ : MatrixLinearNs1568 g M => 1) (fun i x => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x i) (submoduleAbsDef 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : MatrixLinearNs1568 g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have supp_deg_mem_lem : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have h_step_hyp_58062 : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply h_step_hyp_14068
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1320 (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.mvpolyPolyIdealDef_66, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨h_eq_hyp_5250, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply polynomial_rings_eq_zero_of_mvpoly_poly_lem_128 C' supp_deg_mem_lem h_step_hyp_58062 k
  refine ⟨(matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x c₀)⁻¹ • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := h_eq_hyp_5250
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.linear_recurrence_le_lem, div_eq_inv_mul]

private lemma polynomial_rings_exists_lem_848 (hL2 : ArtinGaloisNs94) (hA2 : MatrixLinearNs2) (val_fld_2980 : MatrixLinearNs2338) (h_step_hyp_51472 : MatrixLinearNs2604) (h_step_hyp_36170 : MatrixLinearNs1014)
    (hL : ConvexMeasureCellNs8 g M 𝒯) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ) :
    ∃ (c₀ : MatrixLinearNs1568 g M) (j : Fin (finrankDef_12 𝔩 τ) → MatrixLinearNs1568 g M),
      (∃ x ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ), matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x c₀ ≠ 0) ∧
        F.MatrixLinearNs2376 (F.mvpolyPolyIdealDef_66 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := val_fld_2980 g 𝔩 τ hN
  obtain ⟨h_step_hyp_59684, h_step_hyp_35612⟩ := h_step_hyp_51472 g M 𝒯 hL (submoduleAbsDef 𝔩 τ) τ (finrankDef_12 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : submoduleAbsDef 𝔩 τ ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ) := polynomial_rings_subset_lem_26 hL2 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)
  obtain ⟨r, hr, h_finrank_le_hyp_54⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (finrankDef_12 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply h_finrank_le_hyp_54
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (finrankDef_12 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ submoduleAbsDef 𝔩 τ := fun w hw =>
    hch.IsAbsExistsPred156 ▸ Set.mem_image_of_mem Φ (htail w hw)
  have h_step_hyp_55310 : ∀ i : MatrixLinearNs1568 g M, DifferentiableOn ℂ (fun v => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).artin_galois_prop_lem_1672
    have h' : IsDiffOnDiffMatrixMemPred (fun τ' : ArtinGaloisNs1088 g => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' i) := by simpa only [eval_X] using h
    exact h_step_hyp_59684 _ h'
  have h_diff_hyp_50 : Differentiable ℂ (fun w : Fin (finrankDef_12 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (finrankDef_12 𝔩 τ + 1) → ℂ => (1 + w 0) • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (h_step_hyp_55310 i).comp h_diff_hyp_50.differentiableOn htail
  obtain ⟨j, hj⟩ := h_step_hyp_36170 (finrankDef_12 𝔩 τ + 1) (MatrixLinearNs1568 g M) _ r hr hdiff (h_step_hyp_35612 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (finrankDef_12 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, h_ne_zero_hyp_280, hH⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_78 h0
    refine h_ne_zero_hyp_280 (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have core_arithmetic_eq_lem_15176 := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.linear_recurrence_le_lem (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact core_arithmetic_eq_lem_15176
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.linear_recurrence_le_lem]
    exact mul_div_mul_left _ _ hw0

private lemma polynomial_rings_eq_lem_2764 (hL2 : ArtinGaloisNs94) (val_fld_5750 : MatrixLinearNs2856) (hA2 : MatrixLinearNs2) (val_fld_2980 : MatrixLinearNs2338) (val_fld_5760 : MatrixLinearNs224) (h_step_hyp_17852 : PolynomialRingsNs2220)
    (h_step_hyp_51472 : MatrixLinearNs2604) (h_step_hyp_36170 : MatrixLinearNs1014) (h_step_hyp_46340 : IsDiffAbsExistsPred) (val_fld_2890 : ArtinGaloisStruct8) (hK1 : F.CoreArithmeticNs124) (hK2 : F.CoreArithmeticNs234) (h_le_hyp_3118 : F.ArtinGaloisStruct496)
    (hL : ConvexMeasureCellNs8 g M 𝒯) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ) :
    dim (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) = finrankDef_12 𝔩 τ := by
  have hsub := polynomial_rings_prop_lem_642 hL2 val_fld_5750 hA2 val_fld_2980 val_fld_5760 h_step_hyp_51472 h_step_hyp_46340 hL hN
  have h_step_hyp_7400 : F.Subvariety (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) := hsub
  have absDef_164 := val_fld_2890 g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := polynomial_rings_exists_lem_848 hL2 hA2 val_fld_2980 h_step_hyp_51472 h_step_hyp_36170 hL hN
  have hdim := (h_le_hyp_3118 (ArtinGaloisNs1088 g) (MatrixLinearNs1568 g M) (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) 𝒯 absDef_164).2 _ c₀ h_step_hyp_7400 hx
  have hprime := (((hK2 (ArtinGaloisNs1088 g) (MatrixLinearNs1568 g M) (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) 𝒯 absDef_164).2 c₀).1 _ h_step_hyp_7400 hx).1
  have hrank := (hK1 (MatrixLinearNs1568 g M) _ hprime).1
  change F.dim (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (finrankDef_12 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact polynomial_rings_not_lem_30 hA2 h_step_hyp_17852 hL hN c₀ j' hj'

end MatrixLinearNs2372

theorem MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_eq_lem_3396 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.MatrixLinearNs2338 → MatrixLinearNs2372.MatrixLinearNs224 → MatrixLinearNs2372.PolynomialRingsNs2220 → MatrixLinearNs2372.MatrixLinearNs2604 → MatrixLinearNs2372.MatrixLinearNs1014 → MatrixLinearNs2372.IsDiffAbsExistsPred → MatrixLinearNs2372.ArtinGaloisStruct8 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 := by
  intro hL2 val_fld_5750 hA2 val_fld_2980 val_fld_5760 h_step_hyp_17852 h_step_hyp_51472 h_step_hyp_36170 h_step_hyp_46340 val_fld_2890 hK1 hK2 h_le_hyp_3118 g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨MatrixLinearNs2372.polynomial_rings_prop_lem_642 hL2 val_fld_5750 hA2 val_fld_2980 val_fld_5760 h_step_hyp_51472 h_step_hyp_46340 hL hN,
      MatrixLinearNs2372.polynomial_rings_eq_lem_2764 hL2 val_fld_5750 hA2 val_fld_2980 val_fld_5760 h_step_hyp_17852 h_step_hyp_51472 h_step_hyp_36170 h_step_hyp_46340 val_fld_2890 hK1 hK2 h_le_hyp_3118 hL hN⟩,
    fun 𝔩 τ hN => MatrixLinearNs2372.polynomial_rings_eq_zero_lem_86 hA2 val_fld_2980 val_fld_5760 h_step_hyp_51472 hL hN⟩
