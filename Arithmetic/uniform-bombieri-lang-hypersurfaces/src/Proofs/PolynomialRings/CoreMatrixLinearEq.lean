import Proofs.PolynomialRings.MilnorWoodComp

namespace Arithmetic2.MilnorWood.Core

section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma matrix_linear_eq_lem_4098 {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) :
    U.ComplexAnalyticNs154 fun z => f z + g z :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma schemes_curves_prop_of_matrix_lem_10 {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) :
    U.ComplexAnalyticNs154 fun z => f z * g z :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma mvpoly_poly_ideal_eq_lem_126 (U : MatrixLinearNs626 X n) : U.ComplexAnalyticNs154 fun _ => (0 : ℂ) :=
  fun _ _ _ => differentiableOn_const 0

private def mvpolyPolyIdealDef_172 (U : MatrixLinearNs626 X n) {r : ℕ} (g : Fin r → X → ℂ)
    (hP : ∀ c : MvPolynomial (Fin n) ℂ, U.ComplexAnalyticNs154 fun z => MvPolynomial.eval (U.p z) c) :
    Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ a : Fin r → X → ℂ, (∀ i, U.ComplexAnalyticNs154 (a i)) ∧
    ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z}
  add_mem' := by
    rintro Q₁ Q₂ ⟨a, ha, hQa⟩ ⟨b, hb, hQb⟩
    refine ⟨fun i z => a i z + b i z, fun i => matrix_linear_eq_lem_4098 (ha i) (hb i), fun z hz => ?_⟩
    simp only [map_add, hQa z hz, hQb z hz, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => 0, fun _ => mvpoly_poly_ideal_eq_lem_126 U, fun z _ => by simp⟩
  smul_mem' := by
    rintro c Q ⟨a, ha, hQa⟩
    refine ⟨fun i z => MvPolynomial.eval (U.p z) c * a i z, fun i => schemes_curves_prop_of_matrix_lem_10 (hP c) (ha i), fun z hz => ?_⟩
    simp only [smul_eq_mul, map_mul, hQa z hz, Finset.mul_sum, mul_assoc]

private lemma polynomial_rings_eq_lem_2060 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (c : ℂ) :
    U.MatrixLinearNs1264 fun _ => c :=
  (hM n X U hU).2.2.1 _ _ ((hM n X U hU).1 (MvPolynomial.C c)) fun x _ => by simp

private lemma polynomial_rings_eq_lem_1602 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f g : X → ℂ}
    (hf : U.MatrixLinearNs1264 f) (hg : U.MatrixLinearNs1264 g) : U.MatrixLinearNs1264 fun z => f z + g z :=
  ((hM n X U hU).2.1 f g hf hg).1

private lemma polynomial_rings_eq_lem_1782 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f g : X → ℂ}
    (hf : U.MatrixLinearNs1264 f) (hg : U.MatrixLinearNs1264 g) : U.MatrixLinearNs1264 fun z => f z * g z :=
  ((hM n X U hU).2.1 f g hf hg).2

private lemma matrix_linear_eq_lem_12052 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ}
    (hf : U.MatrixLinearNs1264 f) (k : ℕ) : U.MatrixLinearNs1264 fun z => f z ^ k := by
  induction k with
  | zero => simpa using polynomial_rings_eq_lem_2060 hM hU 1
  | succ k ih => simpa only [pow_succ] using polynomial_rings_eq_lem_1782 hM hU ih hf

private lemma mvpoly_poly_eq_lem_2526 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {s : X → ℂ}
    (hs : U.MatrixLinearNs1264 s) (R : Polynomial (MvPolynomial (Fin n) ℂ)) :
    U.MatrixLinearNs1264 fun z => R.eval₂ (MvPolynomial.eval (U.p z)) (s z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using polynomial_rings_eq_lem_1602 hM hU hp hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial] using
      polynomial_rings_eq_lem_1782 hM hU ((hM n X U hU).1 a) (matrix_linear_eq_lem_12052 hM hU hs k)

private lemma sum_eq_lem_1558 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {r : ℕ}
    (f : Fin r → X → ℂ) (hf : ∀ i, U.MatrixLinearNs1264 (f i)) : U.MatrixLinearNs1264 fun z => ∑ i, f i z := by
  have h := Finset.sum_induction (fun i => f i) U.MatrixLinearNs1264 (fun a b ha hb => polynomial_rings_eq_lem_1602 hM hU ha hb)
    ((hM n X U hU).2.2.1 _ _ (polynomial_rings_eq_lem_2060 hM hU 0) fun x _ => rfl) (s := Finset.univ) fun i _ => hf i
  exact (hM n X U hU).2.2.1 _ _ h fun x _ => by simp

end

private lemma sum_ne_zero_lem_24 {X : Type} {r : ℕ} (g : Fin r → X → ℂ) (F : Set X) (hF : F.Finite)
    (h : ∀ x ∈ F, ∃ i, g i x ≠ 0) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ i, c i * g i x ≠ 0 := by
  let q : X → Polynomial ℂ := fun x => ∑ i : Fin r, Polynomial.C (g i x) * Polynomial.X ^ (i : ℕ)
  have hq : ∀ x ∈ F, q x ≠ 0 := by
    intro x hx h0
    obtain ⟨i, hi⟩ := h x hx
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] at this
    exact hi this
  obtain ⟨t, ht⟩ := (hF.biUnion fun x hx => Polynomial.finite_setOfPred_isRoot (hq x hx)).exists_notMem
  refine ⟨fun i => t ^ (i : ℕ), fun x hx h0 => ht (Set.mem_biUnion hx ?_)⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem polynomial_rings_eq_lem_5114 : IsPolynomialRingsEqPred418 := by
  intro hL n r X _ U g hU hg
  have hM : IsMvpolyPolyProdExistsPred2 := hL.matrix_linear_prop_of_norm_lem_16
  have hP : ∀ c : MvPolynomial (Fin n) ℂ, U.ComplexAnalyticNs154 fun z => MvPolynomial.eval (U.p z) c :=
    fun c => ((hM n X U hU).1 c).1
  refine ⟨mvpolyPolyIdealDef_172 U g hP, ?_, fun Q hQ => hQ⟩
  ext ξ
  constructor
  · rintro ⟨z, ⟨hz, h_ne_zero_hyp_186⟩, rfl⟩
    refine ⟨hU.2.1 z hz, ?_⟩
    rintro Q ⟨a, -, hQa⟩
    rw [hQa z hz]
    simp [h_ne_zero_hyp_186]
  · rintro ⟨hΔ, hI⟩
    by_contra coeff_ne_zero_of_val_lem
    have h_step_hyp_26934 : ∀ x ∈ U.abs_le_lem_6 ξ, ∃ i, g i x ≠ 0 := by
      intro x hx
      by_contra h
      push Not at h
      exact coeff_ne_zero_of_val_lem ⟨x, ⟨hx.1, h⟩, hx.2⟩
    obtain ⟨c, hc⟩ := sum_ne_zero_lem_24 g (U.abs_le_lem_6 ξ) (hU.2.2.2 ξ) h_step_hyp_26934
    set h : X → ℂ := fun x => ∑ i, c i * g i x with h_def
    have hh : U.MatrixLinearNs1264 h :=
      sum_eq_lem_1558 hM hU _ fun i => polynomial_rings_eq_lem_1782 hM hU (polynomial_rings_eq_lem_2060 hM hU (c i)) (hg i)
    obtain ⟨a, P, hPa⟩ := (hM n X U hU).2.2.2.1 h hh
    set s : X → ℂ := fun z => MvPolynomial.eval (U.p z) U.Δ ^ a * h z with prop_fld_662
    have hs : U.MatrixLinearNs1264 s := polynomial_rings_eq_lem_1782 hM hU (matrix_linear_eq_lem_12052 hM hU ((hM n X U hU).1 U.Δ) a) hh
    set D : X → ℂ := fun z => P.divX.eval₂ (MvPolynomial.eval (U.p z)) (s z) with h_step_hyp_58814
    have hD : U.MatrixLinearNs1264 D := mvpoly_poly_eq_lem_2526 hM hU hs P.divX
    have hmem : P.coeff 0 ∈ mvpolyPolyIdealDef_172 U g hP := by
      refine ⟨fun i z => -(c i * (MvPolynomial.eval (U.p z) U.Δ ^ a * D z)), fun i => ?_, fun z hz => ?_⟩
      · have := polynomial_rings_eq_lem_1782 hM hU (polynomial_rings_eq_lem_2060 hM hU (-c i))
          (polynomial_rings_eq_lem_1782 hM hU (matrix_linear_eq_lem_12052 hM hU ((hM n X U hU).1 U.Δ) a) hD)
        exact fun O σ hσ => (this.1 O σ hσ).congr fun ξ _ => by simp
      · have witt_subspace_eq_zero_lem_174 : P.eval₂ (MvPolynomial.eval (U.p z)) (s z) = 0 := by
          rw [hPa (U.p z) (hU.2.1 z hz), finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 (U.p z))]
          exact Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset _).2 ⟨hz, rfl⟩) (by simp [s])
        have hsplit := congrArg (fun R => R.eval₂ (MvPolynomial.eval (U.p z)) (s z)) (Polynomial.X_mul_divX_add P)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hsplit
        rw [witt_subspace_eq_zero_lem_174] at hsplit
        have hcoeff : MvPolynomial.eval (U.p z) (P.coeff 0) = -(s z * D z) := by
          rw [h_step_hyp_58814]; linear_combination hsplit
        rw [hcoeff, prop_fld_662, h_def]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine absurd (hI _ hmem) ?_
    rw [← Polynomial.eval₂_at_zero, hPa ξ hΔ, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    simpa [hΔ] using hc x hx

end Arithmetic2.MilnorWood.Core
