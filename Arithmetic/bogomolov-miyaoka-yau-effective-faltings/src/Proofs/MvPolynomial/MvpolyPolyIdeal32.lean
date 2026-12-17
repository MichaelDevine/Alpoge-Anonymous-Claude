import Proofs.Measure.MeasureIntermediateFieldMvpoly8

namespace aux_sym_5167.aux_sym_7962.Core

section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma aux_lem_9683 {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) :
    U.aux_sym_8435 fun z => f z + g z :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma aux_sym_8660 {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) :
    U.aux_sym_8435 fun z => f z * g z :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma aux_lem_29515 (U : aux_sym_2191 X n) : U.aux_sym_8435 fun _ => (0 : ℂ) :=
  fun _ _ _ => differentiableOn_const 0

private def mvpolyIdealComplexDef_56 (U : aux_sym_2191 X n) {r : ℕ} (g : Fin r → X → ℂ)
    (hP : ∀ c : MvPolynomial (Fin n) ℂ, U.aux_sym_8435 fun z => MvPolynomial.eval (U.p z) c) :
    Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ a : Fin r → X → ℂ, (∀ i, U.aux_sym_8435 (a i)) ∧
    ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z}
  add_mem' := by
    rintro Q₁ Q₂ ⟨a, ha, hQa⟩ ⟨b, hb, hQb⟩
    refine ⟨fun i z => a i z + b i z, fun i => aux_lem_9683 (ha i) (hb i), fun z hz => ?_⟩
    simp only [map_add, hQa z hz, hQb z hz, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => 0, fun _ => aux_lem_29515 U, fun z _ => by simp⟩
  smul_mem' := by
    rintro c Q ⟨a, ha, hQa⟩
    refine ⟨fun i z => MvPolynomial.eval (U.p z) c * a i z, fun i => aux_sym_8660 (hP c) (ha i), fun z hz => ?_⟩
    simp only [smul_eq_mul, map_mul, hQa z hz, Finset.mul_sum, mul_assoc]

private lemma of_complex_lem_250 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) (c : ℂ) :
    U.AuxNs3221 fun _ => c :=
  (hM n X U hU).2.2.1 _ _ ((hM n X U hU).1 (MvPolynomial.C c)) fun x _ => by simp

private lemma aux_lem_7519 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {f g : X → ℂ}
    (hf : U.AuxNs3221 f) (hg : U.AuxNs3221 g) : U.AuxNs3221 fun z => f z + g z :=
  ((hM n X U hU).2.1 f g hf hg).1

private lemma aux_lem_8303 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {f g : X → ℂ}
    (hf : U.AuxNs3221 f) (hg : U.AuxNs3221 g) : U.AuxNs3221 fun z => f z * g z :=
  ((hM n X U hU).2.1 f g hf hg).2

private lemma aux_lem_28605 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {f : X → ℂ}
    (hf : U.AuxNs3221 f) (k : ℕ) : U.AuxNs3221 fun z => f z ^ k := by
  induction k with
  | zero => simpa using of_complex_lem_250 hM hU 1
  | succ k ih => simpa only [pow_succ] using aux_lem_8303 hM hU ih hf

private lemma mvpoly_eval_of_poly_lem_9 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {s : X → ℂ}
    (hs : U.AuxNs3221 s) (R : Polynomial (MvPolynomial (Fin n) ℂ)) :
    U.AuxNs3221 fun z => R.eval₂ (MvPolynomial.eval (U.p z)) (s z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using aux_lem_7519 hM hU hp hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial] using
      aux_lem_8303 hM hU ((hM n X U hU).1 a) (aux_lem_28605 hM hU hs k)

private lemma sum_of_complex_lem_22 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {r : ℕ}
    (f : Fin r → X → ℂ) (hf : ∀ i, U.AuxNs3221 (f i)) : U.AuxNs3221 fun z => ∑ i, f i z := by
  have h := Finset.sum_induction (fun i => f i) U.AuxNs3221 (fun a b ha hb => aux_lem_7519 hM hU ha hb)
    ((hM n X U hU).2.2.1 _ _ (of_complex_lem_250 hM hU 0) fun x _ => rfl) (s := Finset.univ) fun i _ => hf i
  exact (hM n X U hU).2.2.1 _ _ h fun x _ => by simp

end

private lemma complex_sum_ne_zero_lem_2 {X : Type} {r : ℕ} (g : Fin r → X → ℂ) (F : Set X) (hF : F.Finite)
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

theorem aux_lem_22932 : auxDef_4042 := by
  intro hL n r X _ U g hU hg
  have hM : mvpolyPolyComplexDef_9 := hL.aux_sym_11016
  have hP : ∀ c : MvPolynomial (Fin n) ℂ, U.aux_sym_8435 fun z => MvPolynomial.eval (U.p z) c :=
    fun c => ((hM n X U hU).1 c).1
  refine ⟨mvpolyIdealComplexDef_56 U g hP, ?_, fun Q hQ => hQ⟩
  ext ξ
  constructor
  · rintro ⟨z, ⟨hz, h_step_5611⟩, rfl⟩
    refine ⟨hU.2.1 z hz, ?_⟩
    rintro Q ⟨a, -, hQa⟩
    rw [hQa z hz]
    simp [h_step_5611]
  · rintro ⟨hΔ, hI⟩
    by_contra aux_sym_8036
    have h_step_23817 : ∀ x ∈ U.aux_sym_124 ξ, ∃ i, g i x ≠ 0 := by
      intro x hx
      by_contra h
      push Not at h
      exact aux_sym_8036 ⟨x, ⟨hx.1, h⟩, hx.2⟩
    obtain ⟨c, hc⟩ := complex_sum_ne_zero_lem_2 g (U.aux_sym_124 ξ) (hU.2.2.2 ξ) h_step_23817
    set h : X → ℂ := fun x => ∑ i, c i * g i x with h_def
    have hh : U.AuxNs3221 h :=
      sum_of_complex_lem_22 hM hU _ fun i => aux_lem_8303 hM hU (of_complex_lem_250 hM hU (c i)) (hg i)
    obtain ⟨a, P, hPa⟩ := (hM n X U hU).2.2.2.1 h hh
    set s : X → ℂ := fun z => MvPolynomial.eval (U.p z) U.Δ ^ a * h z with fld_894
    have hs : U.AuxNs3221 s := aux_lem_8303 hM hU (aux_lem_28605 hM hU ((hM n X U hU).1 U.Δ) a) hh
    set D : X → ℂ := fun z => P.divX.eval₂ (MvPolynomial.eval (U.p z)) (s z) with h_step_52057
    have hD : U.AuxNs3221 D := mvpoly_eval_of_poly_lem_9 hM hU hs P.divX
    have hmem : P.coeff 0 ∈ mvpolyIdealComplexDef_56 U g hP := by
      refine ⟨fun i z => -(c i * (MvPolynomial.eval (U.p z) U.Δ ^ a * D z)), fun i => ?_, fun z hz => ?_⟩
      · have := aux_lem_8303 hM hU (of_complex_lem_250 hM hU (-c i))
          (aux_lem_8303 hM hU (aux_lem_28605 hM hU ((hM n X U hU).1 U.Δ) a) hD)
        exact fun O σ hσ => (this.1 O σ hσ).congr fun ξ _ => by simp
      · have aux_sym_6647 : P.eval₂ (MvPolynomial.eval (U.p z)) (s z) = 0 := by
          rw [hPa (U.p z) (hU.2.1 z hz), finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 (U.p z))]
          exact Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset _).2 ⟨hz, rfl⟩) (by simp [s])
        have hsplit := congrArg (fun R => R.eval₂ (MvPolynomial.eval (U.p z)) (s z)) (Polynomial.X_mul_divX_add P)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hsplit
        rw [aux_sym_6647] at hsplit
        have hcoeff : MvPolynomial.eval (U.p z) (P.coeff 0) = -(s z * D z) := by
          rw [h_step_52057]; linear_combination hsplit
        rw [hcoeff, fld_894, h_def]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine absurd (hI _ hmem) ?_
    rw [← Polynomial.eval₂_at_zero, hPa ξ hΔ, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    simpa [hΔ] using hc x hx

end aux_sym_5167.aux_sym_7962.Core
