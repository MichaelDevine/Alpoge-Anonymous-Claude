module
public import Proofs.PolynomialRings.CurvesSubadditiveTensorNorm

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open MvPolynomial

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} {J : Type}

private def sumDef_552 (wt : J → M → ℤ) (β : J →₀ ℕ) : M → ℤ := β.sum fun j k => k • wt j

private theorem polynomial_rings_eq_lem_2254 (wt : J → M → ℤ) (β β' : J →₀ ℕ) :
    sumDef_552 wt (β + β') = sumDef_552 wt β + sumDef_552 wt β' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem mvpoly_poly_abs_eq_zero_lem (wt : J → M → ℤ) : sumDef_552 wt (0 : J →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private inductive ArtinGaloisNs2364 (S : IsSubadditiveTensorNorm R M L) (wt : J → M → ℤ) :
    (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
  | term (α : M → ℤ) (ρ : ℝ) (l : ℕ) (β : J →₀ ℕ) (c : R) :
      c ∈ S.V (α + sumDef_552 wt β) ρ l → ArtinGaloisNs2364 S wt α ρ l (monomial β c)
  | add (α : M → ℤ) (ρ : ℝ) (l : ℕ) (a b : MvPolynomial J R) :
      ArtinGaloisNs2364 S wt α ρ l a → ArtinGaloisNs2364 S wt α ρ l b → ArtinGaloisNs2364 S wt α ρ (l + 1) (a + b)
  | mono (α : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) (a : MvPolynomial J R) :
      ρ ≤ ρ' → l ≤ l' → ArtinGaloisNs2364 S wt α ρ l a → ArtinGaloisNs2364 S wt α ρ' l' a

variable {S : IsSubadditiveTensorNorm R M L} {wt : J → M → ℤ}

private theorem polynomial_rings_eq_lem_3090 (α : M → ℤ) (ρ : ℝ) (l : ℕ) : ArtinGaloisNs2364 S wt α ρ l 0 := by
  simpa using ArtinGaloisNs2364.term (S := S) (wt := wt) (α := α) ρ l 0 0 (S.zero_mem _ _ _)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1082 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : ArtinGaloisNs2364 S wt α ρ l a) : ArtinGaloisNs2364 S wt α ρ l (-a) := by
  induction h with
  | term ρ l β c hc =>
    rw [← map_neg]
    exact ArtinGaloisNs2364.term _ ρ l β (-c) (S.neg_mem _ _ _ _ hc)
  | add ρ l a b _ _ iha ihb =>
    rw [neg_add]
    exact ArtinGaloisNs2364.add _ ρ l _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact ArtinGaloisNs2364.mono _ ρ ρ' l l' _ hρ hl ih

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_460 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a : MvPolynomial J R}
    {γ : J →₀ ℕ} {c : R} (h : ArtinGaloisNs2364 S wt α ρ l a) (hc : c ∈ S.V (β + sumDef_552 wt γ) ρ' l') :
    ArtinGaloisNs2364 S wt (α + β) (ρ + ρ') (l + l') (a * monomial γ c) := by
  induction h with
  | term ρ l δ d hd =>
    rw [monomial_mul_monomial]
    refine ArtinGaloisNs2364.term _ _ _ _ _ ?_
    have hw : α + β + sumDef_552 wt (δ + γ) = (α + sumDef_552 wt δ) + (β + sumDef_552 wt γ) := by
      rw [polynomial_rings_eq_lem_2254]; abel
    rw [hw]
    exact S.mul_mem _ _ _ _ _ _ _ _ hd hc
  | add ρ l a b _ _ iha ihb =>
    rw [add_mul, Nat.add_right_comm]
    exact ArtinGaloisNs2364.add _ _ _ _ _ iha ihb
  | mono ρ ρ₁ l l₁ a hρ hl _ ih =>
    exact ArtinGaloisNs2364.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_320 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a b : MvPolynomial J R}
    (ha : ArtinGaloisNs2364 S wt α ρ l a) (hb : ArtinGaloisNs2364 S wt β ρ' l' b) :
    ArtinGaloisNs2364 S wt (α + β) (ρ + ρ') (l + l') (a * b) := by
  induction hb with
  | term ρ' l' γ c hc => exact polynomial_rings_prop_of_mvpoly_poly_lem_460 ha hc
  | add ρ' l' b₁ b₂ _ _ ih₁ ih₂ =>
    rw [mul_add, ← Nat.add_assoc]
    exact ArtinGaloisNs2364.add _ _ _ _ _ ih₁ ih₂
  | mono ρ' ρ₁ l' l₁ b hρ hl _ ih =>
    exact ArtinGaloisNs2364.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem coeff_mem_of_mvpoly_poly_lem_60 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : ArtinGaloisNs2364 S wt α ρ l a) (β : J →₀ ℕ) : a.coeff β ∈ S.V (α + sumDef_552 wt β) ρ l := by
  classical
  induction h with
  | term ρ l γ c hc =>
    rw [coeff_monomial]
    split_ifs with hγ
    · subst hγ; exact hc
    · exact S.zero_mem _ _ _
  | add ρ l a b _ _ iha ihb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact S.add_mem _ _ _ _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact S.mono _ _ _ _ _ hρ hl ih

private theorem polynomial_rings_prop_lem_1426 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {c : R} (hc : c ∈ S.V α ρ l) :
    ArtinGaloisNs2364 S wt α ρ l (C c) := by
  rw [C_apply]
  exact ArtinGaloisNs2364.term α ρ l 0 c (by rwa [mvpoly_poly_abs_eq_zero_lem, add_zero])

private def mvpolyPolyDef_164 (S : IsSubadditiveTensorNorm R M L) (wt : J → M → ℤ) : IsSubadditiveTensorNorm (MvPolynomial J R) M L where
  V α ρ l := {a | ArtinGaloisNs2364 S wt α ρ l a}
  mono α ρ ρ' l l' hρ hl a ha := ArtinGaloisNs2364.mono α ρ ρ' l l' a hρ hl ha
  zero_mem α ρ l := polynomial_rings_eq_lem_3090 α ρ l
  one_mem := by
    rw [← C_1]
    exact polynomial_rings_prop_lem_1426 S.one_mem
  neg_mem _ _ _ _ ha := polynomial_rings_prop_of_mvpoly_poly_lem_1082 ha
  add_mem α ρ l a b ha hb := ArtinGaloisNs2364.add α ρ l a b ha hb
  mul_mem _ _ _ _ _ _ _ _ ha hb := polynomial_rings_prop_of_mvpoly_poly_lem_320 ha hb
  inv_mem j hj := by
    rw [MvPolynomial.algebraMap_apply]
    exact polynomial_rings_prop_lem_1426 (S.inv_mem j hj)

private theorem polynomial_rings_iff_of_mvpoly_poly_lem_108 {S : IsSubadditiveTensorNorm R M L} {wt : J → M → ℤ} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    {a : MvPolynomial J R} : a ∈ (mvpolyPolyDef_164 S wt).V α ρ l ↔ ArtinGaloisNs2364 S wt α ρ l a :=
  Iff.rfl

theorem polynomial_rings_eq_zero_lem_216 : IsPolynomialRingsEqPred316 := by
  intro h_step_hyp_5028 R M _ _ L S n J wt
  refine ⟨mvpolyPolyDef_164 S wt, fun α ρ l a ha => polynomial_rings_prop_lem_1426 ha, fun j => ?_, ?_,
    fun α ρ l H hH β => coeff_mem_of_mvpoly_poly_lem_60 hH β⟩
  · refine ArtinGaloisNs2364.term _ _ _ _ _ ?_
    have hw : -wt j + sumDef_552 wt (Finsupp.single j 1) = 0 := by
      simp [sumDef_552, Finsupp.sum_single_index]
    rw [hw]
    exact S.one_mem
  · intro α ρ l H hH hcard
    classical
    have hsum := (h_step_hyp_5028 (MvPolynomial J R) M L (mvpolyPolyDef_164 S wt)).1 (J →₀ ℕ) H.support
      (fun β => monomial β (H.coeff β)) α ρ l n hcard
      (fun β _ => polynomial_rings_iff_of_mvpoly_poly_lem_108.2 (ArtinGaloisNs2364.term α ρ l β _ (hH β)))
    rwa [← H.as_sum] at hsum

end Corollaries.Curves
