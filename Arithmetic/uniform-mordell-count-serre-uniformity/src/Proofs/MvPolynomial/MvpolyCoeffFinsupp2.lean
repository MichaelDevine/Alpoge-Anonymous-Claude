module
public import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open MvPolynomial

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} {J : Type}

private def sumDef_205 (wt : J → M → ℤ) (β : J →₀ ℕ) : M → ℤ := β.sum fun j k => k • wt j

private theorem aux_eq_lem_5181 (wt : J → M → ℤ) (β β' : J →₀ ℕ) :
    sumDef_205 wt (β + β') = sumDef_205 wt β + sumDef_205 wt β' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem aux_eq_zero_lem_35 (wt : J → M → ℤ) : sumDef_205 wt (0 : J →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private inductive AuxNs5196 (S : AuxStruct2 R M L) (wt : J → M → ℤ) :
    (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
  | term (α : M → ℤ) (ρ : ℝ) (l : ℕ) (β : J →₀ ℕ) (c : R) :
      c ∈ S.V (α + sumDef_205 wt β) ρ l → AuxNs5196 S wt α ρ l (monomial β c)
  | add (α : M → ℤ) (ρ : ℝ) (l : ℕ) (a b : MvPolynomial J R) :
      AuxNs5196 S wt α ρ l a → AuxNs5196 S wt α ρ l b → AuxNs5196 S wt α ρ (l + 1) (a + b)
  | mono (α : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) (a : MvPolynomial J R) :
      ρ ≤ ρ' → l ≤ l' → AuxNs5196 S wt α ρ l a → AuxNs5196 S wt α ρ' l' a

variable {S : AuxStruct2 R M L} {wt : J → M → ℤ}

private theorem aux_lem_13931 (α : M → ℤ) (ρ : ℝ) (l : ℕ) : AuxNs5196 S wt α ρ l 0 := by
  simpa using AuxNs5196.term (S := S) (wt := wt) (α := α) ρ l 0 0 (S.zero_mem _ _ _)

private theorem of_mvpoly_lem_438 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : AuxNs5196 S wt α ρ l a) : AuxNs5196 S wt α ρ l (-a) := by
  induction h with
  | term ρ l β c hc =>
    rw [← map_neg]
    exact AuxNs5196.term _ ρ l β (-c) (S.neg_mem _ _ _ _ hc)
  | add ρ l a b _ _ iha ihb =>
    rw [neg_add]
    exact AuxNs5196.add _ ρ l _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact AuxNs5196.mono _ ρ ρ' l l' _ hρ hl ih

private theorem of_mvpoly_lem_172 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a : MvPolynomial J R}
    {γ : J →₀ ℕ} {c : R} (h : AuxNs5196 S wt α ρ l a) (hc : c ∈ S.V (β + sumDef_205 wt γ) ρ' l') :
    AuxNs5196 S wt (α + β) (ρ + ρ') (l + l') (a * monomial γ c) := by
  induction h with
  | term ρ l δ d hd =>
    rw [monomial_mul_monomial]
    refine AuxNs5196.term _ _ _ _ _ ?_
    have hw : α + β + sumDef_205 wt (δ + γ) = (α + sumDef_205 wt δ) + (β + sumDef_205 wt γ) := by
      rw [aux_eq_lem_5181]; abel
    rw [hw]
    exact S.mul_mem _ _ _ _ _ _ _ _ hd hc
  | add ρ l a b _ _ iha ihb =>
    rw [add_mul, Nat.add_right_comm]
    exact AuxNs5196.add _ _ _ _ _ iha ihb
  | mono ρ ρ₁ l l₁ a hρ hl _ ih =>
    exact AuxNs5196.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem of_mvpoly_lem_117 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a b : MvPolynomial J R}
    (ha : AuxNs5196 S wt α ρ l a) (hb : AuxNs5196 S wt β ρ' l' b) :
    AuxNs5196 S wt (α + β) (ρ + ρ') (l + l') (a * b) := by
  induction hb with
  | term ρ' l' γ c hc => exact of_mvpoly_lem_172 ha hc
  | add ρ' l' b₁ b₂ _ _ ih₁ ih₂ =>
    rw [mul_add, ← Nat.add_assoc]
    exact AuxNs5196.add _ _ _ _ _ ih₁ ih₂
  | mono ρ' ρ₁ l' l₁ b hρ hl _ ih =>
    exact AuxNs5196.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem coeff_mem_of_mvpoly_lem_17 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : AuxNs5196 S wt α ρ l a) (β : J →₀ ℕ) : a.coeff β ∈ S.V (α + sumDef_205 wt β) ρ l := by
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

private theorem aux_lem_23273 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {c : R} (hc : c ∈ S.V α ρ l) :
    AuxNs5196 S wt α ρ l (C c) := by
  rw [C_apply]
  exact AuxNs5196.term α ρ l 0 c (by rwa [aux_eq_zero_lem_35, add_zero])

private def mvpolyDef_35 (S : AuxStruct2 R M L) (wt : J → M → ℤ) : AuxStruct2 (MvPolynomial J R) M L where
  V α ρ l := {a | AuxNs5196 S wt α ρ l a}
  mono α ρ ρ' l l' hρ hl a ha := AuxNs5196.mono α ρ ρ' l l' a hρ hl ha
  zero_mem α ρ l := aux_lem_13931 α ρ l
  one_mem := by
    rw [← C_1]
    exact aux_lem_23273 S.one_mem
  neg_mem _ _ _ _ ha := of_mvpoly_lem_438 ha
  add_mem α ρ l a b ha hb := AuxNs5196.add α ρ l a b ha hb
  mul_mem _ _ _ _ _ _ _ _ ha hb := of_mvpoly_lem_117 ha hb
  inv_mem j hj := by
    rw [MvPolynomial.algebraMap_apply]
    exact aux_lem_23273 (S.inv_mem j hj)

private theorem iff_of_mvpoly_lem_30 {S : AuxStruct2 R M L} {wt : J → M → ℤ} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    {a : MvPolynomial J R} : a ∈ (mvpolyDef_35 S wt).V α ρ l ↔ AuxNs5196 S wt α ρ l a :=
  Iff.rfl

theorem aux_lem_12459 : auxDef_3216 := by
  intro h_step_4434 R M _ _ L S n J wt
  refine ⟨mvpolyDef_35 S wt, fun α ρ l a ha => aux_lem_23273 ha, fun j => ?_, ?_,
    fun α ρ l H hH β => coeff_mem_of_mvpoly_lem_17 hH β⟩
  · refine AuxNs5196.term _ _ _ _ _ ?_
    have hw : -wt j + sumDef_205 wt (Finsupp.single j 1) = 0 := by
      simp [sumDef_205, Finsupp.sum_single_index]
    rw [hw]
    exact S.one_mem
  · intro α ρ l H hH hcard
    classical
    have hsum := (h_step_4434 (MvPolynomial J R) M L (mvpolyDef_35 S wt)).1 (J →₀ ℕ) H.support
      (fun β => monomial β (H.coeff β)) α ρ l n hcard
      (fun β _ => iff_of_mvpoly_lem_30.2 (AuxNs5196.term α ρ l β _ (hH β)))
    rwa [← H.as_sum] at hsum

end AuxNs3019.AuxNs6255
