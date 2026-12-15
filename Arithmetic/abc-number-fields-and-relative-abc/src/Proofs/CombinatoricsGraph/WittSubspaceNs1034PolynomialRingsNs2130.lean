import Proofs.WittSubspace.WittSubspaceNs60HomogenizeSpecialize

section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
  Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

def PolynomialRingsNs2130 : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, logHeightFinrankDef_2 (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        CoreArithmeticNs596 κ L y

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034

end

end

section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
  Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V (abelianHeightsDef_36)

def IsMvpolyPolyEqPred4 : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (abelianHeightsDef_36 c x g)

def WittSubspaceNs260 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    coeffDef_64 p K n (β := β) den ≠ 0

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034

end

end

section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open MvPolynomial NumberField Module Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V (abelianHeightsDef_36)

namespace CombinatoricsGraphNs1074

variable {F : Type} [Field F] [NumberField F]

theorem inj_coeff_sum_eq_zero_lem : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, NumberField.house]

theorem combinatorics_graph_eq_zero_lem_338 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (n : ℕ) : logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := by
  simpa using ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem combinatorics_graph_eq_zero_lem_362 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  simpa [artinGaloisDef] using combinatorics_graph_eq_zero_lem_338 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350 1

theorem abs_sum_prod_le_lem_4 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    logHeightFinrankDef_2 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, logHeightFinrankDef_2 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [combinatorics_graph_eq_zero_lem_362 witt_subspace_eq_of_mvpoly_poly_lem_350]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (g a) (∏ i ∈ s, g i)).1]

theorem abs_le_lem_486 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  simpa using abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 (Finset.range n) (fun _ => x)

theorem deg_le_lem_22 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, logHeightFinrankDef_2 (y j) ≤ B) : logHeightFinrankDef_2 (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans (Finset.sum_le_sum fun j _ =>
    (abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem card_sum_le_lem_26 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHeightFinrankDef_2 (g i) ≤ B) : logHeightFinrankDef_2 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inj_coeff_sum_eq_zero_lem, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (logHeightFinrankDef_2 (g a)) (logHeightFinrankDef_2 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem det_card_le_of_matrix_lem_10 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, logHeightFinrankDef_2 (A i j) ≤ B) :
    logHeightFinrankDef_2 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_abs_hyp_36 : ∀ π : Equiv.Perm μ, logHeightFinrankDef_2 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : logHeightFinrankDef_2 (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 _ 0).2.2.1]
  refine (card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ (by positivity) fun π _ => h_abs_hyp_36 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end CombinatoricsGraphNs1074

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034

end

end

section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)

namespace PolynomialRingsNs2130

theorem inj_coeff_sum_eq_zero_lem {F : Type} [Field F] [NumberField F] : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, NumberField.house]

theorem coeff_sum_eq_of_inj_lem {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_step_hyp_18768 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_step_hyp_18768.ne hi]
  · simp

theorem coeff_sum_eq_zero_lem_6 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end PolynomialRingsNs2130

open PolynomialRingsNs2130 in
theorem sum_eq_lem_1634 : PolynomialRingsNs2130 := by
  intro σ μ _ κ mon h_step_hyp_18768 IsPolyCoeffNatDegLePred6 F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_eq_of_inj_lem mon h_step_hyp_18768 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (IsPolyCoeffNatDegLePred6 b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_eq_of_inj_lem mon h_step_hyp_18768 c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_eq_zero_lem_6 mon c a ha, inj_coeff_sum_eq_zero_lem]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034

end

end

section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open MvPolynomial Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V (abelianHeightsDef_36)

theorem mvpoly_poly_abs_lt_lem : IsMvpolyPolyEqPred4 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, abelianHeightsDef_36]
  | add p q hp hq => simp only [specialize, abelianHeightsDef_36, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, abelianHeightsDef_36, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034

end

end

section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace WittSubspaceNs260

theorem witt_coeff_eq_of_mvpoly_lem_10 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem coeff_eq_of_witt_mvpoly_lem_36 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [wittMvpolyPolyDef_6, coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_10, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_10]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _

end WittSubspaceNs260

open WittSubspaceNs260 in
theorem witt_subspace_eq_lem_3316 : WittSubspaceNs260 := by
  intro p _ K _ n α β den x hn hx h_step_hyp_40868
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) h_step_hyp_40868
  rw [coeffDef_64, map_pow, coeff_eq_of_witt_mvpoly_lem_36 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034

end

end
