module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.ArtinGaloisNs3096
open Fintype (card)

namespace PolynomialRingsNs1012

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

theorem artin_galois_prop_lem_1890 {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem polynomial_rings_prop_lem_1934 {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, AlgOfSize g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => artin_galois_prop_lem_1890 hy (hbs i)

theorem mvpoly_poly_eq_lem_1104 {G : ℕ → ℕ} (hD : PolynomialRingsNs10.WittSubspaceStruct6 G) (E : ArtinGaloisNs758) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : AlgOfSize g E.y t) (hbs : ∀ i, AlgOfSize g E.y (b i)) : AlgOfSize (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem sum_exists_lem (X : PolynomialRingsNs44) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have core_arithmetic_eq_lem_7230 : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have mvpoly_poly_coeff_eq_lem_106 : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [mvpoly_poly_coeff_eq_lem_106, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, core_arithmetic_eq_lem_7230 z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ prop_fld_236 using fun z : t => primeSpectrumIdealPrimeDef z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← prop_fld_236 a, ← prop_fld_236 a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← prop_fld_236 (e.symm k)]

end PolynomialRingsNs1012

open PolynomialRingsNs1012 in
theorem polynomial_rings_eq_lem_1928 : PolynomialRingsNs1012 := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS h_step_hyp_3686 h_step_hyp_27566 x hx
  obtain ⟨h_mem_hyp_2498, -, h_step_hyp_33998, -, -, -, -, h_step_hyp_12012, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have h_finrank_le_hyp_142 : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := sum_exists_lem X c hS.base
  have hcard := hS.card_le
  let E₀ : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : ArtinGaloisNs758 := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := h_finrank_le_hyp_142 g
  have h₂ := h_finrank_le_hyp_142 (G g)
  have h₃ := h_finrank_le_hyp_142 (G (G g))
  have hbs : ∀ i, AlgOfSize g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, AlgOfSize (G g) y (y i) := fun i => (h_mem_hyp_2498 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, AlgOfSize (G g) y t → AlgOfSize (G (G g)) E₁.y t := fun t ht =>
    mvpoly_poly_eq_lem_1104 h_step_hyp_33998 E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => artin_galois_prop_lem_3028 (by omega) (hbs i)
  have h_coeff_ne_zero_hyp_14 : AlgOfSize (G (G (G g))) E₁.y (D x) := by
    refine h_step_hyp_12012 E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (artin_galois_prop_lem_3028 (by omega) hx))
    rintro (i | k)
    exacts [up _ (artin_galois_prop_lem_3028 (by omega) (h_step_hyp_27566 i)), up _ (artin_galois_prop_lem_3028 (by omega) (h_step_hyp_3686 (j k)))]
  have h_mem_hyp_1420 : IsTranscendenceBasis ℚ y := polynomial_rings_prop_lem_1934 hS.indep hb hbs
  have h_step_hyp_16948 : AlgOfSize (G (G (G (G g)))) y (D x) :=
    mvpoly_poly_eq_lem_1104 h_step_hyp_33998 E₁ h_mem_hyp_1420 (by omega) (by omega) h_coeff_ne_zero_hyp_14 fun i => artin_galois_prop_lem_3028 (by omega) (up _ (hy i))
  refine artin_galois_prop_lem_3028 ?_ h_step_hyp_16948
  have coreArithmeticDef_2274 : id ≤ G := fun n => by have := h_finrank_le_hyp_142 n; simp only [id]; omega
  have h_eq_hyp_3398 := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at h_eq_hyp_3398
  exact h_eq_hyp_3398.trans (hG' g)

end Arithmetic2.V.EffectiveForm.Field
