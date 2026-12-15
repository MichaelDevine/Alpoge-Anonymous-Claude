module
public import Proofs.PolynomialRings.EffectiveFormMvpolyPolyCard

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

structure PolynomialRingsValNs (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where
  T : Finset ι
  ρ : ι → MvPolynomial ι ℤ
  m : ℕ
  le : m ≤ (coreArithmeticDef_2284 w')^[Fintype.card ι] m₀
  artin_galois_le_lem_1488 : m₀ ≤ m
  sub : T ⊆ T₀
  keep : ∀ i ∉ T₀, ρ i = ρ₀ i
  etale : IsMvpolyPolyPropPred238 T ρ x
  bounded : ∀ i ∉ T, Bounded2 m (ρ i)
  val_fld_6508 : ¬ Exceptional (w' m) fun t : T => x t
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  w : ι → K
  val_fld_2158 : gen w = ⊤
  spec : Specialises w x
  rel : ∀ i ∉ T, aeval w (ρ i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  D : Basis T K (Derivation ℚ K K)
  dual : ∀ s t : T, D s (w t) = if s = t then 1 else 0
  size : ∀ i, AlgOfSize (G m) (fun t : T => w t) (w i)

attribute [instance] PolynomialRingsValNs.field PolynomialRingsValNs.charZero

private theorem matrix_det_ne_zero_of_mvpoly_poly_lem_12 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : IsMvpolyPolyPropPred238 T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_61964⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_step_hyp_61964 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply core_arithmetic_eq_lem_15176
  funext j
  simpa [V, j.2] using congrFun hV j.1

theorem artin_galois_nonempty_of_mvpoly_poly_lem {G : ℕ → ℕ} (w' : ℕ → ℕ)
    (hlift : Field.ArtinGaloisMainNs4) (hgen : Field.PolynomialRingsNs2248) (htan : Field.PolynomialRingsStruct82)
    (h_step_hyp_29918 : PolynomialRingsNs10.ArtinGaloisNs90 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (hx : IsMvpolyPolyPropPred238 T₀ ρ₀ x)
    (hρ : ∀ i ∉ T₀, Bounded2 m₀ (ρ₀ i)) (hcard : Fintype.card ι ≤ m₀) :
    Nonempty (PolynomialRingsValNs G w' T₀ ρ₀ x m₀) := by
  obtain ⟨j, T, ρ, hj, hT, h_step_hyp_16180, hb, h_witt_le_hyp, hex⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_264 hx hρ w'
  obtain ⟨K, _, _, w, h_step_hyp_5988, hspec, hrel, hind⟩ := hlift ι F T ρ x h_step_hyp_16180
  have hw : IsMvpolyPolyPropPred238 T ρ w := hgen ι K F T ρ w x hspec hrel h_step_hyp_16180
  have h_eq_hyp_7540 : id ≤ coreArithmeticDef_2284 w' := fun _ => le_max_left _ _
  have hm₀ : m₀ ≤ (coreArithmeticDef_2284 w')^[j] m₀ := Function.id_le_iterate_of_id_le h_eq_hyp_7540 j m₀
  have h_card_le_hyp_92 : (coreArithmeticDef_2284 w')^[j] m₀ ≤ (coreArithmeticDef_2284 w')^[Fintype.card ι] m₀ :=
    Function.monotone_iterate_of_id_le h_eq_hyp_7540 (hj.trans (Finset.card_le_univ T₀)) m₀
  let e := Equiv.sumCompl fun l => l ∈ T
  let ρ' : {l // l ∉ T} → MvPolynomial (T ⊕ {l // l ∉ T}) ℤ := fun i => rename e.symm (ρ i)
  let x' : T ⊕ {l // l ∉ T} → K := w ∘ e
  have hcomp : x' ∘ e.symm = w := by funext l; simp [x']
  have zmodDef_48 (p : MvPolynomial ι ℤ) : aeval x' (rename e.symm p) = aeval w p := by
    rw [aeval_rename, hcomp]
  have h_step_hyp_10856 (l : T ⊕ {l // l ∉ T}) (p : MvPolynomial ι ℤ) :
      pderiv l (rename e.symm p) = rename e.symm (pderiv (e l) p) := by
    conv_lhs => rw [← e.symm_apply_apply l]
    exact pderiv_rename e.symm.injective _ _
  have h_step_hyp_46490 : gen x' = ⊤ := by
    change IntermediateField.adjoin ℚ (Set.range (w ∘ e)) = ⊤
    rw [EquivLike.range_comp]
    exact h_step_hyp_5988
  have h_sum_hyp_324 (i : {l // l ∉ T}) : aeval x' (ρ' i) = 0 := by rw [zmodDef_48]; exact hrel i i.2
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))).det ≠ 0 := by
    convert matrix_det_ne_zero_of_mvpoly_poly_lem_12 hw using 3
    ext i j
    simp only [ρ', h_step_hyp_10856, zmodDef_48]
    simp [e]
  have h_inj_hyp_40 : AlgebraicIndependent ℚ (x' ∘ Sum.inl) := hind
  obtain ⟨deriv_sum_eq_of_coeff_lem, h_step_hyp_23578⟩ := htan T {l // l ∉ T} K ρ' x' h_step_hyp_46490 h_sum_hyp_324 diff_det_eq_of_matrix_lem_6 h_inj_hyp_40
  exact ⟨⟨T, ρ, (coreArithmeticDef_2284 w')^[j] m₀, h_card_le_hyp_92, hm₀, hT, h_witt_le_hyp, h_step_hyp_16180, hb, hex, K, w, h_step_hyp_5988, hspec,
    hrel, hind, deriv_sum_eq_of_coeff_lem, h_step_hyp_23578.2.2.1, fun l => h_step_hyp_29918 _ ι K T ρ w (hcard.trans hm₀) hb hw l⟩⟩

end EffectiveForm

end Corollaries.GeneratedCotangent
