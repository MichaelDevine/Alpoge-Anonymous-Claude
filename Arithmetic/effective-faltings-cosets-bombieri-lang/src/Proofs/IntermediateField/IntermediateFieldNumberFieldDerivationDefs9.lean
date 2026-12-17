module
public import Proofs.MvPolynomial.MvpolyFinsetCardLe8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

structure AuxNs4156 (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where
  T : Finset ι
  ρ : ι → MvPolynomial ι ℤ
  m : ℕ
  le : m ≤ (auxDef_10971 w')^[Fintype.card ι] m₀
  aux_sym_4744 : m₀ ≤ m
  sub : T ⊆ T₀
  keep : ∀ i ∉ T₀, ρ i = ρ₀ i
  etale : mvpolyFinsetAevalDef_14 T ρ x
  bounded : ∀ i ∉ T, aux_sym_388 m (ρ i)
  fld_2884 : ¬ aux_sym_6190 (w' m) fun t : T => x t
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  w : ι → K
  fld_961 : gen w = ⊤
  spec : AuxNs3351 w x
  rel : ∀ i ∉ T, aeval w (ρ i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  D : Basis T K (Derivation ℚ K K)
  dual : ∀ s t : T, D s (w t) = if s = t then 1 else 0
  size : ∀ i, aux_sym_9536 (G m) (fun t : T => w t) (w i)

attribute [instance] AuxNs4156.field AuxNs4156.charZero

private theorem mvpoly_matrix_ne_zero_of_finset_lem_3 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : mvpolyFinsetAevalDef_14 T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro aux_sym_6395
  obtain ⟨v, aux_sym_6589, h_step_54861⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_step_54861 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply aux_sym_6589
  funext j
  simpa [V, j.2] using congrFun hV j.1

theorem nonempty_of_mvpoly_finset_lem {G : ℕ → ℕ} (w' : ℕ → ℕ)
    (hlift : Field.AuxNs5184) (hgen : Field.AuxNs6622) (htan : Field.auxDef_1953)
    (h_step_26414 : AuxNs32.AuxNs454 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (hx : mvpolyFinsetAevalDef_14 T₀ ρ₀ x)
    (hρ : ∀ i ∉ T₀, aux_sym_388 m₀ (ρ₀ i)) (hcard : Fintype.card ι ≤ m₀) :
    Nonempty (AuxNs4156 G w' T₀ ρ₀ x m₀) := by
  obtain ⟨j, T, ρ, hj, hT, h_step_14262, hb, h_step_1592, hex⟩ := mvpoly_finset_le_lem_3 hx hρ w'
  obtain ⟨K, _, _, w, h_step_5237, hspec, hrel, hind⟩ := hlift ι F T ρ x h_step_14262
  have hw : mvpolyFinsetAevalDef_14 T ρ w := hgen ι K F T ρ w x hspec hrel h_step_14262
  have h_step_43166 : id ≤ auxDef_10971 w' := fun _ => le_max_left _ _
  have hm₀ : m₀ ≤ (auxDef_10971 w')^[j] m₀ := Function.id_le_iterate_of_id_le h_step_43166 j m₀
  have h_step_12646 : (auxDef_10971 w')^[j] m₀ ≤ (auxDef_10971 w')^[Fintype.card ι] m₀ :=
    Function.monotone_iterate_of_id_le h_step_43166 (hj.trans (Finset.card_le_univ T₀)) m₀
  let e := Equiv.sumCompl fun l => l ∈ T
  let ρ' : {l // l ∉ T} → MvPolynomial (T ⊕ {l // l ∉ T}) ℤ := fun i => rename e.symm (ρ i)
  let x' : T ⊕ {l // l ∉ T} → K := w ∘ e
  have hcomp : x' ∘ e.symm = w := by funext l; simp [x']
  have aux_sym_1515 (p : MvPolynomial ι ℤ) : aeval x' (rename e.symm p) = aeval w p := by
    rw [aeval_rename, hcomp]
  have h_step_9536 (l : T ⊕ {l // l ∉ T}) (p : MvPolynomial ι ℤ) :
      pderiv l (rename e.symm p) = rename e.symm (pderiv (e l) p) := by
    conv_lhs => rw [← e.symm_apply_apply l]
    exact pderiv_rename e.symm.injective _ _
  have h_step_41060 : gen x' = ⊤ := by
    change IntermediateField.adjoin ℚ (Set.range (w ∘ e)) = ⊤
    rw [EquivLike.range_comp]
    exact h_step_5237
  have h_step_49645 (i : {l // l ∉ T}) : aeval x' (ρ' i) = 0 := by rw [aux_sym_1515]; exact hrel i i.2
  have aux_sym_6395 : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))).det ≠ 0 := by
    convert mvpoly_matrix_ne_zero_of_finset_lem_3 hw using 3
    ext i j
    simp only [ρ', h_step_9536, aux_sym_1515]
    simp [e]
  have h_step_5858 : AlgebraicIndependent ℚ (x' ∘ Sum.inl) := hind
  obtain ⟨aux_sym_1508, h_step_20894⟩ := htan T {l // l ∉ T} K ρ' x' h_step_41060 h_step_49645 aux_sym_6395 h_step_5858
  exact ⟨⟨T, ρ, (auxDef_10971 w')^[j] m₀, h_step_12646, hm₀, hT, h_step_1592, h_step_14262, hb, hex, K, w, h_step_5237, hspec,
    hrel, hind, aux_sym_1508, h_step_20894.2.2.1, fun l => h_step_26414 _ ι K T ρ w (hcard.trans hm₀) hb hw l⟩⟩

end aux_sym_7037

end AuxNs3019.AuxNs4389
