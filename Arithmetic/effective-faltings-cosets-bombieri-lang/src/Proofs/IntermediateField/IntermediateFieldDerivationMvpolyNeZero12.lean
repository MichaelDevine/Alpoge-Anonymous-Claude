module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly100
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5908
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace IntermediateFieldDerivationNs32

theorem aeval_ne_zero_lem_27 {σ C : Type} [Field C] [CharZero C] {x : σ → C} (hx : AlgebraicIndependent ℚ x)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  refine hP (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [map_zero]
  exact hx (h.trans (map_zero _).symm)

theorem intermediate_field_of_derivation_lem_3 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0)
    (c : C) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := IntermediateFieldDerivationNs38.derivation_eq_lem (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := E) (K := C) D' hE
  have aux_sym_10642 : v = 0 := hD v fun l => by
    rw [aux_sym_6589]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (aux_sym_6589 c).trans (hD1 ())
  rw [aux_sym_10642, Derivation.zero_apply] at h1
  exact zero_ne_one h1

theorem aux_lem_13324 {τ C : Type} [CommRing C] (u : τ → C) (i : τ) {g : ℕ} (hg : 2 ≤ g) :
    aux_sym_9536 g u (u i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 fun h => Option.some_ne_none i (X_injective h).symm, ?_, by simp⟩
  have hX : ∀ j : Option τ, aux_sym_388 1 (X j : MvPolynomial (Option τ) ℤ) := fun j =>
    (aux_lem_31905 (Option τ) (Option τ) 0 0 0 0).2.2.1 j
  have hn : aux_sym_388 1 (-X (some i) : MvPolynomial (Option τ) ℤ) :=
    (aux_lem_31905 (Option τ) (Option τ) 1 1 (X (some i)) 0).2.2.2.2.1 (hX _)
  have h2 : aux_sym_388 (1 + 1) (X none + -X (some i) : MvPolynomial (Option τ) ℤ) :=
    (aux_lem_31905 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (hX _) hn
  rw [sub_eq_add_neg]
  exact AuxNs3511.aux_sym_6714 (by omega) h2

end IntermediateFieldDerivationNs32

open IntermediateFieldDerivationNs32

theorem mvpoly_poly_ne_zero_of_derivation_lem_3 {G : ℕ → ℕ} (hG : AuxNs32.AuxNs263 G) (h_step_48755 : aux_sym_8606 G) {E C : Type} [Field E]
    [CharZero E] [Field C] [CharZero C]
    [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C) (hu : AlgebraicIndependent ℚ u)
    {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, aux_sym_9536 g u (y l))
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0) (i : Fin a) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), AuxNs4315 (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom (u i) = 0 := by
  classical
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨intermediate_field_of_derivation_lem_3 y hD⟩
  obtain ⟨t, h_step_40749, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Fintype t := ((Set.finite_range y).subset h_step_40749).fintype
  choose e he using fun s : t => h_step_40749 s.2
  have h_step_24987 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim (u i) Subtype.val
  let EB : AuxNs1828 := ⟨C, Fin a, u, hu⟩
  have aux_sym_9871 : EB.AuxStruct302 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e h_step_24987
      omega
    · rintro (_ | s)
      · exact aux_lem_13324 u i (by omega)
      · change aux_sym_9536 g u (s : C)
        rw [← he s]
        exact hy _
  have h_step_32633 : ¬ AlgebraicIndependent ℚ z := by
    rw [ht.1.option_iff_transcendental]
    intro aux_sym_6778
    refine aux_sym_6778 ?_
    have := ht.isAlgebraic
    rw [Subtype.range_coe] at this ⊢
    exact Algebra.IsAlgebraic.isAlgebraic (u i)
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hG.2.2.1 EB g (Option t) z aux_sym_9871 h_step_32633
  have h_step_47354 : G g ≤ G (G g) := by
    refine h_step_48755.1 ?_
    have h1 := h_step_48755.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => h_step_8519 ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := AuxNs3511.of_mvpoly_option_lem_19 h_step_53716
  have h_step_25185 : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans h_step_47354), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ := aux_lem_31905 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact h_step_55918 (AuxNs3511.aux_sym_6714 h_step_47354 (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra aux_sym_3246
      push_neg at aux_sym_3246
      exact hP0 (Polynomial.ext fun k => by rw [aux_sym_3246 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_step_25185]
    exact aeval_ne_zero_lem_27 ht.1 hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_step_25185.symm]
    rw [hcomp, AuxNs3511.aeval_eval_of_mvpoly_lem_8]
    exact h_step_21811

theorem mvpoly_poly_ne_zero_lem_28 {C : Type} [Field C] [CharZero C] {τ : Type} {u : τ → C}
    (hu : AlgebraicIndependent ℚ u) {g : ℕ} {c : C} (hc : aux_sym_9536 g u c) :
    ∃ R : Polynomial (MvPolynomial τ ℤ), AuxNs4315 g R ∧ aeval u R.leadingCoeff ≠ 0 ∧
      R.eval₂ (aeval u).toRingHom c = 0 := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hc
  refine ⟨optionEquivLeft ℤ τ H, AuxNs3511.of_mvpoly_option_lem_19 h_step_53716, ?_, ?_⟩
  · refine aeval_ne_zero_lem_27 hu (Polynomial.leadingCoeff_ne_zero.2 fun h => h_step_8519 ?_)
    exact (optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm)
  · rw [AlgHom.toRingHom_eq_coe, AuxNs3511.aeval_eval_of_mvpoly_lem_8]
    exact h_step_21811

end AuxNs3019.AuxNs3294.AuxNs5908
