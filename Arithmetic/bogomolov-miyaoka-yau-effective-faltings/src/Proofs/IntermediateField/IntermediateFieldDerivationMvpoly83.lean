module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero12

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs185

theorem intermediate_field_of_derivation_lem_2 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (c : C)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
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
  have h0 : v c = 0 := hD v fun l => by
    rw [aux_sym_6589]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (aux_sym_6589 c).trans (hD1 ())
  rw [h0] at h1
  exact zero_ne_one h1

theorem sum_eq_zero_lem_12 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_step_53604 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) → ∀ i, ∑ a, h_step_53604 i a * v a = 0) (w : Fin n → Ω)
    (hw : ∀ i, ∑ a, lam i a • w a = 0) (j : Fin p') : ∑ a, h_step_53604 j a • w a = 0 := by
  classical
  let L : Fin p → (Fin n → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let L' : (Fin n → E) →ₗ[E] E := ∑ a, h_step_53604 j a • LinearMap.proj a
  have hL : ∀ i v, L i v = ∑ a, lam i a * v a := fun i v => by simp [L]
  have hL' : ∀ v, L' v = ∑ a, h_step_53604 j a * v a := fun v => by simp [L']
  have hmem : L' ∈ Submodule.span E (Set.range L) := mem_span_of_iInf_ker_le_ker fun v aux_sym_6589 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at aux_sym_6589
    rw [LinearMap.mem_ker, hL']
    exact h v (fun i => (hL i v) ▸ aux_sym_6589 i) j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
  have h_step_36023 : ∀ a, h_step_53604 j a = ∑ i, c i * lam i a := fun a => by
    have := congrArg (fun f : (Fin n → E) →ₗ[E] E => f (Pi.single a 1)) hc
    simp [hL, hL', Pi.single_apply] at this
    exact this.symm
  calc ∑ a, h_step_53604 j a • w a = ∑ a, ∑ i, (c i * lam i a) • w a := by simp_rw [h_step_36023, Finset.sum_smul]
    _ = ∑ i, c i • ∑ a, lam i a • w a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum, mul_smul]
    _ = 0 := by simp [hw]

end AuxNs185

open AuxNs5908.IntermediateFieldDerivationNs32

theorem mvpoly_poly_ne_zero_of_derivation_lem {G : ℕ → ℕ} (hG : AuxNs32.AuxNs263 G) (h_step_48755 : aux_sym_8606 G) {E C : Type} [Field E] [CharZero E]
    [Field C] [CharZero C] [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C)
    (hu : AlgebraicIndependent ℚ u) {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, aux_sym_9536 g u (y l)) (c : C) (hc : aux_sym_9536 g u c)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), AuxNs4315 (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom c = 0 := by
  classical
  have h_step_45287 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) c :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (AuxNs185.intermediate_field_of_derivation_lem_2 y c hD)
  obtain ⟨t, aux_sym_8993⟩ := (AlgebraicIndependent.matroid ℚ C).exists_isBasis (Set.range y)
  obtain ⟨hind, h_step_40749, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 aux_sym_8993
  have hct : IsAlgebraic (Algebra.adjoin ℚ t) c :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis aux_sym_8993).2 h_step_45287
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → C) := hind
  have : Fintype t := ((Set.finite_range y).subset h_step_40749).fintype
  choose e he using fun s : t => h_step_40749 s.2
  have h_step_24987 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim c Subtype.val
  let EB : AuxNs1828 := ⟨C, Fin a, u, hu⟩
  have aux_sym_9871 : EB.AuxStruct302 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e h_step_24987
      omega
    · rintro (_ | s)
      · exact hc
      · change aux_sym_9536 g u (s : C)
        rw [← he s]
        exact hy _
  have h_step_32633 : ¬ AlgebraicIndependent ℚ z := by
    rw [hti.option_iff_transcendental]
    intro aux_sym_6778
    refine aux_sym_6778 ?_
    rw [Subtype.range_coe]
    exact hct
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
      push Not at aux_sym_3246
      exact hP0 (Polynomial.ext fun k => by rw [aux_sym_3246 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_step_25185]
    exact aeval_ne_zero_lem_27 hti hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_step_25185.symm]
    rw [hcomp, AuxNs3511.aeval_eval_of_mvpoly_lem_8]
    exact h_step_21811

theorem sum_iff_lem_6 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_step_53604 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) ↔ ∀ i, ∑ a, h_step_53604 i a * v a = 0) (w : Fin n → Ω) :
    (∀ i, ∑ a, lam i a • w a = 0) ↔ ∀ i, ∑ a, h_step_53604 i a • w a = 0 := by
  exact ⟨fun hw => AuxNs185.sum_eq_zero_lem_12 lam h_step_53604 (fun v => (h v).1) w hw,
    fun hw => AuxNs185.sum_eq_zero_lem_12 h_step_53604 lam (fun v => (h v).2) w hw⟩

end AuxNs3019.AuxNs3294.AuxNs5236
