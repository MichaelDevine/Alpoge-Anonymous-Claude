module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5432
open MvPolynomial

variable {E : Type} [Field E] (O : ValuationSubring E)

private lemma aux_le_lem_7034 {γ : O.ValueGroup} {a b c d : E} (hac : O.valuation (a - c) ≤ γ)
    (aux_sym_7917 : O.valuation (b - d) ≤ γ) (hb : O.valuation b ≤ 1) (hc : O.valuation c ≤ 1) :
    O.valuation (a * b - c * d) ≤ γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine O.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hac hb
  · simpa using mul_le_mul' hc aux_sym_7917

private lemma aux_eq_lem_5457 (a₁₁ a₁₀ h_step_8281 h_step_43040 b₁₁ h_step_22167 h_step_14593 h_step_54395 : E) :
    a₁₁ * b₁₁ - a₁₀ * h_step_22167 - h_step_8281 * h_step_14593 + h_step_43040 * h_step_54395 = (a₁₁ - a₁₀ - h_step_8281 + h_step_43040) * b₁₁ +
      (a₁₀ - h_step_43040) * (b₁₁ - h_step_22167) + (h_step_8281 - h_step_43040) * (b₁₁ - h_step_14593) + h_step_43040 * (b₁₁ - h_step_22167 - h_step_14593 + h_step_54395) := by
  ring

private lemma aux_le_lem_675 {γ γ' : O.ValueGroup} {m a b c d b₁₁ : E}
    (hm : O.valuation m ≤ γ * γ') (h_step_49500 : O.valuation b₁₁ ≤ 1) (ha : O.valuation a ≤ γ) (hb : O.valuation b ≤ γ')
    (hc : O.valuation c ≤ γ') (hd : O.valuation d ≤ γ) :
    O.valuation (m * b₁₁ + a * b + c * d) ≤ γ * γ' := by
  refine O.valuation.map_add_le (O.valuation.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hm h_step_49500
  · exact mul_le_mul' ha hb
  · rw [mul_comm γ]; exact mul_le_mul' hc hd

def valuationSubringDef_3 (γ γ' : O.ValueGroup) : Subring (E × E × E × E) where
  carrier := {a | a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
    O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
    O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
    O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ'}
  mul_mem' := by
    rintro ⟨a₁₁, a₁₀, h_step_8281, h_step_43040⟩ ⟨b₁₁, h_step_22167, h_step_14593, h_step_54395⟩ ⟨ha₁, ha₂, ha₃, h_step_19746, h_step_2460, h_step_40617, h_step_25328, h_step_38242, h_step_36999⟩
      ⟨hb₁, hb₂, h_step_49465, h_step_11590, h_step_41033, h_step_44475, h_step_27611, h_step_54017, h_step_16594⟩
    dsimp only at *
    simp only [← O.valuation_le_one_iff] at ha₁ ha₂ ha₃ h_step_19746 hb₁ hb₂ h_step_49465 h_step_11590
    simp only [Prod.mk_mul_mk, Set.mem_setOf_eq, ← O.valuation_le_one_iff, map_mul]
    refine ⟨mul_le_one' ha₁ hb₁, mul_le_one' ha₂ hb₂, mul_le_one' ha₃ h_step_49465, mul_le_one' h_step_19746 h_step_11590,
      aux_le_lem_7034 O h_step_2460 h_step_41033 hb₁ ha₃, aux_le_lem_7034 O h_step_40617 h_step_44475 hb₂ h_step_19746,
      aux_le_lem_7034 O h_step_25328 h_step_27611 hb₁ ha₂, aux_le_lem_7034 O h_step_38242 h_step_54017 h_step_49465 h_step_19746, ?_⟩
    rw [aux_eq_lem_5457]
    refine O.valuation.map_add_le (aux_le_lem_675 O h_step_36999 hb₁ h_step_40617 h_step_27611 h_step_38242 h_step_41033) ?_
    rw [map_mul]
    simpa using mul_le_mul' h_step_19746 h_step_16594
  one_mem' := by simp
  add_mem' := by
    rintro ⟨a₁₁, a₁₀, h_step_8281, h_step_43040⟩ ⟨b₁₁, h_step_22167, h_step_14593, h_step_54395⟩ ⟨ha₁, ha₂, ha₃, h_step_19746, h_step_2460, h_step_40617, h_step_25328, h_step_38242, h_step_36999⟩
      ⟨hb₁, hb₂, h_step_49465, h_step_11590, h_step_41033, h_step_44475, h_step_27611, h_step_54017, h_step_16594⟩
    dsimp only at *
    simp only [Prod.mk_add_mk, Set.mem_setOf_eq]
    refine ⟨add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ h_step_49465, add_mem h_step_19746 h_step_11590, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_step_2460 h_step_41033
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_step_40617 h_step_44475
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_step_25328 h_step_27611
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_step_38242 h_step_54017
    · rw [show a₁₁ + b₁₁ - (a₁₀ + h_step_22167) - (h_step_8281 + h_step_14593) + (h_step_43040 + h_step_54395) =
        (a₁₁ - a₁₀ - h_step_8281 + h_step_43040) + (b₁₁ - h_step_22167 - h_step_14593 + h_step_54395) by ring]
      exact O.valuation.map_add_le h_step_36999 h_step_16594
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨a₁₁, a₁₀, h_step_8281, h_step_43040⟩ ⟨ha₁, ha₂, ha₃, h_step_19746, h_step_2460, h_step_40617, h_step_25328, h_step_38242, h_step_36999⟩
    dsimp only at *
    simp only [Prod.neg_mk, Set.mem_setOf_eq]
    refine ⟨neg_mem ha₁, neg_mem ha₂, neg_mem ha₃, neg_mem h_step_19746, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rw [show -a₁₁ - -a₁₀ - -h_step_8281 + -h_step_43040 = -(a₁₁ - a₁₀ - h_step_8281 + h_step_43040) by ring, Valuation.map_neg]
      exact h_step_36999

private lemma aux_iff_lem_925 {γ γ' : O.ValueGroup} {a : E × E × E × E} :
    a ∈ valuationSubringDef_3 O γ γ' ↔ a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
      O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
      O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
      O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ' :=
  Iff.rfl

variable {O}

theorem aux_eq_lem_14337 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ valuationSubringDef_3 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    O.valuation a.1 = 1 ∧ O.valuation a.2.1 = 1 ∧ O.valuation a.2.2.1 = 1 := by
  obtain ⟨-, -, -, -, h₅, h₆, -, h₈, -⟩ := ha
  have h₃ : O.valuation a.2.2.1 = 1 :=
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₈.trans_lt hγ')
  exact ⟨h₃ ▸ Valuation.map_eq_of_sub_lt _ (h₃ ▸ h₅.trans_lt hγ),
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₆.trans_lt hγ), h₃⟩

private lemma aux_eq_lem_15814 {p q : E} (hp : O.valuation p = 1) (hq : O.valuation q = 1) :
    O.valuation (p⁻¹ - q⁻¹) = O.valuation (p - q) := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have aux_sym_2439 : q ≠ 0 := fun h0 => by simp [h0] at hq
  rw [inv_sub_inv' hp0 aux_sym_2439, map_mul, map_mul, map_inv₀, map_inv₀, hp, hq, Valuation.map_sub_swap]
  simp

theorem aux_mem_lem_1091 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ valuationSubringDef_3 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    a⁻¹ ∈ valuationSubringDef_3 O γ γ' := by
  obtain ⟨h₁₁, h₁₀, h₀₁⟩ := aux_eq_lem_14337 hγ hγ' ha h
  obtain ⟨a₁₁, a₁₀, h_step_8281, h_step_43040⟩ := a
  obtain ⟨-, -, -, -, h_step_2460, h_step_40617, h_step_25328, h_step_38242, h_step_36999⟩ := ha
  dsimp only at h h₁₁ h₁₀ h₀₁ h_step_2460 h_step_40617 h_step_25328 h_step_38242 h_step_36999
  have hu : ∀ {p : E}, O.valuation p = 1 → p * p⁻¹ = 1 := fun hp =>
    mul_inv_cancel₀ fun h0 => by simp [h0] at hp
  have h_step_41033 := (aux_eq_lem_15814 h₁₁ h₀₁).trans_le h_step_2460
  have h_step_44475 := (aux_eq_lem_15814 h₁₀ h).trans_le h_step_40617
  have h_step_27611 := (aux_eq_lem_15814 h₁₁ h₁₀).trans_le h_step_25328
  have h_step_54017 := (aux_eq_lem_15814 h₀₁ h).trans_le h_step_38242
  have hinv : ∀ {p : E}, O.valuation p = 1 → O.valuation p⁻¹ ≤ 1 := fun hp => by simp [map_inv₀, hp]
  simp only [Prod.inv_mk]
  refine ⟨(O.valuation_le_one_iff _).1 (hinv h₁₁), (O.valuation_le_one_iff _).1 (hinv h₁₀),
    (O.valuation_le_one_iff _).1 (hinv h₀₁), (O.valuation_le_one_iff _).1 (hinv h), h_step_41033, h_step_44475, h_step_27611, h_step_54017, ?_⟩
  have key : h_step_43040 * (a₁₁⁻¹ - a₁₀⁻¹ - h_step_8281⁻¹ + h_step_43040⁻¹) = -((a₁₁ - a₁₀ - h_step_8281 + h_step_43040) * a₁₁⁻¹ +
      (a₁₀ - h_step_43040) * (a₁₁⁻¹ - a₁₀⁻¹) + (h_step_8281 - h_step_43040) * (a₁₁⁻¹ - h_step_8281⁻¹)) := by
    linear_combination hu h₁₁ - hu h₁₀ - hu h₀₁ + hu h
  have aux_sym_1515 := congrArg O.valuation key
  rw [map_mul, h, one_mul, Valuation.map_neg] at aux_sym_1515
  rw [aux_sym_1515]
  exact aux_le_lem_675 O h_step_36999 (hinv h₁₁) h_step_40617 h_step_27611 h_step_38242 h_step_41033

theorem aeval_mem_of_mvpoly_alg_hom_lem_6 {k σ : Type} [CommRing k] [Algebra k E] (P : MvPolynomial (σ ⊕ σ) k)
    (hP : ∀ α, algebraMap k E (P.coeff α) ∈ O) {γ γ' : O.ValueGroup} {x x₀ y y₀ : σ → E} (hx : ∀ i, x i ∈ O)
    (hx₀ : ∀ i, x₀ i ∈ O) (hy : ∀ i, y i ∈ O) (hy₀ : ∀ i, y₀ i ∈ O) (hxx : ∀ i, O.valuation (x i - x₀ i) ≤ γ)
    (h_step_17688 : ∀ i, O.valuation (y i - y₀ i) ≤ γ') :
    (aeval (Sum.elim x y) P, aeval (Sum.elim x y₀) P, aeval (Sum.elim x₀ y) P, aeval (Sum.elim x₀ y₀) P) ∈
      valuationSubringDef_3 O γ γ' := by
  let φ := (aeval (Sum.elim x y)).prod ((aeval (Sum.elim x y₀)).prod
    ((aeval (Sum.elim x₀ y)).prod (aeval (R := k) (Sum.elim x₀ y₀))))
  change φ P ∈ _
  rw [aeval_unique φ, aeval_def, eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · simp [aux_iff_lem_925, Prod.algebraMap_apply, hP α]
  · rcases i with i | i
    · simp [aux_iff_lem_925, φ, hx i, hx₀ i, hxx i]
    · simp [aux_iff_lem_925, φ, hy i, hy₀ i, h_step_17688 i]

end AuxNs3019.AuxNs3294.AuxNs5432
