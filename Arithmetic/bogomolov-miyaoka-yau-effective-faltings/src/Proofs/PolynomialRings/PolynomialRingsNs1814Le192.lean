module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1814
open MvPolynomial

variable {E : Type} [Field E] (O : ValuationSubring E)

private lemma val_le_lem_192 {γ : O.ValueGroup} {a b c d : E} (hac : O.valuation (a - c) ≤ γ)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : O.valuation (b - d) ≤ γ) (hb : O.valuation b ≤ 1) (hc : O.valuation c ≤ 1) :
    O.valuation (a * b - c * d) ≤ γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine O.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hac hb
  · simpa using mul_le_mul' hc supp_coeff_le_of_mvpoly_poly_lem_80

private lemma polynomial_rings_eq_lem_2390 (a₁₁ a₁₀ h_step_hyp_9430 h_step_hyp_48632 b₁₁ h_step_hyp_25036 h_step_hyp_16572 h_step_hyp_61470 : E) :
    a₁₁ * b₁₁ - a₁₀ * h_step_hyp_25036 - h_step_hyp_9430 * h_step_hyp_16572 + h_step_hyp_48632 * h_step_hyp_61470 = (a₁₁ - a₁₀ - h_step_hyp_9430 + h_step_hyp_48632) * b₁₁ +
      (a₁₀ - h_step_hyp_48632) * (b₁₁ - h_step_hyp_25036) + (h_step_hyp_9430 - h_step_hyp_48632) * (b₁₁ - h_step_hyp_16572) + h_step_hyp_48632 * (b₁₁ - h_step_hyp_25036 - h_step_hyp_16572 + h_step_hyp_61470) := by
  ring

private lemma val_le_lem_18 {γ γ' : O.ValueGroup} {m a b c d b₁₁ : E}
    (hm : O.valuation m ≤ γ * γ') (h_val_le_hyp_28 : O.valuation b₁₁ ≤ 1) (ha : O.valuation a ≤ γ) (hb : O.valuation b ≤ γ')
    (hc : O.valuation c ≤ γ') (hd : O.valuation d ≤ γ) :
    O.valuation (m * b₁₁ + a * b + c * d) ≤ γ * γ' := by
  refine O.valuation.map_add_le (O.valuation.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hm h_val_le_hyp_28
  · exact mul_le_mul' ha hb
  · rw [mul_comm γ]; exact mul_le_mul' hc hd

def polynomialRingsDef_532 (γ γ' : O.ValueGroup) : Subring (E × E × E × E) where
  carrier := {a | a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
    O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
    O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
    O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ'}
  mul_mem' := by
    rintro ⟨a₁₁, a₁₀, h_step_hyp_9430, h_step_hyp_48632⟩ ⟨b₁₁, h_step_hyp_25036, h_step_hyp_16572, h_step_hyp_61470⟩ ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, h_step_hyp_2854, h_ne_zero_hyp_1466, h_step_hyp_28664, h_step_hyp_43308, h_step_hyp_41938⟩
      ⟨hb₁, hb₂, h_ideal_exists_hyp, h_ne_zero_hyp_388, h_eq_hyp_7132, h_eq_hyp_7738, h_eq_hyp_4768, h_eq_hyp_9462, h_step_hyp_18790⟩
    dsimp only at *
    simp only [← O.valuation_le_one_iff] at ha₁ ha₂ ha₃ h_eq_zero_hyp_52 hb₁ hb₂ h_ideal_exists_hyp h_ne_zero_hyp_388
    simp only [Prod.mk_mul_mk, Set.mem_setOf_eq, ← O.valuation_le_one_iff, map_mul]
    refine ⟨mul_le_one' ha₁ hb₁, mul_le_one' ha₂ hb₂, mul_le_one' ha₃ h_ideal_exists_hyp, mul_le_one' h_eq_zero_hyp_52 h_ne_zero_hyp_388,
      val_le_lem_192 O h_step_hyp_2854 h_eq_hyp_7132 hb₁ ha₃, val_le_lem_192 O h_ne_zero_hyp_1466 h_eq_hyp_7738 hb₂ h_eq_zero_hyp_52,
      val_le_lem_192 O h_step_hyp_28664 h_eq_hyp_4768 hb₁ ha₂, val_le_lem_192 O h_step_hyp_43308 h_eq_hyp_9462 h_ideal_exists_hyp h_eq_zero_hyp_52, ?_⟩
    rw [polynomial_rings_eq_lem_2390]
    refine O.valuation.map_add_le (val_le_lem_18 O h_step_hyp_41938 hb₁ h_ne_zero_hyp_1466 h_eq_hyp_4768 h_step_hyp_43308 h_eq_hyp_7132) ?_
    rw [map_mul]
    simpa using mul_le_mul' h_eq_zero_hyp_52 h_step_hyp_18790
  one_mem' := by simp
  add_mem' := by
    rintro ⟨a₁₁, a₁₀, h_step_hyp_9430, h_step_hyp_48632⟩ ⟨b₁₁, h_step_hyp_25036, h_step_hyp_16572, h_step_hyp_61470⟩ ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, h_step_hyp_2854, h_ne_zero_hyp_1466, h_step_hyp_28664, h_step_hyp_43308, h_step_hyp_41938⟩
      ⟨hb₁, hb₂, h_ideal_exists_hyp, h_ne_zero_hyp_388, h_eq_hyp_7132, h_eq_hyp_7738, h_eq_hyp_4768, h_eq_hyp_9462, h_step_hyp_18790⟩
    dsimp only at *
    simp only [Prod.mk_add_mk, Set.mem_setOf_eq]
    refine ⟨add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ h_ideal_exists_hyp, add_mem h_eq_zero_hyp_52 h_ne_zero_hyp_388, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_step_hyp_2854 h_eq_hyp_7132
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_ne_zero_hyp_1466 h_eq_hyp_7738
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_step_hyp_28664 h_eq_hyp_4768
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_step_hyp_43308 h_eq_hyp_9462
    · rw [show a₁₁ + b₁₁ - (a₁₀ + h_step_hyp_25036) - (h_step_hyp_9430 + h_step_hyp_16572) + (h_step_hyp_48632 + h_step_hyp_61470) =
        (a₁₁ - a₁₀ - h_step_hyp_9430 + h_step_hyp_48632) + (b₁₁ - h_step_hyp_25036 - h_step_hyp_16572 + h_step_hyp_61470) by ring]
      exact O.valuation.map_add_le h_step_hyp_41938 h_step_hyp_18790
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨a₁₁, a₁₀, h_step_hyp_9430, h_step_hyp_48632⟩ ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, h_step_hyp_2854, h_ne_zero_hyp_1466, h_step_hyp_28664, h_step_hyp_43308, h_step_hyp_41938⟩
    dsimp only at *
    simp only [Prod.neg_mk, Set.mem_setOf_eq]
    refine ⟨neg_mem ha₁, neg_mem ha₂, neg_mem ha₃, neg_mem h_eq_zero_hyp_52, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rw [show -a₁₁ - -a₁₀ - -h_step_hyp_9430 + -h_step_hyp_48632 = -(a₁₁ - a₁₀ - h_step_hyp_9430 + h_step_hyp_48632) by ring, Valuation.map_neg]
      exact h_step_hyp_41938

private lemma val_iff_lem_226 {γ γ' : O.ValueGroup} {a : E × E × E × E} :
    a ∈ polynomialRingsDef_532 O γ γ' ↔ a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
      O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
      O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
      O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ' :=
  Iff.rfl

variable {O}

theorem val_eq_lem_394 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ polynomialRingsDef_532 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    O.valuation a.1 = 1 ∧ O.valuation a.2.1 = 1 ∧ O.valuation a.2.2.1 = 1 := by
  obtain ⟨-, -, -, -, h₅, h₆, -, h₈, -⟩ := ha
  have h₃ : O.valuation a.2.2.1 = 1 :=
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₈.trans_lt hγ')
  exact ⟨h₃ ▸ Valuation.map_eq_of_sub_lt _ (h₃ ▸ h₅.trans_lt hγ),
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₆.trans_lt hγ), h₃⟩

private lemma val_eq_lem_440 {p q : E} (hp : O.valuation p = 1) (hq : O.valuation q = 1) :
    O.valuation (p⁻¹ - q⁻¹) = O.valuation (p - q) := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h0 => by simp [h0] at hq
  rw [inv_sub_inv' hp0 polynomial_rings_eq_lem_1442, map_mul, map_mul, map_inv₀, map_inv₀, hp, hq, Valuation.map_sub_swap]
  simp

theorem polynomial_rings_mem_of_val_lem_18 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ polynomialRingsDef_532 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    a⁻¹ ∈ polynomialRingsDef_532 O γ γ' := by
  obtain ⟨h₁₁, h₁₀, h₀₁⟩ := val_eq_lem_394 hγ hγ' ha h
  obtain ⟨a₁₁, a₁₀, h_step_hyp_9430, h_step_hyp_48632⟩ := a
  obtain ⟨-, -, -, -, h_step_hyp_2854, h_ne_zero_hyp_1466, h_step_hyp_28664, h_step_hyp_43308, h_step_hyp_41938⟩ := ha
  dsimp only at h h₁₁ h₁₀ h₀₁ h_step_hyp_2854 h_ne_zero_hyp_1466 h_step_hyp_28664 h_step_hyp_43308 h_step_hyp_41938
  have hu : ∀ {p : E}, O.valuation p = 1 → p * p⁻¹ = 1 := fun hp =>
    mul_inv_cancel₀ fun h0 => by simp [h0] at hp
  have h_eq_hyp_7132 := (val_eq_lem_440 h₁₁ h₀₁).trans_le h_step_hyp_2854
  have h_eq_hyp_7738 := (val_eq_lem_440 h₁₀ h).trans_le h_ne_zero_hyp_1466
  have h_eq_hyp_4768 := (val_eq_lem_440 h₁₁ h₁₀).trans_le h_step_hyp_28664
  have h_eq_hyp_9462 := (val_eq_lem_440 h₀₁ h).trans_le h_step_hyp_43308
  have hinv : ∀ {p : E}, O.valuation p = 1 → O.valuation p⁻¹ ≤ 1 := fun hp => by simp [map_inv₀, hp]
  simp only [Prod.inv_mk]
  refine ⟨(O.valuation_le_one_iff _).1 (hinv h₁₁), (O.valuation_le_one_iff _).1 (hinv h₁₀),
    (O.valuation_le_one_iff _).1 (hinv h₀₁), (O.valuation_le_one_iff _).1 (hinv h), h_eq_hyp_7132, h_eq_hyp_7738, h_eq_hyp_4768, h_eq_hyp_9462, ?_⟩
  have key : h_step_hyp_48632 * (a₁₁⁻¹ - a₁₀⁻¹ - h_step_hyp_9430⁻¹ + h_step_hyp_48632⁻¹) = -((a₁₁ - a₁₀ - h_step_hyp_9430 + h_step_hyp_48632) * a₁₁⁻¹ +
      (a₁₀ - h_step_hyp_48632) * (a₁₁⁻¹ - a₁₀⁻¹) + (h_step_hyp_9430 - h_step_hyp_48632) * (a₁₁⁻¹ - h_step_hyp_9430⁻¹)) := by
    linear_combination hu h₁₁ - hu h₁₀ - hu h₀₁ + hu h
  have zmodDef_48 := congrArg O.valuation key
  rw [map_mul, h, one_mul, Valuation.map_neg] at zmodDef_48
  rw [zmodDef_48]
  exact val_le_lem_18 O h_step_hyp_41938 (hinv h₁₁) h_ne_zero_hyp_1466 h_eq_hyp_4768 h_step_hyp_43308 h_eq_hyp_7132

theorem polynomial_rings_mem_of_mvpoly_poly_lem_270 {k σ : Type} [CommRing k] [Algebra k E] (P : MvPolynomial (σ ⊕ σ) k)
    (hP : ∀ α, algebraMap k E (P.coeff α) ∈ O) {γ γ' : O.ValueGroup} {x x₀ y y₀ : σ → E} (hx : ∀ i, x i ∈ O)
    (hx₀ : ∀ i, x₀ i ∈ O) (hy : ∀ i, y i ∈ O) (hy₀ : ∀ i, y₀ i ∈ O) (hxx : ∀ i, O.valuation (x i - x₀ i) ≤ γ)
    (h_step_hyp_19990 : ∀ i, O.valuation (y i - y₀ i) ≤ γ') :
    (aeval (Sum.elim x y) P, aeval (Sum.elim x y₀) P, aeval (Sum.elim x₀ y) P, aeval (Sum.elim x₀ y₀) P) ∈
      polynomialRingsDef_532 O γ γ' := by
  let φ := (aeval (Sum.elim x y)).prod ((aeval (Sum.elim x y₀)).prod
    ((aeval (Sum.elim x₀ y)).prod (aeval (R := k) (Sum.elim x₀ y₀))))
  change φ P ∈ _
  rw [aeval_unique φ, aeval_def, eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · simp [val_iff_lem_226, Prod.algebraMap_apply, hP α]
  · rcases i with i | i
    · simp [val_iff_lem_226, φ, hx i, hx₀ i, hxx i]
    · simp [val_iff_lem_226, φ, hy i, hy₀ i, h_step_hyp_19990 i]

end Corollaries.LogCotangent.PolynomialRingsNs1814
