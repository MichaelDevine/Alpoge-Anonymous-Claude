module
public import Proofs.NumberField.NumberFieldPolyAlgHom6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_9420

open NumberField Module Polynomial AuxNs3019.AuxNs6255

namespace AuxNs527

theorem eq_of_alg_hom_lem_5 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring K}
    (hO : O ∈ aux_decl_252 F K) {x : K} {a a' : F} (ha : O.valuation (x - algebraMap F K a) < 1)
    (ha' : O.valuation (x - algebraMap F K a') < 1) : a = a' := by
  by_contra aux_sym_8036
  have hc : a' - a ≠ 0 := sub_ne_zero.2 (Ne.symm aux_sym_8036)
  have h1 : O.valuation (algebraMap F K (a' - a)) < 1 := by
    have e : algebraMap F K (a' - a) = (x - algebraMap F K a) - (x - algebraMap F K a') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha ha')
  have h2 : O.valuation (algebraMap F K (a' - a)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hO.1 _)
  have h3 : algebraMap F K (a' - a) * algebraMap F K (a' - a)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have h4 : O.valuation (algebraMap F K (a' - a) * algebraMap F K (a' - a)⁻¹) < 1 := by
    rw [Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le h1 h2
  rw [h3, Valuation.map_one] at h4
  exact lt_irrefl _ h4

theorem ne_zero_of_poly_lem_8 (hS : AuxNs4352) {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} (hC : AuxNs699 F K) (hM : AuxNs3019.AuxNs6255.AuxNs6188 G t y) (hP : G.IsPrimitive) :
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0}.encard ≤ (aux_decl_252 F K).encard := by
  set S := {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0}
  have hx : ∀ p ∈ S, ∃ O ∈ aux_decl_252 F K, t ∈ O ∧ y ∈ O ∧ O.valuation (t - algebraMap F K p.1) < 1 ∧
      O.valuation (y - algebraMap F K p.2) < 1 := fun p hp => hS F K G t y hC hM hP p.1 p.2 hp.1 hp.2
  choose! f hf using hx
  have hinj : Set.InjOn f S := by
    intro p hp q hq hpq
    obtain ⟨hO, -, -, aux_sym_2202, hpy⟩ := hf p hp
    obtain ⟨-, -, -, hqt, h_step_31961⟩ := hf q hq
    rw [hpq] at hO aux_sym_2202 hpy
    exact Prod.ext (eq_of_alg_hom_lem_5 hO aux_sym_2202 hqt) (eq_of_alg_hom_lem_5 hO hpy h_step_31961)
  calc S.encard = (f '' S).encard := hinj.encard_image.symm
    _ ≤ (aux_decl_252 F K).encard := Set.encard_le_encard (Set.image_subset_iff.2 fun p hp => (hf p hp).1)

end AuxNs527

theorem aux_lem_30439 : AuxNs527 := by
  intro hU hG hS hF n d
  obtain ⟨γ, hγ⟩ := hG n
  have hb : ∀ g : ℕ, ∃ b : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (K : Type) [Field K] [Algebra F K], AuxNs699 F K → AuxNs3019.AuxNs6255.aux_sym_2928 F K = g → (aux_decl_252 F K).encard ≤ b := fun g =>
    if h : 2 ≤ g then (hU g h d).imp fun _ hB _ => hB else ⟨0, fun h' => absurd h' h⟩
  choose b hb using hb
  refine ⟨(Finset.Icc 2 γ).sup b + n ^ 2 * (2 * n - 1), fun F _ _ hd K _ _ G t y hC hg hM hD hP => ?_⟩
  have h_step_31441 : (aux_decl_252 F K).encard ≤ ((Finset.Icc 2 γ).sup b : ℕ) :=
    (hb _ hg F hd K hC rfl).trans
      (by exact_mod_cast Finset.le_sup (f := b) (Finset.mem_Icc.2 ⟨hg, hγ F K G t y hC hM hD⟩))
  calc {p : F × F | G.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0} ∪
          {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative G).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ ((Finset.Icc 2 γ).sup b : ℕ) + n ^ 2 * (2 * n - 1) :=
        add_le_add ((AuxNs527.ne_zero_of_poly_lem_8 hS hC hM hP).trans h_step_31441) (hF F K G t y n hM hD hP)
    _ = _ := by push_cast; rfl

end aux_sym_5167.aux_sym_9420
