module
public import Proofs.General.AuxLemmas259
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs6034

open Module

theorem mem_of_submodule_lem_85 {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ] (V : Submodule K Φ)
    [FiniteDimensional K V] (hmul : ∀ z w, z ∈ V → w ∈ V → z * w ∈ V) (h1 : (1 : Φ) ∈ V) {z : Φ} (hz : z ∈ V) :
    z⁻¹ ∈ V := by
  by_cases h0 : z = 0
  · rw [h0, inv_zero]
    exact V.zero_mem
  let m : V →ₗ[K] V := (LinearMap.mulLeft K z).restrict fun w hw => hmul z w hz hw
  have hinj : Function.Injective m := by
    intro u v huv
    have h := congrArg Subtype.val huv
    simp only [m, LinearMap.restrict_apply, LinearMap.mulLeft_apply] at h
    exact Subtype.ext (mul_left_cancel₀ h0 h)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨1, h1⟩
  have hw' : z * w = 1 := congrArg Subtype.val hw
  rw [inv_eq_of_mul_eq_one_right hw']
  exact w.2

end aux_sym_5167.aux_sym_6953.Dual.AuxNs6034

namespace aux_sym_5167.aux_sym_6953.Dual

open Module AuxNs6034

public theorem aux_lem_12579 : auxDef_8496 := by
  intro hfix hmaps E H _ _ _ _ Θ Φ _ _ i₁ i₂ G G' y aux_sym_8200 hy
  classical
  obtain ⟨h_step_23875, h_step_3714⟩ := hfix E H Θ
  have aux_sym_9449 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.aux_sym_5575, add_zero])
  obtain ⟨K₁, hK₁⟩ := h_step_23875 G
  obtain ⟨K₂, hK₂⟩ := h_step_23875 G'
  have h_step_28830 : ∀ (K : IntermediateField aux_sym_7787 E) (S : AddSubgroup H), Θ.algHomDef_87 S K.val →
      ∀ x, x ∈ K ↔ ∀ a ∈ S, Θ.t a x = x := by
    intro K S hK x
    rw [← hK x]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
  have aux_sym_8921 : ∀ (K : IntermediateField aux_sym_7787 E) (S : AddSubgroup H), Θ.algHomDef_87 S K.val →
      FiniteDimensional K E ∧ finrank K E = Nat.card S := by
    intro K S hK
    have hbot : Θ.algHomDef_87 ⊥ (AlgHom.id aux_sym_7787 E) := by
      intro x
      simp only [AlgHom.coe_id, Set.range_id, Set.mem_univ, true_iff]
      intro a ha
      rw [AddSubgroup.mem_bot.1 ha]
      exact aux_sym_9449 x
    obtain ⟨h1, h2, -⟩ := h_step_3714 K E ⊥ S (AlgHom.id aux_sym_7787 E) K.val bot_le hbot hK fun x => rfl
    exact ⟨h1, by rw [h2, AddSubgroup.relIndex_bot_left]⟩
  obtain ⟨h_step_31306, hn₁⟩ := aux_sym_8921 K₁ G hK₁
  obtain ⟨h_step_39470, hn₂⟩ := aux_sym_8921 K₂ G' hK₂
  set Φ' := IntermediateField.adjoin aux_sym_7787
    (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x}) with h_step_43071
  have hi₁ : ∀ k : K₁, i₁ k ∈ Φ' := fun k =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨k, (h_step_28830 K₁ G hK₁ k).1 k.2, rfl⟩)
  have hi₂ : ∀ k : K₂, i₂ k ∈ Φ' := fun k =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, (h_step_28830 K₂ G' hK₂ k).1 k.2, rfl⟩)
  let b₁ := Module.finBasis K₁ E
  let b₂ := Module.finBasis K₂ E
  let gen : Fin (finrank K₁ E) × Fin (finrank K₂ E) → Φ := fun p => i₁ (b₁ p.1) * i₂ (b₂ p.2)
  set V : Submodule Φ' Φ := Submodule.span Φ' (Set.range gen) with hV
  have h_step_1975 : ∀ x x' : E, i₁ x * i₂ x' ∈ V := by
    intro x x'
    rw [← b₁.sum_repr x, ← b₂.sum_repr x', map_sum, map_sum, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
    have hc : i₁ ((b₁.repr x k : K₁) : E) * i₂ ((b₂.repr x' l : K₂) : E) ∈ Φ' := mul_mem (hi₁ _) (hi₂ _)
    have he : i₁ (b₁.repr x k • b₁ k) * i₂ (b₂.repr x' l • b₂ l) = (⟨_, hc⟩ : Φ') • gen (k, l) := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, gen]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l), rfl⟩)
  have h_step_52315 : (1 : Φ) ∈ V := by simpa using h_step_1975 1 1
  have h_step_44852 : ∀ z w, z ∈ V → w ∈ V → z * w ∈ V := by
    intro z w hz hw
    have hle : V * V ≤ V := by
      rw [hV, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
      have h : gen p * gen q = i₁ (b₁ p.1 * b₁ q.1) * i₂ (b₂ p.2 * b₂ q.2) := by
        simp only [gen, map_mul]
        ring
      show gen p * gen q ∈ _
      rw [h]
      exact h_step_1975 _ _
    exact hle (Submodule.mul_mem_mul hz hw)
  haveI : FiniteDimensional Φ' V := FiniteDimensional.span_of_finite Φ' (Set.finite_range gen)
  let W : Subfield Φ :=
    { carrier := V
      mul_mem' := fun hz hw => h_step_44852 _ _ hz hw
      one_mem' := h_step_52315
      add_mem' := fun hz hw => V.add_mem hz hw
      zero_mem' := V.zero_mem
      neg_mem' := fun hz => V.neg_mem hz
      inv_mem' := fun z hz => mem_of_submodule_lem_85 V h_step_44852 h_step_52315 hz }
  have aux_sym_3246 : ∀ z : Φ, z ∈ V := by
    intro z
    obtain ⟨-, -, aux_sym_446⟩ := aux_sym_8200
    have hz : z ∈ (⊤ : Subfield Φ) := Subfield.mem_top z
    rw [← aux_sym_446] at hz
    refine (Subfield.closure_le (t := W)).2 ?_ hz
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · show _ ∈ V
      simpa using h_step_1975 1 x
    · show _ ∈ V
      simpa using h_step_1975 x 1
  have htop : V = ⊤ := eq_top_iff.2 fun z _ => aux_sym_3246 z
  haveI : FiniteDimensional Φ' Φ := Module.Finite.equiv (LinearEquiv.ofTop V htop)
  have h_step_20249 : finrank Φ' Φ ≤ Nat.card G * Nat.card G' := by
    rw [← (LinearEquiv.ofTop V htop).finrank_eq]
    calc finrank Φ' V ≤ Fintype.card (Fin (finrank K₁ E) × Fin (finrank K₂ E)) := finrank_range_le_card gen
      _ = Nat.card G * Nat.card G' := by simp [hn₁, hn₂]
  choose τ hτ using fun p : G × G' => hmaps E E Φ i₁ i₂ aux_sym_8200 (Θ.t p.1) (Θ.t p.2)
  have huniq : ∀ p (σ : Φ ≃ₐ[aux_sym_7787] Φ), (∀ x, σ (i₁ x) = i₁ (Θ.t p.1 x)) → (∀ x, σ (i₂ x) = i₂ (Θ.t p.2 x)) →
      σ = τ p := fun p σ h1 h2 => (hτ p).2 σ ⟨h1, h2⟩
  let φ : Multiplicative (G × G') →* (Φ ≃ₐ[aux_sym_7787] Φ) :=
    { toFun := fun p => τ p.toAdd
      map_one' := (huniq _ 1 (fun x => by simp [aux_sym_9449]) fun x => by simp [aux_sym_9449]).symm
      map_mul' := fun p q => (huniq _ _ (fun x => by simp [Θ.aux_sym_5575, (hτ _).1.1])
        fun x => by simp [Θ.aux_sym_5575, (hτ _).1.2]).symm }
  have aux_sym_8343 : ∀ c d : H, (∀ x, Θ.t c x = Θ.t d x) → c = d := by
    intro c d h
    have h0 : c - d = 0 := Θ.faithful _ fun x => (Θ.t d).injective (by rw [← Θ.aux_sym_5575, add_sub_cancel]; exact h x)
    exact sub_eq_zero.1 h0
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hpq' : τ p.toAdd = τ q.toAdd := hpq
    have h1 : ∀ x, i₁ (Θ.t (p.toAdd.1 : H) x) = i₁ (Θ.t (q.toAdd.1 : H) x) := fun x => by
      rw [← (hτ _).1.1, ← (hτ _).1.1, hpq']
    have h2 : ∀ x, i₂ (Θ.t (p.toAdd.2 : H) x) = i₂ (Θ.t (q.toAdd.2 : H) x) := fun x => by
      rw [← (hτ _).1.2, ← (hτ _).1.2, hpq']
    exact Multiplicative.toAdd.injective (Prod.ext (Subtype.ext (aux_sym_8343 _ _ fun x => (i₁ : E →+* Φ).injective (h1 x)))
      (Subtype.ext (aux_sym_8343 _ _ fun x => (i₂ : E →+* Φ).injective (h2 x))))
  let Γ := φ.range
  haveI : Finite Γ := Finite.of_surjective (fun p => (⟨φ p, p, rfl⟩ : Γ)) (by rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩)
  haveI : Fintype Γ := Fintype.ofFinite Γ
  have h_step_31006 : Fintype.card Γ = Nat.card G * Nat.card G' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Nat.card_prod _ _
  have h_step_54887 : finrank (IntermediateField.fixedField Γ) Φ = Fintype.card Γ := FixedPoints.finrank_eq_card Γ Φ
  have hle : Φ' ≤ IntermediateField.fixedField Γ := by
    rw [h_step_43071, IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hx' : ∀ a ∈ G, Θ.t a x = x := hx
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨p, rfl⟩
      rw [show φ p = τ p.toAdd from rfl, (hτ _).1.1, hx' _ (p.toAdd.1).2]
    · have hx' : ∀ b ∈ G', Θ.t b x = x := hx
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨p, rfl⟩
      rw [show φ p = τ p.toAdd from rfl, (hτ _).1.2, hx' _ (p.toAdd.2).2]
  have h_step_35791 : y ∈ IntermediateField.fixedField Γ := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨p, rfl⟩
    exact hy (τ p.toAdd) _ (p.toAdd.1).2 _ (p.toAdd.2).2 (hτ _).1.1 (hτ _).1.2
  have heq : Φ' = IntermediateField.fixedField Γ :=
    IntermediateField.eq_of_le_of_finrank_le' hle (by rw [h_step_54887, h_step_31006]; exact h_step_20249)
  rw [heq]
  exact h_step_35791

end aux_sym_5167.aux_sym_6953.Dual
