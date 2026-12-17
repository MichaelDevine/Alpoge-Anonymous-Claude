module
public import Proofs.IntermediateField.IntermediateFieldValuationKaehler

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open scoped NNReal ENNReal
open Module IntermediateField

attribute [local irreducible] ringHomComplexEnnrealDef valuationEnnrealNnrealDef

variable {E F : Type} [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] {g : ℕ}

private theorem eq_of_alg_hom_lem_209 (h : AuxNs2730) (j : E →ₐ[aux_sym_7787] F) {φ ψ : E} {x T : Fin g → E} (b : AuxNs146 aux_sym_7787 T)
    (e : aux_sym_198 aux_sym_7787 (j φ) (j ∘ x) = aux_sym_198 aux_sym_7787 (j ψ) (j ∘ T)) : aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ T := by
  have := (h aux_sym_7787 E aux_sym_7787 F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).2
    (Algebra.IsAlgebraic.of_finite aux_sym_7787 aux_sym_7787) ⟨T, b⟩ (by simpa [aux_sym_198, add_neg_eq_zero] using e)
  simpa [aux_sym_198, add_neg_eq_zero] using this

private theorem of_alg_hom_lem_35 [Algebra E F] [IsScalarTower aux_sym_7787 E F] {x : Fin g → E}
    (h : AuxNs146 aux_sym_7787 (algebraMap E F ∘ x)) : FiniteDimensional E F := by
  let j := IsScalarTower.toAlgHom aux_sym_7787 E F
  have le : adjoin aux_sym_7787 (Set.range (algebraMap E F ∘ x)) ≤ j.fieldRange :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := h.2
  let _ := (inclusion le).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := adjoin aux_sym_7787 (Set.range (algebraMap E F ∘ x))) (S := j.fieldRange)
    (A := F) fun _ => rfl
  have : FiniteDimensional j.fieldRange F := .right (adjoin aux_sym_7787 (Set.range (algebraMap E F ∘ x))) _ _
  exact Module.Finite.of_equiv_equiv (A₁ := j.fieldRange) (B₁ := F) (AlgEquiv.ofInjectiveField j).symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun y => congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply y))

private theorem ring_hom_complex_ne_zero_of_alg_hom_lem (hA : AuxNs3753) (j : E →ₐ[aux_sym_7787] F) {y : Fin g → E} (hy : AuxNs146 aux_sym_7787 (j ∘ y)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ φ (x : Fin g → E), AuxNs146 aux_sym_7787 x → φ ≠ 0 → AuxNs146 aux_sym_7787 (j ∘ x) ∧
      ∀ σ : aux_sym_7787 →+* ℂ, ringHomComplexEnnrealDef σ (j φ) (j ∘ x) = n * ringHomComplexEnnrealDef σ φ x := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := aux_sym_7787) (S := E) (A := F) fun c => (j.commutes c).symm
  have := of_alg_hom_lem_35 (E := E) (F := F) hy
  exact ⟨finrank E F, finrank_pos.ne', fun φ x => hA E F g φ x this⟩

private theorem of_alg_hom_lem_102 (j : E →ₐ[aux_sym_7787] F) {y : Fin g → E} (h : AuxNs146 aux_sym_7787 (j ∘ y)) : AuxNs146 aux_sym_7787 y := by
  refine ⟨.of_comp j h.1, ?_⟩
  have := h.2
  have e : (adjoin aux_sym_7787 (Set.range y)).map j = adjoin aux_sym_7787 (Set.range (j ∘ y)) := by
    rw [adjoin_map, Set.range_comp]
  let k := ((adjoin aux_sym_7787 (Set.range y)).equivMap j).trans (equivOfEq e)
  let _ := ((j : E →+* F).comp (algebraMap (adjoin aux_sym_7787 (Set.range y)) E)).toAlgebra
  have : FiniteDimensional (adjoin aux_sym_7787 (Set.range y)) F := Module.Finite.of_equiv_equiv k.symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun z => congrArg Subtype.val (k.apply_symm_apply z))
  exact .of_injective (⟨(j : E →+* F), fun _ => rfl⟩ : E →ₐ[adjoin aux_sym_7787 (Set.range y)] F).toLinearMap j.injective

public theorem aux_lem_26903 : auxDef_2168 := by
  intro hB hM _ hA hC E F _ _ _ _ a j g φ₀ x₀ ⟨⟨b₀, z₀, r₀⟩, c₀, h⟩
  have b₂ : AuxNs146 aux_sym_7787 (j ∘ a ∘ x₀) := ((hB aux_sym_7787 E g x₀).2.2 b₀).2.1 _
    ((b₀.1.map' a.injective).map' j.injective)
  have b₁ := of_alg_hom_lem_102 j b₂
  obtain ⟨n, n₀, hn⟩ := ring_hom_complex_ne_zero_of_alg_hom_lem hA j b₂
  obtain ⟨k, k₀, hk⟩ := ring_hom_complex_ne_zero_of_alg_hom_lem hA a b₁
  have up : ∀ {m : ℕ} {t : ℝ≥0∞}, m ≠ 0 → 0 < t ∧ t < ⊤ → 0 < m * t ∧ m * t < ⊤ := fun m₀ ht =>
    ⟨ENNReal.mul_pos (Nat.cast_ne_zero.2 m₀) ht.1.ne', ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ht.2⟩
  have reg : ∀ {φ} {x : Fin g → F}, AuxNs19 φ x → AuxNs19 (j φ) (j ∘ x) := fun ⟨b, z, r⟩ =>
    ⟨(hn _ _ b z).1, by simpa using z, fun σ => by rw [(hn _ _ b z).2]; exact up n₀ (r σ)⟩
  have r₁ : AuxNs19 (a φ₀) (a ∘ x₀) :=
    ⟨b₁, by simpa using z₀, fun σ => by rw [(hk _ _ b₀ z₀).2]; exact up k₀ (r₀ σ)⟩
  obtain ⟨d, hd⟩ := (h _ _).1 (reg r₁)
  have scale (c : aux_sym_7787) : aux_sym_198 aux_sym_7787 (j (algebraMap aux_sym_7787 F c * a φ₀)) (j ∘ a ∘ x₀) =
      aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 E (c * d) * φ₀) x₀ := by
    simp only [aux_sym_198, map_mul, mul_smul, j.commutes] at hd ⊢
    rw [hd]
  refine ⟨r₁, hC.1 E F a g φ₀ x₀ _ _ 1 c₀ (by rw [map_one, one_mul]), fun φ x => ⟨fun r => ?_, fun c b z e σ => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (h _ _).1 (reg r)
    have d₀ : d ≠ 0 := fun q => (reg r₁).2.1 ((((hB aux_sym_7787 E g _).2.2 b₂).1 _).unique rfl (by rw [hd, q]; simp [aux_sym_198]))
    exact ⟨c / d, eq_of_alg_hom_lem_209 hM j b₁ (by rw [scale, div_mul_cancel₀ _ d₀, hc])⟩
  · have e₁ := (h _ _).2 _ (hn _ _ b z).1 (by simpa using z) ((hM.eq j e).trans (scale c)) σ
    have e₂ := (h _ _).2 _ b₂ (reg r₁).2.1 hd σ
    rw [(hn _ _ b₁ r₁.2.1).2] at e₂
    rw [(hn _ _ b z).2, map_mul, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc, ← e₂, mul_left_comm] at e₁
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 n₀) (ENNReal.natCast_ne_top n)).1 e₁

end aux_sym_5167.aux_sym_6953.Dual
