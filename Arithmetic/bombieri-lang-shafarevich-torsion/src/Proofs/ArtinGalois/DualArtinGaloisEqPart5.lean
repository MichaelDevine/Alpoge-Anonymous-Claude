module
public import Proofs.ArtinGalois.DualArtinGalois3034

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open scoped NNReal ENNReal
open Module IntermediateField

attribute [local irreducible] IsCoeffEqPred6 artinGaloisDef_1520

variable {E F : Type} [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] {g : ℕ}

private theorem artin_galois_eq_lem_7354 (h : SchemesCurvesNs386) (j : E →ₐ[ArtinGaloisStruct462] F) {φ ψ : E} {x T : Fin g → E} (b : LinearRecurrenceNs4 ArtinGaloisStruct462 T)
    (e : sum_eq_lem_32 ArtinGaloisStruct462 (j φ) (j ∘ x) = sum_eq_lem_32 ArtinGaloisStruct462 (j ψ) (j ∘ T)) : sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ T := by
  have := (h ArtinGaloisStruct462 E ArtinGaloisStruct462 F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).2
    (Algebra.IsAlgebraic.of_finite ArtinGaloisStruct462 ArtinGaloisStruct462) ⟨T, b⟩ (by simpa [sum_eq_lem_32, add_neg_eq_zero] using e)
  simpa [sum_eq_lem_32, add_neg_eq_zero] using this

private theorem artin_galois_finite_lem_12 [Algebra E F] [IsScalarTower ArtinGaloisStruct462 E F] {x : Fin g → E}
    (h : LinearRecurrenceNs4 ArtinGaloisStruct462 (algebraMap E F ∘ x)) : FiniteDimensional E F := by
  let j := IsScalarTower.toAlgHom ArtinGaloisStruct462 E F
  have le : adjoin ArtinGaloisStruct462 (Set.range (algebraMap E F ∘ x)) ≤ j.fieldRange :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := h.2
  let _ := (inclusion le).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := adjoin ArtinGaloisStruct462 (Set.range (algebraMap E F ∘ x))) (S := j.fieldRange)
    (A := F) fun _ => rfl
  have : FiniteDimensional j.fieldRange F := .right (adjoin ArtinGaloisStruct462 (Set.range (algebraMap E F ∘ x))) _ _
  exact Module.Finite.of_equiv_equiv (A₁ := j.fieldRange) (B₁ := F) (AlgEquiv.ofInjectiveField j).symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun y => congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply y))

private theorem artin_galois_eq_lem_7502 (hA : CombinatoricsGraphNs574) (j : E →ₐ[ArtinGaloisStruct462] F) {y : Fin g → E} (hy : LinearRecurrenceNs4 ArtinGaloisStruct462 (j ∘ y)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ φ (x : Fin g → E), LinearRecurrenceNs4 ArtinGaloisStruct462 x → φ ≠ 0 → LinearRecurrenceNs4 ArtinGaloisStruct462 (j ∘ x) ∧
      ∀ σ : ArtinGaloisStruct462 →+* ℂ, IsCoeffEqPred6 σ (j φ) (j ∘ x) = n * IsCoeffEqPred6 σ φ x := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ArtinGaloisStruct462) (S := E) (A := F) fun c => (j.commutes c).symm
  have := artin_galois_finite_lem_12 (E := E) (F := F) hy
  exact ⟨finrank E F, finrank_pos.ne', fun φ x => hA E F g φ x this⟩

private theorem artin_galois_eq_lem_4394 (j : E →ₐ[ArtinGaloisStruct462] F) {y : Fin g → E} (h : LinearRecurrenceNs4 ArtinGaloisStruct462 (j ∘ y)) : LinearRecurrenceNs4 ArtinGaloisStruct462 y := by
  refine ⟨.of_comp j h.1, ?_⟩
  have := h.2
  have e : (adjoin ArtinGaloisStruct462 (Set.range y)).map j = adjoin ArtinGaloisStruct462 (Set.range (j ∘ y)) := by
    rw [adjoin_map, Set.range_comp]
  let k := ((adjoin ArtinGaloisStruct462 (Set.range y)).equivMap j).trans (equivOfEq e)
  let _ := ((j : E →+* F).comp (algebraMap (adjoin ArtinGaloisStruct462 (Set.range y)) E)).toAlgebra
  have : FiniteDimensional (adjoin ArtinGaloisStruct462 (Set.range y)) F := Module.Finite.of_equiv_equiv k.symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun z => congrArg Subtype.val (k.apply_symm_apply z))
  exact .of_injective (⟨(j : E →+* F), fun _ => rfl⟩ : E →ₐ[adjoin ArtinGaloisStruct462 (Set.range y)] F).toLinearMap j.injective

public theorem artin_galois_eq_lem_8526 : IsCoreArithmeticEqPred456 := by
  intro hB hM _ hA hC E F _ _ _ _ a j g φ₀ x₀ ⟨⟨b₀, z₀, r₀⟩, c₀, h⟩
  have b₂ : LinearRecurrenceNs4 ArtinGaloisStruct462 (j ∘ a ∘ x₀) := ((hB ArtinGaloisStruct462 E g x₀).2.2 b₀).2.1 _
    ((b₀.1.map' a.injective).map' j.injective)
  have b₁ := artin_galois_eq_lem_4394 j b₂
  obtain ⟨n, n₀, hn⟩ := artin_galois_eq_lem_7502 hA j b₂
  obtain ⟨k, k₀, hk⟩ := artin_galois_eq_lem_7502 hA a b₁
  have up : ∀ {m : ℕ} {t : ℝ≥0∞}, m ≠ 0 → 0 < t ∧ t < ⊤ → 0 < m * t ∧ m * t < ⊤ := fun m₀ ht =>
    ⟨ENNReal.mul_pos (Nat.cast_ne_zero.2 m₀) ht.1.ne', ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ht.2⟩
  have reg : ∀ {φ} {x : Fin g → F}, LinearRecurrenceNs φ x → LinearRecurrenceNs (j φ) (j ∘ x) := fun ⟨b, z, r⟩ =>
    ⟨(hn _ _ b z).1, by simpa using z, fun σ => by rw [(hn _ _ b z).2]; exact up n₀ (r σ)⟩
  have r₁ : LinearRecurrenceNs (a φ₀) (a ∘ x₀) :=
    ⟨b₁, by simpa using z₀, fun σ => by rw [(hk _ _ b₀ z₀).2]; exact up k₀ (r₀ σ)⟩
  obtain ⟨d, hd⟩ := (h _ _).1 (reg r₁)
  have scale (c : ArtinGaloisStruct462) : sum_eq_lem_32 ArtinGaloisStruct462 (j (algebraMap ArtinGaloisStruct462 F c * a φ₀)) (j ∘ a ∘ x₀) =
      sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 E (c * d) * φ₀) x₀ := by
    simp only [sum_eq_lem_32, map_mul, mul_smul, j.commutes] at hd ⊢
    rw [hd]
  refine ⟨r₁, hC.1 E F a g φ₀ x₀ _ _ 1 c₀ (by rw [map_one, one_mul]), fun φ x => ⟨fun r => ?_, fun c b z e σ => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (h _ _).1 (reg r)
    have d₀ : d ≠ 0 := fun q => (reg r₁).2.1 ((((hB ArtinGaloisStruct462 E g _).2.2 b₂).1 _).unique rfl (by rw [hd, q]; simp [sum_eq_lem_32]))
    exact ⟨c / d, artin_galois_eq_lem_7354 hM j b₁ (by rw [scale, div_mul_cancel₀ _ d₀, hc])⟩
  · have e₁ := (h _ _).2 _ (hn _ _ b z).1 (by simpa using z) ((hM.eq j e).trans (scale c)) σ
    have e₂ := (h _ _).2 _ b₂ (reg r₁).2.1 hd σ
    rw [(hn _ _ b₁ r₁.2.1).2] at e₂
    rw [(hn _ _ b z).2, map_mul, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc, ← e₂, mul_left_comm] at e₁
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 n₀) (ENNReal.natCast_ne_top n)).1 e₁

end Arithmetic2.AbelianHeights.Dual
