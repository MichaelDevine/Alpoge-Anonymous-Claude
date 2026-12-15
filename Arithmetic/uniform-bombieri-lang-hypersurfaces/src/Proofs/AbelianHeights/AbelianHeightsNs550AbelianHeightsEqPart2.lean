module
public import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights798

public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550

open AbcStatement Module NumberField

namespace AbelianHeightsNs576

lemma abelian_heights_eq_lem_2918 {K : Type} [Field K] (f : K →+* ℂ) (c₄ c₆ : K) :
    (abelianHeightsDef_798 c₄ c₆).map f = abelianHeightsDef_798 (f c₄) (f c₆) := by
  simp [abelianHeightsDef_798, WeierstrassCurve.map, map_ofNat f 27, map_ofNat f 54]

lemma abelian_heights_eq_zero_lem_88 {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (W : WeierstrassCurve K)
    (W' : WeierstrassCurve ℂ) (hW : W.map f = W') {x y : K} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (f x) (f y)) (n : ℕ)
    (hn : n • (.some _ _ h' : W'.toAffine.Point) = 0) :
    n • (.some x y h : W.toAffine.Point) = 0 := by
  subst hW
  let := f.toAlgebra
  have e :=
    map_nsmul (WeierstrassCurve.Affine.Point.map (W' := W) (F := K) (Algebra.ofId K ℂ)) n
      (WeierstrassCurve.Affine.Point.some x y h : (W.baseChange K).toAffine.Point)
  exact WeierstrassCurve.Affine.Point.map_injective (W' := W) (F := K) (Algebra.ofId K ℂ)
    (e.trans hn)

lemma abelian_heights_eq_zero_lem_148 {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (c₄ c₆ x y : K)
    (C₄ C₆ X Y : ℂ) (h₄ : f c₄ = C₄) (h₆ : f c₆ = C₆) (hx : f x = X) (hy : f y = Y) (n : ℕ)
    (hC : ∃ h, n • (.some X Y h : (abelianHeightsDef_798 C₄ C₆).toAffine.Point) = 0) :
    ∃ h : (abelianHeightsDef_798 c₄ c₆).toAffine.Nonsingular x y,
      n • (.some x y h : (abelianHeightsDef_798 c₄ c₆).toAffine.Point) = 0 := by
  subst h₄ h₆ hx hy
  obtain ⟨h', hn⟩ := hC
  have h : (abelianHeightsDef_798 c₄ c₆).toAffine.Nonsingular x y := by
    rw [← WeierstrassCurve.Affine.map_nonsingular (W := (abelianHeightsDef_798 c₄ c₆).toAffine) f.injective]
    rwa [WeierstrassCurve.Affine.map, abelian_heights_eq_lem_2918]
  exact ⟨h, abelian_heights_eq_zero_lem_88 f _ _ (abelian_heights_eq_lem_2918 f c₄ c₆) h h' n hn⟩

lemma abelian_heights_mem_of_zmod_lem_6 {p : ℕ} [NeZero p] (Λ : PeriodPair) (h : Fin 2 → ZMod 2)
    (a : Fin 2 → ZMod p) : ((2 * p : ℕ) : ℂ) * matrixZmodZmodDef_12 Λ h a ∈ Λ.lattice := by
  rw [PeriodPair.mem_lattice]
  refine ⟨p * (h 0).val + 2 * (a 0).val, p * (h 1).val + 2 * (a 1).val, ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [matrixZmodZmodDef_12, polynomialRingsDef_88]
  push_cast
  field_simp
  ring

end AbelianHeightsNs576

open AbelianHeightsNs576 in
theorem abelian_heights_eq_lem_1948 : AbelianHeightsNs576 := by
  intro hW p _ L _ j Λ A _ hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hdisc, -, ⟨u, v, hu, core_arithmetic_eq_lem_15176⟩, x, y, hxy, -⟩ := hL
  let S : Set Algebraic2 :=
    Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => x q.1 q.2) ∪
      Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => y q.1 q.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let M : IntermediateField ℚ Algebraic2 := L ⊔ IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  have : NumberField M := ⟨⟩
  have h_eq_hyp_9294 : L ≤ M := le_sup_left
  have hSM : ∀ z ∈ S, z ∈ M := fun z hz => le_sup_right (a := L) (IntermediateField.subset_adjoin ℚ S hz)
  let f : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hf : ∀ z : M, f z = ((z : Algebraic2) : ℂ) := fun _ => rfl
  let c₄ : M := IntermediateField.inclusion h_eq_hyp_9294 u / 108
  let c₆ : M := IntermediateField.inclusion h_eq_hyp_9294 v / 216
  have h₄ : f c₄ = Λ.g₂ / 108 := by
    simp only [c₄, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 108) hu
  have h₆ : f c₆ = Λ.g₃ / 216 := by
    simp only [c₆, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 216) core_arithmetic_eq_lem_15176
  refine ⟨M, inferInstance, c₄, c₆, h_eq_hyp_9294, h₄, h₆, fun h a hz => ?_⟩
  let xM : M := ⟨x h a, hSM _ (Or.inl ⟨(h, a), rfl⟩)⟩
  let primeDef_66 : M := ⟨y h a, hSM _ (Or.inr ⟨(h, a), rfl⟩)⟩ / 2
  have hx : f xM = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) := (hxy h a).1
  have hy : f primeDef_66 = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a) / 2 := by
    simp only [primeDef_66, map_div₀, map_ofNat]
    exact congrArg (· / 2) (hxy h a).2
  have h_le_hyp_5180 : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 := by rw [hdisc]; norm_num
  obtain ⟨hP, hn⟩ := abelian_heights_eq_zero_lem_148 f c₄ c₆ xM primeDef_66 _ _ _ _ h₄ h₆ hx hy (2 * p)
    (hW Λ _ (2 * p) h_le_hyp_5180 hz (abelian_heights_mem_of_zmod_lem_6 Λ h a))
  exact ⟨xM, primeDef_66, hP, hx, hy, hn⟩

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550
