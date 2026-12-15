import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8

namespace CoreArithmeticNs2522.AbelianHeightsNs4

namespace ArtinGaloisNs808

open NumberField Height

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

noncomputable abbrev convex_measure_prop_lem_12 (i : L →+* ℂ) : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange

theorem artin_galois_mem_lem_12 (i : L →+* ℂ) (x : L) : i x ∈ convex_measure_prop_lem_12 i := AlgHom.mem_fieldRange.2 ⟨x, rfl⟩

instance (i : L →+* ℂ) : FiniteDimensional ℚ (convex_measure_prop_lem_12 i) :=
  Module.Finite.of_surjective
    ({ toFun := fun x => ⟨i x, artin_galois_mem_lem_12 i x⟩
       map_add' := fun x y => Subtype.ext (map_add i x y)
       map_smul' := fun c x => Subtype.ext (map_rat_smul i c x) } : L →ₗ[ℚ] convex_measure_prop_lem_12 i)
    fun z => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨x, Subtype.ext hx⟩

noncomputable abbrev artinGaloisDef_1588 (i : L →+* ℂ) (i' : L' →+* ℂ) : IntermediateField ℚ ℂ := convex_measure_prop_lem_12 i ⊔ convex_measure_prop_lem_12 i'

instance (i : L →+* ℂ) (i' : L' →+* ℂ) : NumberField (artinGaloisDef_1588 i i') := {}

noncomputable def left (i : L →+* ℂ) (i' : L' →+* ℂ) : L →+* artinGaloisDef_1588 i i' :=
  i.codRestrict (artinGaloisDef_1588 i i') fun x => le_sup_left (a := convex_measure_prop_lem_12 i) (b := convex_measure_prop_lem_12 i') (artin_galois_mem_lem_12 i x)

noncomputable def right (i : L →+* ℂ) (i' : L' →+* ℂ) : L' →+* artinGaloisDef_1588 i i' :=
  i'.codRestrict (artinGaloisDef_1588 i i') fun x => le_sup_right (a := convex_measure_prop_lem_12 i) (b := convex_measure_prop_lem_12 i') (artin_galois_mem_lem_12 i' x)

theorem artin_galois_ne_zero_lem_280 {ι : Type} (i : L →+* ℂ) (i' : L' →+* ℂ) {v : ι → ℂ} {y : ι → L} {y' : ι → L'}
    (h : PolynomialRingsRepresentsNs i y v) (h' : PolynomialRingsRepresentsNs i' y' v) :
    ∃ μ : artinGaloisDef_1588 i i', μ ≠ 0 ∧ (fun j => right i i' (y' j)) = μ • fun j => left i i' (y j) := by
  obtain ⟨κ, hκ, rfl⟩ := h
  obtain ⟨κ', hκ', e⟩ := h'
  have key : ∀ j, κ * i (y j) = κ' * i' (y' j) := fun j => congrFun e j
  by_cases hy : ∀ j, y j = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    funext j
    have d : i' (y' j) = 0 := by
      have := key j
      rw [hy j, map_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ'
    rw [(map_eq_zero i').1 d, hy j, map_zero, map_zero]
  · simp only [not_forall] at hy
    obtain ⟨j₀, prop_fld_236⟩ := hy
    have h₀ : i (y j₀) ≠ 0 := (map_ne_zero i).2 prop_fld_236
    have h₀' : y' j₀ ≠ 0 := by
      intro d
      have := key j₀
      rw [d, map_zero, mul_zero] at this
      exact mul_ne_zero hκ h₀ this
    refine ⟨right i i' (y' j₀) / left i i' (y j₀), div_ne_zero ((map_ne_zero _).2 h₀') ((map_ne_zero _).2 prop_fld_236),
      funext fun j => Subtype.ext ?_⟩
    show i' (y' j) = i' (y' j₀) / i (y j₀) * i (y j)
    rw [div_mul_eq_mul_div, eq_div_iff h₀]
    refine mul_left_cancel₀ hκ' ?_
    linear_combination (-(i (y j₀))) * key j + i (y j) * key j₀

end ArtinGaloisNs808

theorem artin_galois_eq_lem_4400 : ArtinGaloisNs808 := by
  intro ι L L' _ _ _ _ _ i i' v y y' h h'
  obtain ⟨μ, hμ, e⟩ := ArtinGaloisNs808.artin_galois_ne_zero_lem_280 i i' h h'
  rw [← LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 (ArtinGaloisNs808.left i i') y, ← LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 (ArtinGaloisNs808.right i i') y', e,
    Height.logHeight_smul_eq_logHeight _ hμ]

end CoreArithmeticNs2522.AbelianHeightsNs4
