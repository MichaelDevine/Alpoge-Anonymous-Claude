module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module IsDedekindDomain

attribute [-instance] AuxNs4306.witt_lem_2

private lemma mvpoly_alg_hom_eq_lem_14 {F : Type} [Field F] [Algebra ℚ F] (x : F) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 0)
        (mvpolyDef_128.map (algebraMap (𝓞 ℚ) ℚ)) = x * (x - 1) := by
  simp [mvpolyDef_128]

private lemma mvpoly_alg_hom_eq_lem_32 {F : Type} [Field F] [Algebra ℚ F] {x : F} (hx : x ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 1)
        (mvpolyDef_128.map (algebraMap (𝓞 ℚ) ℚ)) = (x - 1) / x ^ 2 := by
  simp [mvpolyDef_128]
  field_simp

private lemma ne_of_number_field_lem
    (aux_sym_6589 : matrixDef_191.mvpolyDef_336 schemeSheafDef_31 mvpolyDef_128)
    {F : Type} [Field F] [NumberField F] [Algebra ℚ F] {x : F} (hx : x ≠ 0)
    {w : HeightOneSpectrum (𝓞 F)}
    (hw : matrixDef_191.sheafNumberFieldAlgHomDef_2 schemeSheafDef_31 ![1, x] w) :
    w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1 := by
  obtain ⟨b, -, -, hlt⟩ := hw mvpolyDef_128 aux_sym_6589
  by_contra! aux_sym_8036
  obtain ⟨h1, h2⟩ := aux_sym_8036
  change Fin 2 at b
  fin_cases b
  · have e := mvpoly_alg_hom_eq_lem_14 (F := F) x
    erw [e] at hlt
    rw [map_mul, h1, h2, mul_one] at hlt
    exact lt_irrefl _ hlt
  · have e := mvpoly_alg_hom_eq_lem_32 (F := F) hx
    erw [e] at hlt
    rw [map_div₀, map_pow, h1, h2, one_pow, div_one] at hlt
    exact lt_irrefl _ hlt

private lemma sum_le_lem_386 {α : Type*} {p q : α → Prop} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hq : {a | q a}.Finite) (h : ∀ a, p a → q a) :
    (∑ᶠ (a : α) (_ : p a), f a) ≤ ∑ᶠ (a : α) (_ : q a), f a := by
  have hp : {a | p a}.Finite := hq.subset fun a ha => h a ha
  change (∑ᶠ (a : α) (_ : a ∈ {a | p a}), f a) ≤ ∑ᶠ (a : α) (_ : a ∈ {a | q a}), f a
  rw [finsum_mem_eq_finite_toFinset_sum f hp, finsum_mem_eq_finite_toFinset_sum f hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hq.mem_toFinset.2 (h a (hp.mem_toFinset.1 ha))) fun a _ _ => hf a

theorem aux_lem_12145 : auxDef_9188 := by
  classical
  intro aux_sym_6589 F _ _ inst x hx0 hx1
  have h_step_7377 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    refine (AuxNs3019.finsetDef_122 x ∪ AuxNs3019.finsetDef_122 (x - 1)).finite_toSet.subset ?_
    intro v hv'
    rcases hv' with h | h
    · exact Finset.mem_union_left _ ((AuxNs3019.aux_iff_lem_416 hx0).2 h)
    · exact Finset.mem_union_right _ ((AuxNs3019.aux_iff_lem_416 h_step_7377).2 h)
  have hsum := sum_le_lem_386 (f := fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) (fun _ => Real.log_natCast_nonneg _) hS
      (p := fun w => matrixDef_191.sheafNumberFieldAlgHomDef_2 schemeSheafDef_31 ![1, x] w)
      fun w hw => ne_of_number_field_lem aux_sym_6589 hx0 hw
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  unfold AuxNs4306.finrankSumDef aux_sym_4157.finrankIdealLogDef_6
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end aux_sym_5167.V.aux_sym_956
