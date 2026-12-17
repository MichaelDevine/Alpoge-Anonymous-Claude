import Proofs.IntermediateField.IntermediateFieldNumberFieldSubmodule2
import Proofs.Padic.PadicPolyMatrixEq2
import Proofs.Valuation.ValuationPadicPolyIff2

open aux_sym_4781.AuxNs326
namespace AuxNs4304.AuxNs2639

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (aux_sym_5890 f)} {φ : aux_sym_5890 f →+* aux_sym_7787}

theorem mem_of_intermediate_field_subalgebra_lem {K : intermediateFieldDef_13} {z w : aux_sym_7787} (S : Subalgebra ℚ aux_sym_7787) (hK : ∀ a ∈ K,
    a ∈ S) (hz : z ∈ S)
    (hw : w ∈ K ⊔ IntermediateField.adjoin ℚ {z}) : w ∈ S := by
  have alg : S.IsAlgebraic := fun a _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a
  have le : K ⊔ IntermediateField.adjoin ℚ {z} ≤ alg.toIntermediateField :=
    sup_le (fun a ha => hK a ha) (IntermediateField.adjoin_simple_le_iff.2 hz)
  exact le hw

theorem mem_of_subalgebra_lem_14 {K : intermediateFieldDef_13} (β : Module.Basis (Fin n) ℚ K) (S : Subalgebra ℚ aux_sym_7787)
    (hβ : ∀ i, (β i : aux_sym_7787) ∈ S)
    (a : aux_sym_7787) (ha : a ∈ K) : a ∈ S := by
  have e := congrArg K.val (β.sum_repr ⟨a, ha⟩)
  rw [map_sum] at e
  refine (show _ = a from e) ▸ S.sum_mem fun i _ => ?_
  rw [map_rat_smul]
  exact S.smul_mem (hβ i) _

theorem norm_le_lem_277 {p : ℕ} [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p) {a : aux_sym_7787}
    (ha : IsIntegral ℤ a) : ‖ι a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral
    ((ha.map ι.toIntAlgHom).tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem AuxNs1843.norm_le_of_ring_hom_prime_lem_2 (h : AuxNs1843 Z φ) {p : ℕ} [Fact p.Prime]
    (ι : aux_sym_7787 →+* PadicAlgCl p)
    (γ : RingAut aux_sym_7787) {t : aux_sym_5890 f} (ht : IsIntegral ℤ (φ t)) (hm : 1 ≤ ‖ι (γ (φ t) - φ t)‖) :
    ∃ v, 1 ≤ ‖ι (γ (φ (finsetSumDef_137 Z v)) - φ (finsetSumDef_137 Z v))‖ := by
  by_contra! c
  refine absurd hm (not_le.2 ?_)
  clear hm
  have ht' := h.aux_iff_lem_56.1 ht
  clear ht
  induction ht' using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨v, rfl⟩ := m
    exact c v
  | zero => simp
  | add a b _ _ u v =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u v)
  | neg a _ u => rwa [map_neg, map_neg, ← neg_sub', map_neg, norm_neg]

theorem AuxNs1843.iff_of_number_field_lem_7 (h : AuxNs1843 Z φ) {K : intermediateFieldDef_13} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → aux_sym_5890 f} (hκ : ∀ i, φ (κ i) = β i) {δ x y : aux_sym_5890 f} (δ₀ : δ ≠ 0)
      (int : IsIntegral ℤ (φ δ)) :
    finsetDef_386 Z κ δ x y ↔ ringHomPrimeNormDef_5 K (φ δ) (φ x / φ y) := by
  have hw : Function.Injective fun v : Fin (s + 1) → Fin (aux_decl_360 f + 1) =>
      (finFunctionFinEquiv v : ℕ) := Fin.val_injective.comp finFunctionFinEquiv.injective
  have key : ∀ (γ : RingAut aux_sym_7787) (r : aux_sym_5890 f), (∀ a, γ (φ a) = φ (aux_sym_114 r a)) →
      (aux_sym_114 r x * y = x * aux_sym_114 r y ↔ γ (φ x / φ y) = φ x / φ y) := by
    intro γ r e
    rw [← h.injective.eq_iff, map_mul, map_mul, ← e, ← e, map_div₀]
    by_cases y₀ : φ y = 0
    · simp [y₀]
    · exact (div_eq_div_iff ((map_ne_zero γ).2 y₀) y₀).symm
  refine ⟨fun H p _ ι γ unit fr => ?_, fun H r hr fix => ?_⟩
  · obtain ⟨r, hr, e⟩ := h.restrict γ.1
    rcases H r hr (fun i => h.injective (by rw [← e, hκ]; exact γ.2 _ (β i).2)) with u | u
    · exact (key γ.1 r e).1 u
    · obtain ⟨_, ⟨v, rfl⟩, -, le⟩ := (h.aux_iff_lem_1256 hw δ₀ int).1 u p ι unit
      have := fr _ (norm_le_lem_277 ι
        (h.aux_iff_lem_56.2 (AddSubgroup.subset_closure ⟨v, rfl⟩)))
      beta_reduce at le
      rw [map_one, map_one, norm_one, map_sub, ← e] at le
      rw [pow_one] at this
      exact absurd le (not_le.2 this)
  obtain ⟨γ, e⟩ := (h.extend r hr).2
  by_cases ne : γ (φ x / φ y) = φ x / φ y
  · exact .inl ((key γ r e).2 ne)
  refine .inr ((h.aux_iff_lem_1256 hw δ₀ int).2 fun p _ ι unit => ?_)
  let E : RingAut aux_sym_7787 → Subalgebra ℚ aux_sym_7787 := fun σ =>
    AlgHom.equalizer (σ : aux_sym_7787 →+* aux_sym_7787).toRatAlgHom (AlgHom.id ℚ aux_sym_7787)
  have hγ : γ ∈ auxDef_1946 K := mem_of_subalgebra_lem_14 β (E γ) fun i => show γ (β i : aux_sym_7787) = β i by
    rw [← hκ, e, fix]
  have alg : IsIntegral ℚ (φ x / φ y) := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).isIntegral
  have := IntermediateField.adjoin.finiteDimensional alg
  let L : intermediateFieldDef_13 := K ⊔ IntermediateField.adjoin ℚ {φ x / φ y}
  have : NumberField L := NumberField.mk
  obtain ⟨i, hi⟩ := norm_le_lem_323 (K := K) (L := L) (ι := ι) le_sup_left
    (fun σ fr _ hz => mem_of_intermediate_field_subalgebra_lem (E σ.1) σ.2 (H p ι σ unit fr) hz)
    (NumberField.RingOfIntegers.basis L) (γ := ⟨γ, hγ⟩)
    ((le_sup_right : _ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ _)) ne
  have ratio : φ x / φ y ∈ φ.toRatAlgHom.range := by
    rw [div_eq_mul_inv]
    exact mul_mem ⟨x, rfl⟩ (φ.toRatAlgHom.range.inv_mem_of_algebraic (x := ⟨φ y, y, rfl⟩)
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _))
  obtain ⟨t, ht⟩ := mem_of_intermediate_field_subalgebra_lem φ.toRatAlgHom.range
    (mem_of_subalgebra_lem_14 β _ fun i => ⟨κ i, hκ i⟩) ratio (NumberField.RingOfIntegers.basis L i : L).2
  replace ht : φ t = _ := ht
  obtain ⟨v, aux_sym_6589⟩ := h.norm_le_of_ring_hom_prime_lem_2 ι γ (t := t)
    (ht ▸ (NumberField.RingOfIntegers.basis L i).isIntegral_coe.map L.val.toRingHom.toIntAlgHom)
      (ht ▸ hi)
  rw [e, ← map_sub] at aux_sym_6589
  refine ⟨_, ⟨v, rfl⟩, fun z₀ => ?_, by simpa only [map_one, norm_one] using aux_sym_6589⟩
  beta_reduce at z₀
  rw [z₀, map_zero, norm_zero] at aux_sym_6589
  exact absurd aux_sym_6589 (by norm_num)

end AuxNs4304.AuxNs2639
