import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace33

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field

namespace AuxNs353
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : AuxNs353 F K g)

theorem aux_iff_lem_664 (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.aux_sym_1139), RingHom.mem_ker]

theorem aux_sym_5914 (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem alg_hom_mem_lem_28 (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) : D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem aux_lem_9818 : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V := ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.aux_sym_5914 a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => D.alg_hom_mem_lem_28 (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_, fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (D.aux_sym_5914 a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem aux_ne_zero_lem_190 : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem aux_eq_lem_13284 : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm (not_lt.1 fun h => D.aux_ne_zero_lem_190 ((D.aux_iff_lem_664 _).2 h))

theorem aux_lem_19810 : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.aux_sym_2928.1.2 _ fun h => D.regular.1 (D.alg_hom_mem_lem_28 _ h)).imp_right And.left

theorem aux_lem_5547 : Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.aux_sym_2928.2.2 _ D.regular.1).imp_right And.left

theorem aux_mem_lem_2063 {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (D.aux_sym_5914 a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aux_mem_lem_2456 (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := D.alg_hom_mem_lem_28 ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, D.aux_mem_lem_2063 hx'⟩ ⟨y, D.aux_mem_lem_2063 hy'⟩).symm ▸ add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, D.aux_mem_lem_2063 hx'⟩ ⟨y, D.aux_mem_lem_2063 hy'⟩).symm ▸ mul_mem (hx _) (hy _)

def ringHomDef_89 : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => D.aux_mem_lem_2063 f.2

theorem aux_sym_10156 {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq D.ringHomDef_89 (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem aux_lem_18928 (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := D.ringHomDef_89.toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp D.ringHomDef_89).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => D.aux_mem_lem_2456 _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def aux_decl_130 : D.V := ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, D.aux_eq_lem_13284, inv_one])⟩

theorem aux_lem_12347 : D.ρ D.aux_decl_130 = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.aux_eq_lem_13284
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem _root_.aux_sym_5167.aux_sym_7962.Field.aux_eq_lem_1203 {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) :
    k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : AuxNs353 F K g := { D with
  φ := D.aux_decl_130
  regular := by
    rw [D.aux_lem_12347, aux_eq_lem_1203, show D.aux_decl_130.1 = D.φ.1⁻¹ from rfl, aux_eq_lem_1203]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end AuxNs353

end aux_sym_5167.aux_sym_7962.Field
