import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev auxDef_5126 (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev auxDef_4620 (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem aux_mem_lem_844 (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem aux_eq_lem_7267 (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem aux_ne_zero_lem_799 {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem aux_eq_lem_9212 {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem aux_eq_lem_16453 (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem aux_mem_lem_2591 {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, aux_eq_lem_7267,
    aux_eq_lem_9212 h]
  exact ha

private theorem aux_eq_lem_14635 (S : FractionalIdeal (𝓞 K)⁰ K) (b : auxDef_4620 S) :
    ∃ p : auxDef_5126 S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨h_step_23559, aux_sym_989⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact aux_sym_989
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [aux_eq_lem_7267] at hu
  refine ⟨(⟨(u : K) * b, aux_mem_lem_844 S u h_step_23559, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def numberFieldDef_73 (S : FractionalIdeal (𝓞 K)⁰ K) (p : auxDef_5126 S × (𝓞 K)ˣ) : auxDef_4620 S :=
  ⟨(p.2 : K) * p.1, aux_mem_lem_844 S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (aux_ne_zero_lem_799 p.1.2.2)⟩

private def aux_sym_163 (S : FractionalIdeal (𝓞 K)⁰ K) (g : auxDef_4620 S → auxDef_5126 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : auxDef_5126 S × (𝓞 K)ˣ) :
    auxDef_4620 S × torsion K :=
  (numberFieldDef_73 S p, ⟨p.2⁻¹ * (g (numberFieldDef_73 S p)).2,
    aux_mem_lem_2591 (g (numberFieldDef_73 S p)).1.2.2 p.1.2.2 (hg (numberFieldDef_73 S p))⟩)

private def aux_sym_2525 (S : FractionalIdeal (𝓞 K)⁰ K) (g : auxDef_4620 S → auxDef_5126 S × (𝓞 K)ˣ)
    (q : auxDef_4620 S × torsion K) : auxDef_5126 S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, aux_mem_lem_844 S _ (g q.1).1.2.1, by
      rw [← aux_eq_lem_7267]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem aux_eq_lem_958 (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem aux_eq_lem_7491 (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def auxDef_220 (S : FractionalIdeal (𝓞 K)⁰ K) (g : auxDef_4620 S → auxDef_5126 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : auxDef_5126 S × (𝓞 K)ˣ ≃ auxDef_4620 S × torsion K where
  toFun := aux_sym_163 S g hg
  invFun := aux_sym_2525 S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact aux_eq_lem_9212 (hg (numberFieldDef_73 S p))
    · exact aux_eq_lem_958 p.2 (g (numberFieldDef_73 S p)).2
  right_inv q := by
    have h1 : numberFieldDef_73 S (aux_sym_2525 S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [aux_eq_lem_16453, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (aux_sym_2525 S g q).2⁻¹ * (g (numberFieldDef_73 S (aux_sym_2525 S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact aux_eq_lem_7491 _ _

theorem ennreal_sum_ne_zero_lem (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using aux_eq_lem_14635 S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have aux_sym_7472 : ∀ b : auxDef_4620 S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : auxDef_4620 S, F b
      = ∑' b : auxDef_4620 S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (aux_sym_7472 b).symm
    _ = ∑' q : auxDef_4620 S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : auxDef_4620 S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : auxDef_5126 S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((auxDef_220 S g hg).tsum_eq (fun q : auxDef_4620 S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : auxDef_5126 S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end aux_sym_9369

end AuxNs288
