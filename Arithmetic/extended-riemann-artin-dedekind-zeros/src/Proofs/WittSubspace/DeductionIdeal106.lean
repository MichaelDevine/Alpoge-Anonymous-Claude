import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev idealDef_106 (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev idealDef_104 (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem witt_subspace_mem_of_ideal_lem_8 (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem witt_subspace_eq_lem_1554 (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem witt_subspace_ne_zero_lem_196 {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem witt_subspace_eq_lem_1980 {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem witt_subspace_eq_lem_3526 (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem witt_subspace_mem_lem_616 {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, witt_subspace_eq_lem_1554,
    witt_subspace_eq_lem_1980 h]
  exact ha

private theorem witt_subspace_eq_of_ideal_lem_28 (S : FractionalIdeal (𝓞 K)⁰ K) (b : idealDef_104 S) :
    ∃ p : idealDef_106 S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨h_le_hyp_6578, polynomial_rings_eq_lem_496⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact polynomial_rings_eq_lem_496
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [witt_subspace_eq_lem_1554] at hu
  refine ⟨(⟨(u : K) * b, witt_subspace_mem_of_ideal_lem_8 S u h_le_hyp_6578, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def IsIdealIdealEqPred (S : FractionalIdeal (𝓞 K)⁰ K) (p : idealDef_106 S × (𝓞 K)ˣ) : idealDef_104 S :=
  ⟨(p.2 : K) * p.1, witt_subspace_mem_of_ideal_lem_8 S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (witt_subspace_ne_zero_lem_196 p.1.2.2)⟩

private def idealDef_2 (S : FractionalIdeal (𝓞 K)⁰ K) (g : idealDef_104 S → idealDef_106 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : idealDef_106 S × (𝓞 K)ˣ) :
    idealDef_104 S × torsion K :=
  (IsIdealIdealEqPred S p, ⟨p.2⁻¹ * (g (IsIdealIdealEqPred S p)).2,
    witt_subspace_mem_lem_616 (g (IsIdealIdealEqPred S p)).1.2.2 p.1.2.2 (hg (IsIdealIdealEqPred S p))⟩)

private def wittDef_16 (S : FractionalIdeal (𝓞 K)⁰ K) (g : idealDef_104 S → idealDef_106 S × (𝓞 K)ˣ)
    (q : idealDef_104 S × torsion K) : idealDef_106 S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, witt_subspace_mem_of_ideal_lem_8 S _ (g q.1).1.2.1, by
      rw [← witt_subspace_eq_lem_1554]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem witt_subspace_eq_lem_162 (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem ideal_eq_lem_234 (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def artinGaloisDef_52 (S : FractionalIdeal (𝓞 K)⁰ K) (g : idealDef_104 S → idealDef_106 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : idealDef_106 S × (𝓞 K)ˣ ≃ idealDef_104 S × torsion K where
  toFun := idealDef_2 S g hg
  invFun := wittDef_16 S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact witt_subspace_eq_lem_1980 (hg (IsIdealIdealEqPred S p))
    · exact witt_subspace_eq_lem_162 p.2 (g (IsIdealIdealEqPred S p)).2
  right_inv q := by
    have h1 : IsIdealIdealEqPred S (wittDef_16 S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [witt_subspace_eq_lem_3526, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (wittDef_16 S g q).2⁻¹ * (g (IsIdealIdealEqPred S (wittDef_16 S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact ideal_eq_lem_234 _ _

theorem witt_subspace_prop_of_ideal_sum_lem (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using witt_subspace_eq_of_ideal_lem_28 S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have core_arithmetic_prop_lem_2620 : ∀ b : idealDef_104 S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : idealDef_104 S, F b
      = ∑' b : idealDef_104 S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (core_arithmetic_prop_lem_2620 b).symm
    _ = ∑' q : idealDef_104 S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : idealDef_104 S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : idealDef_106 S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((artinGaloisDef_52 S g hg).tsum_eq (fun q : idealDef_104 S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : idealDef_106 S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end ZetaLSeriesNs44

end Deduction
