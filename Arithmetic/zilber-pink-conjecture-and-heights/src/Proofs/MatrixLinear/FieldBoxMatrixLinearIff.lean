module
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace AnalyticZeroFree.Field

section Box
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def IsMatrixLinearIffPred78 (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) : Finset O :=
  (Fintype.piFinset fun j => Finset.Ico (v j) (v j + Ω)).map
    ⟨b.equivFun.symm, b.equivFun.symm.injective⟩

end Box

namespace CoreArithmeticNs3458
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem matrix_linear_iff_lem_380 (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ IsMatrixLinearIffPred78 b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold IsMatrixLinearIffPred78
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    have key : b.repr (b.equivFun.symm x) j = x j := congrFun (b.equivFun.apply_symm_apply x) j
    rw [key]
    exact hx j
  · intro h
    exact ⟨b.equivFun z, fun j => h j, b.equivFun.symm_apply_apply z⟩

theorem card_eq_lem_502 (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) :
    (IsMatrixLinearIffPred78 b v Ω).card = Ω ^ Fintype.card D := by
  unfold IsMatrixLinearIffPred78
  rw [Finset.card_map, Fintype.card_piFinset]
  simp [Int.card_Ico]

theorem abs_le_lem_1690 {b : Module.Basis D ℤ O} {y : O} {t : ℕ} (h : coreArithmeticDef_548 b y ≤ t) (j : D) :
    |b.repr y j| ≤ (t : ℤ) := by
  have h2 : (b.repr y j).natAbs ≤ coreArithmeticDef_548 b y :=
    Finset.le_sup (f := fun j => (b.repr y j).natAbs) (Finset.mem_univ j)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2.trans h

end CoreArithmeticNs3458

namespace MatrixLinearBoxNs
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : MatrixLinearBoxNs b c)
include hb

theorem ideal_norm_ideal_card_le_lem_8 {𝔞 : Ideal (𝓞 L)} (prop_fld_466 : 𝔞 ≠ ⊥) (a : 𝓞 L) (v : D → ℤ) (Ω t : ℕ)
    (ht : c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t) :
    ((((IsMatrixLinearIffPred78 b v Ω).filter fun z => z - a ∈ 𝔞).card : ℝ) * Ideal.absNorm 𝔞) ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
  haveI : Finite (𝓞 L ⧸ 𝔞) := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 prop_fld_466
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔞)
  obtain ⟨rep, hrep, hsize⟩ := hb.core_arithmetic_exists_of_abs_lem prop_fld_466
  have h_step_hyp_46074 : ∀ r j, |b.repr (rep r) j| ≤ (t : ℤ) := fun r j =>
    CoreArithmeticNs3458.abs_le_lem_1690 (by exact_mod_cast (hsize r).trans ht) j
  have hN : Ideal.absNorm 𝔞 = Fintype.card (𝓞 L ⧸ 𝔞) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (fun p : 𝓞 L × (𝓞 L ⧸ 𝔞) => p.1 + rep p.2)
      ↑(((IsMatrixLinearIffPred78 b v Ω).filter fun z => z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞))) := by
    rintro ⟨z, r⟩ hz ⟨z', r'⟩ hz' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hz hz'
    simp only at h
    have hr : r = r' := by
      have e : Ideal.Quotient.mk 𝔞 (z + rep r) = Ideal.Quotient.mk 𝔞 (z' + rep r') := by rw [h]
      have matrix_linear_eq_lem_13028 : Ideal.Quotient.mk 𝔞 z = Ideal.Quotient.mk 𝔞 a := Ideal.Quotient.eq.mpr hz.1.2
      have hz2 : Ideal.Quotient.mk 𝔞 z' = Ideal.Quotient.mk 𝔞 a := Ideal.Quotient.eq.mpr hz'.1.2
      rw [map_add, map_add, matrix_linear_eq_lem_13028, hz2, hrep, hrep] at e
      exact add_left_cancel e
    subst hr
    rw [add_right_cancel h]
  have h_step_hyp_6472 : (((IsMatrixLinearIffPred78 b v Ω).filter fun z => z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞))).image
      (fun p : 𝓞 L × (𝓞 L ⧸ 𝔞) => p.1 + rep p.2) ⊆ IsMatrixLinearIffPred78 b (fun j => v j - t) (Ω + 2 * t) := by
    intro x hx
    obtain ⟨⟨z, r⟩, hzr, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product, Finset.mem_filter] at hzr
    rw [CoreArithmeticNs3458.matrix_linear_iff_lem_380]
    intro j
    have h1 := (CoreArithmeticNs3458.matrix_linear_iff_lem_380 b v Ω z).1 hzr.1.1 j
    have h2 := abs_le.1 (h_step_hyp_46074 r j)
    simp only [map_add, Finsupp.add_apply]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcard := Finset.card_le_card h_step_hyp_6472
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
    CoreArithmeticNs3458.card_eq_lem_502] at hcard
  rw [hN]
  exact_mod_cast hcard

theorem ideal_norm_ideal_card_le_lem_10 {𝔞 : Ideal (𝓞 L)} (prop_fld_466 : 𝔞 ≠ ⊥) (a : 𝓞 L) (v : D → ℤ) (Ω t : ℕ)
    (ht : c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t) (h_step_hyp_61992 : 2 * t ≤ Ω) :
    ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      (((IsMatrixLinearIffPred78 b v Ω).filter fun z => z - a ∈ 𝔞).card : ℝ) * Ideal.absNorm 𝔞 := by
  haveI : Finite (𝓞 L ⧸ 𝔞) := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 prop_fld_466
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔞)
  obtain ⟨rep, hrep, hsize⟩ := hb.core_arithmetic_exists_of_abs_lem prop_fld_466
  have h_step_hyp_46074 : ∀ r j, |b.repr (rep r) j| ≤ (t : ℤ) := fun r j =>
    CoreArithmeticNs3458.abs_le_lem_1690 (by exact_mod_cast (hsize r).trans ht) j
  have hN : Ideal.absNorm 𝔞 = Fintype.card (𝓞 L ⧸ 𝔞) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (fun x : 𝓞 L => (x - rep (Ideal.Quotient.mk 𝔞 (x - a)),
      Ideal.Quotient.mk 𝔞 (x - a))) ↑(IsMatrixLinearIffPred78 b (fun j => v j + t) (Ω - 2 * t)) := by
    intro x _ y _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h2] at h1
    exact sub_left_injective h1
  have h_step_hyp_6472 : (IsMatrixLinearIffPred78 b (fun j => v j + t) (Ω - 2 * t)).image (fun x : 𝓞 L =>
      (x - rep (Ideal.Quotient.mk 𝔞 (x - a)), Ideal.Quotient.mk 𝔞 (x - a))) ⊆
      ((IsMatrixLinearIffPred78 b v Ω).filter fun z => z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞)) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨?_, ?_⟩, Finset.mem_univ _⟩
    · rw [CoreArithmeticNs3458.matrix_linear_iff_lem_380] at hx ⊢
      intro j
      have h1 := hx j
      have h2 := abs_le.1 (h_step_hyp_46074 (Ideal.Quotient.mk 𝔞 (x - a)) j)
      rw [map_sub b.repr x (rep (Ideal.Quotient.mk 𝔞 (x - a))), Finsupp.sub_apply]
      push_cast [Nat.cast_sub h_step_hyp_61992] at h1
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, hrep, sub_sub_cancel, sub_self]
  have hcard := Finset.card_le_card h_step_hyp_6472
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
    CoreArithmeticNs3458.card_eq_lem_502] at hcard
  have e : ((Ω : ℝ) - 2 * t) = ((Ω - 2 * t : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub h_step_hyp_61992]
    ring
  rw [e, hN]
  exact_mod_cast hcard

end MatrixLinearBoxNs

end AnalyticZeroFree.Field
