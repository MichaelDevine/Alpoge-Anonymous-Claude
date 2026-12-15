import Proofs.ArtinGalois.ArtinGaloisNs386ArtinGaloisNs2500
import Proofs.ArtinGalois.FieldFinrankNcardExists

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
open Genus Genus.PolynomialRingsNs50
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

private theorem coeff_abs_iff_lem (d : ℕ) (x : k⸨X⸩) : -(d : ℤ) ≤ x.order ↔ ∀ i < -(d : ℤ), x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

private theorem submodule_eq_lem_312 (a : k) (f : A) : (a • f).1 = a • f.1 := by
  rw [Algebra.smul_def, polynomial_rings_eq_lem_646]; rfl

variable (A) in
def artinGaloisDef_40 (d : ℕ) : Submodule k A where
  carrier := {f | -(d : ℤ) ≤ f.1.order}
  add_mem' ha hb := (coeff_abs_iff_lem _ _).2 fun i hi => by
    simp [(coeff_abs_iff_lem _ _).1 ha i hi, (coeff_abs_iff_lem _ _).1 hb i hi]
  zero_mem' := by simp
  smul_mem' a f hf := (coeff_abs_iff_lem _ _).2 fun i hi => by
    rw [submodule_eq_lem_312, HahnSeries.coeff_smul, (coeff_abs_iff_lem _ _).1 hf i hi, smul_zero]

theorem artin_galois_mem_lem_1250 {d : ℕ} {f : A} : f ∈ artinGaloisDef_40 A d ↔ -(d : ℤ) ≤ f.1.order := Iff.rfl

theorem matrix_linear_exists_lem_1418 (c : ConvexMeasureNs20) (h : CoreArithmeticEchelonNs g A) {e : ℕ} (he : 2 * g ≤ e) :
    ∃ f : A, f ≠ 0 ∧ f.1.order = -e := by
  obtain ⟨C, hC, -, rfl⟩ := (c.core_arithmetic_eq_lem_24118.val_fld_5536 k g A).1 h.1 h.2
  obtain ⟨h1, h2⟩ := (c.core_arithmetic_eq_lem_24118.val_fld_5560 k g C hC).2.1 e he
  have h0 : (C.f e).coeff (-(e : ℤ)) ≠ 0 := h1 ▸ one_ne_zero
  exact ⟨⟨C.f e, Algebra.subset_adjoin ⟨e, rfl⟩⟩, fun z => h0 (by rw [show C.f e = 0 from Subtype.ext_iff.1 z]; rfl),
    (HahnSeries.order_le_of_coeff_ne_zero h0).antisymm ((coeff_abs_iff_lem _ _).2 h2)⟩

theorem finrank_le_lem_176 (c : ConvexMeasureNs20) (h : CoreArithmeticEchelonNs g A) (d : ℕ) : FiniteDimensional k (artinGaloisDef_40 A d) ∧
    finrank k (artinGaloisDef_40 A d) ≤ d + 1 ∧ d + 1 ≤ finrank k (artinGaloisDef_40 A d) + g ∧
      (2 * g ≤ d → finrank k (artinGaloisDef_40 A d) + g = d + 1) := by
  obtain ⟨h1, h2⟩ := id h
  set G := {k : ℕ | ∀ f ∈ A, f.order ≠ -k} with hG
  have hf := Set.finite_of_encard_eq_coe h2
  have hg : G.ncard = g := by simp [Set.ncard, h2]
  have e : {n : ℤ | ∃ v ∈ artinGaloisDef_40 A d, v ≠ 0 ∧ (A.val.toAddMonoidHom v).order = n} =
      (fun e : ℕ => -(e : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, core_arithmetic_eq_lem_15176, -, rfl⟩
      have := h1 _ v.2
      have core_arithmetic_eq_lem_15176 := artin_galois_mem_lem_1250.1 core_arithmetic_eq_lem_15176
      have e : -((-v.1.order).toNat : ℤ) = v.1.order := by omega
      exact ⟨_, ⟨Set.mem_Iic.2 (by omega), fun H => H _ v.2 e.symm⟩, e⟩
    · rintro ⟨n, ⟨hn, H⟩, rfl⟩
      obtain ⟨f, hf, e⟩ : ∃ f ∈ A, f.order = -n := by simpa [hG] using H
      obtain rfl | h0 := eq_or_ne f 0
      · exact ⟨1, by simp [artin_galois_mem_lem_1250], one_ne_zero, by simpa using e⟩
      · exact ⟨⟨f, hf⟩, artin_galois_mem_lem_1250.2 (e ▸ by simpa using hn), fun z => h0 (Subtype.ext_iff.1 z), e⟩
  obtain ⟨fin, key⟩ := finrank_ncard_exists_of_submodule_inj_lem_2 A.val.toAddMonoidHom Subtype.val_injective submodule_eq_lem_312 (artinGaloisDef_40 A d)
    (e ▸ ((Set.finite_Iic d).sdiff).image _)
  rw [e, Set.ncard_image_of_injective _ fun a b => by simp] at key
  have s := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iic d) G (Set.finite_Iic d)
  have := Set.ncard_le_ncard (Set.inter_subset_right (s := Set.Iic d)) hf
  rw [Set.ncard_Iic_nat] at s
  refine ⟨fin, by omega, by omega, fun hd => ?_⟩
  rw [Set.inter_eq_right.2 fun i (hi : i ∈ G) => Set.mem_Iic.2 (le_of_not_ge fun hi' =>
    (matrix_linear_exists_lem_1418 c h (hd.trans hi')).elim fun f H => hi _ f.2 H.2)] at s
  omega

end Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
