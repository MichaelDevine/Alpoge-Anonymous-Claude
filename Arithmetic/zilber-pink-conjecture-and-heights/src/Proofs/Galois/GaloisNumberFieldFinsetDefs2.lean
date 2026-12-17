module
public import Proofs.Finset.NnrealFinsetDefs3
public import Proofs.Galois.GaloisNumberFieldEq3
public import Proofs.Measure.MeasureGaloisNumberFieldLe414
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

structure AuxStruct208 : Prop where
  arith : ∃ A : aux_sym_279, auxDef_3585 A ∧ matrixDef_145 A
  degree : ∀ A : aux_sym_279, Nonempty (AuxNs273 A)
  aux_sym_8186 : ∀ (A : aux_sym_279) (d : AuxNs273 A), d.aux_decl_646 2000
  aux_sym_545 : auxDef_5356
  baseChange : galoisNumberFieldMatrixDef_2

def galoisNumberFieldDef_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : AuxNs1686 L, c₀ ≤ w.aux_sym_9065

theorem of_galois_number_field_lem_26 (h : AuxStruct208) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : galoisNumberFieldDef_2 L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := eq_of_galois_number_field_lem_3 L A d (h.aux_sym_8186 A d) hA hF h.baseChange
  obtain ⟨aux_sym_9065, m0, hle, h_step_53332⟩ := H.aux_le_lem_7970 c₀
  have hK : ∀ P : Nat.Primes, ∃ α : aux_sym_7243 P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (aux_lem_16577 (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, AuxNs413 (p := (P : ℕ)) (core P).W' := fun P =>
    (aux_lem_16472 (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { toAuxStruct6 := H
      aux_sym_9065 := aux_sym_9065
      m0 := m0
      fld_2853 := h_step_53332
      aux_sym_545 := h.aux_sym_545
      core := core
      digits := digits
      sys := fun P hP => (aux_sym_4249.AuxNs4096.aux_lem_6710 (digits P) hP).some
      aux_sym_5458 := ∅
      fld_1709 := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      ring_hom_zmod_fld := fun P hP => absurd hP (hE P)
      fld_290 := fun P hP => absurd hP (hE P)
      fld_2554 := fun P hP => absurd hP (hE P) }, hle⟩

end aux_sym_9833.Field.AuxNs305
