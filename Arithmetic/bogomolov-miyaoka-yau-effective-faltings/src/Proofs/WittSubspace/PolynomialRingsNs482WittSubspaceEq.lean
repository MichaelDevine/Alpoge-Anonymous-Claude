import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open NumberField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus Genus.PolynomialRingsNs50

private theorem witt_subspace_eq_lem_2926 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : CoreArithmeticNs2430 R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [CoreArithmeticNs2430.map]
  congr 1

private def valPrimeDef {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem matrix_linear_prop_of_val_lem_2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : valPrimeDef w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ valPrimeDef w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

theorem witt_subspace_eq_lem_1938 : IsCoreArithmeticEqPred330 := by
  intro cells schemes_curves_eq_lem_654 F _ _ g A hg hA
  obtain ⟨C, Φ, h_step_hyp_35444, -, h_le_hyp_2696, h_eq_hyp_7304, hΦ, hAC, -⟩ := cells.val_fld_3540 F g A hg hA
  set T : Set F := insert ((small g : F)⁻¹) ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (matrixLinearDef_1230 g : Set (ℕ × ℤ)))
    with hT
  set S : Subring F := Subring.closure T with hS
  have h_ne_zero_hyp_830 : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have h_step_hyp_30964 : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [h_ne_zero_hyp_830])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.core_arithmetic_eq_lem_24118.generate F S g C hg h_step_hyp_30964 h_step_hyp_35444).2 h_le_hyp_2696
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, h_step_hyp_53678, h_step_hyp_404, -, -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 F g C h_step_hyp_35444).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.val_fld_6624 S g C₀ hg h_step_hyp_30964 h_step_hyp_53678
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (h_eq_hyp_7304 _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [witt_subspace_eq_lem_2926, h_step_hyp_404] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (matrixLinearDef_1230 g : Set (ℕ × ℤ))) \ {0} with IsConvexMeasureExistsPred82
  have h_finite_hyp_184 : Z.Finite :=
    ((Set.toFinite _).union ((matrixLinearDef_1230 g).finite_toSet.image _)).subset Set.sdiff_subset
  refine (h_finite_hyp_184.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have matrix_linear_le_lem_796 : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (matrixLinearDef_1230 g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h_step_hyp_40134 : w (small g : F) = 1 := matrix_linear_le_lem_796 _ h_ne_zero_hyp_830 (Or.inl rfl)
  have h_step_hyp_49698 : w ((δ l : S) : F) = 1 := matrix_linear_le_lem_796 _ hl (Or.inr (Or.inl rfl))
  have h_mem_hyp_3486 : S ≤ valPrimeDef w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, h_step_hyp_40134, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (matrix_linear_le_lem_796 _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set ι := Subring.inclusion h_mem_hyp_3486 with hι
  have hsub : (valPrimeDef w).subtype.comp ι = S.subtype := by
    ext x
    rfl
  have hD := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 S g C₀ h_step_hyp_53678).2.2.2.2.2.1 (valPrimeDef w) ι
  refine schemes_curves_eq_lem_654 F g A w (valPrimeDef w) (C₀.map ι) 1 Φ hg (fun a => Iff.rfl) h_step_hyp_40134 hD.1 ?_ hΦ ?_
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp ι)
      rw [witt_subspace_eq_lem_2926] at h
      refine h.mp ⟨l, ?_⟩
      exact (matrix_linear_prop_of_val_lem_2 w (ι (δ l)) h_step_hyp_49698).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [← witt_subspace_eq_lem_2926, hsub, h_step_hyp_404, hAC]

end Arithmetic2.MilnorWood.PolynomialRingsNs482
