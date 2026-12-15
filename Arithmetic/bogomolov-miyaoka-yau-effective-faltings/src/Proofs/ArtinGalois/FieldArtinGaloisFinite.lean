import Proofs.LinearRecurrence.FieldIdealExists104
import Proofs.ArtinGalois.FieldCoreArithmetic2200

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

theorem artin_galois_finite_lem_60 (c : ConvexMeasureNs20) {k : Type} [Field k] {g : ℕ} {C : CoreArithmeticNs2430 k g} (hC : C.CoreArithmeticModelNs)
    (hn : IsIntegrallyClosed C.ring) : IsDedekindDomain C.ring ∧ Algebra.FiniteType k C.ring := by
  let y : C.ring := ⟨C.f (2 * g + 1), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hfin := (((c.core_arithmetic_eq_lem_24118.val_fld_5536 k g C.ring).2 C hC rfl).2.2 (2 * g + 1) y
    ((c.core_arithmetic_eq_lem_24118.val_fld_5560 k g C hC).2.1 _ (Nat.le_succ _)) (Nat.succ_pos _)).1
  have hs : Function.Surjective (Polynomial.aeval (R := k) y).rangeRestrict := AlgHom.rangeRestrict_surjective _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hfin
  have : IsPrincipalIdealRing (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have : Algebra.FiniteType k (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have hft : Algebra.FiniteType k C.ring := .trans this inferInstance
  exact ⟨(isDedekindDomain_iff _ (FractionRing C.ring)).2 ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _,
    .of_isIntegral (Polynomial.aeval (R := k) y).range _, (isIntegrallyClosed_iff _).1 hn⟩, hft⟩

theorem MatrixLinearNs2402 : IsArtinGaloisEqPred1942 := by
  intro c k _ _ g C hC hn L _ _ ρ
  obtain ⟨hV, -, -, hmem, -⟩ := (c.core_arithmetic_eq_lem_24118.val_fld_5560 k g C hC).2.2.2.2.2.1 L ρ
  obtain ⟨_, _⟩ := artin_galois_finite_lem_60 c hC hn
  refine iff_of_true ⟨(), by simp⟩ (((c.val_fld_1982 g).1 L _ hV).1.2 fun χ => ?_)
  let ι : C.ring →+* (C.map ρ).ring :=
    ((coreArithmeticDef_2200 ρ).comp C.ring.val.toRingHom).codRestrict _ fun y => hmem y.1 y.2
  by_cases h : ∃ u ≠ 0, χ (ι u) = 0
  · refine ideal_exists_lem_104 ρ ι (fun a => Subtype.ext ?_) (top_le_iff.1 ?_) χ h
    · change (algebraMap k k⸨X⸩ a).map ρ = algebraMap L L⸨X⸩ (ρ a)
      rw [matrix_linear_le_lem_1900, matrix_linear_le_lem_1900]
      exact HahnSeries.map_single (ρ : ZeroHom k L)
    · refine (Algebra.adjoin_adjoin_coe_preimage (R := L) (s := Set.range (C.map ρ).f)).ge.trans
        (Algebra.adjoin_mono ?_)
      rintro x ⟨j, hj⟩
      exact ⟨⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, Subtype.ext hj⟩
  · refine ideal_exists_lem_96 c hC ρ χ fun u hu v core_arithmetic_eq_lem_15176 h0 => by_contra fun coeff_ne_zero_of_val_lem => h ⟨⟨u, hu⟩, ?_, ?_⟩
    · exact fun e => coeff_ne_zero_of_val_lem (congrArg Subtype.val e)
    · exact (congrArg χ (Subtype.ext core_arithmetic_eq_lem_15176.symm)).trans h0

end Arithmetic2.MilnorWood.Field
