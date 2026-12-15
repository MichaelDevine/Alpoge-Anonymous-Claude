import Proofs.ArtinGalois.FieldCoeffEq460
import Proofs.ArtinGalois.FieldIff168

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

theorem MatrixLinearNs112.artin_galois_prop_lem_2612 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
    (D : MatrixLinearNs112 F K g) {j : K →ₐ[F] F⸨X⸩} (ht : ∃ t, (j t).order = 1) : D.IsArtinGaloisPropPred j ∨ D.swap.IsArtinGaloisPropPred j := by
  have hi := abs_eq_lem_364 j D.φ.1
  have h0 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.val_eq_lem_364
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ho | ho | ho := lt_trichotomy (j D.φ.1).order 0
  · refine ⟨ht, (show 0 ≤ (j D.φ.1⁻¹).order by omega), ?_⟩
    change (j D.φ.1⁻¹).coeff 0 ∈ D.O
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
    exact zero_mem _
  · have ho' : 0 ≤ (j D.φ.1⁻¹).order := by omega
    have e := map_mul (artinGaloisDef_1284 j) ⟨_, artin_galois_iff_lem_100.2 ho'⟩ ⟨_, artin_galois_iff_lem_100.2 ho.ge⟩
    rw [show (⟨_, artin_galois_iff_lem_100.2 ho'⟩ * ⟨_,      artin_galois_iff_lem_100.2 ho.ge⟩ : abelianHeightsDef_132 j) = 1 from
      Subtype.ext (inv_mul_cancel₀ h0), map_one, coeff_mem_lem_196, coeff_mem_lem_196] at e
    refine ⟨ht, ho', ((D.mem _).1).2 ?_⟩
    change D.w ((j D.φ.1⁻¹).coeff 0) ≤ 1
    rw [eq_inv_of_mul_eq_one_left e.symm, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 fun hw => h ⟨ht, ho.ge, ((D.mem _).1).2 hw⟩).le
  · exact (h ⟨ht, ho.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order ho]; exact zero_mem _⟩).elim

theorem artin_galois_eq_lem_2042 : IsArtinGaloisEqPred726 := by
  intro c card_le_of_prime_lem_16 schemes_curves_eq_lem_1644 model F K _ _ _ _ g j hg hK ht
  obtain ⟨h1, h2, -⟩ := card_le_of_prime_lem_16 F K g j hK ht
  obtain ⟨C, hC, -, e⟩ := (c.core_arithmetic_eq_lem_24118.val_fld_5536 F g _).1 h1.1 h1.2
  refine ⟨h1, ⟨C, hC, schemes_curves_eq_lem_1644 F g C hC (e ▸ h2), e⟩, fun w ⟨V, κ, L, _, _, _, ρ, φ, hV, ho, hc, hL, hφ⟩ => ?_⟩
  let O : Subring F :=
    { carrier := {a | w a ≤ 1}
      mul_mem' := fun ha hb => (map_mul w _ _).trans_le ((mul_le_of_le_one_left (apply_nonneg _ _) ha).trans hb)
      one_mem' := (map_one w).le
      add_mem' := fun ha hb => (w.add_le _ _).trans (max_le ha hb)
      zero_mem' := (map_zero w).trans_le zero_le_one
      neg_mem' := fun ha => (map_neg_eq_map w _).trans_le ha }
  let D : MatrixLinearNs112 F K g := ⟨w, O, V, κ, L, ρ, φ, fun a => ⟨Iff.rfl, hV a⟩, ho, hc, ⟨hK, hL⟩, hφ⟩
  obtain h | h := D.artin_galois_prop_lem_2612 ht <;> obtain ⟨C, μ, Φ, H⟩ := model F K g _ j hg h <;>
    exact ⟨O, C, μ, Φ, fun _ => Iff.rfl, H⟩

end Arithmetic2.MilnorWood.Field
