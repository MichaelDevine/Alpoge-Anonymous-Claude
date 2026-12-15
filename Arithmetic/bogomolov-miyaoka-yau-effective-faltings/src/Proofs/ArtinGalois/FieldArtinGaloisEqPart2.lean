import Proofs.ArtinGalois.FieldCoreArithmeticEq
import Proofs.CoreArithmetic.FieldCoreArithmeticEq
import Proofs.ArtinGalois.FieldArtinGaloisCoeff

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50
open HahnSeries (single)

theorem artin_galois_eq_lem_292 {R : Type} [CommRing R] (d : ℕ) (y : R⸨X⸩) :
    single (-1 : ℤ) (1 : R) ^ d * (single (1 : ℤ) (1 : R) ^ d * y) = y := by
  rw [← mul_assoc, ← mul_pow, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
    one_pow, one_mul]

theorem artin_galois_eq_lem_9246 {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (n : ℤ) (a : R) :
    coreArithmeticDef_2200 τ (single n a) = single n (τ a) := HahnSeries.map_single τ.toAddMonoidHom.toZeroHom

theorem artin_galois_eq_lem_1052 : IsArtinGaloisEqPred450 := by
  intro c cl pl polynomial_rings_eq_lem_3886 on pa F K _ _ _ _ g D j hj
  obtain ⟨s, u, h_lt_hyp_96, h_mem_hyp_98, hs1, -, hu1, hR⟩ := pa F K g D j hj
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < 1, (j s).coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hs1 ▸ hn)
  have hμ : (j s).coeff 1 ≠ 0 := hs1 ▸ HahnSeries.coeff_order_eq_zero.not.2 fun h => by simp [h] at hs1
  obtain ⟨Ψ, ⟨hΨ, h_eventually_hyp_60⟩, -⟩ := c.core_arithmetic_eq_lem_24118.val_fld_1160 F (Units.mk0 _ hμ) (j s) rfl polynomial_rings_le_of_mvpoly_poly_lem_152
  have hΦ := (((c.core_arithmetic_eq_lem_24118.val_fld_4804 F).2 _).2 Ψ hΨ).1
  have hΦs : Ψ.symm (j s) = single 1 1 := by rw [← h_eventually_hyp_60, Ψ.symm_apply_apply]
  generalize Ψ.symm = Φ at hΦ hΦs
  have hconst : ∀ a : F, Φ (j (algebraMap F K a)) = single 0 a := fun a => by
    rw [j.commutes, Φ.commutes, matrix_linear_le_lem_1900]
  have zmodDef_48 : ∀ f ∈ D.ring D.φ.1, (Φ (j f)).coeff 0 = (j f).coeff 0 := fun f hf => coeff_eq_lem_776 hΦ (hR f hf).1
  have hunit : IsUnit (⟨_, (hR u h_mem_hyp_98).2.1⟩ : D.O) := (D.val_iff_lem_2 _).2 hu1
  obtain ⟨e, he⟩ := hunit.exists_left_inv
  obtain ⟨E, hE⟩ := analytic_norm_exists_lem ((Φ : F⸨X⸩ →+* F⸨X⸩).comp (j : K →+* F⸨X⸩)) D.O (D.ring D.φ.1) hΦs h_mem_hyp_98
    ⟨e, e.2, (congrArg (e.1 * ·) (zmodDef_48 u h_mem_hyp_98)).trans (congrArg Subtype.val he)⟩
    (fun f hf => ⟨(abs_eq_lem_1254 hΦ _).symm ▸ (hR f hf).1, (zmodDef_48 f hf).symm ▸ (hR f hf).2.1⟩)
    (fun a ha => ⟨_, (D.artin_galois_mem_lem_458 _).2 ⟨a, ha⟩, hconst a⟩)
    (fun f hf h => (hR f hf).2.2 ((zmodDef_48 f hf).symm.trans h))
  replace hE : ∀ f, coreArithmeticDef_2200 D.O.subtype (E f) = Φ (j f) := hE
  have matrix_linear_eq_lem_10524 : ∀ f n, ((E f).coeff n : F) = (Φ (j f)).coeff n := fun f n => congrArg (·.coeff n) (hE f)
  have hinj : Function.Injective (coreArithmeticDef_2200 D.O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have h_step_hyp_53932 : E ⟨s, h_lt_hyp_96⟩ = single 1 1 := hinj (by rw [hE, artin_galois_eq_lem_9246]; exact hΦs)
  have h_closed_hyp_24 : ∀ a : D.O, E ⟨_, (D.artin_galois_mem_lem_458 _).2 a⟩ = single 0 a := fun a =>
    hinj (by rw [hE, artin_galois_eq_lem_9246]; exact hconst a)
  have h_step_hyp_30152 : ∀ f, 0 ≤ (coreArithmeticDef_2200 D.τ (E f)).order := fun f => by
    by_contra h
    have h0 : (E f).coeff (coreArithmeticDef_2200 D.τ (E f)).order = 0 := Subtype.ext <| (matrix_linear_eq_lem_10524 f _).trans <|
      HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le ((abs_eq_lem_1254 hΦ _).symm ▸ (hR f f.2).1))
    have h1 : (coreArithmeticDef_2200 D.τ (E f)).coeff (coreArithmeticDef_2200 D.τ (E f)).order = 0 := (congrArg D.τ h0).trans (map_zero _)
    simp [HahnSeries.coeff_order_eq_zero.1 h1] at h
  have hs' : coreArithmeticDef_2200 D.τ (E ⟨s, h_lt_hyp_96⟩) = single 1 1 := by rw [h_step_hyp_53932, artin_galois_eq_lem_9246, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  obtain ⟨hD, h_eq_hyp_7502⟩ := D.artin_galois_exists_lem_428 cl polynomial_rings_eq_lem_3886 on
  obtain ⟨j₀, prop_fld_236⟩ := core_arithmetic_eq_lem_266 D.zmodZmodDef h_eq_hyp_7502 ((coreArithmeticDef_2200 D.τ).comp E) (fun f hf => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (D.ideal_eq_of_irred_lem_4 polynomial_rings_eq_lem_3886 hπ ▸ RingHom.mem_ker.2 hf)
      have hτ : D.τ π = 0 := not_not.1 fun h => hπ.not_isUnit ((artin_galois_iff_of_surj_lem D.surj_eq_lem_54 π).1 h)
      rw [RingHom.comp_apply, map_mul, map_mul, h_closed_hyp_24, artin_galois_eq_lem_9246, hτ, map_zero, zero_mul])
    ⟨s, h_lt_hyp_96⟩ (by rw [RingHom.comp_apply, hs']; simp) fun r h => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hs'] at h
      have h1 := congrArg HahnSeries.order h
      rw [HahnSeries.order_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_one] at h1
      linarith [h_step_hyp_30152 r]
  replace prop_fld_236 : ∀ f, j₀ (D.zmodZmodDef f) = coreArithmeticDef_2200 D.τ (E f) := prop_fld_236
  let j' : D.L →ₐ[D.κ] D.κ⸨X⸩ := ⟨j₀, fun a => by
    obtain ⟨a, rfl⟩ := D.surj_eq_lem_54 a
    rw [matrix_linear_le_lem_1900, ← artin_galois_eq_lem_9246, ← h_closed_hyp_24, ← prop_fld_236, D.artin_galois_eq_lem_10024]
    rfl⟩
  have hj' : ∀ f, j' (D.zmodZmodDef f) = coreArithmeticDef_2200 D.τ (E f) := prop_fld_236
  have hs'' : (j' (D.zmodZmodDef ⟨s, h_lt_hyp_96⟩)).order = 1 := by rw [hj', hs', HahnSeries.order_single one_ne_zero]
  refine ⟨_, Φ, D.τ, j', hΦ, D.surj_eq_lem_54, ⟨_, hs''⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine D.artin_galois_prop_of_coeff_lem_14 cl pl polynomial_rings_eq_lem_3886 on j hj j' ⟨s, h_lt_hyp_96⟩ ⟨u, h_mem_hyp_98⟩
      (fun f => hj' f ▸ ⟨h_step_hyp_30152 f, (E f).coeff 0, ((matrix_linear_eq_lem_10524 f 0).trans (zmodDef_48 f f.2)).symm, rfl⟩) (hs'' ▸ one_pos) ?_
      (fun f hf => (hR f hf).2.2) f hf
    have h0 : (E ⟨u, h_mem_hyp_98⟩).coeff 0 = ⟨_, (hR u h_mem_hyp_98).2.1⟩ := Subtype.ext ((matrix_linear_eq_lem_10524 _ 0).trans (zmodDef_48 u h_mem_hyp_98))
    rw [hj']
    exact (artin_galois_iff_of_surj_lem D.surj_eq_lem_54 _).2 (h0 ▸ hunit)
  · obtain ⟨d, hd⟩ := D.polynomial_rings_exists_lem_564 pl polynomial_rings_eq_lem_3886 j hj.1 (Or.inl rfl) h_lt_hyp_96 (fun _ => polynomial_rings_le_of_mvpoly_poly_lem_152 0 one_pos) f.2 hf
    have h_step_hyp_26672 : D.zmodZmodDef ⟨_, hd⟩ = D.zmodZmodDef ⟨s, h_lt_hyp_96⟩ ^ d * D.ρ f := by
      rw [MatrixLinearNs112.zmodZmodDef, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      rfl
    refine ⟨single (-1) 1 ^ d * E ⟨_, hd⟩, ?_, ?_⟩
    · rw [← core_arithmetic_eq_lem_22786, map_mul, map_pow, artin_galois_eq_lem_9246, map_one, hE, map_mul, map_mul, map_pow, map_pow, hΦs,
        artin_galois_eq_lem_292]
    · rw [← core_arithmetic_eq_lem_22786, map_mul, map_pow, artin_galois_eq_lem_9246, map_one, ← hj', h_step_hyp_26672, map_mul, map_pow, hj', hs',
        artin_galois_eq_lem_292]

end Arithmetic2.MilnorWood.Field
