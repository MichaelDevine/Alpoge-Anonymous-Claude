import Proofs.ArtinGalois.FieldPolynomialRingsExists

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem MatrixLinearNs112.artin_galois_prop_of_coeff_lem_14 (D : MatrixLinearNs112 F K g) (cl : ArtinGaloisNs8) (pl : WittSubspaceNs188) (polynomial_rings_eq_lem_3886 : Regular2) (on : CoreArithmeticEvalNs)
    (j : K →ₐ[F] F⸨X⸩) (hj : D.IsArtinGaloisPropPred j) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) (s u : D.ring D.φ.1)
    (zmodDef_48 : ∀ f : D.ring D.φ.1, 0 ≤ (j' (D.zmodZmodDef f)).order ∧
      ∃ c : D.O, (j f).coeff 0 = c ∧ (j' (D.zmodZmodDef f)).coeff 0 = D.τ c)
    (hs : 0 < (j' (D.zmodZmodDef s)).order) (hu : (j' (D.zmodZmodDef u)).coeff 0 ≠ 0)
    (log_height_le_lem_26 : ∀ f ∈ D.ring D.φ.1, (j f).coeff 0 = 0 → u * f / s ∈ D.ring D.φ.1) (f : D.V) (hf : IsArtinGaloisExistsPred56 j f.1) :
    IsArtinGaloisExistsPred56 j' (D.ρ f) := by
  rintro P hκ ⟨y, h_step_hyp_56252, hy⟩
  have clear : ∀ ψ v : D.V, ψ.1 ∈ ({D.φ.1, D.φ.1⁻¹} : Set K) → v.1 ∈ D.ring ψ.1 →
      (0 ≤ (j ψ).order → (j v).coeff 0 = 0) → D.ρ ψ ∈ P → P.valuation (D.ρ v) = 1 → D.ρ f ∈ P := by
    intro ψ v hψ core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 hP h1
    obtain ⟨d, hd⟩ := D.polynomial_rings_exists_lem_564 pl polynomial_rings_eq_lem_3886 j hj.1 hψ core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 f.2 hf
    have h := D.artin_galois_mem_lem_736 P hκ (f := v ^ d * f) hP hd
    rwa [← P.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow, h1, one_pow, one_mul,
      P.valuation_le_one_iff] at h
  have hconst : ∀ a, P.valuation (algebraMap D.κ D.L a) ≤ 1 := fun a => (P.valuation_le_one_iff _).2 (hκ a)
  by_cases hφ : D.ρ D.φ ∈ P
  · by_contra hfP
    have split : ∀ a : D.ring D.φ.1, ∃ b : D.ring D.φ.1, (j b).coeff 0 = 0 ∧
        D.zmodZmodDef a = D.zmodZmodDef b + algebraMap D.κ D.L ((j' (D.zmodZmodDef a)).coeff 0) := fun a => by
      obtain ⟨-, c, hc, hc'⟩ := zmodDef_48 a
      refine ⟨a - ⟨_, (D.artin_galois_mem_lem_458 _).2 c⟩, ?_, ?_⟩
      · rw [AddSubgroupClass.coe_sub, map_sub, HahnSeries.coeff_sub, hc, (coeff_mem_lem_138 j _).2, sub_self]
      · rw [hc', D.artin_galois_eq_lem_10024, map_sub]
        exact (sub_add_cancel _ _).symm
    have small : ∀ b : D.ring D.φ.1, (j b).coeff 0 = 0 → P.valuation (D.zmodZmodDef b) < 1 := fun b hb =>
      ((P.valuation_le_one_iff _).2 (D.artin_galois_mem_lem_736 P hκ (f := D.IsTensorLiouvilleEqPred10 b) hφ b.2)).lt_of_ne fun h =>
        hfP (clear D.φ (D.IsTensorLiouvilleEqPred10 b) (Or.inl rfl) b.2 (fun _ => hb) hφ h)
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    have hs0 : D.zmodZmodDef s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : (s : K) ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
    have hyi : 0 < (j' y⁻¹).order := by rw [abs_eq_lem_364]; omega
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, hab⟩ := coeff_exists_lem_100 j' D.zmodZmodDef.range
      (by rintro _ ⟨a, rfl⟩; exact (zmodDef_48 a).1) (fun y => by
        obtain ⟨a, b, hb, h⟩ := (D.artin_galois_exists_lem_428 cl polynomial_rings_eq_lem_3886 on).2 y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩) hs ⟨u, rfl⟩ hu (by
        rintro _ ⟨a, rfl⟩ ha
        obtain ⟨b, hb, hab⟩ := split a
        refine ⟨⟨_, log_height_le_lem_26 b b.2 hb⟩, ?_⟩
        rw [hab, ha, map_zero, add_zero, eq_div_iff hs0, ← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hs1))) hyi.le
    have polynomial_rings_eq_lem_496 : D.zmodZmodDef b ≠ 0 := fun h => by simp [h] at hb
    rw [eq_div_iff polynomial_rings_eq_lem_496] at hab
    have ha : (j' (D.zmodZmodDef a)).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
      rw [← hab, artin_galois_eq_lem_10218 j' (inv_ne_zero hy0) polynomial_rings_eq_lem_496]
      linarith [(zmodDef_48 b).1]
    obtain ⟨a', ha', prop_fld_1970⟩ := split a
    obtain ⟨b', hb', h_ne_zero_hyp_1932⟩ := split b
    have h1 : P.valuation (algebraMap D.κ D.L ((j' (D.zmodZmodDef b)).coeff 0)) = 1 := (hconst _).antisymm <| by
      have h := hconst ((j' (D.zmodZmodDef b)).coeff 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hb))] at h
    have h2 : P.valuation (D.zmodZmodDef b) = 1 := by
      rw [h_ne_zero_hyp_1932, Valuation.map_add_eq_of_lt_right _ (h1 ▸ small b' hb'), h1]
    have h3 := small a' ha'
    rw [ha, map_zero, add_zero] at prop_fld_1970
    rw [← prop_fld_1970, ← hab, map_mul, h2, mul_one, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hy0))] at h3
    exact h3.not_ge ((P.valuation_le_one_iff _).2 h_step_hyp_56252)
  · have hlt : P.valuation (D.ρ D.core_arithmetic_eq_lem_90) < 1 := by
      rw [D.matrix_linear_mem_lem_1038, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 hφ))
    have h_ne_zero_hyp_34 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.val_eq_lem_364
    refine clear D.core_arithmetic_eq_lem_90 (1 - D.const ⟨_, hj.2.2⟩ * D.core_arithmetic_eq_lem_90) (Or.inr rfl)
      (sub_mem (one_mem _) (mul_mem ((D.artin_galois_mem_lem_458 _).2 ⟨_, hj.2.2⟩) (D.artin_galois_mem_lem_458 _).1)) (fun h => ?_)
      ((P.valuation_le_one_iff _).1 hlt.le) (by
        rw [map_sub, map_one, map_mul, ← D.artin_galois_eq_lem_10024, Valuation.map_one_sub_of_lt]
        rw [map_mul]
        exact (mul_le_of_le_one_left' (hconst _)).trans_lt hlt)
    change (j (1 - algebraMap F K ((j D.φ.1).coeff 0) * D.core_arithmetic_eq_lem_90)).coeff 0 = 0
    rw [map_sub, map_mul, HahnSeries.coeff_sub, coeff_eq_lem_460 (artin_galois_ne_zero_lem_178 j _).ge h, (coeff_mem_lem_138 j _).2,
      ← coeff_eq_lem_460 hj.2.1 h, ← map_mul, show D.φ.1 * D.core_arithmetic_eq_lem_90 = 1 from mul_inv_cancel₀ h_ne_zero_hyp_34, sub_self]

end Arithmetic2.MilnorWood.Field
