import Proofs.ArtinGalois.FieldCoeffEq460
import Proofs.ArtinGalois.FieldRing

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace MatrixLinearNs112
variable (D : MatrixLinearNs112 F K g)

theorem polynomial_rings_exists_lem_564 (pl : WittSubspaceNs188) (polynomial_rings_eq_lem_3886 : Regular2) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {ψ v f : K}
    (hψ : ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K)) (core_arithmetic_eq_lem_15176 : v ∈ D.ring ψ) (abs_sum_le_lem_246 : 0 ≤ (j ψ).order → (j v).coeff 0 = 0)
    (hf : f ∈ D.V) (hoff : IsArtinGaloisExistsPred56 j f) : ∃ d : ℕ, v ^ d * f ∈ D.ring ψ := by
  have h_mem_hyp_1128 : ψ ∈ D.V := by
    obtain rfl | rfl := hψ
    exacts [D.φ.2, D.core_arithmetic_eq_lem_90.2]
  refine ⟨(-(j f).order).toNat + 1, ((polynomial_rings_eq_lem_3886 F K g D).2.2.2 ψ hψ).2 _ |>.2 ⟨D.V.mul_mem _ _ (pow_mem
    (D.artin_galois_mem_lem_880 D.V h_mem_hyp_1128 (fun a => (D.const a).2) core_arithmetic_eq_lem_15176) _) hf, (artin_galois_mem_lem_1216 _ _).2 fun P hP h_mem_hyp_2264 => ?_⟩⟩
  have mvpolyPolyMatrixDef_154 := D.artin_galois_mem_lem_880 P h_mem_hyp_2264 (fun a => hP a) core_arithmetic_eq_lem_15176
  by_cases h : ∃ y ∈ P, (j y).order < 0
  · exact P.mul_mem _ _ (pow_mem mvpolyPolyMatrixDef_154 _) (hoff P hP h)
  push Not at h
  refine (pl F K g j D.genus.1 hj).2 P hP h _ ?_
  obtain rfl | h0 := eq_or_ne v 0
  · simp
  obtain rfl | core_arithmetic_eq_zero_lem_46 := eq_or_ne f 0
  · simp
  have h1 := (coeff_iff_lem_74 (h v mvpolyPolyMatrixDef_154)).2 ⟨(map_ne_zero j).2 h0, abs_sum_le_lem_246 (h ψ h_mem_hyp_2264)⟩
  rw [artin_galois_eq_lem_10218 j (pow_ne_zero _ h0) core_arithmetic_eq_zero_lem_46, coeff_iff_lem_36]
  push_cast
  nlinarith [Int.self_le_toNat (-(j f).order), Int.natCast_nonneg (-(j f).order).toNat]

theorem artin_galois_mem_lem_736 (P : ValuationSubring D.L) (hκ : ∀ a, algebraMap D.κ D.L a ∈ P) {ψ f : D.V} (hψ : D.ρ ψ ∈ P)
    (hf : f.1 ∈ D.ring ψ.1) : D.ρ f ∈ P := by
  have key : ∀ y : K, y⁻¹ ∉ D.V → y ∈ (P.toSubring.comap D.ρ).map D.V.subtype := fun y hy => by
    refine ⟨⟨y, (D.V.mem_or_inv_mem y).resolve_right hy⟩, ?_, rfl⟩
    rw [← D.V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀] at hy
    change D.ρ _ ∈ P
    rw [(D.val_iff_lem_168 _).2 hy.2]
    exact P.zero_mem
  let Q : ValuationSubring K := ⟨(P.toSubring.comap D.ρ).map D.V.subtype, fun x => by
    obtain rfl | h0 := eq_or_ne x 0
    · exact .inl ((P.toSubring.comap D.ρ).map D.V.subtype).zero_mem
    by_cases h : x⁻¹ ∈ D.V
    swap
    · exact .inl (key x h)
    by_cases h' : x ∈ D.V
    swap
    · exact .inr (key _ (by rwa [inv_inv]))
    have e : D.ρ ⟨x⁻¹, h⟩ = (D.ρ ⟨x, h'⟩)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← D.ρ.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0)))
    exact (P.mem_or_inv_mem (D.ρ ⟨x, h'⟩)).imp (fun H => ⟨⟨x, h'⟩, H, rfl⟩) fun H => ⟨⟨x⁻¹, h⟩, (e ▸ H : D.ρ ⟨x⁻¹, h⟩ ∈ P), rfl⟩⟩
  obtain ⟨y, hy, e⟩ := D.artin_galois_mem_lem_880 Q ⟨ψ, hψ, rfl⟩
    (fun a => ⟨D.const a, (D.artin_galois_eq_lem_10024 a ▸ hκ _ : D.ρ _ ∈ P), rfl⟩) hf
  exact (Subtype.ext e : y = f) ▸ hy

end MatrixLinearNs112

end Arithmetic2.MilnorWood.Field
