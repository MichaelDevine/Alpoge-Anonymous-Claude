import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs962

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

def CoreArithmeticNs3170 (G : Finset W) (P : W → Prop) (G' : Finset W) (S : Finset K) : Prop :=
  ArtinGaloisMemNs S ∧ ∀ (V : ValuationSubring K) (γ : V.ValueGroup) (w : W),
    w ∈ convex_measure_mem_lem_12 V γ (G' : Set W) ↔ P w ∧ w ∈ convex_measure_mem_lem_12 V (γ * matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V) (G : Set W)

variable [IsAlgClosed K]

theorem matrix_linear_eq_lem_192 (G : Finset W) (la : W →ₗ[K] K) :
    ∃ (G' : Finset W) (S : Finset K), CoreArithmeticNs3170 G (fun w => la w = 0) G' S := by
  by_cases h : ∀ g ∈ G, la g = 0
  · refine ⟨G, 1, artin_galois_eq_lem_6482, fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, fun hw => ?_⟩⟩
    · have hle : Submodule.span K (G : Set W) ≤ LinearMap.ker la :=
        Submodule.span_le.mpr fun g hg => h g hg
      exact hle (submodule_mem_lem_4 hw)
    · rwa [artin_galois_eq_lem_4722, mul_one]
    · rw [artin_galois_eq_lem_4722, mul_one] at hw
      exact hw.2
  simp only [not_forall] at h
  obtain ⟨g₁, hg₁, coeff_ne_zero_of_val_lem⟩ := h
  have hS : ArtinGaloisMemNs (G.image la) := ⟨la g₁, Finset.mem_image_of_mem _ hg₁, coeff_ne_zero_of_val_lem⟩
  refine ⟨(G ×ˢ G).image (fun p => la p.1 • p.2 - la p.2 • p.1), G.image la, hS,
    fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, ?_⟩⟩
  · have hle : Submodule.span K
        (((G ×ˢ G).image (fun p : W × W => la p.1 • p.2 - la p.2 • p.1) : Finset W) : Set W) ≤
        LinearMap.ker la := by
      refine Submodule.span_le.mpr ?_
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨p, _, rfl⟩ := hz
      simp [mul_comm]
    exact hle (submodule_mem_lem_4 hw)
  · refine artin_galois_le_lem_3436 (fun z hz => ?_) hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product] at hz
    obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hz
    refine sub_mem (artin_galois_mem_of_val_lem_26 (Finset.mem_coe.mpr h2) ?_) ?_
    · simpa using val_le_lem_96 (K := K) hS V (Finset.mem_image_of_mem la h1)
    · refine artin_galois_mem_of_val_lem_26 (Finset.mem_coe.mpr h1) ?_
      simpa using val_le_lem_96 (K := K) hS V (Finset.mem_image_of_mem la h2)
  · rintro ⟨hla, hw⟩
    obtain ⟨c, hc, rfl⟩ := mvpoly_poly_weighted_homog_iff_lem.mp hw
    obtain ⟨s, hs, artin_galois_eq_lem_7136⟩ := val_exists_lem_178 (K := K) hS V
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hs
    replace artin_galois_eq_lem_7136 : V.valuation (la g₀) = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G.image la)) V := artin_galois_eq_lem_7136
    have hz := artin_galois_ne_zero_lem_692 (core_arithmetic_eq_lem_154 K (G.image la)) V
    have h0 : la g₀ ≠ 0 := fun h0 => hz (by rw [← artin_galois_eq_lem_7136, h0, map_zero])
    have hsum : ∑ g ∈ G, c g * la g = 0 := by simpa [map_sum] using hla
    have e : ∑ g ∈ G, c g • g = ∑ g ∈ G, (c g / la g₀) • (la g₀ • g - la g • g₀) := by
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, div_mul_cancel₀ _ h0,
        ← Finset.sum_smul]
      have h' : ∑ g ∈ G, c g / la g₀ * la g = 0 := by
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, hsum, zero_div]
      rw [h', zero_smul, sub_zero]
    rw [e]
    refine sum_mem fun g hg => artin_galois_mem_of_val_lem_26 ?_ ?_
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(g₀, g), ⟨hg₀, hg⟩, rfl⟩
    · rw [map_div₀, artin_galois_eq_lem_7136, div_eq_mul_inv]
      calc V.valuation (c g) * (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G.image la)) V)⁻¹
          ≤ γ * matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G.image la)) V * (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G.image la)) V)⁻¹ :=
            mul_le_mul' (hc g hg) le_rfl
        _ = γ := mul_inv_cancel_right₀ hz γ

theorem IsCoreArithmeticEqPred20 (G : Finset W) (l : List (W →ₗ[K] K)) :
    ∃ (G' : Finset W) (S : Finset K), CoreArithmeticNs3170 G (fun w => ∀ la ∈ l, la w = 0) G' S := by
  induction l with
  | nil => exact ⟨G, 1, artin_galois_eq_lem_6482, fun V γ w => by simp [artin_galois_eq_lem_4722 (K := K) (F := K)]⟩
  | cons la l ih =>
    obtain ⟨G₁, S₁, hS₁, h₁⟩ := ih
    obtain ⟨G₂, S₂, hS₂, h₂⟩ := matrix_linear_eq_lem_192 G₁ la
    refine ⟨G₂, S₂ * S₁, hS₂.mul hS₁, fun V γ w => ?_⟩
    rw [h₂, h₁, artin_galois_eq_lem_6750 hS₂ hS₁, mul_assoc]
    simp only [List.forall_mem_cons]
    tauto

end ArtinGaloisNs962

theorem ArtinGaloisNs962 : CoreArithmeticNs3982 := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ _ G A
  have := hx.closed
  obtain ⟨G', S, hS, h⟩ := ArtinGaloisNs962.IsCoreArithmeticEqPred20 G
    (List.ofFn fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ)
  have hA : ∀ w, (∀ la ∈ List.ofFn (fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ),
      la w = 0) ↔ w ∈ A := by
    intro w
    simp only [List.forall_mem_ofFn_iff, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Basis.forall_coord_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  exact ⟨G', S, hS, fun V γ w => (h V γ w).trans (and_congr_left fun _ => hA w)⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
