import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs1200

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem artin_galois_iff_lem_26 {V : ValuationSubring K} {G : Set W} {c : K} (hc : c ≠ 0) {s : V.ValueGroup}
    (hs : V.valuation c = s) (y : W) : y ∈ convex_measure_mem_lem_12 V s G ↔ c⁻¹ • y ∈ convex_measure_mem_lem_12 V 1 G := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  constructor
  · intro h
    exact witt_subspace_iff_lem_2 c⁻¹ (by rw [map_inv₀, hs, ← hs, inv_mul_cancel₀ h0]) h
  · intro h
    have := witt_subspace_iff_lem_2 (γ' := s) c (by rw [mul_one, hs]) h
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at this

theorem core_arithmetic_iff_lem_898 {V : ValuationSubring K} {c : K} (hc : c ≠ 0) {s m : V.ValueGroup}
    (hs : V.valuation c = s) (a : K) : V.valuation (c⁻¹ * a) ≤ m ↔ V.valuation a ≤ m * s := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  rw [map_mul, map_inv₀, hs]
  subst hs
  constructor
  · intro h
    calc V.valuation a = V.valuation c * ((V.valuation c)⁻¹ * V.valuation a) := by
          rw [mul_inv_cancel_left₀ h0]
      _ ≤ V.valuation c * m := mul_le_mul_right h _
      _ = m * V.valuation c := mul_comm _ _
  · intro h
    calc (V.valuation c)⁻¹ * V.valuation a ≤ (V.valuation c)⁻¹ * (m * V.valuation c) :=
          mul_le_mul_right h _
      _ = m := by rw [mul_comm m, inv_mul_cancel_left₀ h0]

end ArtinGaloisNs1200

theorem ArtinGaloisNs1200 : IsArtinGaloisEqPred92 := by
  intro hSub L Ω K _ _ _ _ _ t x ht hx W W' _ _ _ _ _ G A' π
  have := hx.closed
  obtain ⟨G₀, S, h_subset_hyp_204, hG₀⟩ := hSub L Ω K t x ht hx W G A'
  have hA' : ∀ V γ y, y ∈ convex_measure_mem_lem_12 V γ (G₀ : Set W) → y ∈ A' := fun V γ y h => ((hG₀ V γ y).mp h).1
  refine ⟨G₀.image π, core_arithmetic_eq_lem_154 K S, fun hG => ?_, fun A w hw M hk hA => ?_⟩
  · rw [Finset.coe_image, Submodule.span_image]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro g hg
      exact hA' ⊤ 1 g (artin_galois_mem_lem_82 hg)
    · intro y hy
      have h_mem_hyp_4320 : y ∈ Submodule.span K (G : Set W) := hG ▸ Submodule.mem_top
      obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).mp h_mem_hyp_4320
      have h1 : y ∈ convex_measure_mem_lem_12 (⊤ : ValuationSubring K) 1 (G : Set W) :=
        mvpoly_poly_weighted_homog_iff_lem.mpr ⟨f, fun g _ => (⊤ : ValuationSubring K).valuation_le_one ⟨f g, trivial⟩,
          hf.2.symm⟩
      have h2 : y ∈ convex_measure_mem_lem_12 (⊤ : ValuationSubring K) ((matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) ⊤)⁻¹ * matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) ⊤)
          (G : Set W) := by
        rwa [inv_mul_cancel₀ (artin_galois_ne_zero_lem_692 _ _)]
      exact submodule_mem_lem_4 ((hG₀ ⊤ _ y).mpr ⟨hy, h2⟩)
  · unfold CoreArithmeticNs24
    have h_step_hyp_3576 : w ∉ A ↔ π w ∉ A.map π := by
      refine not_congr ⟨fun h => ⟨w, h, rfl⟩, fun ⟨z, hz, e⟩ => ?_⟩
      have hd : w - z ∈ A' ⊓ LinearMap.ker π :=
        ⟨sub_mem hw (hA hz), by simp [LinearMap.mem_ker, e]⟩
      simpa using add_mem (hk hd) hz
    have key : ∀ V (a : K) (c : K), c ≠ 0 → V.valuation c = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V →
        ((∃ z ∈ A.map π, a • π w + z ∈ convex_measure_mem_lem_12 V 1 ((G₀.image π : Finset W') : Set W')) ↔
          ∃ z ∈ A, (c⁻¹ * a) • w + z ∈ convex_measure_mem_lem_12 V 1 (G : Set W)) := by
      intro V a c hc h_exp_le_hyp_16
      rw [Finset.coe_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        obtain ⟨y, hy, e⟩ := artin_galois_mem_lem_12 π h
        have hd : y - (a • w + z) ∈ A' ⊓ LinearMap.ker π :=
          ⟨sub_mem (hA' V 1 y hy) (add_mem (A'.smul_mem a hw) (hA hz)), by
            simp [LinearMap.mem_ker, e]⟩
        have hy' := ((hG₀ V 1 y).mp hy).2
        rw [one_mul, Arithmetic2.Parshin.MatrixLinearNs1896.ArtinGaloisNs1200.artin_galois_iff_lem_26 hc h_exp_le_hyp_16] at hy'
        refine ⟨c⁻¹ • (z + (y - (a • w + z))), A.smul_mem _ (add_mem hz (hk hd)), ?_⟩
        convert hy' using 1
        simp only [smul_add, smul_sub, mul_smul]
        abel
      · rintro ⟨z, hz, h⟩
        refine ⟨π (c • z), ⟨c • z, A.smul_mem c hz, rfl⟩, ?_⟩
        have hy : a • w + c • z ∈ convex_measure_mem_lem_12 V 1 (G₀ : Set W) := by
          refine (hG₀ V 1 _).mpr ⟨add_mem (A'.smul_mem a hw) (hA (A.smul_mem c hz)), ?_⟩
          rw [one_mul, Arithmetic2.Parshin.MatrixLinearNs1896.ArtinGaloisNs1200.artin_galois_iff_lem_26 hc h_exp_le_hyp_16]
          convert h using 1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have := polynomial_rings_iff_lem_6 π hy
        rw [map_add, map_smul] at this
        exact this
    constructor
    · rintro ⟨h_ne_zero_hyp_802, hst⟩
      refine ⟨h_step_hyp_3576.mp h_ne_zero_hyp_802, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_exp_le_hyp_16⟩ := val_ne_zero_lem_98 (core_arithmetic_eq_lem_154 K S) V
      rw [key V a c hc h_exp_le_hyp_16, hst V hV, core_arithmetic_le_lem_6606, Arithmetic2.Parshin.MatrixLinearNs1896.ArtinGaloisNs1200.core_arithmetic_iff_lem_898 hc h_exp_le_hyp_16]
    · rintro ⟨h_ne_zero_hyp_802, hst⟩
      refine ⟨h_step_hyp_3576.mpr h_ne_zero_hyp_802, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_exp_le_hyp_16⟩ := val_ne_zero_lem_98 (core_arithmetic_eq_lem_154 K S) V
      have := hst V hV (c * a)
      rw [key V _ c hc h_exp_le_hyp_16, inv_mul_cancel_left₀ hc, core_arithmetic_le_lem_6606,
        ← Arithmetic2.Parshin.MatrixLinearNs1896.ArtinGaloisNs1200.core_arithmetic_iff_lem_898 hc h_exp_le_hyp_16 (c * a), inv_mul_cancel_left₀ hc] at this
      exact this

end Arithmetic2.Parshin.MatrixLinearNs1896
