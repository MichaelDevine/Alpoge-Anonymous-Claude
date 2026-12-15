import Proofs.MatrixLinear.MatrixLinearNs2190MvpolyPolyEq

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V MatrixLinearNs2190
open scoped Classical

theorem matrix_linear_eq_lem_4844 (h : CoreArithmeticStruct278) : CombinatoricsGraphNs148 := by
  intro K L _ _ _ _ _ _ W hW m Q d hQ hg hd
  obtain ⟨C, hC⟩ := schemes_curves_exists_lem_208 hd
  obtain ⟨_, ν, hν⟩ := finrank_exists_of_submodule_lem_16 h hW hQ hg
  obtain ⟨_, ν, hν, ht⟩ := core_arithmetic_exists_lem_644 h hW ν hν
  obtain ⟨f, η, H⟩ := core_arithmetic_exists_lem_470 h hW hd hC ν hν ht
  obtain ⟨e, ind, sp, red, he⟩ := h.lattice K L W hW f H.mvpoly_poly_eq_lem_4 (matrixDef_200 (2 • (val_iff_lem_160 K f)⁻)) inferInstance
  have H' : ∀ b : Bool, MatrixLinearNs2216 W Q d C (if b then f⁻¹ else f) (if b then η * f ^ 2 else η) := by
    rintro (_ | _)
    exacts [H, H.core_arithmetic_eq_lem_90 h hW hd hC]
  choose s hs polynomial_rings_iff_lem_290 using fun b => (H' b).SchemesCurvesNs32 h hW hd hC
  let Δ : SchemesCurvesNs262 K L m := ⟨_, fun i => η * e i, f, η, s⟩
  have h0 : ∀ y, ArtinGaloisNs544 W.toSubring Δ.e y ↔ y ∈ matrixDef_200 (16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j))) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, y / η ∈ V.V := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ x, y = η * x := ⟨y / η, (mul_div_cancel₀ _ H.ne).symm⟩
    rw [H.mvpoly_poly_weighted_homog_iff_lem, mul_div_cancel_left₀ _ H.ne, ← he]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [Δ, ← mul_smul_comm, ← Finset.mul_sum, mul_right_inj' H.ne]
  have h1 : ∀ b y, ArtinGaloisNs544 W.toSubring Δ.e y ↔ y ∈ matrixDef_200 (16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j))) ∧
      ∀ V ∈ tot_deg_sum_prod_exists_lem W (Δ.φ b), y / Δ.u b ∈ V.V := by
    rintro (_ | _) y
    · exact h0 y
    · rw [h0]
      change _ ↔ _ ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f⁻¹, y / (η * f ^ 2) ∈ V.V
      rw [(h.closure K L W hW f H.mvpoly_poly_eq_lem_4).2.2.1]
      refine and_congr_right fun _ => forall₂_congr fun V hV => ?_
      simp only [← V.V.valuation_le_one_iff, map_div₀, map_mul, map_pow, val_eq_lem_370 hV, one_pow, mul_one]
  have ring : ∀ b, Δ.ring W.toSubring b = tendsto_eq_lem_112 W.toSubring (Δ.φ b) := fun b => (H' b).matrix_linear_eq_lem_7284 h hW (h1 b)
  have int : ∀ b i, Δ.e i / Δ.u b ∈ tendsto_eq_lem_112 W.toSubring (Δ.φ b) := fun b i => (ring b).le (witt_subspace_mem_lem_370 ⟨i, rfl⟩)
  have complexAnalyticDef_42 : ∀ i, Δ.e i / Δ.η = e i := fun i => mul_div_cancel_left₀ _ H.ne
  refine ⟨Δ, H.mvpoly_poly_eq_lem_4, ind.map' (LinearMap.mulLeft K η) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ H.ne)),
    fun C' hC' => ?_, fun b => ⟨(h1 b _).2 ⟨?_, fun V _ => ?_⟩, (ring b).ge (artin_galois_le_lem_1586 _ _ (witt_subspace_mem_lem_370 rfl))⟩, int,
    fun b => mvpoly_poly_abs_eq_lem h hW (H' b).mvpoly_poly_eq_lem_4 (ring b), fun b c hc => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · obtain rfl : C' = C := Finsupp.ext fun P => (hC' P).trans (hC P).symm
    change Submodule.span K (Set.range (LinearMap.mulLeft K η ∘ e)) = _
    rw [Set.range_comp, Submodule.span_image, sp]
    ext y
    exact ⟨fun ⟨x, hx, c⟩ => c ▸ (H.mvpoly_poly_weighted_homog_iff_lem x).2 hx, fun c => ⟨y / η, (H.mvpoly_poly_weighted_homog_iff_lem _).1
      (by rwa [mul_div_cancel₀ _ H.ne]), mul_div_cancel₀ _ H.ne⟩⟩
  · refine (artin_galois_iff_lem_658 (H' b).ne).2 ?_
    rw [(H' b).div]
    exact nsmul_nonneg (negPart_nonneg _) 2
  · rw [div_self (a := Δ.u b) (H' b).ne]; exact one_mem _
  · obtain ⟨c₁, c₂, c₃, c₄⟩ := hs b c hc
    have c₀ : c.φ = Δ.φ b := c₁
    exact ⟨c₀, c₃, (ring b).ge (c₀ ▸ c₂.1), fun i => c₂.2.1 (c₀ ▸ int b i), c₄⟩
  · rw [ring]; exact polynomial_rings_iff_lem_290 b
  · obtain ⟨β, p, i, a, a', a'', -⟩ := (h.frame K L W hW (Δ.φ b) (H' b).mvpoly_poly_eq_lem_4).2.2
    exact ⟨β, p, i, fun j => (ring b).ge (a j), a', a''⟩
  · simp only [ring, complexAnalyticDef_42]
    exact det_sum_exists_lem h hW H.mvpoly_poly_eq_lem_4 (fun i => complexAnalyticDef_42 i ▸ int false i) red

end Arithmetic2.CoreArithmeticNs50
