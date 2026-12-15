import Proofs.SchemesCurves.PolynomialRingsNs510WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V Polynomial SmoothCurve CategoryTheory AlgebraicGeometry KaehlerDifferential PolynomialRingsNs510

theorem schemes_curves_eq_lem_178 (h : CoreArithmeticStruct110) : IsDerivExistsPred8 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ pos
  let w : ComplexAnalyticNs64 K L m → L := fun c => d c.φ / c.val (derivative c.G)
  have good : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).artin_galois_iff_of_mvpoly_poly_lem_72 b, c.CoreArithmeticNs3170 (mvpoly_poly_finrank_eq_zero_lem A.ρ j) Q ∧ d c.φ ≠ 0 ∧ w c ≠ 0 ∧
      ∀ y, c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) ≤ S.X.CoreArithmeticNs16 y → CoreArithmeticNs2238 (c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j)) (S.X.CoreArithmeticNs16 y) := fun j hj b c hc => by
    obtain ⟨e, g, -, i, u⟩ := (A.good j hj).artin_galois_eq_lem_7100 b c hc
    have n : d c.φ ≠ 0 := fun z => u.1 (by simp [ComplexAnalyticNs64.log_eq_lem_2, z, pos.ne'])
    refine ⟨g, n, div_ne_zero n (h.absDef_38 K L m Q _ c g).2.1, fun y le => ?_⟩
    have le' : (A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b ≤ c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) :=
      ideal_eventually_lem.2 ⟨fun _ => core_arithmetic_iff_lem_466, Set.range_subset_iff.2 i⟩
    have hU := (S.artin_galois_eq_lem_7100 j hj).2.1 b
    exact (schemes_curves_eq_lem_1888 hU ((hU.2.2.2 y).2 (le'.trans le))).mono le' le
  have cmp : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).artin_galois_iff_of_mvpoly_poly_lem_72 b, ∀ j' ∈ A.J, ∀ b', ∀ c' ∈ (A.Δ j').artin_galois_iff_of_mvpoly_poly_lem_72 b', ∀ y,
      c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) ≤ S.X.CoreArithmeticNs16 y → c'.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j') ≤ S.X.CoreArithmeticNs16 y → IsMatrixLinearNeZeroPred60 (S.X.CoreArithmeticNs16 y) (w c / w c') :=
    fun j hj b c hc j' hj' b' c' hc' y le le' => by
      obtain ⟨g, n, z, l⟩ := good j hj b c hc
      obtain ⟨g', n', z', l'⟩ := good j' hj' b' c' hc'
      exact ⟨div_ne_zero z z', abelian_heights_eq_lem_24 h.absDef_38 h.mvpolyPolyDef_1234 g g' (l y le) (l' y le') d n',
        inv_div (w c) (w c') ▸ abelian_heights_eq_lem_24 h.absDef_38 h.mvpolyPolyDef_1234 g' g (l' y le') (l y le) d n⟩
  choose j hj b c hc O mem le artin_galois_eq_lem_7100 using S.abs_exists_lem_108
  have on : ∀ y, ∀ z ∈ O y, (c y).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ (j y)) ≤ S.X.CoreArithmeticNs16 z := fun y z => ((artin_galois_eq_lem_7100 y).2.2.2 z).1
  obtain ⟨f, -, coreArithmeticDef_570⟩ := on (genericPoint _) _ (mem _) (witt_subspace_mem_lem_370 (.inl rfl))
  have ne : d (S.X.ι f) ≠ 0 := coreArithmeticDef_570 ▸ (good _ (hj _) _ _ (hc _)).2.1
  have ex : ∀ y, ∃ e, IsNodalChart S.π (O y) (e • D _ _ f) ∧
      IsMatrixLinearNeZeroPred60 ((c y).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ (j y))) (d (S.X.ι f) * S.X.ι e / w (c y)) := fun y => by
    obtain ⟨g, n, -⟩ := good _ (hj y) _ _ (hc y)
    obtain ⟨⟨δ, h₁, h₂, u⟩, -⟩ := h.mvpolyPolyDef_1234 K L m Q _ _ g
    have u' := u ⟨_, witt_subspace_mem_lem_370 (.inl rfl)⟩ rfl
    obtain ⟨hV, -, sup⟩ := S.artin_galois_eq_lem_7100 _ (hj y)
    obtain ⟨e, e₁, e₂⟩ := schemes_curves_exists_lem_112 S hV (artin_galois_eq_lem_7100 y) ((le y).trans (by rw [sup]; cases b y <;> simp)) h₁ h₂ _
      (div_ne_zero_iff.1 u'.1).1 f ne
    refine ⟨e, e₁, ?_⟩
    convert val_ne_zero_lem_50 u' using 1
    rw [e₂]
    simp only [w]
    field_simp
  choose e nodal unit using ex
  have mat : S.WittSubspaceNs (d (S.X.ι f)) e w := fun j' hj' b' c' hc' y le' => by
    convert schemes_curves_eq_lem_16 (schemes_curves_mem_lem_240 (unit y) (on y y (mem y)))
      (cmp _ (hj y) _ _ (hc y) j' hj' b' c' hc' y (on y y (mem y)) le') using 1
    rw [div_mul_div_cancel₀ (good _ (hj y) _ _ (hc y)).2.2.1]
  refine ⟨D _ _ f, e, d (S.X.ι f), fun z => ne ?_, fun y => ⟨O y, e y, mem y, nodal y, fun z hz => ?_⟩, mat⟩
  · obtain ⟨l, l₁, l₂⟩ := convex_measure_prop_lem_20 S
    rw [← l₂, z, ← zero_smul S.X.X.functionField (0 : Ω[S.X.X.functionField⁄Base S.π]), l₁, map_zero, zero_mul]
  · rw [← mvpoly_poly_tot_deg_iff_lem_10, map_div₀]
    convert schemes_curves_eq_lem_16 (schemes_curves_mem_lem_240 (unit y) (on y z hz)) (val_ne_zero_lem_50 (mat _ (hj y) _ _ (hc y) z (on y z hz))) using 1
    have := (good _ (hj y) _ _ (hc y)).2.2.1
    field_simp

end Arithmetic2.CoreArithmeticNs50
