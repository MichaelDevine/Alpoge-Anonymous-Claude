import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.ArtinGalois.MatrixLinearNs1486Den

set_option autoImplicit false
open MvPolynomial NumberField
namespace SmoothHypersurfaces
open MatrixLinearNs1486
theorem polynomial_rings_eq_lem_1144 : IsPolynomialRingsEqPred1062 → IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → PolynomialRingsNs368 → MvpolyPolyValStruct2 → LogHeightFinrankLogStruct → ArtinGaloisNs1770 → IsMvpolyPolyFinrankExistsPred88 := by
  intro complexAnalyticDef_42 artin_galois_le_lem_2234 gi fb sum_exists_lem_330 sh sp n d K _ _ x d3 top
  obtain ⟨e⟩ := complexAnalyticDef_42 n d
  obtain ⟨ψ, tac_step_4⟩ : ∃ ψ : Fin e.s → MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : mvpolyPolyMatrixDef_40 n d → F), O.valuation (d : F) = 1 →
      (ArtinGaloisNs3078 O (mvpolyPolySumDef_66 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := ⟨fun l => val (mvpolyPolySumDef_66 X) (e.φ l), fun F _ _ O y h => by
    refine (gi n d e F O (mvpolyPolySumDef_66 y) (hom y) h).trans (and_congr sum_iff_lem (exists_congr fun l => Eq.congr_left (congrArg _ ?_)))
    refine Eq.trans (congrArg (val · _) ?_) (((artin_galois_le_lem_2234 n _ (mvpolyPolySumDef_66 X)).2.2.2.2.2.1 F (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] F).toRingHom).2.2.2.1 _)
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (aeval_X y α)))).symm⟩
  have absMeasurableDef : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => val_iff_lem_340.2 ⟨h, trivial, trivial⟩
  have d0 : d ≠ 0 := by omega
  by_cases z : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, by simp, fun r => ⟨0, fun F _ _ N y _ MatrixLinearNs996 go h _ => ?_⟩⟩
    obtain ⟨l, u⟩ := ((tac_step_4 F ⊤ y (absMeasurableDef (Nat.cast_ne_zero.2 d0))).1 (go ⊤ (absMeasurableDef (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')))).2
    exact (z ⟨l, mt (h _) (val_iff_lem_340.1 u).1⟩).elim
  have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
      (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
    simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, val_iff_lem_340]
    exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, convex_measure_mem_lem_12 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
  obtain ⟨F₀, IsArtinGaloisLtPred82, matrix_linear_le_lem_2338⟩ := (tac_step_4 K ⊤ x (absMeasurableDef (Nat.cast_ne_zero.2 d0))).2 ⟨fun _ => trivial, z.imp fun _ => absMeasurableDef⟩
  replace matrix_linear_le_lem_2338 := ((artin_galois_le_lem_2234 n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 matrix_linear_le_lem_2338
  rw [IsArtinGaloisLtPred82] at matrix_linear_le_lem_2338
  obtain ⟨p, m, τ, f, g, ind, linear_recurrence_eq_lem_96, al, fr⟩ := fb n d ℚ K (mvpolyPolySumDef_66 x) _ d3 (hom x) matrix_linear_le_lem_2338 ((Set.toFinite _).image _) fun T u O o v => ⟨mvpolyPolySumDef_66 x, 1,
    (tac_step_4 K O x (val_iff_lem_340.2 ⟨Nat.cast_ne_zero.2 d0, natCast_mem O d, by simpa using o (d : ℚ)⁻¹⟩)).2 ((tt O o).1 ⟨T, u, v⟩), (artin_galois_le_lem_2234 n _ _).1.symm⟩
  obtain ⟨u₀, w, u0, hw, h1⟩ := sum_exists_lem_330 K _ e.s p m x ψ τ f top z ind linear_recurrence_eq_lem_96 fun O o => by
    simpa only [tt O o] using fr O o
  choose Q hQ using fun α => den (k := ℚ) (al α)
  obtain ⟨u, u1, h2⟩ := sp n d p K x τ g Q u₀ w top hw hQ
  refine ⟨u * u₀, by rw [map_mul]; exact mul_ne_zero u1 u0, fun r => ?_⟩
  obtain ⟨a, h1⟩ := h1 r
  obtain ⟨b, h2⟩ := h2 r
  obtain ⟨c, complexAnalyticDef_134, h3⟩ := abelian_heights_le_lem_14 a (Nat.pos_of_ne_zero d0) b
  refine ⟨c, fun F _ _ N y hr MatrixLinearNs996 go h ne => ?_⟩
  obtain ⟨H, H1, l1, sqrtNormIntegralDef⟩ := h3 N |(discr F : ℝ)| MatrixLinearNs996 (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have mvpolyPolyDef_182 : ∀ {L : Type} [Field L] {A B : ℝ} {t : L}, A ≤ B → PolynomialRingsNs10 A t → PolynomialRingsNs10 B t := fun l s => ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩
  obtain ⟨L, _, _, _, g', rk, s⟩ := h2 F y H hr H1 h ne fun j => mvpolyPolyDef_182 (l1 _ (h1 F y (N * d) hr (Nat.mul_pos MatrixLinearNs996 (Nat.pos_of_ne_zero d0)) h
    (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (tac_step_4 F O y (polynomial_rings_eq_lem_7108 (mul_comm N d ▸ v))).1 (go O (polynomial_rings_eq_lem_7108 v))) j)) (sh F _).1
  exact ⟨L, _, ‹_›, _, g', rk.trans complexAnalyticDef_134, fun α => mvpolyPolyDef_182 sqrtNormIntegralDef (s α)⟩
end SmoothHypersurfaces
