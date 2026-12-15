import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.AbelianHeights.AbelianHeightsNs516TensorLiouville2
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial NumberField IsDedekindDomain
namespace AbelianHeightsNs516
variable {n : ℕ}
theorem mvpoly_poly_matrix_eq_lem_12 {A : Type} [CommRing A] {u : A} (h : IsUnit u) {F : MvPolynomial (Fin n) A} (s : IsSmoothForm F) : IsSmoothForm (C u * F) :=
  fun k _ φ x a b => by
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, (h.map φ).mul_right_eq_zero] at a b
    exact s k φ x a b
theorem mvpoly_poly_eq_lem_666 {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (a : A) (F : MvPolynomial (Fin n) A) : subst g (C a * F) = C a * subst g F :=
  (map_mul _ _ _).trans (congrArg (· * subst g F) (aeval_C _ a))
variable (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) {K : Type} [Field K]
include artin_galois_le_lem_2234
theorem polynomial_rings_mem_lem_2 (F : MvPolynomial (Fin n) K) (a α : Kˣ) (g γ : GL (Fin n) K) :
    C (α : K) * subst γ.val F = C ((α * a⁻¹ : Kˣ) : K) * subst (g⁻¹ * γ).val (C (a : K) * subst g.val F) := by
  rw [mvpoly_poly_eq_lem_666, (artin_galois_le_lem_2234 n K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel_right]
theorem move (O : ValuationSubring K) {a : K} {m : GL (Fin n) K} {G : MvPolynomial (Fin n) K} (v : O.valuation a = 1)
    (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) (g : ArtinGaloisNs3078 O G) : ArtinGaloisNs3078 O (C a * subst m.val G) := by
  obtain ⟨F, rfl, s⟩ := g
  obtain ⟨m₀, e⟩ := AbelianHeightsNs516.lift O m h
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : O, O.subtype a₀ = a := ⟨⟨a, (O.valuation_le_one_iff a).1 v.le⟩, rfl⟩
  exact ⟨C a₀ * subst m₀.val F, by rw [map_mul, map_C, ((artin_galois_le_lem_2234 n O F).2.2.2.2.2.1 K O.subtype).1, e],
    mvpoly_poly_matrix_eq_lem_12 ((O.valuation_eq_one_iff a₀).2 v) ((artin_galois_le_lem_2234 n O F).2.2.2.2.1 m₀ s)⟩
end AbelianHeightsNs516

theorem ideal_norm_ideal_card_ne_zero_lem : IsPolynomialRingsEqPred1062 → IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → PrimeSpectrumIdealValStruct2 → LogHeightFinrankLogStruct → ArtinGaloisNs760 → WittSubspaceNs344 → Szpiro := by
  classical
  intro el artin_galois_le_lem_2234 gi absDef_184 sh convexMeasureDef_662 matrix_eq_lem_2602 n d r d3
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, g1⟩ := convexMeasureDef_662 n r
  obtain ⟨c₂, g2⟩ := convexMeasureDef_662 1 r
  obtain ⟨c, hc⟩ := matrix_eq_lem_2602 n d r d3
  refine ⟨r * (c * (1 + c₁ + c₂)), fun K _ _ hr S F hF matrixLinearDef_1292 => ?_⟩
  obtain ⟨P0, D1, artinGaloisDef_1300⟩ := AbelianHeightsNs516.norm_integral_eq_of_measurable_lem S
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := absDef_184.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (absDef_184.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := core_arithmetic_le_lem_4728 O
      · exact ValuationSubring.mem_top _
      · exact (core_arithmetic_le_lem_2850 S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (AbelianHeightsNs516.abelian_heights_eq_zero_lem_6 q)
  have artin_galois_eq_lem_3740 : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (artin_galois_le_lem_2234 n K F).1]
  have matrix_linear_le_lem_2338 : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := matrixLinearDef_1292 v₀ n0
    rw [AbelianHeightsNs516.polynomial_rings_mem_lem_2 artin_galois_le_lem_2234 F a α g γ, ← q]
    exact AbelianHeightsNs516.mvpoly_poly_matrix_eq_lem_12 (Units.isUnit _) ((artin_galois_le_lem_2234 n K _).2.2.2.2.1 _ (((artin_galois_le_lem_2234 n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, matrixLinearDef_216⟩ := e.ne K F d0 hF (artin_galois_eq_lem_3740 ▸ matrix_linear_le_lem_2338 1 1)
  obtain ⟨S₀, h₀⟩ := AbelianHeightsNs516.IsTensorLiouvilleLtPred (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → ArtinGaloisNs3078 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := matrixLinearDef_1292 v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [artin_galois_eq_lem_3740]
      exact (gi n d e K _ F hF (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ matrixLinearDef_216 k.1 k.2.1⟩
  choose a g matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using ch
  obtain ⟨s, hs⟩ := AbelianHeightsNs516.matrix_eq_lem_1402 K
  obtain ⟨γ, b, matrix_linear_eq_lem_4104, matrixLinearDef_486, hb⟩ := g1 K hr S₀ g fun v m => (matrix_linear_le_lem_2040 v m).2
  obtain ⟨γ', b', h_lt_hyp_748, bl', hb'⟩ := g2 K hr S₀ (fun v => s (a v)) fun v m => (congrArg s (matrix_linear_le_lem_2040 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((artin_galois_le_lem_2234 n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K hr (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos matrix_linear_eq_lem_4104 h_lt_hyp_748) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := core_arithmetic_le_lem_4728 O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (matrix_linear_le_lem_2338 α γ)).imp fun _ => t _⟩
    obtain ⟨u, wittMvpolyPolyDef_84⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ o
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [AbelianHeightsNs516.polynomial_rings_mem_lem_2 artin_galois_le_lem_2234 F (a v) α (g v) γ]
    refine AbelianHeightsNs516.move artin_galois_le_lem_2234 _ (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ (Units.ne_zero _) (mm _ w.1) (AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ core_arithmetic_eq_lem_20322 (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (polynomial_rings_le_lem_1078 v fun m => core_arithmetic_le_lem_2850 S v m wittMvpolyPolyDef_84)
    rw [mul_inv_rev, inv_inv]
    exact AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, MatrixLinearNs1458⟩ := AbelianHeightsNs516.abelian_heights_le_lem_14 c D1 matrix_linear_eq_lem_4104 h_lt_hyp_748 P0 matrixLinearDef_486 bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [AbelianHeightsNs516.mvpoly_poly_eq_lem_666, (artin_galois_le_lem_2234 n K F).2.1, hr] at y
  rw [mul_assoc (r : ℝ), ← artinGaloisDef_1300]
  exact y.trans (mul_le_mul_of_nonneg_left MatrixLinearNs1458 r.cast_nonneg)

end SmoothHypersurfaces
