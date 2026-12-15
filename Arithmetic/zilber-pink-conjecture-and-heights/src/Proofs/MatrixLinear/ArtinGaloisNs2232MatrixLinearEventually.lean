import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem

set_option autoImplicit false
namespace MixedShimuraBounds.ArtinGaloisNs2232
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 Filter
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)}

theorem matrix_linear_eventually_lem_34 (x : IsPolynomialRingsEqPred490 n ℚ) : ∀ᶠ s in atTop, AbelianHeightsNs252 s x := eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
theorem matrix_linear_eventually_lem_86 (D : SchemesCurvesNs262 n) : ∀ᶠ s in atTop, ConvexMeasurePermNs D s := by
  obtain ⟨T, e⟩ := IsNoetherian.noetherian D.u
  exact (eventually_ge_atTop n).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((matrix_linear_eventually_lem_34 _).and ((T.eventually_all.2 fun x _ => matrix_linear_eventually_lem_34 x).mono fun s h =>
      e.ge.trans (Submodule.span_mono fun x m => ⟨e.le (Submodule.subset_span m), h x m⟩))))
theorem matrix_linear_eventually_lem_160 (h : MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ) : ∀ᶠ s in atTop, WittSubspaceNs16 D μ₀ Γ s :=
  let ⟨_, f, t⟩ := h.2
  (eventually_ge_atTop _).mono fun _ l => ⟨h.1, f.toFinset, l, fun γ m => (t γ m).imp fun _ i => ⟨f.mem_toFinset.2 i.1, i.2⟩⟩
theorem polynomial_rings_eq_lem_6130 {δ δ' : ℕ} {V} (h : CutOutInWeight D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight D μ₀ Γ δ' V := h.imp fun _ h => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := h.1 m
  ⟨k, a.trans l, s, f, fun χ i => ⟨fun j => ((b χ i).1 j).imp l.trans' l.trans', (b χ i).2⟩, c⟩, h.2⟩
theorem matrix_linear_eq_lem_8636 : IsCoreArithmeticEqPred2688 := fun _ em matrixLinearDef_1292 lm pa mp polynomialRingsDef_692 primeDef_258 supp_coeff_eq_lem_16 S al n D μ₀ Γ h₀ ar => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨M₀, m0, z⟩ := OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (matrixLinearDef_1292 n D μ₀ h₀ g r B 𝔲 e) (lm g)
  have m := Nat.mul_pos three_pos m0
  obtain ⟨⟨Λ, gp⟩, h⟩ := z (3 * M₀) m (dvd_mul_left _ _)
  replace h := h (dvd_mul_right _ _) r B _ _ _ ((S.C B.D).base _ m (dvd_mul_right _ _)).1
  obtain ⟨c, c1, d⟩ := supp_coeff_eq_lem_16 n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨c', c2, f⟩ := al g r _ B h
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := mp n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mod
  obtain ⟨d1, d2⟩ := witt_subspace_eq_lem_2272 (fun x => c x + x) fun δ => ⟨fun V v => ((d δ).1 V v).imp fun _ i => ⟨fun P j =>
    ⟨(i.1 P j).1.imp fun _ k => ⟨k.1.trans le_self_add, k.2⟩, (i.1 P j).2⟩, i.2⟩, fun Z v => polynomial_rings_eq_lem_6130 ((d δ).2 Z v) le_self_add⟩
  have matrix_linear_eq_lem_12938 : Monotone fun x => c x + x := c1.add monotone_id
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := ((eventually_ge_atTop 65536).and ((matrix_linear_eventually_lem_86 D).and ((matrix_linear_eventually_lem_160 gp.1).and (matrix_linear_eventually_lem_160 ar)))).exists
  exact ⟨_, primeDef_258 n D μ₀ h₀ Λ Γ R _ r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 (fun x z l => matrix_linear_eq_lem_12938 ((ack_mono_right 6).iterate 1 (Nat.add_le_add_right (c2 (matrix_linear_eq_lem_12938 l)) _)))
    (polynomialRingsDef_692 n D μ₀ h₀ Λ _ gp.1 (pa n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ c' gp.1 mvpolyPolyDef_182 s1 s2 le_add_self le_self_add matrix_linear_eq_lem_12938
      (fun _ => le_add_self) d1 d2 f))⟩
end MixedShimuraBounds.ArtinGaloisNs2232
