import Proofs.ArtinGalois.AbelianHeightsNs516MatrixLinearNs1204
import Proofs.CombinatoricsGraph.MatrixLinearNs1568MatrixEq2602
import Proofs.ArtinGalois.CoreArithmeticNs16MatrixEq668

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516.PolynomialRingsNs758
open PureShimura U.CoreArithmeticNs16 B.MatrixLinearNs1568 Pointwise

theorem polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218 := fun n L J _ J' m M R r θ ζ a => by
  have h := artin_galois_mem_lem_216 L m
  have h2 := artin_galois_eq_lem_982 L m
  obtain ⟨θ', p, q⟩ : ∃ θ', IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') (core_arithmetic_eq_of_matrix_lem_476 L J') θ' M R ζ ∧
      artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') θ' = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) θ := by
    rw [h, h2, artin_galois_eq_lem_1026 h]
    exact ⟨θ, (artin_galois_iff_lem_412 L).1 a, rfl⟩
  replace q : cone_2 L J' θ' = cone_2 L J θ := q
  refine ⟨θ', (artin_galois_iff_lem_412 L).2 p, fun C k c ⟨b, e⟩ => ⟨fun Γ i V v r' Θ δ D e K e0 f z ⟨⟨w, l, o⟩, s, t⟩ u => ?_, ?_⟩⟩
  · obtain ⟨witt_fld, p', q'⟩ : ∃ witt_fld : Fin r' → (Fin n → Fin (matrixLinearDef_510 L J') → ℂ) → ℂ,
        (∀ i, IsMatrixDetNormExistsPred4 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J' M) w (witt_fld i)) ∧
          artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') witt_fld = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) Θ := by
      rw [h, h2, artin_galois_eq_lem_1026 h]
      exact ⟨Θ, fun i => (artin_galois_iff_lem_622 L).1 (o i), rfl⟩
    replace q' : cone_2 L J' witt_fld = cone_2 L J Θ := q'
    have := b Γ (by unfold WittSubspaceNs16; rwa [mvpoly_poly_eq_lem_2572 h]) V (by rwa [artin_galois_eq_lem_8240 h h2]) r' witt_fld δ D e K e0 f z
      ⟨⟨w, l, fun i => (artin_galois_iff_lem_622 L).2 (p' i)⟩, by rwa [q', h, artin_galois_eq_lem_1026 h], by rwa [q, q', h]⟩ (by unfold IsMvpolyPolyCoeffExistsPred22; rwa [q', h])
    unfold FewOptimal IsMvpolyPolyCoeffExistsPred22 at this ⊢
    rwa [q, h, artin_galois_eq_lem_4770 h h2, artin_galois_eq_lem_5036 h h2, artin_galois_eq_lem_7182 h, artin_galois_eq_lem_9218 h] at this
  · unfold IsArtinGaloisEqPred172 IsMvpolyPolyAbsExistsPred52 SchemesCurvesGaloisNs at e ⊢
    rwa [q, h, artin_galois_eq_lem_1026 h, mvpoly_poly_eq_lem_2572 h, artin_galois_eq_lem_4770 h h2, artin_galois_eq_lem_5036 h h2, artin_galois_eq_lem_7182 h, artin_galois_eq_lem_9218 h] at e

theorem shift {G A : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
    {K K' K'' : ℕ → Set A → Prop} (p : MatrixLinearNs972 Γ T j C C' S S' K K') (q : MatrixLinearNs972 Λ T' j' C C'' S S'' K K'') (l : Γ ≤ Λ) {Y Z : Set A}
    (y : B.MatrixLinearNs1568.MatrixLinearNs1520 C' Y) (z : S' Z) (h : Y ⊆ IsNormAbsLtPred Λ Z) : ∃ Z', S' Z' ∧ Y ⊆ Z' ∧ complex_analytic_eq_lem_4 C' Z' = complex_analytic_eq_lem_4 C' Z := by
  obtain ⟨Z, s, rfl⟩ := (p.sp _).1 z
  obtain ⟨Y, y', rfl⟩ := p.val_mem_lem y
  obtain ⟨t, m, e⟩ := q.IsCoreArithmeticExistsPred526 y' (q.polynomialRingsDef_692 s).1 ((complex_analytic_subset_lem_8.trans h).trans (by
    rintro _ ⟨μ, a, _, ⟨γ, b, x, c, rfl⟩, rfl⟩
    exact ⟨μ * γ, mul_mem a (l b), x, c, (mul_smul _ _ _).symm⟩))
  have s' := (q.polynomialRingsDef_692 s).2 t (q.t t m)
  exact ⟨_, (p.sp _).2 ⟨_, s', rfl⟩, combinatorics_graph_mem_lem_284 e, by
    rw [p.core_arithmetic_mem_lem_778 (q.polynomialRingsDef_692 s').1, p.core_arithmetic_mem_lem_778 (q.polynomialRingsDef_692 s).1, ← q.core_arithmetic_mem_lem_778 (q.polynomialRingsDef_692 s').1, ← q.core_arithmetic_mem_lem_778 (q.polynomialRingsDef_692 s).1, matrix_linear_mem_lem_608 (q.t t m)]⟩

theorem val_mem_lem (lv : PureShimura.F.CanonicalHeights) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) (norm_sum_eq_lem_28 : B.IsMatrixLinearLePred98) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) : IsMatrixLinearEqPred1446 := fun D M Γ _ ar S V W o l => by
  let := matrix_eq_lem_2602 D.n
  obtain ⟨n, -⟩ := deriv_norm_integral_le_lem D Γ ar
  obtain ⟨-, -, -, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := n1 _ _ _ n
  obtain ⟨T, t1, t2⟩ := ar.2
  have v : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun γ g => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (ar.1 γ g)
  have matrix_linear_le_lem_2088 : ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → ∃ t ∈ t1.toFinset, t⁻¹ * γ ∈ Γ := fun γ g => (t2 γ g).imp fun _ k => ⟨t1.mem_toFinset.2 k.1, k.2⟩
  obtain ⟨N, U, m1, -, abelian_heights_eq_lem_2914, -, val_fld_5106⟩ := matrix_linear_prop_of_matrix_lem (H := D.core_arithmetic_eq_of_matrix_lem_476 1) (fun γ g => matrix_linear_le_lem_2088 γ (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv g)) fun γ g => matrix_linear_le_lem_2088 γ (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv g)
  have i : WittSubspaceNs16 D.L D.y₀ N U.card := ⟨fun γ g => ar.1 γ (m1 g), U, le_rfl, fun γ g => val_fld_5106 γ (AbelianHeightsNs16.matrix_linear_iff_lem_886 lv g)⟩
  obtain ⟨P, -, p⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem norm_sum_eq_lem_28 i ⟨ar.1, _, le_rfl, matrix_linear_le_lem_2088⟩ m1 abelian_heights_eq_lem_2914
  obtain ⟨Q, -, q⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem norm_sum_eq_lem_28 i (Γ := D.core_arithmetic_eq_of_matrix_lem_476 1) ⟨fun γ g => AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv g, U, le_rfl, fun γ g =>
    (val_fld_5106 γ (AbelianHeightsNs16.matrix_linear_iff_lem_886 lv g)).imp fun _ k => ⟨k.1, v (m1 k.2)⟩⟩ (m1.trans v) abelian_heights_eq_lem_2914
  refine ⟨⟨o.1, Set.subset_inter o.2.1 (l.1.2.trans complex_analytic_subset_lem_8)⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := shift p q v a l.1.1 ((b.trans Set.inter_subset_right).trans fun _ ⟨γ, g, k⟩ =>
    ⟨γ, AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (((lv D M).1 γ).1 g).1, k⟩)
  have e : Subvariety D.L D.y₀ Γ = MatrixLinearNs2372.F.Subvariety D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) := by
    unfold Subvariety; rw [show Closed2 D.L D.y₀ Γ = _ from funext fun W => propext (polynomial_rings_iff_lem_218 D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = MatrixLinearNs2372.F.dim D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) := by unfold dim chains_2; rw [e]; rfl
  have p := (convexMeasureDef_106 W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, WittSubspaceNs904 D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) (m := dim D.L D.y₀ Γ S)
    ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, congrArg sSup matrix_linear_mem_lem_616⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, WittSubspaceNs904 D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := polynomial_rings_not_lem_24 _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold defect at *
  omega
end PureShimuraBounds.AbelianHeightsNs516.PolynomialRingsNs758
