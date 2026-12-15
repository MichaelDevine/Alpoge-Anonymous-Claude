import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298
open MatrixLinearNs2372 OptimalSubvarieties CoreArithmeticNs1418
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ArtinGaloisNs1154.mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} (h : ArtinGaloisNs1154 D R) (l : R ≤ R') : ArtinGaloisNs1154 D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
theorem convex_measure_eventually_lem_94 {g r N N' : ℕ} {𝔥 : Lie (g + r)} (h : MatrixLinearNs466 𝔥 N) (l : N ≤ N') : MatrixLinearNs466 𝔥 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩

def IsPolynomialRingsExistsPred454 : Prop := ∀ g M, ConvexMeasureSitesNs 9 g M → ContainsSpecialLinear M ∧ ConvexMeasureSitesNs 7 g M ∧ ∀ r 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲),
  F.Spec (absDef_574 g r) D.θ D.PolynomialRingsNs272 D.coreArithmeticDef_62 D.CoreArithmeticNs2664 (hasDerivDef_8 M) ∧ ∀ R, CombinatoricsGraphNs938 g r M R → D.CoreArithmeticNs2664 (absDef_574 g r) (E 9 R)

theorem abelian_heights_eq_lem_1344 (supp_coeff_eq_lem_2 : PolynomialRingsNs1434) (polynomial_rings_eq_lem_4332 : IsPolynomialRingsExistsPred454) (pt : IsWittSubspaceEqPred1366) (dg : IsNcardAbsLePred32) (all : CardNcardAbsStruct2) : IsWittSubspaceEqPred242 := by
  intro g M lv r 𝔲 D R scheme_eq_lem_284
  obtain ⟨bM, core_arithmetic_le_lem_1406, s⟩ := polynomial_rings_eq_lem_4332 g M lv
  have h_le_hyp_9428 : ContainsSpecialLinear R := (bM.E 95).mono scheme_eq_lem_284.1.1
  have mvpolyPolyDef_182 : ∀ S N N', N ≤ N' → D.CoreArithmeticNs2664 S N → D.CoreArithmeticNs2664 S N' := fun S N N' l ⟨𝔥, T, a, b, c⟩ => ⟨𝔥, T, a, convex_measure_eventually_lem_94 b l, c⟩
  have p := pt g M lv r 𝔲 D _ (scheme_eq_lem_284.mono (core_arithmetic_le_lem_4468 1 R))
  beta_reduce at p
  rw [abs_le_lem_1444] at p
  have l : ∀ {k}, k ≤ 30 → E k R ≤ E (600 * ((g + r) ^ 2 + 2) + 1) R := fun h => core_arithmetic_le_lem_5820 (by omega) R
  have h := all _ _ _ _ _ _ _ _ _ R _ D.model (s r 𝔲 D).1 h_le_hyp_9428 (by simpa using scheme_eq_lem_284.2.1) (core_arithmetic_le_lem_4468 _ R)
    (mvpolyPolyDef_182 _ _ _ (l (by norm_num)) ((s r 𝔲 D).2 R scheme_eq_lem_284.1))
    (fun S ⟨𝔥, T, a, _, c⟩ => let ⟨N, b⟩ := (supp_coeff_eq_lem_2 g r).1 𝔥; ⟨N, 𝔥, T, a, b, c⟩) mvpolyPolyDef_182 (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (l le_rfl)
      obtain ⟨a, b⟩ := dg g M core_arithmetic_le_lem_1406 r 𝔲 D R scheme_eq_lem_284 N
      refine ⟨a.trans u, fun S x y c => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := b S x y c
      exact ⟨P, p1, ⟨⟨k, linear_recurrence_eq_lem_486.trans u, linear_recurrence_eq_lem_500⟩, p2⟩, core_arithmetic_ne_zero_lem_70⟩) p
  rw [abs_le_lem_1444] at h
  intro μ hμ 𝒢 h𝒢 a d H ha
  obtain ⟨ω, a1, a2⟩ := h μ hμ 𝒢 h𝒢 a d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ ?_ (core_arithmetic_le_lem_5820 (by omega) R)), a2⟩
  obtain ⟨k, _, y, -, -, h⟩ := ha
  have : 0 ≤ MatrixLinearNs1842.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end ArtinGaloisNs298
