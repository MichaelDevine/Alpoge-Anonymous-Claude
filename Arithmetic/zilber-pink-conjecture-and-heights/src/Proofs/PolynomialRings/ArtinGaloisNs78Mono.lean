import Proofs.PolynomialRings.ArtinGaloisNs78PolynomialRingsEq
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.MatrixLinearNs746 MixedShimura.CoreArithmeticNs3622 MvPolynomial
open OptimalSubvarieties (co matrixLinearDef_1370 tensorLiouvilleDef_74)
open CoreArithmeticNs1418 (E Le ContainsSpecialLinear matrix_linear_eq_lem_192 core_arithmetic_le_lem_5026)
open PureShimuraBounds.B (CombinatoricsGraphNs332)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)

variable {b b' : ℕ} (l : b ≤ b')
include l
theorem PolynomialRingsNs972.mono {g r M a : ℕ} (h : PolynomialRingsNs972 g r M a b) : PolynomialRingsNs972 g r M a b' :=
  ⟨h.law, h.low, fun T m => (h.submodule_mem_lem_284 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩, fun T m => (h.matrix_linear_le_of_mvpoly_poly_lem_2 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
theorem CoreArithmeticStepNs2.mono {D κ} [Fintype κ] {t : _ → κ → ℂ} {Λ a j 𝒥} (h : CoreArithmeticStepNs2 D t Λ a j b 𝒥) : CoreArithmeticStepNs2 D t Λ a j b' 𝒥 :=
  ⟨h.artin_galois_prop_lem_1672, h.law, h.low, fun y m => (h.matrix_linear_le_of_mvpoly_poly_lem_2 y m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
theorem MatrixLinearNs1250.mono {e : CoreArithmeticNs40 D μ₀ r B 𝔲} (h : MatrixLinearNs1250 e b) : MatrixLinearNs1250 e b' := ⟨h.1.trans l, h.2.1.trans l, fun _ _ _ => PureShimuraBounds.B.artin_galois_le_lem_3564 (h.2.2.1 _ _ _) l,
  fun t m A p q i => (h.2.2.2 t m A p q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p)⟩
theorem polynomial_rings_le_lem_1700 {Γ} : formsLe D μ₀ Γ b ⊆ formsLe D μ₀ Γ b' := fun _ ⟨k, p, s, f, h, q⟩ =>
  ⟨k, p.trans l, s, f, fun c m => ⟨fun i => PureShimuraBounds.B.artin_galois_le_lem_3564 ((h c m).1 i) l, (h c m).2⟩, q⟩
omit l
theorem PolynomialRingsNs1080 {F k R} (g : PureShimuraBounds.PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (l : k ≤ 999) : E k R ≤ F R := core_arithmetic_le_lem_354 (m := 0) g b le_rfl l
theorem polynomial_rings_eq_lem_6940 (mvpoly_poly_eq_lem_1986 : OptimalSubvarieties.WittSubspaceNs1172) (artin_galois_le_lem_818 : OptimalSubvarieties.IsMatrixLinearIffPred48) : IsPolynomialRingsEqPred262 := by
  rintro fs sc sr up F diffOnDiffProdDef n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R polynomial_rings_eq_lem_2330 cs mvpoly_poly_le_of_submodule_lem q0 matrixDef_730 bal MvpolyPolyCardStruct14 Γ lb δ _ ⟨𝒢, hG, rfl⟩
  have h_le_hyp_9428 : ContainsSpecialLinear (R + M) := MvpolyPolyCardStruct14.absProdDef_2.mono le_add_self
  obtain ⟨a, p, fs⟩ := fs g M r (E 95 (R + M)) (MvpolyPolyCardStruct14.mono le_rfl le_self_add) ⟨CoreArithmeticNs1418.matrix_linear_le_lem_1746 95 le_add_self, core_arithmetic_le_lem_5026 95 (polynomial_rings_eq_lem_2330.2.1.trans le_self_add)⟩
  obtain ⟨a', p', j, pj, 𝒥, sc, ms⟩ := sc n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R polynomial_rings_eq_lem_2330 cs mvpoly_poly_le_of_submodule_lem q0 matrixDef_730 bal MvpolyPolyCardStruct14
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at p fs
  replace up := up n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ a a' j _ 𝒥 (h_le_hyp_9428.E _) p (CoreArithmeticNs1418.up p') (CoreArithmeticNs1418.up pj)
    ((sr n D μ₀ h₀ g r B 𝔲 e R polynomial_rings_eq_lem_2330).mono (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_le_lem_1746 3 le_self_add))) fs (sc.mono (CoreArithmeticNs1418.up le_rfl))
    (fun γ h => ⟨lb.1.1 γ h, let ⟨β, y, δ, δ', z, w, v⟩ := lb.2 γ h; ⟨β, y, δ, ⟨δ', z, w⟩, v⟩⟩) δ
  obtain ⟨π₁, π₂, π, -⟩ := (mvpoly_poly_eq_lem_1986 g' 0).2 g r M
  have IsMatrixLinearLePred76 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (show MatrixLinearNs2372.ArtinGaloisNs1088 (g' + 0) from τ (e.σ μ).2) ∈ OptimalSubvarieties.absDef_574 g' 0 := fun μ m =>
    ⟨(ms _ (IsConvexMeasureExistsPred2 e m).2.1).1, ms _ (IsConvexMeasureExistsPred2 e m).2.1⟩
  have ev : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ P, eval (artin_galois_exists_lem_240 (co M) (fun y => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) (e.σ μ)) (rename (fun k => (π₁ k, (π₂ k).2)) P) =
      eval (co M (sumDef_8 e τ μ)) P := fun μ m P => by
    rw [eval_rename]
    have : ∀ k : tensorLiouvilleDef_74 g' 0 M, co M (show MatrixLinearNs2372.ArtinGaloisNs1088 (g' + 0) from τ (e.σ μ).2) k = MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ (e.σ μ).2) k.2 := by
      rintro ⟨_ | o, c⟩
      exacts [(((mvpoly_poly_eq_lem_1986 g' 0).1 _ (IsMatrixLinearLePred76 μ m)).2.2.2 M (none, c)).2, o.1.1.elim0]
    exact congrArg (eval · P) (funext fun k => ((π _ (IsConvexMeasureExistsPred2 e m).1 _ (IsMatrixLinearLePred76 μ m) k).trans (congrArg (_ * ·) (this _))).symm)
  have le : E 2 (δ + E (1 + 95) (R + M)) ≤ F (δ + R + M) := by
    have IsMvpolyPolyCardExistsPred10 := h_le_hyp_9428.mono (show _ ≤ δ + R + M by omega)
    exact (CoreArithmeticNs1418.matrix_linear_le_lem_1746 2 (matrix_linear_eq_lem_192 (k := 1 + 95) IsMvpolyPolyCardExistsPred10 (.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 _ (by omega))) (.coreArithmeticDef_56 (CoreArithmeticNs1418.matrix_linear_le_lem_1746 _ (by omega)))))).trans
      ((CoreArithmeticNs1418.abs_le_lem_1444 _ _ _).trans_le (PolynomialRingsNs1080 diffOnDiffProdDef IsMvpolyPolyCardExistsPred10 (by norm_num)))
  refine polynomial_rings_eq_lem_3250 (D := D.IsWittSubspaceLePred2) (fun _ => And.left) fun μ m z => ?_
  obtain ⟨P, hP, z⟩ : ∃ P ∈ 𝒢, eval (co M (sumDef_8 e τ μ)) P ≠ 0 := by
    by_contra! y
    exact z ⟨m, ((artin_galois_le_lem_818 g r g' 0).1 _ _).1.2 ⟨(IsConvexMeasureExistsPred2 e m).1, IsMatrixLinearLePred76 μ m⟩, y⟩
  obtain ⟨T, u, v⟩ := up (rename _ P) ⟨(hG P hP).1.imp fun _ y => ⟨y.1, y.2.rename_isHomogeneous⟩, fun _ => trivial⟩
  obtain ⟨f, y, w⟩ : ∃ f ∈ T, f μ ≠ 0 := by
    by_contra! y
    exact z ((ev μ m P).symm.trans (v.ge ⟨m, y⟩).2)
  exact ⟨f, polynomial_rings_le_lem_1700 le (u y), w, fun ν k => (v.le ⟨k.1, (ev ν k.1 P).trans (k.2.2 P hP)⟩).2 f y⟩
end MixedShimuraBounds.ArtinGaloisNs78
