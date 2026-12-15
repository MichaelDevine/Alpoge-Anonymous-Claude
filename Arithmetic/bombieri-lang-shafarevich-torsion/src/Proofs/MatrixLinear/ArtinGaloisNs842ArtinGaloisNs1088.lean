import Proofs.PolynomialRings.DynamicalSettingCoreArithmeticNs228
import Proofs.PolynomialRings.TCombinatoricsGraphNs470
import Proofs.PolynomialRings.PSubmoduleLtPred2

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.ArtinGaloisNs842
open MvPolynomial Filter Topology DynamicalSetting PolynomialRingsNs2250.A
open Function (Injective Surjective Bijective)
abbrev ArtinGaloisNs1088 (N : ℕ) := Fin (N + 1) → ℂ
abbrev CoreArithmeticNs3880 (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
structure MatrixLinearNs2250 {N d : ℕ} (f : PolynomialRingsNs582 ℂ N d) where
  (j M : ℕ)
  θ : PolynomialRingsNs582 ℂ M (d ^ j)
  B : Set (ArtinGaloisNs1088 M)
  H : Homogeneous2 θ B
  Γ : Set (CoreArithmeticNs3880 N M)
  hyp : 1 ≤ j ∧ Std H ∧ IsArtinGaloisNeZeroPred Γ ∧ (∀ p ∈ Γ, Sum.elim (f.matrix_linear_exists_lem_20^[j] (p ∘ .inl)) (θ.matrix_linear_exists_lem_20 (p ∘ .inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1
section
variable {N d : ℕ} {f : PolynomialRingsNs582 ℂ N d} (G : MatrixLinearNs2250 f)
def MatrixLinearNs2250.X : Set (ArtinGaloisNs1088 N) := (· ∘ Sum.inl) '' G.Γ
def MatrixLinearNs2250.ArtinGaloisNs2824 (Y : Set (ArtinGaloisNs1088 N)) (Z : Set (CoreArithmeticNs3880 N G.M)) : Prop := let S := (· ∘ Sum.inr) '' Z
  IsArtinGaloisNeZeroPred Z ∧ Z ⊆ G.Γ ∧ (· ∘ Sum.inl) '' Z = Y ∧ dim Y + dim G.B = dim S + dim G.X ∧ G.H.Torsion2 S ∧ IsMvpolyPolyEqZeroPred34 (⋃ k, G.θ.matrix_linear_exists_lem_20^[k] '' S) G.B ∧
    ∃ 𝒜 : Set (AffineSubspace ℂ (V.V G.H × V.U G.H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, Module.finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, G.H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def MatrixLinearNs2250.CoreArithmeticNs812 (Y : Set (ArtinGaloisNs1088 N)) (x : ArtinGaloisNs1088 N) : Prop := ∃ (σ : E (dim G.X) → ArtinGaloisNs1088 N) (l : E (dim G.X) → V.V G.H × V.U G.H) (L : Submodule ℂ (V.V G.H × V.U G.H)),
  AnalyticAt ℂ σ 0 ∧ AnalyticAt ℂ l 0 ∧ σ 0 = x ∧ Injective (fderiv ℂ σ 0) ∧ Surjective (fderiv ℂ l 0) ∧ (∀ᶠ w in 𝓝 0, Sum.elim (σ w) (G.H.Φ (l w)) ∈ G.Γ) ∧
    map σ (𝓝[{w | l w - l 0 ∈ L}] 0) = 𝓝[Y] x ∧ tangent_2 Y x = fderiv ℂ σ 0 '' {v | fderiv ℂ l 0 v ∈ L}
end
def IsMatrixLinearEqPred1128 (P : ∀ {N d : ℕ}, PolynomialRingsNs582 ℂ N d → Set (ArtinGaloisNs1088 N) → Prop) : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y, 2 ≤ d → SchemesCurvesPointsNs Y → P f Y
def IsMatrixLinearExistsPred528 : Prop := ∀ A, IsMatrixLinearEqPred1128 fun f Y => IsAbsLtPred16 A f Y → ∃ G : MatrixLinearNs2250 f, ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) → ∃ n Z, G.ArtinGaloisNs2824 (f.matrix_linear_exists_lem_20^[n] '' Y) Z ∧ ∃ p ∈ Z, eval p g ≠ 0
def IsMatrixLinearEqPred228 : Prop := ∀ H, (∀ A n, W.IsArtinGaloisEqPred454 H (W.polynomialRingsDef_30 A) n) → W.IsArtinGaloisExistsPred520 H → W.MatrixStruct62 H → IsMatrixLinearExistsPred528
def IsPolynomialRingsEqPred730 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)) k, ConvexMeasureNs106 p k → ∃ w ∉ p, ∀ x ∈ IsMvpolyPolyIdealLePred6 p, eval x w ≠ 0 → ∃ γ : E k → ι → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧
  Injective (fderiv ℂ γ 0) ∧ map γ (𝓝 0) = 𝓝[IsMvpolyPolyIdealLePred6 p] x ∧ ∀ v, v ∈ Set.range (fderiv ℂ γ 0) ↔ ∀ P ∈ p, ∑ i, eval x (pderiv i P) * v i = 0
def IsDerivBijExistsPred2 : Prop := IsMatrixLinearEqPred1128 fun f Y => (∀ n, SchemesCurvesPointsNs (f.matrix_linear_exists_lem_20^[n] '' Y) ∧ dim (f.matrix_linear_exists_lem_20^[n] '' Y) = dim Y ∧ ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 →
    Bijective (fderiv ℂ f.matrix_linear_exists_lem_20^[n] x) → fderiv ℂ f.matrix_linear_exists_lem_20^[n] x '' tangent_2 Y x = tangent_2 (f.matrix_linear_exists_lem_20^[n] '' Y) (f.matrix_linear_exists_lem_20^[n] x)) ∧
  (∀ Y', SchemesCurvesPointsNs Y' → Y ⊆ Y' → dim Y' ≤ dim Y → Y = Y') ∧ ∀ x ∈ Y, ∀ O ∈ 𝓝[Y] x, IsMvpolyPolyEqZeroPred34 O Y
def IsDerivBijExistsPred4 : Prop := IsMatrixLinearEqPred1128 fun f Y => ∀ x ∈ f.IsDerivBijAbsExistsPred Y, x ≠ 0 → (∀ k, Bijective (fderiv ℂ f.matrix_linear_exists_lem_20^[k] x)) ∧ ∃ a, ∃ π > 0, ∀ b ≥ a, ∀ k, ∃ c : ℂ, c ≠ 0 ∧
  f.matrix_linear_exists_lem_20^[b + π * k] x = c • f.matrix_linear_exists_lem_20^[b] x ∧ fderiv ℂ f.matrix_linear_exists_lem_20^[b + π * k] x '' tangent_2 Y x = fderiv ℂ f.matrix_linear_exists_lem_20^[b] x '' tangent_2 Y x
def IsDiffExistsPred10 : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) (G : MatrixLinearNs2250 f), 2 ≤ d → ∃ g, (∃ p ∈ G.Γ, eval p g ≠ 0) ∧ ∀ Y Z, G.ArtinGaloisNs2824 Y Z → (∃ p ∈ Z, eval p g ≠ 0) →
  ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 → G.CoreArithmeticNs812 Y x
def MeasurableExpNormStruct : Prop := ∀ N M k (Γ : Set (CoreArithmeticNs3880 N M)) (γ : ℕ → E k → ArtinGaloisNs1088 N) (η : ℕ → E k → ArtinGaloisNs1088 M) x, IsArtinGaloisNeZeroPred Γ → dim Γ = k + 1 →
  (∀ i, AnalyticAt ℂ (γ i) 0 ∧ AnalyticAt ℂ (η i) 0 ∧ γ i 0 = x ∧ Injective (fderiv ℂ (γ i) 0) ∧ ∀ᶠ w in 𝓝 0, Sum.elim (γ i w) (η i w) ∈ Γ) →
    ∃ i i', i < i' ∧ ∃ h : E k → E k, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ ∀ᶠ w in 𝓝 0, γ i' w = γ i (h w) ∧ ∃ c : ℂ, η i' w = c • η i (h w)
def IsPolynomialRingsEqPred1350 : Prop := IsMatrixLinearEqPred1128 fun f Y => ∀ (G : MatrixLinearNs2250 f) x, x ∈ Y → G.CoreArithmeticNs812 Y x → x ∈ f.IsDerivBijAbsExistsPred Y → f.CoreArithmeticNs228 Y
def MatrixLinearNs2428 : Prop := IsMatrixLinearEqPred1128 fun f Y => IsMvpolyPolyEqZeroPred34 (f.IsDerivBijAbsExistsPred Y) Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.matrix_linear_exists_lem_20^[n] x)) ∧ IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y ∧
  ∀ n, IsMvpolyPolyEqZeroPred34 (f.IsDerivBijAbsExistsPred (f.matrix_linear_exists_lem_20^[n] '' Y)) (f.matrix_linear_exists_lem_20^[n] '' Y)
def IsDerivBijExistsPred : Prop := IsMatrixLinearEqPred1128 fun f Y => f.CoreArithmeticNs228 Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.matrix_linear_exists_lem_20^[n] x)) → IsMvpolyPolyEqZeroPred34 (f.IsDerivBijAbsExistsPred Y) Y
def IsMatrixLinearEqPred1464 : Prop := IsMatrixLinearLePred62 fun {_ _ θ _} H => Std H → ∀ S, H.Torsion2 S → ∀ m > 0, ∀ c : ℂ, H.φ ^ m = c • 1 → θ.CoreArithmeticNs228 S
def IsCardExistsPred68 : Prop := IsMatrixLinearEqPred1128 fun f Y => ∀ (G : MatrixLinearNs2250 f) Z, G.ArtinGaloisNs2824 Y Z → G.θ.CoreArithmeticNs228 ((· ∘ Sum.inr) '' Z) → f.CoreArithmeticNs228 Y

theorem matrix_linear_eq_lem_7862 {N d n : ℕ} {f : PolynomialRingsNs582 ℂ N d} {Y} (h : f.CoreArithmeticNs228 (f.matrix_linear_exists_lem_20^[n] '' Y)) : f.CoreArithmeticNs228 Y :=
  let ⟨a, b, l, e⟩ := h
  ⟨a + n, b + n, by omega, by simpa only [Function.iterate_add, Set.image_comp] using e⟩
theorem matrix_linear_eq_lem_936 (ex : IsLogHeightFinrankExistsPred4) (matrix_linear_le_lem_2338 : P.IsDetEventuallyPred) (scheme_eq_lem_284 : IsMatrixLinearExistsPred528) (pu : IsDerivBijExistsPred2) (ch : IsDiffExistsPred10) (en : IsPolynomialRingsEqPred1350) (deriv_norm_integral_le_lem_2 : MatrixLinearNs2428) (matrixLinearDef_962 : IsDerivBijExistsPred) : IsDerivBijIffPred := by
  refine fun N d f hd Y y => ⟨fun h => ?_, fun h => matrixLinearDef_962 N d f Y hd y h.1 h.2⟩
  obtain ⟨b, p, q⟩ := deriv_norm_integral_le_lem_2 N d f Y hd y h
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := scheme_eq_lem_284 A N d f Y hd y (matrix_linear_le_lem_2338 A N d f Y hd y p)
  obtain ⟨g, matrixLinearDef_936, hg⟩ := ch N d f G hd
  obtain ⟨n, Z, o, z⟩ := hG g matrixLinearDef_936
  obtain ⟨w, ⟨u, h_step_hyp_18576, u0⟩, hw⟩ := hg _ Z o z
  refine ⟨matrix_linear_eq_lem_7862 (n := n) (by_contra fun t => u0 (q n w (fun x hx => by_contra fun k => t ?_) u h_step_hyp_18576)), b⟩
  exact en N d f _ hd ((pu N d f Y hd y).1 n).1 G x hx.2 (hw x hx.2 k) hx.1
theorem matrix_linear_eq_lem_122 (ex : IsLogHeightFinrankExistsPred4) (matrix_linear_le_lem_2338 : P.IsDetEventuallyPred) (scheme_eq_lem_284 : IsMatrixLinearExistsPred528) (pu : IsDerivBijExistsPred2) (sp : IsMatrixLinearEqPred1464) (matrixLinearDef_580 : IsCardExistsPred68) : TensorLiouvilleLocalNs := by
  intro N d f hd Y y p
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := scheme_eq_lem_284 A N d f Y hd y (matrix_linear_le_lem_2338 A N d f Y hd y p)
  obtain ⟨j, st, bi, abs_ne_zero_lem_140, on, matrixLinearDef_510⟩ := G.hyp
  obtain ⟨n, Z, o, -⟩ := hG 1 (bi.1.2.1.imp fun _ h => ⟨h, by simp⟩)
  refine or_iff_not_imp_right.2 fun t => matrix_linear_eq_lem_7862 (matrixLinearDef_580 N d f _ hd ((pu N d f Y hd y).1 n).1 G Z o (by_contra fun k => t ?_))
  exact ⟨n, G.j, G.M, G.θ, G.B, G.H, G.Γ, j, bi, abs_ne_zero_lem_140, on, matrixLinearDef_510, o.2.2.1 ▸ Set.image_mono o.2.1,
    fun m hm c e => k (sp _ _ _ _ G.H (hd.trans (Nat.le_self_pow (by omega) d)) st _ o.2.2.2.2.1 m hm c e)⟩

end PolynomialRingsNs2250.ArtinGaloisNs842
