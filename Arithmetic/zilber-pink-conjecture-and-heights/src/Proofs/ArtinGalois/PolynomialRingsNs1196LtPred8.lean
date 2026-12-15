import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticIff
import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1196
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106)

def IsValLtPred8 {p : ℕ} (v : CoreArithmeticNs226 p) (K : IntermediateField ℚ ℂ) : Prop := ∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1
structure WittSubspaceNs764 {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (p : ℕ) (δ : T.G) (x : T.X) : Prop where
  tac_step_4 : ArtinGaloisNs636 m V p
  measurableDef_2 : ∀ (M : ℕ) A, M.Coprime p → A ≤ m.Γ → (∀ g, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1 → g ∈ A) → m.SchemesCurvesNs856 V A
  iso : ∀ (d : ℕ) g, d.Coprime p → ArtinGaloisNs3002 D D d (o.mat g) → m.MatrixLinearNs62 V m g
  IsMvpolyPolyCardExistsPred10 : ∀ (g : T.G) y, m.ArtinGaloisNs1088 V y → ∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • g • y)
  matrix_linear_le_of_matrix_lem_2 : ∃ s Φ I τ, CoreArithmeticNs3758 m V p s δ Φ x I τ
  deriv_norm_integral_le_lem_2 : ∃ Δ : Subgroup T.G, (∀ g ∈ Δ, ∃ d : ℕ, d.Coprime p ∧ ArtinGaloisNs3002 D D d (o.mat g) ∧ Eqv d 3 (o.mat g) 1) ∧ CoreArithmeticNs3878 m V Δ x
def IsPolynomialRingsEqPred1400 (S : WittSubspaceNs1120) (P : ∀ (D : PolynomialRingsNs280) (_ : MatrixLinearNs1520 D.n) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → T.X → Prop) : Prop :=
  ∀ D 𝔱 T o m x, ContainsSpecialLinear D (ArtinGaloisNs300.pr o x) 𝔱 → Is o 1 (S.C D) 3 m → m.WittSubspaceNs42 AlgebraicNumbers x → P D 𝔱 T o m x
def IsMeasurableExistsPred (S : WittSubspaceNs1120) : Prop := IsPolynomialRingsEqPred1400 S fun D 𝔱 _ o m x => ∀ m₀ : ℕ, 0 < m₀ → ∃ (r N : ℕ) (K : IntermediateField ℚ ℂ), r.Prime ∧
  ¬ r ∣ 3 * m₀ ∧ 0 < N ∧ FiniteDimensional ℚ K ∧ ∀ p, p.Prime → ¬ p ∣ N → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ CoreArithmeticNs3762.IsSumEqZeroPred4 D.n p, CoreArithmeticNs3762.ArtinGaloisNs1938 v (S.C D) M 0) ∧
    (IsValLtPred8 v K → ∃ δ, CoreArithmeticNs3762.CoprimeValStruct v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ WittSubspaceNs764 o m v.V p δ x)
def IsPrimeExistsPred78 (S : WittSubspaceNs1120) : Prop := IsPolynomialRingsEqPred1400 S fun D 𝔱 _ o m x => ∀ (N : ℕ) (K₁ : IntermediateField ℚ ℂ), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : CoreArithmeticNs3762.WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : IntermediateField ℚ ℂ)
    (𝒢 : Set (CoreArithmeticNs3762.MatrixDetStruct4 (S.C D) s K N₀)), s.L = H.L ∧ MatrixLinearNs1452.Std H ∧ (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ 0 < N₀ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    CoreArithmeticNs3762.CoreArithmeticNs912 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p, IsValLtPred8 v K → ∀ r m₀ δ,
      CoreArithmeticNs3762.CoprimeValStruct v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) → WittSubspaceNs764 o m v.V p δ x → IsAdicComplete (Ideal.span {(p : v.V)}) v.V →
        ∃ 𝒜 Φ, CoreArithmeticNs3762.ArtinGaloisStruct562 v (S.C D) s H 𝒜 Φ 𝒢 (o.pr x) (o.mat δ)
def IsArtinGaloisExistsPred368 (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱 T (o : ArtinGaloisNs300 T D) m, ContainsSpecialLinear D c 𝔱 → Is o 1 (S.C D) 3 m → ∃ x, o.pr x = c ∧ m.WittSubspaceNs42 AlgebraicNumbers x

theorem complex_analytic_ne_zero_lem_18 (D : PolynomialRingsNs280) : ArtinGaloisNs3002 D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by
    simp only [one_apply]; split_ifs <;> simp⟩

theorem artin_galois_eq_lem_6084 (S : WittSubspaceNs1120) (artin_galois_iff_lem_538 : IsMatrixExistsPred248) (rat : IsArtinGaloisExistsPred368 S) (sp : IsMeasurableExistsPred S) (cr : IsPrimeExistsPred78 S) : CoreArithmeticNs3762.IsPrimeValExistsPred S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, h⟩ := artin_galois_iff_lem_538 D 1 (fun _ => D) (fun _ => S.C D) (fun _ => 1) (fun _ => 3) one_pos
    fun _ => ⟨⟨1, complex_analytic_ne_zero_lem_18 D⟩, three_pos, dvd_rfl⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, h2⟩ := cr D 𝔱 T o m x b hm hx (3 * m₀ * r * N) K₁
    (by have := r1.pos; positivity) fd
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, a1, a2, a3, r1, r2, polynomial_rings_le_lem_1128, (dvd_mul_right _ N).trans polynomial_rings_le_lem_1056, a7, fun p hp n v => ?_⟩
  have h1 := h1 p hp.out (fun e => n ((e.mul_left _).trans polynomial_rings_le_lem_1056)) v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, absDef_436⟩ := h1.2 fun a ha => k a (polynomial_rings_exists_lem_148 ha)
  exact ⟨_, s2, h2 p n v k r m₀ δ s2 absDef_436⟩

end PureShimura.PolynomialRingsNs1196
