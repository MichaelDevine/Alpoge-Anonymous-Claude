import Proofs.PolynomialRings.PolynomialRingsNs1434WittSubspaceNs26
import Proofs.ComplexAnalytic.MatrixLinearNs14ComplexAnalyticNs58
import Proofs.ArtinGalois.PolynomialRingsNs1196LtPred8

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1196
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.CoreArithmeticNs3762 PureShimura.MatrixLinearNs832

def PolynomialRingsChainNs4 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (ε : m.κ ≃ Fin (C.r 3)) : Prop :=
  AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) T.k ∧ ∃ a : ℂ, ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = a * C.θ 3 y (ε i)
def IsCoreArithmeticEqPred2142 (s : WittSubspaceNs8) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) : Prop := s.L = H.L ∧ MatrixLinearNs1452.Std H ∧ ∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)
structure CoreArithmeticStruct156 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (𝔱 : MatrixLinearNs1520 D.n) {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (x : T.X) {p : ℕ} (v : CoreArithmeticNs226 p) (K : CoreArithmeticNs2402) (r m₀ : ℕ)
    (δ : T.G) : Prop where
  one : IsValLtPred8 v K
  matrix_linear_prop_of_prime_lem_26 : CoreArithmeticNs816 v
  core_arithmetic_eq_of_prime_lem_4 : r.Coprime p ∧ m₀.Coprime p
  prod_mem_of_submodule_lem_12 : CoprimeValStruct v C r (3 * m₀) (o.pr x) 𝔱 (o.mat δ)
  matrix_linear_le_lem_224 : WittSubspaceNs764 o m v.V p δ x
  cont_eq_zero_lem : PolynomialRingsNs1434.IsPolynomialRingsNeZeroPred18 v C o m δ
def IsMvpolyPolyMemPred (S : WittSubspaceNs1120) : Prop := IsPolynomialRingsEqPred1400 S fun D 𝔱 _ o m x => ∀ ε, PolynomialRingsChainNs4 (S.C D) o m ε → ∀ (N : ℕ) (K₁ : CoreArithmeticNs2402), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : CoreArithmeticNs2402) (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), IsCoreArithmeticEqPred2142 s H μ ∧ 0 < N₀ ∧
    N ∣ N₀ ∧ K₁ ≤ K ∧ CoreArithmeticNs912 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : CoreArithmeticNs226 p) r m₀ δ, CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ →
      ∃ 𝒜, ConvexMeasureNs1988 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm
def IsMvpolyPolyIffPred12 (S : WittSubspaceNs1120) : Prop := IsPolynomialRingsEqPred1400 S fun D 𝔱 _ o m x => ∀ ε, PolynomialRingsChainNs4 (S.C D) o m ε → ∀ (s : WittSubspaceNs8) l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) μ N₀ K
  (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), IsCoreArithmeticEqPred2142 s H μ → 0 < N₀ → CoreArithmeticNs912 (S.C D) s 𝒢 → ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ →
    ∀ (v : CoreArithmeticNs226 p) r m₀ δ, CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, ConvexMeasureNs1988 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, CombinatoricsGraphStruct30 v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

theorem core_arithmetic_prop_lem_2100 (S : WittSubspaceNs1120) (all : IsPrimeExistsPred136 S) (artin_galois_iff_lem_538 : MatrixLinearNs14.CombinatoricsGraphNs484) (rat : IsArtinGaloisExistsPred368 S) (sp : IsMeasurableExistsPred S) (cont_eq_zero_lem : PolynomialRingsNs1434.TensorLiouvilleNs176) (lin_indep_exists_lem : IsMvpolyPolyMemPred S) (phi : IsMvpolyPolyIffPred12 S) :
    IsPrimeValExistsPred2 S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, m, hm, wt, ε, a, ha⟩ := artin_galois_iff_lem_538 D (S.C D) 3 three_pos dvd_rfl
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨K₂, h_step_hyp_15274, N₂, polynomial_rings_not_lem_24, h3⟩ := cont_eq_zero_lem S all D _ 𝔱 3 T o m b three_pos dvd_rfl hm rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, h2⟩ := lin_indep_exists_lem D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ (3 * m₀ * r) (K₁ ⊔ K₂)
    (by have := r1.pos; positivity) inferInstance
  obtain ⟨N₁, n1, h4⟩ := phi D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh polynomial_rings_le_lem_1128 a7
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh.1, sh.2.1, sh.2.2, r1, r2, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, a7, N * N₂ * (N₀ * N₁), by positivity, fun p hp n v => ?_⟩
  simp only [hp.out.dvd_mul, not_or] at n
  have h1 := h1 p hp.out n.1.1 v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, absDef_436⟩ := h1.2 fun a ha => k a (polynomial_rings_exists_lem_148 (le_sup_left (a := K₁) ha))
  refine ⟨_, s2, fun matrix_linear_prop_of_prime_lem_26 => ?_⟩
  obtain ⟨j, A, e⟩ := s2.core_arithmetic_eq_lem_18274.2.2.1
  have g : CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, matrix_linear_prop_of_prime_lem_26, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans polynomial_rings_le_lem_1056)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans polynomial_rings_le_lem_1056)).symm⟩, s2, absDef_436,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (polynomial_rings_exists_lem_148 (le_sup_right (a := K₁) ha))) δ ⟨s2.core_arithmetic_eq_lem_18274.1, s2.core_arithmetic_eq_lem_18274.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.core_arithmetic_eq_lem_18274.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, artin_galois_prop_lem_910 F G⟩

end PureShimura.PolynomialRingsNs1196
