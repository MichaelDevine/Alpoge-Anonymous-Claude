import Proofs.MatrixLinear.MCardStruct150
import Proofs.CoreArithmetic.PolynomialRingsNs526CoreArithmeticNs1994
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearNs186

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C
open Matrix MvPolynomial NumberField PureShimura PureShimura.MatrixLinearNs2048
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is AlgebraicNumbers)
open CoreArithmeticNs3762 (WittSubspaceNs8 MatrixDetStruct4 CoreArithmeticNs912 coeff_deg_sum_mem_lem)
open MatrixLinearNs826 (CoreArithmeticNs812)
open PolynomialRingsNs526 (ArtinGaloisNs530 CoreArithmeticNs2402 CoreArithmeticNs1994 SchemesCurvesNs588 MatrixLinearNs2828)
open M (CardStruct150 polynomial_rings_eq_lem_4492 IsMultiplicativeSpectrumPoint MatrixLinearNs14 ArtinGaloisNs2070 CombinatoricsGraphNs270 PolynomialRingsNs1066 GeneralPosition)

section
variable (R : ℕ) {σ B : Type} [Fintype σ] [CommRing B] (ρ : σ → B)
def MatrixLinearNs2678 (a : B) : Prop := ∃ P, MatrixLinearNs466 R P ∧ a = aeval ρ P
def CoreArithmeticNs2170 : Prop := Fintype.card σ ≤ R ∧ Subring.closure (Set.range ρ) = ⊤ ∧ IsArtinGaloisEqPred1512 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ
def IsMvpolyPolyCoeffLePred24 {N n : ℕ} (P : MatrixLinearNs1610 B N n) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := CoreArithmeticNs2170 R ρ ∧
  (∀ b, MatrixLinearNs2678 R ρ (P.t b) ∧ (∀ i, MatrixLinearNs2678 R ρ (P.d b (ρ i))) ∧ ∀ i, MatrixLinearNs2678 R ρ (P.l b i) ∧ ∀ j, MatrixLinearNs2678 R ρ (P.Γ b i j)) ∧
  (∀ i, MatrixLinearNs2678 R ρ (P.h i) ∧ ∀ j k, MatrixLinearNs2678 R ρ (P.c i j k)) ∧ ∀ Q ∈ 𝒬, (P.τ Q).totalDegree ≤ R ∧ ∀ e, MatrixLinearNs2678 R ρ ((P.τ Q).coeff e)
end
def IsIdealPrimeMvpolyExistsPred (N R : ℕ) {s : WittSubspaceNs8} {σ B : Type} [CommRing B] (ρ : σ → B) (P : MatrixLinearNs1610 B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → (N : B) ∉ 𝔪 → ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : CoreArithmeticNs1920 s.N U) (n : ℕ)
    (υ : Fin n → U) (q : Ideal U), IsUnit (N : U) ∧ ι.Etale ∧ MatrixLinearNs62 P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ CoreArithmeticNs2170 R υ ∧ (∀ i, MatrixLinearNs2678 R υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → ArtinGaloisNs2926 P ι g d a → (∀ i, MatrixLinearNs2678 R υ (d (υ i))) ∧ ∀ i, MatrixLinearNs2678 R υ (a i)
def IsMvpolyPolyPrimeExistsPred80 (N₀ : ℕ) {s : WittSubspaceNs8} {B : Type} [CommRing B] (P : MatrixLinearNs1610 B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : B →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : CoreArithmeticNs1920 s.N U) (y : U →+* k), ι.Etale ∧ MatrixLinearNs62 P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
structure MvpolyPolyStruct294 (R : ℕ) (s : WittSubspaceNs8) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop
    extends PolynomialRingsNs1658 s H μ 𝒬 where
  sz : ConvexMeasurePermNs s.L R ∧ l ≤ R ∧ (∀ i a, |H.wt i a| ≤ R) ∧ (∀ a, |μ a| ≤ R) ∧ ∀ Q ∈ 𝒬, MatrixLinearNs466 R Q
  out : ∃ S : Finset (CoreArithmeticNs1920 s.N ℚ), (∀ δ ∈ S, ∀ i j, PolynomialRingsNs410 R (δ i j)) ∧ ∀ g, Lie.MatrixLinearNs34 H.L g → ∃ δ ∈ S, ∃ k ∈ MatrixLinearNs1452.G H ⊤ ⊤, g = k * coeff_deg_sum_mem_lem δ
  lang : ∀ (p e : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → R < p → 0 < e → ∀ g : CoreArithmeticNs1920 s.N k, Lie.MatrixLinearNs34 H.L g →
    Commute g (convexMeasureDef_422 s k) → (∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : CoreArithmeticNs1920 s.N k, Lie.MatrixLinearNs34 H.L u ∧
      Commute u (convexMeasureDef_422 s k) ∧ (∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u
variable (F : ℕ → ℕ)
def IsArtinGaloisLePred52 (Q : ∀ (_ : ℕ) {σ B : Type} [Fintype σ] [CommRing B], (σ → B) → Prop) : Prop :=
  ∀ R (σ B : Type) [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] (ρ : σ → B), ContainsSpecialLinear R → CoreArithmeticNs2170 R ρ → Q R ρ
def IsCardSumExistsPred14 : Prop := IsArtinGaloisLePred52 fun R _ B _ _ ρ => ∀ (ι : Type) [Fintype ι] (a : ι → B) b, Fintype.card ι ≤ R → (∀ i, MatrixLinearNs2678 R ρ (a i)) → MatrixLinearNs2678 R ρ b →
  (∀ x : B →+* ℂ, (∀ i, x (a i) = 0) → x b = 0) → ∃ N e : ℕ, 0 < N ∧ N ≤ F R ∧ e ≤ F R ∧ ∃ c : ι → B, (∀ i, MatrixLinearNs2678 (F R) ρ (c i)) ∧
    N * b ^ e = ∑ i, c i * a i
def IsSchemesCurvesLtPred16 : Prop := IsArtinGaloisLePred52 fun R _ B _ _ ρ => ∀ n (t : Fin n → B) (N : ℕ), (∀ b, MatrixLinearNs2678 R ρ (t b)) → 0 < N →
  MatrixLinearNs2828 (algebraMap B (Localization.Away (N : B)) ∘ t) → MatrixLinearNs2828 (algebraMap B (Localization.Away ((F R).factorial : B)) ∘ t)
def IsSchemesCurvesExistsPred36 : Prop := IsArtinGaloisLePred52 fun R _ B _ _ ρ => ∀ (s : WittSubspaceNs8) l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) μ 𝒬 (P : MatrixLinearNs1610 B s.N s.m), MvpolyPolyStruct294 R s H μ 𝒬 → P.ConvexMeasureSitesNs2 → IsMvpolyPolyCoeffLePred24 R ρ P 𝒬 →
  (∀ ε : B →+* ℂ, ∃ g, MatrixLinearNs62 P 𝒬 ε g) → MatrixLinearNs2828 (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t) →
    ∀ N, 0 < N → (F R).factorial ∣ N → IsMvpolyPolyPrimeExistsPred80 N P 𝒬 ∧ IsIdealPrimeMvpolyExistsPred N (F N) ρ P 𝒬
def IsSchemesCurvesEqPred352 : Prop := ∀ R N (s : WittSubspaceNs8) (σ B B' : Type) [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalization.Away (N : B) B'] (ρ : σ → B)
  (P : MatrixLinearNs1610 B s.N s.m) P' 𝒬, P.CoreArithmeticNs3786 (algebraMap B B') 𝒬 P' → IsIdealPrimeMvpolyExistsPred N R ρ P 𝒬 →
    IsIdealPrimeMvpolyExistsPred 1 R (algebraMap B B' ∘ ρ) P' 𝒬
def CoreArithmeticNs3620 (R : ℕ) {K : CoreArithmeticNs2402} (ζ : 𝓞 K) : Prop := PolynomialRingsNs410 R ζ ∧ K = .adjoin ℚ {((ζ : K) : ℂ)}
def IsMatrixLinearExistsPred56 : Prop := ∀ R, ContainsSpecialLinear R → ∃ (ζ : 𝓞 (CardStruct150 R)) (N : ℕ), 0 < N ∧ N ≤ F R ∧ CoreArithmeticNs3620 (F R) ζ ∧
  (∀ z, PolynomialRingsNs410 R z → MatrixLinearNs2678 (F R) ![((ζ : CardStruct150 R) : ℂ), (N : ℂ)⁻¹] z) ∧ (∀ a : 𝓞 (CardStruct150 R), ((a : CardStruct150 R) : ℂ) ∈ Subring.closure {((ζ : CardStruct150 R) : ℂ), (N : ℂ)⁻¹}) ∧
    Ab (F R) fun p V => ∀ a ∈ CardStruct150 R, V.valuation a < 1 → a / p ∈ V

def ArtinGaloisNs2082 (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := submoduleMatrixMatrixDef_2 α *ᵥ y = y ∧ ∃ (V : ValuationSubring ℂ) (e : ℂ), e ≠ 0 ∧ V.valuation e < 1 ∧
  LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation e, Module.End.eigenspace (coeff_deg_sum_mem_lem α).mulVecLin l
section
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n : ℕ} (c : MatrixLinearNs2048.MatrixLinearNs44 μ n)
def matrixMatrixDef_4 (w : List (Fin n)) (b : Fin n) (w' : List (Fin n)) (b' : Fin n) : μ.M := c.row w b ⬝ᵥ (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ *ᵥ c.row w' b'
def IsSchemesCurvesMemPred16 (a : μ.M) : Prop := ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ π, μ.MatrixLinearNs760 (submoduleDef_162 γ) π → π a = a
end
def IsSubmoduleMemPred20 : Prop := ∀ (D : PolynomialRingsNs280) (W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)), (∀ x, MatrixLinearNs650 D x → x ∈ W) → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ W, coeff_deg_sum_mem_lem (submoduleDef_162 γ) *ᵥ x ∈ W) →
  ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W
def IsTendstoEventuallyPred2 : Prop := IsPolynomialRingsPropPred60 fun {D _} μ {n} c => ∀ N α π y (P : MatrixLinearNs1610 μ.M N n) (e Z : CoreArithmeticNs1920 N μ.M) (w : Fin N → List (Fin n)) (b : Fin N → Fin n),
  D.MatrixLinearNs62 D α → ArtinGaloisNs2082 D α y → μ.MatrixLinearNs760 α π → c.MatrixLinearNs2330 y → (∀ i, P.t i = c.t i ∧ IsSchemesCurvesMemPred16 (c.t i) ∧ ∀ a, P.d i a = c.δ i a) →
  (∀ i j, (P.l i j ∈ μ.O y ∧ IsSchemesCurvesMemPred16 (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ IsSchemesCurvesMemPred16 (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ IsSchemesCurvesMemPred16 (Z j k)) →
  Z * (of fun i => P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i)) = 1 → (P.l.map (μ.val y)).rank = n →
  (∀ i, e.map (P.d i) + e * P.Γ i = P.convex_measure_le_lem_46 π.toRingHom (P.d i) * e) → P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l →
    ∀ u a, c.row u a = (P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i)
def IsSchemesCurvesExistsPred132 : Prop := IsConvexMeasureNeZeroPred fun {_ D} o _ {_} μ ψ {n} a c x L => ∀ s E₀, ArtinGaloisNs1484 D s E₀ → ∃ (P : MatrixLinearNs1610 L s.N n) (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n),
  P.ConvexMeasureSitesNs2 ∧ a.ConvexMeasureNs74 P ∧ Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i)) ∧ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧
    ∀ i, (w i).length ≤ 2 ∧ P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i) = Pi.single i 1 ∧ (P.h i = 0 ∨ P.h i = -1)
def IsSumEqPred50 : Prop := IsPolynomialRingsPropPred60 fun {D _} μ {n} c => ∀ N (A : Type) [CommRing A] (P : MatrixLinearNs1610 A N n) (φ : A →+* μ.M) 𝓔, Real c P φ 𝓔 →
  𝓔 * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * 𝓔ᵀ * (of fun i j => φ (P.c i * P.c j).trace) = 1 ∧
    ∀ b j k, φ ((P.l b ᵥ* P.c j) k) = φ (∑ i, (P.l i k * P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b j - P.l i j * P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b k))
def IsSchemesCurvesExistsPred80 : Prop := IsPolynomialRingsEqPred1400 fun {T D} o m => ∀ (K : CoreArithmeticNs812 D) (h : K.N = T.n), ∃ t : ℂ, t ≠ 0 ∧ ∀ I, ∀ y ∈ D.X, T.ev (o.sec y) (m.J I) =
  t * MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 (fun i x => T.ev (o.sec x) (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k
abbrev ArtinGaloisJoinNs (n : ℕ) := (Fin 3 → Option (Fin n)) × Fin n
def absDef_16 {n : ℕ} (u : ArtinGaloisJoinNs n) : List (Fin n) := (List.ofFn u.1).reduceOption
section
variable (R : ℕ) {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644)
def CoreArithmeticNs3798 : Prop := D.n ≤ R ∧ ArtinGaloisNs2070 m R ∧ ∃ x g, ArtinGaloisNs2082 D (o.mat g) (o.pr x) ∧ CombinatoricsGraphNs270 m R x ∧ PolynomialRingsNs1066 m R m g
def CoreArithmeticNs4008 (ξ : T.X) (ε : T.F →+* ℂ) : Prop := GeneralPosition ξ ∧ ∀ f, Val ⊥ ξ f (ε f)
def ArtinGaloisNs2824 {n : ℕ} (a : MatrixLinearNs1998 m n) (S : T.R → Prop) (f : T.F) : Prop := ∃ e ≤ R, ∃ Φ ∈ T.polynomial_rings_exists_lem m.Γ, S Φ ∧
  T.PolynomialRingsNs64 (e * (T.k * (T.n + 1) + 2)) Φ ∧ T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ
end
def IsPolynomialRingsEqPred1216 (Q : ∀ {T : CombinatoricsGraphNs618} (_ : T.MatrixLinearNs1644) (_ : ℕ), T.X → (T.F →+* ℂ) → Prop) : Prop := M.MatrixLinearStruct70 fun _ m R => ∀ ξ ε, CoreArithmeticNs4008 ξ ε → Q m R ξ ε
def IsMvpolyPolyTotDegExistsPred8 : Prop := IsPolynomialRingsEqPred1216 fun {_} m R ξ ε => ∀ n (a : MatrixLinearNs1998 m n) i f, a.ArtinGaloisNs846 ξ → ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (ε f) → ArtinGaloisNs2632 ℂ (F R) (polynomial_rings_eq_lem_4492 m ξ) (ε (a.d i f))
def IsCardExistsPred112 : Prop := IsPolynomialRingsEqPred1216 fun {T} m R ξ ε => ∀ (ι : Type) [Fintype ι] (f : ι → T.F), Fintype.card ι ≤ R → ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (ε ∘ f) →
  ∃ S : (ι → ℂ) → Prop, IsArtinGaloisEqPred1512 (F R) S ∧ S (ε ∘ f) ∧ ∀ v, S v → ∃ x, ∀ i, Val ⊥ x (f i) (v i)
def IsValNeZeroPred12 : Prop := IsPolynomialRingsEqPred1216 fun {T} m R ξ ε => ∀ D (o : ArtinGaloisNs300 T D) (K : CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K) ψ n (a a' : MatrixLinearNs1998 m n) (c c' : MatrixLinearNs2048.MatrixLinearNs44 μ n) g π, IsMatrixLinearExistsPred478 μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ψ (a'.t b) = c'.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → μ.MatrixLinearNs760 (o.mat g) π →
  PolynomialRingsNs1066 m R m g → a.ArtinGaloisNs846 ξ → a'.ArtinGaloisNs846 ξ → ∃ κ : ArtinGaloisJoinNs n → ArtinGaloisJoinNs n → T.F, ArtinGaloisNs2632 ℂ (F R) (polynomial_rings_eq_lem_4492 m ξ) (fun u v => ε (κ u v)) ∧
    (∀ x, a.ArtinGaloisNs846 x → a'.ArtinGaloisNs846 (g • x) → ∀ u v, ∃ z, Val ⊥ x (κ u v) z) ∧ ∀ u, (π ∘ c'.row (absDef_16 u) u.2) ᵥ* (coeff_deg_sum_mem_lem (o.mat g)).map (algebraMap ℂ μ.M) =
      ∑ v, ψ (κ u v) • c.row (absDef_16 v) v.2
def IsMatrixLinearEqPred334 (Q : ∀ {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (_ : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (_ : ℕ) (s : WittSubspaceNs8) (_ : Matrix (Fin s.N) (Fin D.n) ℂ) {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K}
    (_ : T.F →+* μ.M), MatrixLinearNs1998 m s.m → MatrixLinearNs2048.MatrixLinearNs44 μ s.m → Prop) : Prop := IsPolynomialRingsEqPred1400 fun {_ D} o m => ∀ R s E₀ (K : CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K) ψ (a : MatrixLinearNs1998 m s.m)
  (c : MatrixLinearNs2048.MatrixLinearNs44 μ s.m), CoreArithmeticNs3798 R o m → ArtinGaloisNs1484 D s E₀ → IsMatrixLinearExistsPred478 μ o m ψ → (∃ x, a.ArtinGaloisNs846 x) → (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) →
    (∀ x, a.ArtinGaloisNs846 x → c.MatrixLinearNs2330 (o.pr x)) → Q o m R s E₀ ψ a c
def CoreArithmeticNs3954 (S : ∀ {T : CombinatoricsGraphNs618}, T.MatrixLinearNs1644 → ℕ → T.R → Prop) : Prop := IsMatrixLinearEqPred334 fun {_ _} _ m R _ _ _ _ ψ a c => ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 →
  ∃ f, ψ f = matrixMatrixDef_4 c w b w' b' ∧ ArtinGaloisNs2824 (F R) m a (S m (F R)) f
def MatrixLinearNs68 (S : ∀ {T : CombinatoricsGraphNs618}, T.MatrixLinearNs1644 → ℕ → T.R → Prop) : Prop := IsMatrixLinearEqPred334 fun {_ D} _ m R s E₀ _ μ ψ a c => ∀ l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) ν 𝒬, MvpolyPolyStruct294 R s H ν 𝒬 →
  ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), (∀ i, (w i).length ≤ 2) → ∀ Q ∈ 𝒬, ∀ e, ∃ f, ArtinGaloisNs2824 (F R) m a (S m (F R)) f ∧
    ψ f = (artin_galois_le_lem_2234 (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M) * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) Q).coeff e
def IsDetExistsPred12 : Prop := CoreArithmeticNs3954 F (fun _ _ _ => True) ∧ MatrixLinearNs68 F fun _ _ _ => True
def IsSchemesCurvesEqPred46 : Prop := CoreArithmeticNs3954 F IsMultiplicativeSpectrumPoint
def IsSchemesCurvesEqPred18 : Prop := MatrixLinearNs68 F IsMultiplicativeSpectrumPoint
def IsSumExistsPred20 : Prop := IsPolynomialRingsEqPred1400 fun {T D} o m => ∀ R s l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) ν 𝒬 E₀ R' (q : Fin 2 → AlgebraicNumbers), CoreArithmeticNs3798 R o m → MvpolyPolyStruct294 R s H ν 𝒬 → ArtinGaloisNs1484 D s E₀ →
  F R ≤ R' → (∀ i, PolynomialRingsNs410 R' (q i)) → (∀ z, PolynomialRingsNs410 (F R) z → MatrixLinearNs2678 R' q z) → ∃ (r : ℕ) (a : Fin r → CoreArithmeticNs228 o m H 𝒬 E₀), (∀ x, D.CombinatoricsGraphNs366 (o.pr x) → WittSubspaceNs1056 x) ∧
    (∀ i j, ArtinGaloisNs3002 (a i) (a j)) ∧ (∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, IsMultiplicativeSpectrumPoint m (F R) (b j)) ∧ m.prod_eq_lem_2 c ^ k = ∑ j, b j * (a j).u) ∧
    ∀ j, ↑(a j).cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → (a j).A, IsMvpolyPolyCoeffLePred24 (F R') ρ (a j).P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbers T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z ((a j).I 0))

section
variable (R : ℕ) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402}
def CoreArithmeticNs1386 {N : ℕ} (g : MatrixDetStruct4 C s K N) : Prop := ∃ (n : ℕ) (υ : Fin n → g.R) (ζ : 𝓞 K), CoreArithmeticNs2170 R υ ∧ CoreArithmeticNs3620 R ζ ∧ MatrixLinearNs2678 R υ (g.o ζ) ∧ (∀ l, MatrixLinearNs2678 R υ (g.f l)) ∧
  ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, MatrixLinearNs2678 R υ (g.d b (υ i))) ∧ ∀ i, MatrixLinearNs2678 R υ (g.A b i)
def IsSchemesCurvesExistsPred50 (W : ArtinGaloisNs530 D C s K) : Prop := W.k ≤ R ∧ ∃ ζ, CoreArithmeticNs3620 R ζ ∧ ∀ j, (∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) ∧
  ∃ ρ : Option (Fin (C.r 3)) → W.S j, (∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) ∧ IsIdealPrimeMvpolyExistsPred 1 R ρ (W.P j) W.𝒬
end
def IsPrimeValAbsExistsPred : Prop := IsPolynomialRingsEqPred1400 fun {T D} o m => ∀ (C : D.LinearRecurrenceNs6) ε R s l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) ν 𝒬 E₀, Is o 1 C 3 m → PolynomialRingsNs1196.PolynomialRingsChainNs4 C o m ε →
  CoreArithmeticNs3798 R o m → MvpolyPolyStruct294 R s H ν 𝒬 → ArtinGaloisNs1484 D s E₀ → PolynomialRingsNs410 R (C.ζ 3) → ∃ R' ≤ F R, ∃ N₀ ≤ F R, R ≤ R' ∧ 0 < N₀ ∧ R.factorial ∣ N₀ ∧
    ∃ (W : ArtinGaloisNs530 D C s (CardStruct150 R')) (ψ : W.F ≃+* T.F), IsSchemesCurvesExistsPred50 (F R) W ∧ CoreArithmeticNs1994 o m ε W ψ ∧
    (∀ p (v : CoreArithmeticNs3762.CoreArithmeticNs226 p), p.Prime → ¬ p ∣ N₀ → ∀ a ∈ CardStruct150 R', v.V.valuation a < 1 → a / p ∈ v.V) ∧
    ∀ G : W.SchemesCurvesNs726 H N₀ → W.SchemesCurvesNs726 H N₀, SchemesCurvesNs588 (G · |>.fin) ∧ SchemesCurvesNs588 (G · |>.gen) ∧ SchemesCurvesNs588 (G · |>.polynomial_rings_iff_lem_290) ∧ SchemesCurvesNs588 (G · |>.measurableDef_2) ∧
      SchemesCurvesNs588 (G · |>.mvpoly_poly_iff_of_prime_lem) ∧ SchemesCurvesNs588 (G · |>.fr) ∧ SchemesCurvesNs588 (G · |>.abs_ne_zero_of_mvpoly_poly_lem_22) ∧ SchemesCurvesNs588 (G · |>.hk)
def IsSchemesCurvesExistsPred48 : Prop := PolynomialRingsNs526.ArtinGaloisStruct382 fun {_ C s _} W _ _ N => ∀ R, IsSchemesCurvesExistsPred50 R W → W.IsPrimeMemPred8 N → ∃ 𝒢, W.IsArtinGaloisExistsPred202 N 𝒢 ∧ CoreArithmeticNs912 C s 𝒢 ∧ ∀ g ∈ 𝒢, CoreArithmeticNs1386 R g

end PureShimuraBounds.C
