import Proofs.Matrix.MatrixComplexNorm39
import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
import Proofs.Galois.GaloisPolyRingHom

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology Metric
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 IC mvpolyPolyCoeffDef_5)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.N (aux_sym_4578 AuxStruct101)
open scoped IntermediateField

abbrev aux_sym_3555 {n : ℕ} (l : ℕ) (A : aux_sym_5046 n ℤ) : aux_sym_5046 n (ZMod l) := A.map Int.cast
variable {D : AuxStruct54} (C : D.AuxNs171)
def aux_sym_2361 (ζ : ℂ) : Prop := IsIntegral ℤ ζ ∧ C.ζ 3 ∈ ℚ⟮ζ⟯
structure aux_sym_899 (ζ : ℂ) (m l Y : ℕ) where
  k : ℕ
  j : ℕ
  G : Subgroup (Equiv.Perm (Fin k))
  red : G →* aux_sym_5046 D.n (ZMod l)
  ι : D.aux_sym_5807 3 →* G
  b : aux_sym_3583 D.n ℝ → Fin m × Fin k → ℂ
  card : k ≤ Y ∧ Nat.card G ≤ Y
  aux_sym_5811 : ∀ a, (fun x => b x a) ∈ D.aux_sym_4913
  aux_sym_5807 : ∀ γ, red (ι γ) = aux_sym_3555 l γ.1.1
  aux_sym_8472 : ∀ γ, ∀ x ∈ D.X, ∀ a ω i,
    b (aux_sym_47 γ.1 x) (a, (ι γ).1 ω) * C.θ 3 x i ^ j = b x (a, ω) * C.θ 3 (aux_sym_47 γ.1 x) i ^ j
  aux_sym_7594 : ∀ σ x x' u, σ ζ = ζ → C.AuxNs1714 σ x x' u → ∃ g : G, red g = aux_sym_3555 l (u l) ∧ ∀ i a ω,
    σ (b x (a, ω) / C.θ 3 x i ^ j) = b x' (a, g.1 ω) / C.θ 3 x' i ^ j
  small : ∀ i, ∃ p, mvpolyPolyCoeffDef_5 p Y ∧ ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (aux_sym_1037 (aux_sym_138 (C.θ 3) i x)) (b x a / C.θ 3 x i ^ j) = 0
  sep : ∀ x ∈ D.X, ∀ ω ω', (∀ a, b x (a, ω) = b x (a, ω')) → ω = ω'
variable {C}
def aux_sym_899.U {ζ m l Y} (Λ : aux_sym_899 C ζ m l Y) (c₀ : Fin (C.r 3)) (x : aux_sym_3583 D.n ℝ) (a : Fin m × Fin Λ.k) : ℂ := Λ.b x a / C.θ 3 x c₀ ^ Λ.j
def aux_sym_899.aux_sym_8248 {ζ m l Y} (Λ : aux_sym_899 C ζ m l Y) {F : Type} (g : Λ.G) (U : Fin m × Fin Λ.k → F) (a : Fin m × Fin Λ.k) : F := U (a.1, g.1 a.2)
variable (C)
def auxDef_11379 (ζ : ℂ) (m : ℕ) : Prop := ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ l : ℕ, l.Prime ∧ Z < l ∧ l ≤ Z ^ c ∧ ¬ l ∣ N ∧ Nonempty (aux_sym_899 C ζ m l (Z ^ c))
def auxDef_1514 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ ζ m, aux_sym_2361 (S.C D) ζ ∧ auxDef_11379 (S.C D) ζ m

def complexSumDef_69 : Prop := ∀ (P ι κ : Type) [Fintype ι] [Fintype κ] (e : ι → P → ℂ) (f : κ → P → ℂ) (r : ι → ℂ) (s : κ → ℂ),
  (∀ p, (∀ i, IsAlgebraic ℚ (e i p)) ∧ (∀ i, IsAlgebraic ℚ (f i p)) ∧ (∑ i, r i * e i p) * (∑ i, s i * f i p) ≠ 0 ∧
    IsAlgebraic ℚ ((∑ i, r i * e i p) * ∑ i, s i * f i p)) →
  (∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (b i)) →
    (∀ p, (∑ i, a i * e i p) * ∑ i, b i * f i p = 0) → a = 0 ∨ b = 0) → ∀ i j, IsAlgebraic ℚ (r i * s j)
def auxDef_6686 : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (φ : κ → MvPowerSeries (Fin n) ℂ),
  (∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) → ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ,
    ((c * P.totalDegree : ℕ) : ℕ∞) < (aeval φ P).order → aeval φ P = 0
def aux_sym_255 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (a : ℂ) : aux_sym_5046 D.n ℂ := a • D.aux_sym_68 y + a⁻¹ • D.pm y + (1 - D.aux_sym_68 y - D.pm y)
def auxDef_11570 : Prop := ∀ (D : AuxStruct54) y, D.aux_sym_3590 y → ∃ (K : AuxStruct297) (s : List (ℂ ≃+* ℂ)), FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
  (∀ i j, D.aux_sym_68 y i j ∈ K ∧ D.pm y i j ∈ K) ∧ (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧
  (∀ (σ : ℂ ≃+* ℂ) a b, Commute ((aux_sym_255 D y a).map σ) (aux_sym_255 D y b)) ∧
  ∀ a ∈ K, a ≠ 0 → ∃ g, D.AuxNs199 D g ∧ aux_sym_192 D g y = y ∧ g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod
def auxDef_11668 : Prop := ∀ (D : AuxStruct54), ∀ y ∈ D.X, (∀ i j, IsAlgebraic ℚ (D.aux_sym_68 y i j)) → ∃ (N₀ : ℕ) (Δ : Finset (D.aux_sym_5807 3)), 0 < N₀ ∧
  ∀ (O : ValuationSubring ℂ) (w : aux_sym_5046 D.n ℤ), O.valuation (N₀ : ℂ) = 1 → O.valuation (w.det : ℂ) = 1 →
    (∀ a i j, O.valuation ((w * ad D.L ℤ a - ad D.L ℤ (w *ᵥ a) * w) i j : ℂ) < 1) →
    (∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) → ∀ i, O.valuation ((w *ᵥ a - a) i : ℂ) < 1) →
    (∀ δ ∈ Δ, ∀ (σ : ℂ ≃+* ℂ) i j, O.valuation (((1 - (D.aux_sym_68 (aux_sym_47 δ.1 y)).map σ) * w.map (Int.cast : ℤ → ℂ) *
      (D.aux_sym_68 (aux_sym_47 δ.1 y)).map σ : aux_sym_5046 D.n ℂ) i j) < 1) → ∀ i j, O.valuation ((w - 1) i j : ℂ) < 1
def auxDef_2713 : Prop := Lie.aux_sym_8163 → Lie.AuxNs2224 → N.aux_sym_8136 → N.auxDef_11238 → mvpolyComplexEventuallyDef_14 → auxDef_11668
def aux_decl_621 : Prop := aux_sym_298.auxDef_11976 → aux_sym_298.auxDef_229 → aux_sym_298.complexDef_385 → F.AuxNs335 → auxDef_5492 → auxDef_10148 → complexSumDef_69 → AuxNs6120
def auxDef_1043 : Prop := F.aux_sym_3085 → F.auxDef_6035 → F.AuxNs335 → aux_sym_298.auxDef_11976 → aux_sym_298.auxDef_229 → aux_sym_298.complexDef_385 → aux_sym_10665.subalgebraComplexDef_3 → aux_sym_10665.auxDef_10560 → finrankDef_51 → auxDef_5492 → AuxNs6120 → polyPrimeEvalDef_18 → auxDef_11570 → auxDef_11668 → auxDef_6686 →
  N.aux_sym_556 → N.complexDef_537 → ∀ S, auxDef_1514 S

def auxDef_6409 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, aux_sym_4240 T (x i) Y (2 ^ Y)) →
  Module.finrank (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (Set.range x)) ≤ Y → (∀ φ : aux_sym_4464 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ 𝔪 : Ideal (aux_decl_700 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : aux_decl_700 T) ∈ 𝔪
def intermediateFieldRingHomAlgHomDef_4 : Prop := ∀ (σ L F : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] [Field F] (T : σ → L)
  (E : IntermediateField (AuxNs187 T) L) (φ ψ : aux_decl_700 T →+* F), IsTranscendenceBasis ℚ T → (∀ a : aux_decl_700 T, (a : L) ∈ E → φ a = ψ a) →
    ∃ ρ : L ≃ₐ[AuxNs187 T] L, (∀ a ∈ E, ρ a = a) ∧ ∀ a ∈ aux_decl_700 T, val φ (ρ a) = val ψ a
def AuxNs4222 {σ L : Type} [Field L] [CharZero L] (T : σ → L) (V : ValuationSubring L) (a : L) : Prop :=
  ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → a ∈ O ∧ ∀ g : L ≃ₐ[AuxNs187 T] L, AuxStruct101 (aux_sym_1037 T) O g → g a = a
def mvpolyPolyAlgHomDef_34 : Prop := aux_sym_6671.N.AuxNs366 fun σ L _ _ _ T => ∀ (V : ValuationSubring L) (g : L ≃ₐ[AuxNs187 T] L) η (Q : Polynomial (MvPolynomial σ ℤ))
  (ν : σ →₀ ℕ), (∀ i, T i ∈ V) → AuxStruct101 (aux_sym_1037 T) V g → AuxNs4222 T V η → Q.eval₂ (aux_sym_1037 T) (g η - η) = 0 → ν.degree = (Q.coeff 0).totalDegree →
    V.valuation (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : L) < 1
def auxDef_10665 : Prop := aux_sym_6671.N.AuxNs366 fun _ L _ _ _ T => ∀ i₀ (V : ValuationSubring L) (φ : L) (A : ℕ), (∀ i, T i ∈ V) → φ ≠ 0 →
  V.valuation (A.factorial : L) = 1 → AuxNs4222 T V φ → (∀ O, aux_sym_4578 (aux_sym_1037 T) V O → T i₀ ^ A / φ ∈ O) →
    ∃ a ≤ A, ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → O.valuation φ = O.valuation (T i₀) ^ a
def AuxNs1472 {n : ℕ} {K : Type} [Field K] [CharZero K] (Ψ : Finset K) (N e : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ Ψ) ∧ (∀ ψ ∈ Ψ, N * ψ ∈ aux_decl_700 t) ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (j : K →+* L),
    (∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → (∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ) ∧ ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∨
      ∃ ψ ∈ Ψ, ∃ ψ' ∈ Ψ, ∃ b ∈ aux_decl_700 t, (ι (j ψ) - j ψ) * j b = N * j ψ')) ∧
    ∀ (σ : Type) [Fintype σ] (T : σ → L) (i₀ : σ) (f : Fin n ↪ σ) (W : ValuationSubring ℂ) (q : aux_decl_700 T →+* ℂ)
      (V : ValuationSubring L) (A E : ℕ), IsTranscendenceBasis ℚ T → 0 < E →
      (∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i)) → 
      (∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) →
      val q (T i₀) ≠ 0 → W.valuation (val q (T i₀)) < 1 → W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1 →
      (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) →
      ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → ∀ ψ ∈ Ψ, O.valuation (j ψ) = O.valuation (T i₀) ^ (e * E * a ψ)
def finsetDef_258 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K),
  AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ aux_decl_700 x) → ∃ (Ψ : Finset K) (N e : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ aux_decl_700 x) ∧ ∀ a, ∃ t : Fin n → K, AuxNs1472 Ψ N e a t
def auxDef_8786 : Prop := N.auxDef_9151 → auxDef_10665 → aux_sym_9078.aux_sym_3096.mvpolyPolyCoeffDef_3 → finsetDef_258
def auxDef_3080 : Prop := ∀ (k : AuxStruct297) [NumberField k] (O : ValuationSubring ℂ) (z π t : ℂ) (l E j : ℕ), l.Prime → 0 < E → z ∈ k → π ∈ k →
  π ≠ 0 → O.valuation π < 1 → (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ j →
  ¬ l ∣ j → O.valuation (E : ℂ) = 1 → t ^ E = z → ∃ σ, aux_sym_9078.aux_sym_6091.AuxNs3849 O σ ∧ (∀ x ∈ k, σ x = x) ∧
    ∀ (ε : ℂ) (i : ℕ), ε ^ E = 1 → ε ^ l ^ i = 1 → ∃ r : ℕ, ε = (σ t / t) ^ r
def auxDef_4192 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (h : Ideal R → R), (∀ P : Ideal R, P.IsPrime → h P ∉ P) →
  ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ ∀ Q : Ideal R, Q.IsPrime → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q
def auxDef_8836 (P : ∀ (D : AuxStruct54) (_ : D.AuxNs171), ℂ → Prop) : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) ζ, aux_sym_2361 C ζ → P D C ζ
def aux_sym_10349 {F : Type} [CommRing F] (u : Fin (C.r 3) → F) : Prop := ∃ T ∈ C.𝒯 3, ∏ c ∈ T, u c ≠ 0
def mvpolyFinsetOptionDef_7 : Prop := auxDef_8836 fun D C ζ => ∀ c₀, ∃ 𝓔 : Finset (MvPolynomial (Option (Fin (C.r 3))) ℤ), ∀ u, aux_sym_10349 C u →
  ((∀ f ∈ 𝓔, aeval (fun o : Option _ => o.elim ζ u) f = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ aux_sym_138 (C.θ 3) c₀ x = u)
def mvpolyOptionAevalDef_5 : Prop := auxDef_8836 fun D C ζ => ∀ m l Y (Λ : aux_sym_899 C ζ m l Y) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, ∀ U', C.θ 3 x c₀ ≠ 0 → C.θ 3 x' c₀ ≠ 0 →
  (∀ f : MvPolynomial (Option (Fin (C.r 3)) ⊕ Fin m × Fin Λ.k) ℤ,
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (aux_sym_138 (C.θ 3) c₀ x)) (Λ.U c₀ x)) f = 0 →
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (aux_sym_138 (C.θ 3) c₀ x')) U') f = 0) → ∃ g, U' = Λ.aux_sym_8248 g (Λ.U c₀ x')
def auxDef_595 : Prop := auxDef_8836 fun D C ζ => ∀ m, ∃ c : ℕ, ∀ l Y (Λ : aux_sym_899 C ζ m l Y), 2 ≤ Y → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ x ∈ D.X, ∀ c₀ (O : ValuationSubring ℂ), C.θ 3 x c₀ ≠ 0 → O.valuation (N : ℂ) = 1 → (∀ c, aux_sym_138 (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def auxDef_2678 : Prop := mvpolyFinsetOptionDef_7 → mvpolyOptionAevalDef_5 → auxDef_6409 → auxDef_595
end aux_sym_6671.H
