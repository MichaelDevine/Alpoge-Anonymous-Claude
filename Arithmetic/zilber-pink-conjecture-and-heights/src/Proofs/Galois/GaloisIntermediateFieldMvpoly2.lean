import Proofs.Norm.ComplexNorm2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.MvPolynomial.MvpolyMatrixTrace17
import Proofs.Derivation.DerivationMvpolyPolyDefs4
import Proofs.IntermediateField.IntermediateFieldFinrankRingHom6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.H AuxNs4961
open aux_sym_6671.aux_sym_7103 hiding aux_sym_1701
open aux_sym_4729.H (Le)
open aux_sym_4729.aux_sym_6445 (aux_sym_1951 aux_sym_1633 aux_sym_3715)
open aux_sym_9078.aux_sym_3096 (mvpolyPolyCoeffDef_5 aux_sym_1037)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006)
open scoped IntermediateField
abbrev aux_sym_6650 := aux_sym_6671.N.AuxNs2693.aux_sym_2788
def aux_sym_9700 (R : ℕ) : AuxStruct297 := .adjoin ℚ {z | aux_sym_1701 R z}
def aux_sym_3214 (K : AuxStruct297) (R : ℕ) : Prop := FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ R ∧
  ∃ d ≤ R, 0 < d ∧ ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | aux_sym_6650 K d ω}

def aux_sym_2803 : Prop := ∀ R, aux_sym_6058 R → aux_sym_3214 (aux_sym_9700 R) (A 9 R) ∧ IsGalois ℚ (aux_sym_9700 R) ∧ (∀ z, aux_sym_1701 R z → aux_sym_6650 (aux_sym_9700 R) (R + 1).factorial z) ∧
  ∃ θ, aux_sym_1701 (A 1 R) θ ∧ IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = aux_sym_9700 R
def auxDef_9964 : Prop := ∀ R (f : Polynomial ℤ), aux_sym_6058 R → f.natDegree ≤ R → (∀ i, |f.coeff i| ≤ R) → f.Monic → 0 < f.natDegree →
  Le R 30 (aux_sym_2926 fun h : polyPrimeEvalDef_18 ∧ f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom ℚ)).Separable => h.1 f h.2.1 h.2.2.1 h.2.2.2)
def mvpolyDetComplexDef_5 : Prop := auxDef_6063 fun Ω _ _ N aux_sym_6930 => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → Ω) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ) (K : AuxStruct297) (R d : ℕ), aux_sym_6058 R → aux_sym_3214 K R → Fintype.card ι + n + N ≤ R →
  0 < d → d ≤ R → (P.totalDegree ≤ R ∧ ∀ t r, (Q t r).totalDegree ≤ R) → (∀ ν, aux_sym_6650 K d (P.coeff ν) ∧ ∀ t r, aux_sym_6650 K d ((Q t r).coeff ν)) →
  aux_sym_6650 K d l → (∀ a, aux_sym_6650 K d (Λ a) ∧ ∀ r, aux_sym_6650 K d (aux_sym_6930.aux_sym_3864 [a] (G (b r)))) → (∀ t, aux_sym_6650 K d (aux_sym_6930.ev (G t))) → aux_sym_6930.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * aux_sym_6930.d a (G t) = ∑ r, aeval G (Q t r) * aux_sym_6930.d a (G (b r))) →
  (∀ w r, aux_sym_6930.aux_sym_3864 w (G (b' r)) = l * (w.map Λ).prod * aux_sym_6930.aux_sym_3864 w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : aux_sym_5046 n ℂ) - of fun r s => aux_sym_6930.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  Le R 40 fun c => ∀ M, aux_sym_6671.N.aux_sym_1601 K (aux_sym_6930.aux_sym_5969 G M) (2 ^ (M + 2) ^ c)
def mvpolyDetComplexDef_4 : Prop := auxDef_6063 fun Ω _ _ N aux_sym_6930 => IsDomain Ω → aux_sym_6930.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → Ω) (I : Fin (N + 1) → κ) R, aux_sym_6058 R →
  Fintype.card κ + N ≤ R → aux_sym_6930.ev (aux_sym_6930.aux_sym_9735 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ e ≤ R, ∃ P : MvPolynomial (Option (Fin (N + 1))) ℂ, P ≠ 0 ∧
    P.IsHomogeneous e ∧ aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  Le R 30 fun c => ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → aux_sym_6930.Flat (c * e) (aeval φ P) → aeval φ P = 0
def aux_sym_5562 : Prop := ∀ R K r, aux_sym_6058 R → aux_sym_3214 K R → r ≤ R → Le R 30 (aux_sym_2926 fun h : aux_sym_6671.aux_sym_7103.aux_sym_5562 ∧ FiniteDimensional ℚ K => h.1 K r h.2)
def auxDef_2568 : Prop := ∀ R K N k, aux_sym_6058 R → N + k ≤ R → Le R 30 (aux_sym_2926 fun h : aux_sym_6671.aux_sym_7103.auxDef_2568 => h K N k)

def auxDef_12607 : Prop := ∀ (R N : ℕ) (J W : aux_sym_5046 (N + 1) ℂ) (T : aux_sym_5046 N ℂ), aux_sym_6058 R → N < R → (∀ i j, aux_sym_1701 R (J i j)) → (∀ i, aux_sym_1701 R (W i 0)) → W.det ≠ 0 →
  J * W = W * aux_sym_7739 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : aux_sym_5046 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, aux_sym_1701 (A 30 R) (Λ a)) ∧ ∀ i j, aux_sym_1701 (A 30 R) ((W * aux_sym_7739 1 0 P) i j)
def aux_sym_10149 {κ : Type} (Z : (κ → ℂ) → Prop) : Prop := ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p)
def auxDef_3761 : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (Z : (κ → ℂ) → Prop) (u : τ → κ) R, aux_sym_6058 R → Fintype.card κ + Fintype.card τ ≤ R →
  aux_sym_7604 R Z → aux_sym_10149 Z → (∃ P ≠ 0, ∀ p, Z p → eval (p ∘ u) P = 0) → Le R 20 fun e => ∃ P ≠ 0, P.IsHomogeneous e ∧ ∀ p, Z p → eval (p ∘ u) P = 0
def complexCardDef_10 : Prop := ∀ (σ : Type) [Fintype σ] (𝓕 : Set ((σ → ℂ) → ℂ)) (g : (σ → ℂ) → ℂ) R, aux_sym_6058 R → Fintype.card σ ≤ R →
  (∀ f ∈ insert g 𝓕, aux_sym_7951 ℂ R f) → (∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) →
  ∀ O : ValuationSubring ℂ, O.valuation ((A 9 R).factorial : ℂ) = 1 → ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) →
    O.valuation (g x) < 1
def aux_sym_9059 {Ω ι : Type} [CommRing Ω] [Algebra ℂ Ω] {N : ℕ} (aux_sym_6930 : aux_sym_6671.aux_sym_7103.aux_sym_6662 Ω N) (G : ι → Ω) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := aux_sym_6930.ev (aeval G P) = 1 ∧ ∀ t, aeval G P * G t = ∑ r, aeval G (Q t r) * G (b r) ∧
  ∀ a, aeval G P * aux_sym_6930.d a (G t) = ∑ r, aeval G (Q t r) * aux_sym_6930.d a (G (b r))
def mvpolyDetComplexDef_7 : Prop := auxDef_6063 fun Ω _ _ N aux_sym_6930 => IsDomain Ω → ∀ (ι : Type) [Fintype ι] (G : ι → Ω) (b : Fin (N + 1) → ι) (Z : (ι → ℂ) → Prop) R j P Q,
  aux_sym_6058 R → Fintype.card ι + N + j < R → aux_sym_7604 R Z → aux_sym_10149 Z →
  (∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) → (aux_sym_6930.aux_sym_9735 (G ∘ b)).det ≠ 0 →
  (∀ t, ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) →
  (∀ t, aux_sym_1701 R (aux_sym_6930.ev (G t))) → (P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j) → aux_sym_9059 aux_sym_6930 G b P Q →
  ∃ P' Q', (AuxNs30 (A 40 R) P' ∧ ∀ t r, AuxNs30 (A 40 R) (Q' t r)) ∧ aux_sym_9059 aux_sym_6930 G b P' Q'

def aux_sym_235 {n : ℕ} (K : AuxStruct297) (q : ℕ) (α g : aux_sym_5046 n ℚ) : Prop := ∀ v (μ : ℂ), aux_decl_38 α *ᵥ v = μ • v → ∃ l, aux_sym_6650 K q l ∧ aux_decl_38 g *ᵥ v = l • v
def auxDef_901 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) := aux_sym_2926 fun h : complexISupDef ∧ D.aux_sym_3590 y => h.1 D y h.2
def ringHomPrimeComplexDef_2 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (K : AuxStruct297) (α : aux_sym_5046 D.n ℚ) (N₀ c : ℕ) : Prop := ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, aux_sym_4596 D q g ∧ (aux_sym_192 D g y = y ∧ aux_sym_235 K q α g) ∧ ∀ i j,
      O.valuation ((aux_decl_38 g * (D.aux_sym_68 y).map σ : aux_sym_5046 D.n ℂ) i j) < 1 ∧ ((1 - (D.aux_sym_68 y).map σ) * aux_decl_38 g⁻¹ : aux_sym_5046 D.n ℂ) i j ∈ O
def auxDef_768 : Prop := ∀ D R y N₀, aux_sym_2788 D R → aux_sym_1951 D R y → 0 < N₀ → N₀ ≤ R → ∃ α, (Le R 80 fun q => 0 < q ∧ aux_sym_4596 D q α) ∧ AuxNs4330 (A 80 R) α ∧
  auxDef_901 D y α ∧ Le R 80 (ringHomPrimeComplexDef_2 D y (aux_sym_9700 R) α N₀)
def auxDef_11668 : Prop := ∀ D R, ∀ y ∈ D.X, aux_sym_2788 D R → subgroupDef_26 D 3 R → auxDef_6426 ℝ R y → Le R 60 fun N₀ => ∃ Δ,
  aux_sym_3268 (fun h : aux_sym_6671.H.auxDef_11668 ∧ y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (D.aux_sym_68 y i j) => h.1 D y h.2.1 h.2.2) N₀ Δ

def aux_sym_8608 {κ : Type} (D : AuxStruct54) (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (p : κ → ℂ) : Prop := ∃ x ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ p = s • θ x
section
variable {D : AuxStruct54} (C : D.AuxNs171) (c : AuxStruct68 D) (k R : ℕ)
def aux_sym_4462 (z : ℂ) : Prop := z ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous ((c.N + 1) * k + 1) ∧
  (∀ ν, aux_sym_1701 R (Q.coeff ν)) ∧ ∀ x ∈ D.X, z * aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ I) x ^ k = eval (C.θ 3 x) Q
def aux_sym_2618 (y : aux_sym_3583 D.n ℝ) (α : aux_sym_5046 D.n ℚ) : Prop := ∃ M k', 0 < M ∧ 3 ∣ M ∧ AuxStruct23.aux_sym_7418 D M (C.θ M) k' ∧ k' + C.r M ≤ R ∧
  (∀ i, D.AuxStruct153 M k (aux_sym_273 α k (aux_sym_5344 C i))) ∧ aux_sym_7604 R (aux_sym_8608 D (C.θ M)) ∧ aux_sym_1633 R (C.θ M y) ∧ aux_sym_1633 R (C.θ 3 y) ∧ ∀ i,
    aux_sym_3715 D (aux_sym_1701 R) k (C.θ M) (fun x j => aux_sym_5344 C i x ^ (k' - 1) * aux_sym_5344 C j x) ∧
    aux_sym_3715 D (aux_sym_1701 R) k (C.θ M) fun x j => aux_sym_5344 C i x ^ (k' - 1) * aux_sym_273 α k (aux_sym_5344 C j) x
structure aux_sym_1383 (ζ z : ℂ) (y : aux_sym_3583 D.n ℝ) (α : aux_sym_5046 D.n ℚ) : Prop where
  sd : aux_sym_2788 D R ∧ aux_sym_1951 D R y ∧ AuxNs4330 R α ∧ c.N + k + C.r 3 ≤ R
  aux_sym_10449 : aux_sym_5668 C c k ζ z ∧ aux_sym_4462 C c k R z
  aux_sym_10648 : auxDef_901 D y α
  aux_sym_10818 : aux_sym_2618 C k R y α
end
def auxDef_8201 : Prop := auxDef_8617 fun _ C c k => ∀ R z ζ, aux_sym_4462 C c k R z → aux_sym_2361 C ζ → aux_sym_9700 R ≤ ℚ⟮ζ⟯ → aux_sym_5668 C c k ζ z
def aux_sym_3950 : Prop := auxDef_8617 fun D C c k => ∀ R ζ z y α, aux_sym_1383 C c k R ζ z y α → ∃ (Ω : Type) (_ : CommRing Ω) (_ : Algebra ℂ Ω) (aux_sym_6930 : aux_sym_6671.aux_sym_7103.aux_sym_6662 Ω c.N)
  (τ : aux_sym_10006 D →ₐ[ℂ] Ω) (e : Ω) (K : AuxStruct297) (c₀ : ℕ) (t : Fin (C.r 3) → aux_sym_10006 D), IsDomain Ω ∧ aux_sym_6930.Loc ∧ e ≠ 0 ∧ (aux_sym_3214 K (A 250 R) ∧ c₀ ≤ A 250 R) ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = aux_sym_5344 C i) ∧ (∃ I, aux_sym_6930.ev (aux_sym_6930.aux_sym_9735 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → aux_sym_6671.N.aux_sym_1601 K (aux_sym_6930.aux_sym_5969 (fun i => e * τ (t i)) M ∪ aux_sym_6930.aux_sym_5969 (fun f : {f : aux_sym_10006 D // ∃ g a, aux_sym_8996 D q g ∧ (aux_sym_192 D g y = y ∧
    aux_sym_235 (aux_sym_9700 R) q α g) ∧ f.1 = z • aux_sym_1749 C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def auxDef_13383 : Prop := auxDef_8617 fun D C c k => ∀ R ζ z y α, aux_sym_1383 C c k R ζ z y α → aux_sym_7604 R (aux_sym_8608 D (C.θ 3)) → Le R 320 fun c₀ => ∀ q, 0 < q →
  ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧ mvpolyPolyCoeffDef_5 p ((q + 2) ^ c₀) ∧ aux_sym_6071 ((c.N + 1) * k + 1) p ∧ ∀ g, aux_sym_4596 D q g →
    (aux_sym_192 D g y = y ∧ aux_sym_235 (aux_sym_9700 R) q α g) → ∀ a, ∀ x ∈ D.X, p.eval₂ (aux_sym_1037 (C.θ 3 x)) (n * (z * aux_sym_1749 C c k g a x)) = 0
variable (F : ℕ → ℕ)
def auxDef_1764 {D : AuxStruct54} (C : D.AuxNs171) (R : ℕ) : Prop := aux_sym_2788 D R ∧ subgroupDef_26 D 3 R ∧ aux_sym_1701 R (C.ζ 3) ∧ aux_sym_7604 R (aux_sym_8608 D (C.θ 3)) ∧ ∃ c k z y,
  AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k ∧ c.N + k + C.r 3 ≤ R ∧ aux_sym_4462 C c k R z ∧ aux_sym_1951 D R y ∧
    ∀ B ≥ R, ∀ q ≤ B, ∀ α, 0 < q → aux_sym_4596 D q α → AuxNs4330 B α → aux_sym_2618 C k (F B) y α
def aux_sym_5618 : Prop := ∀ F, AuxStruct114 F → ∀ (D : AuxStruct54) (C : D.AuxNs171) R, auxDef_1764 F C R → aux_sym_4729.H.auxDef_11379 (aux_sym_8270 F R) C
def auxDef_8308 : Prop := ∀ F, AuxStruct114 F → ∀ S, AuxNs3439 F S → aux_sym_3388.aux_sym_3590 F → AuxNs3530.auxDef_8850 F → AuxNs3530.auxDef_663 F S → AuxNs3530.auxDef_1840 F S → aux_sym_6445.complexDef_52 (aux_sym_8270 F) →
  ∀ D R, aux_sym_2788 D R → auxDef_1764 (aux_sym_8270^[3] F) (S.C D) (aux_sym_8270^[3] F R)
def AuxNs6120 : Prop := ∀ F (D : AuxStruct54) (C : D.AuxNs171) R k, auxDef_1764 F C R → (∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) →
  ∃ ζ, aux_sym_1701 (A 1 R) ζ ∧ aux_sym_2926 (fun h : aux_sym_6671.H.AuxNs6120 ∧ ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i => h.1 D C k h.2) ζ
end aux_sym_4729.aux_sym_7103
