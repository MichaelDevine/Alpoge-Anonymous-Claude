import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
set_option autoImplicit false

namespace MatrixLinearNs2554.P
end MatrixLinearNs2554.P
namespace CoreArithmeticNs1970.P
open MatrixLinearNs2554 MatrixLinearNs2554.P
variable [MatrixLinearNs16]
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs Matrix MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm
open Fintype (card)
noncomputable section
def abelianHeightsDef_16 {A : Type} [CommRing A] {M e : ℕ} (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) : A :=
  ∑ μ, c μ * if ∑ l, (μ l : ℕ) = e then ∏ l, x l ^ (μ l : ℕ) else 0
variable {M κ δ k j G : ℕ} {U : ℝ} {D : PolynomialRingsNs2078 M κ δ} (R : MvpolyPolyIdealStruct146 D k j G U)
def matrix_linear_le_lem_32 {A : Type} [CommRing A] {m : ℕ} (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o : Option (Fin R.s) × (Fin m → Fin (M + 1))) : A :=
  o.1.elim 1 (v ∘ .inl) ^ ((R.s + 1) * δ ^ ν) * ∏ i, (fun x l => abelianHeightsDef_16 (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) (o.2 i) ^ w
def primeDef_258 (m : ℕ) : Fin R.q ⊕ Fin m × Fin κ → Fin R.s ⊕ Fin m × Fin (M + 1) := Sum.map R.S fun p => (p.1, R.e p.2.succ)
structure CoreArithmeticNs3620 (m g₁ g : ℕ) where
  L : Type
  [polynomialRingsDef_528 : Field L]
  [cl : IsAlgClosed L]
  [matrix_linear_eventually_lem_106 : CharZero L]
  v : Fin R.s ⊕ Fin m × Fin (M + 1) → L
  n : ℕ
  CoreArithmeticNs1746 : Fin (n + 1) → Derivation ℚ L L
  S : Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ
  mvpolyPolySuppDef_10 : SchemesCurvesNs954 ℚ CoreArithmeticNs1746 (v ∘ primeDef_258 R m ∘ S)
  lin_indep_exists_lem : B.ConvexMeasureNs1988 g (v ∘ primeDef_258 R m ∘ S) v
  spec : ∀ z : Fin m → MatrixLinearStruct196 M, (∀ i, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (z i) ∧ z i (R.e 0) = 1 ∧ eval (z i) R.Δ ≠ 0) →
    Specialises v (Sum.elim (fun i => (R.b i : ArtinGaloisStruct462)) z.uncurry)
  E : ℕ
  (r w : Fin 2 → ℕ)
  le : E + r 0 + r 1 ≤ g₁
  pos : 0 < r 0
  polynomial_rings_le_lem_1686 : ∀ a, w a ≤ (M + 1) * (R.t + δ + 3)
  c : ∀ a, Fin (r a) → (Fin (M + 1) → Fin (E + 1 + a + 1)) → MvPolynomial (Fin R.s) ℚ
  P : ∀ a, Fin (r a) → Fin m → L
  hP : ∀ a l i, P a l i = abelianHeightsDef_16 (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l))
  i₀ : Fin m
  IsCoreArithmeticExistsPred526 : Fin (r 1) → Fin (M + 1) × Fin (r 0)
  prop_fld_1984 : ∀ l, P 1 l i₀ = v (.inr (i₀, (IsCoreArithmeticExistsPred526 l).1)) * P 0 (IsCoreArithmeticExistsPred526 l).2 i₀
  d : Fin (M + 1) × Fin (r 0) → Option (Fin (r 1)) → MvPolynomial (Fin R.s) ℚ
  hd : ∀ u, aeval (v ∘ .inl) (d u none) ≠ 0 ∧ aeval (v ∘ .inl) (d u none) * (v (.inr (i₀, u.1)) * P 0 u.2 i₀) =
    ∑ l, aeval (v ∘ .inl) (d u (some l)) * P 1 l i₀
  em : ∀ a, Fin (r a) → Fin m
  ind : ∀ a, (of fun i l => P a l (em a i)).det ≠ 0
  C : ∀ a, (Fin m → Fin (r a)) → (Fin m → Fin (r a)) → MvPolynomial (Fin R.s) ℚ
  det : ∀ a, (of fun J J' => aeval (v ∘ .inl) (C a J J')).det ≠ 0
  p : Option (Σ a, Fin m → Fin (r a)) → MvPolynomial (Fin R.s ⊕ Fin m × Fin (M + 1)) ℚ
  ne : ∀ o, aeval v (p o) ≠ 0
  prop : ∀ a J J', aeval v (p (some ⟨a, J⟩)) * ∑ T, aeval (v ∘ .inl) (C a J' T) * ∏ i, P a (T i) i =
    aeval v (p (some ⟨a, J'⟩)) * ∑ T, aeval (v ∘ .inl) (C a J T) * ∏ i, P a (T i) i
  deg : (∀ a l μ, (c a l μ).totalDegree ≤ g) ∧ (∀ u o, (d u o).totalDegree ≤ g) ∧ (∀ a J J', (C a J J').totalDegree ≤ g) ∧
    ∀ o, (p o).totalDegree ≤ g
  reg : ∀ a J, MatrixLinearNs2330 CoreArithmeticNs1746 (aeval v (p (some ⟨a, J⟩)) / aeval v (p none)) (δ ^ m) (valDef_34 · (matrix_linear_le_lem_32 R (w a) m v))
attribute [instance] CoreArithmeticNs3620.polynomialRingsDef_528 CoreArithmeticNs3620.cl CoreArithmeticNs3620.matrix_linear_eventually_lem_106
def tac_step_4 (e l : ℕ) (x : Fin l → MatrixLinearStruct196 M) : Prop := ∃ (c : Fin l → ArtinGaloisStruct462) (z : Fin l → Fin (M + 1) → PolynomialRingsStruct12), (∀ i, c i ≠ 0 ∧
  (x i = c i • fun l => (z i l : ArtinGaloisStruct462)) ∧ (fun l => (z i l : ArtinGaloisStruct462)) ∈ D.P e ∧ z i (R.e 0) = 1 ∧ eval (fun l => (z i l : ArtinGaloisStruct462)) R.Δ ≠ 0) ∧
    ¬ Exceptional e (Sum.elim R.b z.uncurry ∘ primeDef_258 R l)
def IsArtinGaloisLePred52 (P : ∀ {M κ δ k j G : ℕ} {U : ℝ} {D : PolynomialRingsNs2078 M κ δ}, MvpolyPolyIdealStruct146 D k j G U → Prop) : Prop :=
  ∀ M κ δ k j G U (D : PolynomialRingsNs2078 M κ δ) (R : MvpolyPolyIdealStruct146 D k j G U), M + δ ≤ k → k ≤ j → P R
def IsMvpolyPolyMatrixExistsPred106 (g : ℕ) : Prop := ∃ (A : MatrixLinearNs42 R.I) (w : Fin 2 → ℕ), A.e + A.r 0 + A.r 1 ≤ g ∧ (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧
  (∀ a l α, ∃ p : MvPolynomial (Fin R.s) ℚ, p.totalDegree ≤ g ∧ (A.P a l).coeff α = aeval R.β p) ∧ (∀ l, ∃ i l', A.P 1 l = X i * A.P 0 l') ∧
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) R.Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L]
    [CharZero L] n CoreArithmeticNs1746 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), SchemesCurvesNs954 ℚ CoreArithmeticNs1746 y → CoreArithmeticNs146 R.I κ x →
    (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      MatrixLinearNs2330 CoreArithmeticNs1746 (η * (C.map (algebraMap R.Ω L) *ᵥ sum_iff_lem_44 (A.P a) x) J) (δ ^ ν) (valDef_34 · (matrix_linear_le_lem_32 R (w a) ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
def IsArtinGaloisEqPred1066 : Prop := IsArtinGaloisLePred52 fun {_ _ _ _ j _ _ _} R => IsMvpolyPolyMatrixExistsPred106 R (T 50 j)
def PolynomialRingsNs1888 : Prop := IsArtinGaloisLePred52 fun {_ _ _ _ j _ _ _} R => ∀ m, T 50 j ≤ m → IsMvpolyPolyMatrixExistsPred106 R (T 50 j) → Nonempty (CoreArithmeticNs3620 R m (T 50 j) (T (9 * m + 120) m))
def CoreArithmeticNs2920 : Prop := IsArtinGaloisLePred52 fun {M _ _ k _ G _ D} R => ∀ e ≤ G, tac_step_4 R e 0 Fin.elim0 ∧ ∀ l x, tac_step_4 R e l x →
  ∃ H, D.MatrixLinearNs2764 (T 14 (e + k + (l + 1) * M)) H ∧ ∀ z ∈ D.P e, eval z H ≠ 0 → tac_step_4 R e (l + 1) (Fin.snoc x z)
def IsMvpolyPolySumEqPred2 : Prop := ∀ (L κ B₀ A₁ A₂ ι 𝒜 τ : Type) (ρ : 𝒜 → Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype B₀] [Fintype A₁]
  [Fintype A₂] [Finite ι] [Fintype 𝒜] [Fintype τ] [∀ a, Fintype (ρ a)] (n g e : ℕ) D (w : B₀ ⊕ κ → L) (S : Fin (n + 1) → B₀ ⊕ κ)
  (π₁ : A₁ → MvPolynomial B₀ ℚ) (π₂ : A₂ → MvPolynomial (B₀ ⊕ κ) ℚ) (F : Option ι → MvPolynomial ((B₀ ⊕ κ) ⊕ A₁ ⊕ A₂) ℤ)
  (p : ∀ a, ρ a → A₂) (q : A₂) (s : 𝒜 → τ → MvPolynomial (B₀ ⊕ κ) ℤ) (b : B₀ → PolynomialRingsStruct12), Module.finrank ℚ PolynomialRingsStruct12 + ArtinGaloisNs2890.discrLogAbsDef_2 PolynomialRingsStruct12 ≤ MatrixLinearNs16.ω → SchemesCurvesNs954 ℚ D (w ∘ S) → B.ConvexMeasureNs1988 g (w ∘ S) w →
  card A₁ + card A₂ + e + ∑ a, (card (ρ a) + card τ) ≤ g → 0 < e → (∀ a, (π₁ a).totalDegree ≤ g) → (∀ a, (π₂ a).totalDegree ≤ g) →
  (∀ a, Bounded2 g (F a)) → (∀ a i, Bounded2 g (s a i)) →
  (∀ a, aeval (Sum.elim w (Sum.elim (fun a => aeval (w ∘ .inl) (π₁ a)) fun a => aeval w (π₂ a))) (F a) = 0 ↔ a ≠ none) → aeval w (π₂ q) ≠ 0 →
  (∀ a i, MatrixLinearNs2330 D (aeval w (π₂ (p a i)) / aeval w (π₂ q)) e (valDef_34 · fun k => aeval w (s a k))) →
  ∃ (c : A₁ → ArtinGaloisStruct462) (φ : (κ → PolynomialRingsStruct12) → A₂ → ArtinGaloisStruct462), ∀ (x : κ → PolynomialRingsStruct12) (u : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → ArtinGaloisStruct462),
    u = Sum.elim (fun l => ((Sum.elim b x l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) (Sum.elim c (φ x)) → Specialises w (u ∘ .inl) → (∀ a, aeval u (F (some a)) = 0) ∧
      ∀ H : ℝ, 1 ≤ H → ¬ Exceptional (W (T 9 g)) (Sum.elim b x ∘ S) → (∀ l, affineHeight ![1, u (.inl l)] ≤ H) → aeval u (F none) ≠ 0 ∧ ∀ a,
        (∀ O : ValuationSubring PolynomialRingsStruct12, (∀ l, b l ∈ O) → ∃ ξ : MvPolynomial (B₀ ⊕ κ) ℤ,
          valDef_34 O (fun k => aeval (Sum.elim b x) (s a k)) = O.valuation (aeval (Sum.elim b x) ξ) ^ e) →
        e * affineHeight (φ x ∘ p a) ≤ affineHeight (fun k => aeval (u ∘ .inl) (s a k)) + e * ((card B₀ + 1) * H + (W (T 9 g) : ℕ) * MatrixLinearNs16.ω)
def matrix_linear_le_lem_1954 : Prop := IsArtinGaloisEqPred1066 → PolynomialRingsNs1888 → CoreArithmeticNs2920 → IsMvpolyPolySumEqPred2 → MatrixLinearNs1854

end
end CoreArithmeticNs1970.P
