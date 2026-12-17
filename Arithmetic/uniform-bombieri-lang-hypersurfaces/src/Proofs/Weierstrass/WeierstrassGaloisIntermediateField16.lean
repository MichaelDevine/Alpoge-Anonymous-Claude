module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

section NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev auxDef_4766 (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def aux_sym_5431 (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    auxDef_4766 W →+ auxDef_4766 W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def weierstrassZmodDef_3 (W : WeierstrassCurve F) (p : ℕ) (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def weierstrassMatrixZmodDef_4 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, weierstrassZmodDef_3 W p e ∧ ∀ g : SL(2, ZMod p), ∃ σ, ∀ v,
    aux_sym_5431 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

noncomputable def finrankIdealLogDef_4 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def weierstrassFinrankIdealDef (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : aux_sym_164 v W = 2), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

def weierstrassNumberFieldPrimeDef_12 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p → finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + C

def weierstrassNumberFieldFinrankDef_13 : Prop :=
  ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p →
      ht (aux_sym_4971 W) ≤ 85 * weierstrassFinrankIdealDef W + A * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldPrimeDef_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = aux_sym_4971 W ∧ (∀ v ∉ S, aux_sym_164 v W ≤ 1) ∧
      p.Prime ∧ 13 ≤ p ∧ ¬ weierstrassMatrixZmodDef_4 W p}.Finite

def auxDef_13545 : Prop := auxDef_122 → weierstrassNumberFieldFinrankDef_13 ∧ weierstrassNumberFieldPrimeDef_7

noncomputable def weierstrassFinsetProdDef {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W ((k • T).xRep 0)) ^ 2 / W.Δ ^ (p - 1)

def weierstrassDef_73 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P, P ≠ 0 →
      (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r

noncomputable def aux_sym_9238 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ := max (min (v (P.xRep 0)) 1) √(v W.b₈)

def weierstrassDef_52 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.b₂ = 1 ∧ v W.b₄ ≤ v W.b₈ ∧ v W.b₆ ≤ v W.b₈ ∧ v W.b₈ < 1 ∧ W.b₈ ≠ 0

def weierstrassMultisetDef_2 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    weierstrassDef_52 v W → ∀ (P Q : W.toAffine.Point) (s t : ℝ), s = aux_sym_9238 v W P →
      t = aux_sym_9238 v W Q → ({aux_sym_9238 v W (P + Q), aux_sym_9238 v W (P - Q)} : Multiset ℝ) =
        {min s t / max s t, max (s * t) (v W.b₈ / (s * t))}

def weierstrassPrimeDef_54 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    weierstrassDef_52 v W → ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      1 ≤ v (weierstrassFinsetProdDef W p T) * v W.b₈ ^ (p - 1) ∨ v (weierstrassFinsetProdDef W p T) ^ p = v W.b₈ ^ (p - 1)

def auxDef_3136 : Prop := weierstrassMultisetDef_2 → weierstrassPrimeDef_54

def weierstrassPrimeDef_30 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    W.Δ ≠ 0 → v W.b₂ ≤ 1 → v W.b₄ ≤ 1 → v W.b₆ ≤ 1 → v W.b₈ ≤ 1 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      v W.Δ ^ (p - 1) ≤ v (weierstrassFinsetProdDef W p T)

def weierstrassNumberFieldPrimeDef_20 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p → weierstrassFinsetProdDef W p T ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L),
        (0 ≤ aux_sym_7900 w (aux_sym_4971 W) → aux_sym_7900 w (weierstrassFinsetProdDef W p T) ≤ 12 * (p - 1) * aux_sym_7900 w (6 : L)) ∧
        (aux_sym_7900 w (aux_sym_4971 W) < 0 → aux_sym_7900 w (weierstrassFinsetProdDef W p T) ≤ (p - 1) * aux_sym_7900 w (aux_sym_4971 W) ∨
          p * aux_sym_7900 w (weierstrassFinsetProdDef W p T) = -(p - 1) * aux_sym_7900 w (aux_sym_4971 W))

def auxDef_9552 : Prop := weierstrassDef_73 → weierstrassPrimeDef_54 → weierstrassPrimeDef_30 → weierstrassNumberFieldPrimeDef_20

def weierstrassComplexDef_6 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), weierstrassComplexDef_10 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12

def auxDef_4645 : Prop := weierstrassComplexDef_18 → weierstrassComplexDef_6

def complexFinsetCardDef_4 : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), L.lattice ≤ L'.lattice → Even s.card →
    (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') →
    (∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice) →
      (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * (∏ t ∈ s, L.derivWeierstrassP t) ^ 4 =
        (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ^ (s.card + 1)

def auxDef_1634 : Prop := weierstrassComplexDef_18 → complexFinsetCardDef_4

def normDef_8 : Prop :=
  ∃ C : ℝ, ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def weierstrassPrimeComplexDef_8 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ T : W.toAffine.Point, addOrderOf T = p →
      1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖weierstrassFinsetProdDef W p T‖) ∧
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ (12 * (p - 1)) * ∏ T ∈ s, weierstrassFinsetProdDef W p T = 1

def auxDef_5446 : Prop :=
  weierstrassComplexDef_31 → weierstrassComplexDef_6 → complexFinsetCardDef_4 → normDef_8 → weierstrassComplexNormDef_2 →
    weierstrassPrimeComplexDef_8

def weierstrassNumberFieldZmodDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ e, weierstrassZmodDef_3 W p e ∧ (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), weierstrassFinsetProdDef _ p (e v) = 1

def auxDef_6402 : Prop := weierstrassPrimeComplexDef_8 → weierstrassNumberFieldZmodDef

def matrixSubgroupZmodDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), p ∣ Nat.card G →
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G

def weierstrassNumberFieldPrimeDef_14 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : auxDef_4766 W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) →
      finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + C

def auxDef_12121 : Prop := weierstrassNumberFieldPrimeDef_20 → weierstrassPrimeComplexDef_8 → weierstrassNumberFieldPrimeDef_14

def weierstrassGaloisIntermediateFieldDef_4 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T) →
      finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 1 / p * ht (aux_sym_4971 W) + C

def auxDef_12103 : Prop := weierstrassNumberFieldPrimeDef_20 → weierstrassNumberFieldZmodDef → weierstrassGaloisIntermediateFieldDef_4

def auxDef_5303 : Prop :=
  weierstrassNumberFieldZmodDef → matrixSubgroupZmodDef_6 → weierstrassNumberFieldPrimeDef_14 → weierstrassGaloisIntermediateFieldDef_4 → weierstrassNumberFieldPrimeDef_12

def weierstrassNumberFieldDef_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    logTameCond_2 W ≤ finrankIdealLogDef_4 (aux_sym_4971 W) + 2 * weierstrassFinrankIdealDef W ∧ 0 ≤ weierstrassFinrankIdealDef W

def auxDef_9668 : Prop :=
  weierstrassNumberFieldPrimeDef_12 → weierstrassNumberFieldDef_17 → weierstrassNumberFieldFinrankDef_42 → weierstrassNumberFieldFinrankDef_13 ∧ weierstrassNumberFieldPrimeDef_7

def weierstrassPrimeDef_42 : Prop :=
  ∃ N₁ : ℕ, ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ aux_sym_5228 W →
    p.Prime → 13 ≤ p → weierstrassMatrixZmodDef_4 (W.baseChange ℚ) p

def auxDef_966 : Prop := weierstrassNumberFieldPrimeDef_12 → weierstrassDef_55 → weierstrassPrimeDef_42

def auxDef_2453 : Prop := aux_decl_844 → weierstrassPrimeDef_42

end AuxNs3019
