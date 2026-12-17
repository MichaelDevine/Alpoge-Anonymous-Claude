module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField16
public import Proofs.Weierstrass.WeierstrassValuationMvpoly
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix11

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

def weierstrassNumberFieldFinrankDef_38 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W →
    p.Prime → B (finrank ℚ F) < p → weierstrassMatrixZmodDef_4 W p

def weierstrassNumberFieldFinrankDef_71 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : auxDef_4766 W) (m : ℕ),
    W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W → finrank ℚ F ≤ m → (∀ σ, aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) →
      addOrderOf T ≤ B m

def weierstrassIntermediateFieldNumberFieldDef {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ weierstrassRingHomComplexDef_3 W ∧ IntermediateField.adjoin ℚ {aux_sym_4971 W} = ⊤ ∧ weierstrassDef_14 W p

def weierstrassNumberFieldFinrankDef_34 : Prop :=
  ∀ B, weierstrassNumberFieldFinrankDef_71 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
    W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
    ¬ weierstrassMatrixZmodDef_4 W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
      finrank ℚ K ≤ finrank ℚ F ∧ weierstrassIntermediateFieldNumberFieldDef V p

def auxDef_2110 : Prop :=
  weierstrassNumberFieldZmodDef → weierstrassDef_73 → matrixSubgroupZmodDef_6 → matrixDetTraceDef_8 → weierstrassNumberFieldFinrankDef_34

def numberFieldFinrankLogDef_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
    finrank ℚ F * log (aux_sym_9553 (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)

def weierstrassNumberFieldFinrankDef_25 : Prop :=
  ∀ B, weierstrassNumberFieldFinrankDef_71 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
    weierstrassIntermediateFieldNumberFieldDef W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
      log (aux_sym_9553 (discr F).natAbs) ≤ log (6 * p) + d * finrankIdealLogDef_4 (aux_sym_4971 W) + 2 * d ^ 2 * log p +
        10 ^ 33 * d ^ 6 * (ht (aux_sym_4971 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)

def weierstrassNumberFieldPrimeDef_3 : Prop :=
  weierstrassNumberFieldFinrankDef_34 → numberFieldFinrankLogDef_16 → weierstrassNumberFieldFinrankDef_25 → weierstrassNumberFieldRingHomDef_2 → numberFieldPrimeLogDef_2 →
    weierstrassNumberFieldFinrankDef_5 (10 ^ 700) 120 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
      weierstrassDef_14 W p →
        ¬ weierstrassMatrixZmodDef_4 W p ∧ finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + 80) →
    ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ aux_sym_6738 d (1 / 6) (A d)) → weierstrassNumberFieldFinrankDef_71 B →
      weierstrassNumberFieldFinrankDef_38 fun d => 1000 * B (60 * d ^ 2) + A d ^ 600

variable {p : ℕ} [Fact p.Prime]

def matrixZmodDef_4 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
  ∀ X, aux_sym_9908 X τ₁ τ₂ → AuxNs3584 ψ X → X.map ((↑) : ℤ → ZMod p) = 0

def matrixDetZmodDef_6 (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
  ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → matrixZmodDef_4 ψ τ₁ τ₂ →
    analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
      analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂

def zmodPrimeDef_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
    ∃ N A r b β n m R, AuxNs1031 t N A r b β n m R ∧ matrixDetZmodDef_6 t R

def numberFieldMatrixDetDef_8 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
    (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
    (∀ i, ι (j i) = aux_sym_10519 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = zmodComplexDef_17 k p v (τ i)) →
    j 0 ≠ j 1 → ψ.det ≠ 0 → matrixZmodDef_4 ψ (τ 0) (τ 1) →
    (∀ w ∈ Z, aux_sym_7900 w (6 * p : L) = 0 ∧ 0 ≤ aux_sym_7900 w (j 0) ∧ 0 < g w ∧ g w ≤ aux_sym_7900 w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < aux_sym_7900 w (j 0 - c) → g w ≤ aux_sym_7900 w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
      (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)

def auxDef_3470 : Prop := zmodPrimeDef_16 → numberFieldMatrixDetDef_8

def matrixZmodDef_25 (α : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := ∃ c : ZMod p, α = c • 1

def matrixDetTraceDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (d : ℕ), AuxNs6298 J → 5 ≤ p → 6 * d < p →
    (∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K)) ∧
    ∃ Φ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)), Φ.card ≤ 6 * d ^ 2 + 2 ∧
      (∀ φ ∈ Φ, φ.det ≠ 0 ∧ φ.trace ≠ 0 ∧ ¬ matrixZmodDef_25 φ) ∧
      ∀ (α : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ), α.det ≠ 0 → α * J = J * α ∨ α * J = -(J * α) →
        ¬ matrixZmodDef_25 α → 1 ≤ m → m ≤ d → matrixZmodDef_25 (α ^ (6 * m)) → ∃ φ ∈ Φ, (α.adjugate * φ).trace = 0

structure Frame {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  J : (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  aux_sym_2496 : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : IsPrimitiveRoot ζ p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = aux_sym_10519 (τ a)
  fld_2317 : ∀ a k v, ι (ξ a k v) = zmodComplexDef_17 k p v (τ a)
  aux_sym_10364 : ∀ a, AuxNs6298 (J a)
  aux_sym_10310 : ∀ (s : L ≃ₐ[ℚ] L) a k v, s (ξ a k v) = ξ ((s : L →+* L).comp a) k ((S s a).mulVec v)
  det : ∀ (s : L ≃ₐ[ℚ] L) a, s ζ = ζ ^ (S s a).det.val
  aux_sym_4103 : ∀ (s : L ≃ₐ[ℚ] L) a, S s a * J a = J ((s : L →+* L).comp a) * S s a ∨
    S s a * J a = -(J ((s : L →+* L).comp a) * S s a)

def auxDef_7911 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], 1000 ≤ p →
    weierstrassIntermediateFieldNumberFieldDef W p → ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame W p L)

def weierstrassNumberFieldMatrixDef_3 : Prop :=
  ∀ B, weierstrassNumberFieldFinrankDef_71 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ)
    [Fact p.Prime] (L : Type) [Field L] [NumberField L] (f : Frame W p L) (a b : F →+* L),
    weierstrassIntermediateFieldNumberFieldDef W p → finrank ℚ F ≤ d → 1000 ≤ p → 1000 * B (60 * d ^ 2) < p → a ≠ b →
    (∃ X, aux_sym_9908 X (f.τ a) (f.τ b)) → ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (M : ℕ), Y = X₀.map ((↑) : ℤ → ZMod p) ∧ (∀ X, aux_sym_9908 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) ∧
      Y.det ≠ 0 ∧ (Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y)) ∧ 0 < M ∧ M ≤ p ^ 2 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), aux_sym_7900 w (6 * p * M : L) = 0 →
        0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ¬ matrixZmodDef_25 (Y.adjugate * f.S s a) ∧
          ∃ m, 1 ≤ m ∧ m ≤ d ∧ matrixZmodDef_25 ((Y.adjugate * f.S s a) ^ (6 * m))

def galoisNumberFieldRingHomDef_6 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)), Nonempty (F →+* L) → l.Prime → (l : ℤ) ∣ discr F →
    w.valuation L (l : L) < 1 → ∃ (s : L ≃ₐ[ℚ] L) (a : F →+* L),
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a ≠ a

def auxDef_11460 : Prop :=
  auxDef_7911 → galoisNumberFieldRingHomDef_6 → weierstrassNumberFieldMatrixDef_3 → matrixDetTraceDef → numberFieldMatrixDetDef_8 → weierstrassNumberFieldFinrankDef_25

end AuxNs3019.AuxNs273
