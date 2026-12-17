import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation12
import Proofs.General.AuxLemmas236
import Proofs.NumberField.NumberFieldMvpolyMatrix40
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

structure AuxNs3724 {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {W : AuxNs3983 G 1 Γ}
    (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : Fin 8) : Prop where
  embedding : ∀ i, (ψ i).AuxNs437
  scalar : ∃ d : Fin 8 → ℤ, d i₀ = 1 ∧ ∀ i a, χ.real ((ψ i).real a) = d i • a
  aux_sym_1762 : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).aux_sym_1762 (a i)
  real : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).real (a i)

def auxDef_8125 : Prop := subgroupComplexDef_15 fun {g _ Γ} X =>
  ∃ (W : AuxNs3983 (8 * g) 1 Γ) (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : _), AuxNs3724 ψ χ i₀

def ringHomSubgroupComplexDef_6 {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ) (e : aux_sym_4014 →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 →
  ∃ Z : Finset aux_sym_4014, ∀ σ : Γ, (∀ z ∈ Z, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

def AuxNs2482 : Prop := subgroupComplexDef_15 fun {_ _ Γ} X => ∀ G (W : AuxNs3983 G 1 Γ) (ψ : Fin 8 → Hom X W) χ i₀, AuxNs3724 ψ χ i₀ →
  (∀ e, ringHomSubgroupComplexDef_6 X e → ringHomSubgroupComplexDef_6 W e) ∧ ∀ σ, (∀ b b', W.auxDef_8468 σ b b' → X.auxDef_8468 σ (χ.real b) (χ.real b')) ∧
    ∀ p, p.Prime → X.auxDef_9319 σ p → W.auxDef_9319 σ p

noncomputable abbrev matrixComplexDef_130 {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (b : V (Fin G)) (i : aux_sym_6119 (Fin G) 4) : ℂ :=
  matrixComplexDef_182 4 Ω i b

def auxDef_13861 : Prop := ∀ G Γ (W : AuxNs3983 G 1 Γ) σ b b', W.AuxNs5301 σ (matrixComplexDef_182 4 W.Ω) →
  (W.auxDef_8468 σ b b' ↔ aux_sym_5167.aux_sym_6953.AuxNs108.auxDef_8468 (matrixComplexDef_130 W.Ω) σ.1 b b')

def finrankAlgHomDef_8 : Prop := ∀ (K : AuxStruct297) [NumberField K] (e : aux_sym_4014 →+* ℂ) G M (W : AuxNs3983 G 1 (aux_sym_34 (e '' K))), G ≠ 0 →
  M ≠ 0 → 4 ∣ M → ringHomSubgroupComplexDef_6 W e → ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 G M L), K ≤ L ∧
    finrank ℚ L ≤ finrank ℚ K * auxDef_13393 G 1 M ∧ z.Ω = W.Ω ∧ z.i = e.comp (algebraMap L aux_sym_4014) ∧
    ∀ σ : SchemeGaloisNs.aux_sym_34 (e '' K),
      (σ.1 ∈ SchemeGaloisNs.aux_sym_34 (e '' L) → W.AuxNs5301 σ (matrixComplexDef_182 4 W.Ω)) ∧
        ((∀ y, (2 * M ^ 4) • y = 0 → W.action σ y = y) → σ.1 ∈ SchemeGaloisNs.aux_sym_34 (e '' L))

def AuxNs2997 : Prop := numberFieldRingHomAlgHomDef_18 fun {K _ A e _} c u => ∀ k (Z : AuxNs6204 c u k) X, Z.AuxNs3158 X →
  ringHomSubgroupComplexDef_6 X e ∧ ∀ (w : AuxNs5604 K) (E : AuxNs79 w) (γ : AuxNs181 K) (σ : SchemeGaloisNs.aux_sym_34 (e '' K)), AuxNs6688 A w → ringHomPrimeNormDef_7 E.e 1 γ.1 →
    (∀ z, σ.1 (e z) = e (γ.1 z)) → X.auxDef_9319 σ E.p

def matrixAlgHomComplexDef : Prop := ∀ [Algebra aux_sym_4014 ℂ] G (Ω : Matrix (Fin G) (Fin G) ℂ) (o : aux_sym_6119 (Fin G) 4 → aux_sym_4014) (m : ℕ), aux_sym_4990 Ω →
  AuxNs352 (algebraMap aux_sym_4014 ℂ) o (aux_sym_296 4 Ω 0) → (∀ b, IsIntegral ℤ (o b) ∧ (o b ≠ 0 → auxDef_3593 (o b) m)) →
    complexSumDef_61 (matrixComplexDef_130 Ω) (4 ^ G * m ^ 2)

def auxDef_132 : Prop := ∀ (L : AuxStruct297) [NumberField L] (κ : Type) [Fintype κ] (y : κ → L),
  (y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y)) ∧
  ∀ H : ℝ, 0 ≤ H → (∀ i, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp H) → ∃ m : ℕ, m ≠ 0 ∧
    Real.log m ≤ Fintype.card κ * (finrank ℚ L * H) ∧ ∀ i, y i ≠ 0 → auxDef_3593 (y i) m

noncomputable def aux_sym_282 {L : AuxStruct297} {G δ : ℕ} (v : (Fin δ → Option (Option (Fin G))) → L) :
    (MvPolynomial (Fin G) aux_sym_4014)[X] := ∑ m, .C (.C (v m : aux_sym_4014)) * ∏ j, (m j).elim .X fun o => o.elim 1 fun i => .C (.X i)

def mvpolyPolyLocalizationDef {G : ℕ} (P : (MvPolynomial (Fin G) aux_sym_4014)[X]) : Prop :=
  0 < P.natDegree ∧ (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin G) aux_sym_4014)))).Separable

def AuxNs670 {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (f : Option (Fin G) → aux_sym_6119 (Fin G) 4) : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n → (∀ a, MvPolynomial.eval (aux_sym_296 4 Ω a ∘ f) Q = 0) → Q = 0

def numberFieldComplexDef_7 (P : ∀ [Algebra aux_sym_4014 ℂ] (G M : ℕ) (L : AuxStruct297) [NumberField L], AuxNs4635 G M L → Prop) : Prop :=
  ∀ [Algebra aux_sym_4014 ℂ] G M (L : AuxStruct297) [NumberField L] (z : AuxNs4635 G M L), z.i = aux_sym_363 L → M ≠ 0 →
    4 * (auxDef_1742 G 4).factorial ∣ M → P G M L z

def auxDef_3114 : Prop := numberFieldComplexDef_7 fun G _ _ _ z => (∃ f, AuxNs670 z.Ω f) ∧ auxDef_230 (matrixComplexDef_130 z.Ω) G

def mvpolyFinrankOptionDef : Prop := numberFieldComplexDef_7 fun G _ L _ z => ∀ f i, AuxNs670 z.Ω f → let δ := auxDef_1742 G 4
  ∃ v : (Fin δ → Option (Option (Fin G))) → L, mvpolyPolyLocalizationDef (aux_sym_282 v) ∧
    logHeight v ≤ (G + 2) ^ δ * ((G + 2) ^ δ * finrank ℚ L + δ * logHeight z.y) ∧ ∀ b, matrixComplexDef_130 z.Ω b (f none) ≠ 0 →
      (aux_sym_282 v).eval₂ (MvPolynomial.aeval (aux_decl_202 (matrixComplexDef_130 z.Ω) f b)).toRingHom (aux_sym_177 (matrixComplexDef_130 z.Ω) f b i) = 0

def numberFieldFinrankExpDef_8 : Prop := ∀ (L : AuxStruct297) [NumberField L] (ι : Type) [Fintype ι] (G δ t : ℕ) (H : ℝ)
  (v : ι → (Fin δ → Option (Option (Fin G))) → L), G + δ + Fintype.card ι + finrank ℚ L ≤ t → 0 ≤ H →
  (∀ i, mvpolyPolyLocalizationDef (aux_sym_282 (v i)) ∧ ∀ m, IsIntegral ℤ (v i m) ∧ house (v i m) ≤ Real.exp H) →
    ∃ (u₀ : Fin G → ℤ) (n : ℕ), n ≠ 0 ∧ Real.log n ≤ (t + 2) ^ 9 * (1 + H) ∧ ∀ i,
      aux_decl_540 L δ n u₀ (aux_sym_282 (v i)).leadingCoeff (aux_sym_282 (v i)).integralNormalization

def auxDef_6927 (G D : ℕ) : ℕ := let t := G + auxDef_1742 G 4 + 16 ^ G + D
  (t + 2) ^ (2 * t + 14)

def auxDef_85 : Prop := numberFieldComplexDef_7 fun G _ L _ z => ∀ f D, AuxNs670 z.Ω f → finrank ℚ L ≤ D → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ auxDef_6927 G D * (1 + logHeight z.y) ∧ complexSumDef_61 (matrixComplexDef_130 z.Ω) n ∧
    ∃ u₀ l Φ, aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1574 (matrixComplexDef_130 z.Ω) f L (auxDef_1742 G 4) n u₀ l Φ

def AuxNs6245 : Prop := numberFieldRingHomAlgHomDef_18 fun {_ _ A e _} c u => ∀ k (Z : AuxNs6204 c u k) X G (W : AuxNs3983 G 1 _)
  (χ : Hom W X) f, Z.AuxNs3158 X → Function.Surjective χ.real → AuxNs670 W.Ω f → letI := e.toAlgebra
    ∃ b, matrixComplexDef_130 W.Ω b (f none) ≠ 0 ∧ AlgebraicIndependent aux_sym_4014 (aux_decl_202 (matrixComplexDef_130 W.Ω) f b) ∧
      ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (Z.cover (χ.real b)).aux_decl_92 ⁻¹ᵁ O

def auxDef_3105 (M₀ : ℕ → ℕ) (G : ℕ) : ℕ := M₀ G * (4 * (auxDef_1742 G 4).factorial)

def auxDef_11822 (M₀ C : ℕ → ℕ) (g d : ℕ) : ℕ :=
  let D := d * auxDef_13393 (8 * g) 1 (auxDef_3105 M₀ (8 * g))
  auxDef_6927 (8 * g) D * ((C (8 * g + auxDef_3105 M₀ (8 * g) + D) + 1) *
    (1 + D * (1 + D.factorial + AuxNs5712.auxDef_7910 D)))

def auxDef_10510 : Prop := aux_sym_5167.aux_sym_6953.AuxNs4104.aux_decl_999 → ∀ M₀ C : ℕ → ℕ, Monotone C → (∀ G, M₀ G ≠ 0) →
  (∀ G M, M ≠ 0 → M₀ G ∣ M → AuxNs1855 G M fun d => C (G + M + d)) → auxDef_868 (auxDef_11822 M₀ C)

structure AuxNs5072 : Prop where
  aux_sym_6896 : auxDef_8125
  aux_sym_5385 : AuxNs2482
  aux_sym_1592 : auxDef_13861
  aux_sym_10687 : finrankAlgHomDef_8
  aux_sym_4707 : AuxNs2997
  aux_sym_9801 : matrixAlgHomComplexDef
  clear : auxDef_132
  aux_sym_2513 : auxDef_3114
  aux_sym_9235 : mvpolyFinrankOptionDef
  aux_sym_2704 : auxDef_132 → numberFieldFinrankExpDef_8
  denominator : matrixAlgHomComplexDef → auxDef_132 → mvpolyFinrankOptionDef → numberFieldFinrankExpDef_8 → auxDef_85
  genericPoint : AuxNs6245
  aux_sym_811 : auxDef_8125 → AuxNs2482 → auxDef_13861 → finrankAlgHomDef_8 → AuxNs2997 → auxDef_3114 → auxDef_85 →
    AuxNs6245 → auxDef_10510

theorem AuxNs5072.aux_lem_19243 (P : AuxNs5072) : auxDef_10510 :=
  P.aux_sym_811 P.aux_sym_6896 P.aux_sym_5385 P.aux_sym_1592 P.aux_sym_10687 P.aux_sym_4707 P.aux_sym_2513
    (P.denominator P.aux_sym_9801 P.clear P.aux_sym_9235 (P.aux_sym_2704 P.clear)) P.genericPoint

end AuxNs4304.AuxNs108
