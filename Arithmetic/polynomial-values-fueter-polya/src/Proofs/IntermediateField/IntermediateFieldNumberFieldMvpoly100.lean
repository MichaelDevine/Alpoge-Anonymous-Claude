module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly105
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly71

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs2440
open NumberField Module Real aux_sym_4157 IntermediateField aux_sym_5167.V.aux_sym_7037
open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs1254 AuxNs3019.aux_sym_2892

def AuxNs6350 (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def AuxNs3486 (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def auxDef_8742 : Prop := ∀ G G' : ℕ → ℕ, AuxNs156 1 G G' → auxDef_8823 G → numberFieldFinrankDef_15 G →
  numberFieldPolyFinrankDef_11 G → AuxNs6350 (G' 0) ∧ AuxNs3486 (G' 0)

def auxDef_2321 : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
  ht z ≤ ht (aux_sym_243 a b c z) + 10 * (1 + ht a + ht b + ht c)

def numberFieldMvpolyFinrankDef_37 : Prop := ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 100 * a * (1 + ht z + J)

def numberFieldFinrankLogDef_108 (G : ℕ → ℕ) : Prop := ∀ (k M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K)
  (T : Set K), M ≤ k → finrank ℚ K ≤ k → auxDef_10889 e → auxDef_10889 e' → G k < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
    aux_sym_5624 e e' x ≤ (ht x + aux_sym_7000 e + aux_sym_7000 e' + log |(discr K : ℝ)|) / (k + 1) + G k

def numberFieldMvpolyFinrankDef_50 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → algHomDef_186 σ S → algHomDef_250 σ S B → G B < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (∀ i, P.degreeOf i ≤ G B) ∧ {z ∈ aux_sym_243 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ G B

def polyAlgHomAevalDef_7 : Prop := ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    AuxNs6188 G t y → auxDef_682 G n → auxDef_682 φ n → AuxNs699 k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) →
        aux_sym_2928 k E ≤ (n + 2) ^ 9

def numberFieldPolyFinrankDef_24 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (P : Polynomial (Polynomial F))
  (T : Set (F × F)), Irreducible P → 2 ≤ P.natDegree → auxDef_682 P n → (∀ p ∈ T, P.evalEval p.1 p.2 = 0) →
    (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ G (n + finrank ℚ F)

def numberFieldFinrankAlgHomDef_8 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → algHomDef_186 σ S → algHomDef_250 σ S B → S.encard ≤ G B

def polyEuclideanDef : Prop := ∀ B : ℕ,
  (∀ f : Polynomial ℚ, f.natDegree = 6 → Squarefree f → (polyEvalDef_22 2 f).encard ≤ B) →
    ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → T ⊆ S → (B + 3 : ℕ) < T.encard →
      (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
        ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def auxDef_11290 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → auxDef_8823 G → numberFieldFinrankLogDef_108 G'
def auxDef_13676 : Prop := auxDef_5234 → auxDef_2321 → numberFieldMvpolyFinrankDef_37 → numberFieldMvpolyAlgHomDef_7 → numberFieldLogDef_2 →
  ∀ G G' : ℕ → ℕ, Lift G G' → intermediateFieldNumberFieldFinrankDef_5 G → numberFieldFinrankLogDef_108 G → numberFieldMvpolyFinrankDef_50 G'
def auxDef_6636 : Prop := AuxNs1765 → polyAlgHomAevalDef_7
def auxDef_4176 : Prop := polyPowerSeriesLaurentDef → auxDef_1181 → polyAlgHomAevalDef_7 → ∀ G G' : ℕ → ℕ, Lift G G' →
  numberFieldFinrankDef_15 G → numberFieldPolyFinrankDef_24 G'
def auxDef_11505 : Prop := auxDef_5234 → ∀ G G' : ℕ → ℕ, Lift G G' → numberFieldMvpolyFinrankDef_50 G → numberFieldPolyFinrankDef_24 G →
  numberFieldFinrankAlgHomDef_8 G'
def auxDef_13862 : Prop := complexDef_365 → numberFieldRingHomAlgHomDef_24 → polyDef_115 → polyEuclideanDef →
  ∀ G G' : ℕ → ℕ, Lift G G' → numberFieldPolyFinrankDef_11 G → numberFieldFinrankAlgHomDef_8 G → AuxNs6350 (G' 0)
def auxDef_5556 : Prop := ∀ N, 8 ≤ N → AuxNs6350 N → AuxNs3486 N

end AuxNs3019.AuxNs2440
