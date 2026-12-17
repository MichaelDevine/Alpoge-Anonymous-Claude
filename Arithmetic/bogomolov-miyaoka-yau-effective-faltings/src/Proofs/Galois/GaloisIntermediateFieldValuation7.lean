import Proofs.Valuation.ValuationPolyMatrixDefs

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def valuationNnrealDef_22 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), AuxNs2722 L b → ValuationPolyMatrixStruct L b

def auxDef_1312 : Prop := valuationNnrealDef_22

def valuationAlgHomNnrealDef_16 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F),
  ((∀ c, w (algebraMap Ω F c) = b c) → (AuxNs4021 b w z ↔ w z ≤ 1 ∧ ∀ l : L, ¬w (z - aux_sym_2745 Ω l) < 1)) ∧
  (AuxNs4021 b w z → w z = 1 ∧ AuxNs4021 b w z⁻¹ ∧ (∀ c : Ω, z ≠ algebraMap Ω F c) ∧
    ∀ u e : Ω, b u = 1 → b e ≤ 1 → AuxNs4021 b w (algebraMap Ω F u * z + algebraMap Ω F e))

def auxDef_2909 : Prop := valuationAlgHomNnrealDef_16

def valuationPolyNnrealDef_2 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), AuxNs4021 b w z →
  (∀ p, w (aeval z p) = aux_sym_10007 b p) ∧ Transcendental Ω z ∧
  ∀ (J : Type) [Finite J] (r : J → Ω⟮z⟯), ∃ (p : J → Polynomial Ω) (q : Polynomial Ω), aux_sym_10007 b q = 1 ∧
    ∀ j, w (r j) = aux_sym_10007 b (p j) ∧ (r j : F) * aeval z q = aeval z (p j)

def auxDef_13044 : Prop := valuationNnrealDef_22 → valuationPolyNnrealDef_2

def valuationNnrealDef_7 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z →
  ∃ w : Valuation Ω⟮z⟯ ℝ≥0, AuxNs4021 b w (AdjoinSimple.gen Ω z)

def auxDef_5069 : Prop := valuationNnrealDef_22 → valuationNnrealDef_7

def valuationAlgHomNnrealDef_20 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  (v : Valuation K ℝ≥0), ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def auxDef_5616 : Prop := valuationAlgHomNnrealDef_20

def valuationAlgHomNnrealDef_4 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [Algebra.IsAlgebraic K F]
  (w₀ : Valuation K ℝ≥0) (w : Valuation F ℝ≥0), AuxNs652 b w₀ → (∀ r, w (algebraMap K F r) = w₀ r) → AuxNs652 b w

def auxDef_3144 : Prop := valuationAlgHomNnrealDef_4

def valuationAlgHomNnrealDef_7 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), AuxNs4021 b w z → AuxNs652 b (w.comap (algebraMap Ω⟮z⟯ F)) ∧
  (∀ w', AuxNs4021 b w' z ↔ ∀ r : Ω⟮z⟯, w' r = w r) ∧ (Algebra.IsAlgebraic Ω⟮z⟯ F → AuxNs652 b w)

def auxDef_5300 : Prop := valuationNnrealDef_22 → valuationPolyNnrealDef_2 → valuationAlgHomNnrealDef_4 → valuationAlgHomNnrealDef_7

def aux_sym_49 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, AuxNs652 b (v i)) → ∀ (a : ι → F) (s : ℝ≥0), 0 < s → ∃ f, ∀ i, v i (f - a i) < s

def auxDef_9034 : Prop := valuationNnrealDef_22 → aux_sym_49

def valuationAlgHomNnrealDef_25 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (w₀ : Valuation K ℝ≥0), AuxNs652 b w₀ → ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧
    ∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w

def auxDef_14094 : Prop := valuationAlgHomNnrealDef_20 → valuationAlgHomNnrealDef_4 → aux_sym_49 → valuationAlgHomNnrealDef_25

def valuationNnrealDef_16 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z → FiniteDimensional Ω⟮z⟯ F →
  ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ auxDef_269 b v z

def auxDef_6123 : Prop := valuationNnrealDef_7 → valuationAlgHomNnrealDef_20 → valuationAlgHomNnrealDef_7 → valuationAlgHomNnrealDef_25 → valuationNnrealDef_16

def aux_sym_5890 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ [AuxNs699 Ω F] (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0)
  (z : ι → F), Function.Injective v → (∀ i, AuxNs4021 b (v i) (z i)) →
    ∃ (S : AuxNs5357 L) (V : AuxStruct285 F S) (e : S.ι ≃ ι), AuxStruct159 b V ∧ ∀ i, V.v i = v (e i) ∧ V.z i = z (e i)

def auxDef_4096 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationAlgHomNnrealDef_16 → valuationPolyNnrealDef_2 → aux_sym_5890

def valuationAlgHomNnrealDef_21 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, AuxNs652 b (v i)) → ∀ σ : F ≃ₐ[Ω] F, IsOfFinOrder σ → σ ≠ 1 → ∀ i, (∃ j, ∀ a, v j a = v i (σ a)) →
    ∃ a, (∀ j, v j a ≤ 1) ∧ v i (σ a - a) = 1

def auxDef_12693 : Prop := aux_sym_49 → valuationAlgHomNnrealDef_21

def galoisValuationSubmoduleDef : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F] [IsGalois K F]
  (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), Function.Injective v →
  (∀ i, AuxNs652 b (v i)) → (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) →
    AuxNs420 w₀ (valuationNnrealFinsetDef_2 v) (⊤ : Submodule K F)

def auxDef_10053 : Prop := valuationAlgHomNnrealDef_21 → galoisValuationSubmoduleDef

def valuationSubmoduleAlgHomDef_3 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), AuxNs652 b w₀ →
  (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) → AuxNs420 w₀ (valuationNnrealFinsetDef_2 v) (⊤ : Submodule K F)

def auxDef_2308 : Prop := ValuationNormNnrealStruct → valuationAlgHomNnrealDef_20 → valuationAlgHomNnrealDef_4 → valuationAlgHomNnrealDef_25 → galoisValuationSubmoduleDef → valuationSubmoduleAlgHomDef_3

def valuationSubmoduleAlgHomDef_2 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (i : ι),
  FiniteDimensional Ω⟮z⟯ F → auxDef_269 b v z → AuxNs420 ((v i).comap (algebraMap Ω⟮z⟯ F)) (valuationNnrealFinsetDef_2 v) (⊤ : Submodule Ω⟮z⟯ F)

def auxDef_8651 : Prop := valuationAlgHomNnrealDef_7 → valuationSubmoduleAlgHomDef_3 → valuationSubmoduleAlgHomDef_2

def valuationSubmoduleNnrealDef_6 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → auxDef_269 b v z → ∀ W : Submodule Ω F, Module.Finite Ω W → AuxNs420 b (valuationNnrealFinsetDef_2 v) W

def auxDef_1128 : Prop := ValuationNormNnrealStruct → valuationNnrealDef_22 → valuationPolyNnrealDef_2 → valuationSubmoduleAlgHomDef_2 → valuationSubmoduleNnrealDef_6

def valuationTraceLinearMapDef : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) [FiniteDimensional Ω⟮z⟯ F] (ι : Type) [Fintype ι]
  (v : ι → Valuation F ℝ≥0), auxDef_269 b v z → ∀ a, (∀ i, v i a ≤ 1) → ∀ i, v i (Algebra.trace Ω⟮z⟯ F a) ≤ 1 ∧
    ∀ k, v i ((LinearMap.mulLeft Ω⟮z⟯ a).charpoly.coeff k) ≤ 1

def auxDef_7000 : Prop := valuationPolyNnrealDef_2 → valuationSubmoduleAlgHomDef_2 → valuationAlgHomNnrealDef_7 → valuationTraceLinearMapDef

def valuationPolyNnrealDef_4 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → auxDef_269 b v z → ∀ a, (∀ i, v i a ≤ 1) → ∃ q : Polynomial Ω⟮z⟯,
    ∀ i, (∀ k, v i (q.coeff k) ≤ 1) ∧ v i (aeval a q) < 1 ∧ v i (aeval a (derivative q)) = 1

def auxDef_13373 : Prop := valuationPolyNnrealDef_2 → valuationTraceLinearMapDef → valuationAlgHomNnrealDef_7 → valuationPolyNnrealDef_4

def valuationDerivationAlgHomDef_4 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), AuxNs4021 b w z →
  (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ r : Ω⟮z⟯, w (a r) ≤ w r

def auxDef_1615 : Prop := valuationNnrealDef_22 → valuationPolyNnrealDef_2 → valuationDerivationAlgHomDef_4

def aux_sym_1806 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), AuxNs4021 b w z →
  FiniteDimensional Ω⟮z⟯ F → (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f

def auxDef_8784 : Prop := valuationPolyNnrealDef_2 → valuationAlgHomNnrealDef_7 → aux_sym_49 → valuationNnrealDef_16 → valuationSubmoduleAlgHomDef_2 → valuationPolyNnrealDef_4 → valuationDerivationAlgHomDef_4 → aux_sym_1806

def aux_sym_388 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ [AuxNs699 Ω F] (w : Valuation F ℝ≥0) (z : F), AuxNs4021 b w z →
  ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → ∃ C : ℝ≥0, ∀ (a : Fin r → Ω) j, b (a j) ≤ C * w (∑ k, a k • e k)

def auxDef_13717 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → aux_sym_1806 → aux_sym_388

def valuationSubmoduleNnrealDef_5 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ [AuxNs699 Ω F] (w : Valuation F ℝ≥0) (z : F), AuxNs4021 b w z →
  ∀ W : Submodule Ω F, Module.Finite Ω W → AuxNs420 b w W

def auxDef_4050 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → valuationPolyNnrealDef_2 → valuationAlgHomNnrealDef_7 → aux_sym_49 → valuationNnrealDef_16 → valuationSubmoduleNnrealDef_6 → aux_sym_388 →
  valuationSubmoduleNnrealDef_5

def auxDef_8169 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ b : aux_sym_3292 L t, AuxNs2722 L b.1

def auxDef_4367 : Prop := ValuationNormNnrealStruct → auxDef_8169

def auxDef_10701 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  V.AuxStruct41 b

def auxDef_785 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationAlgHomNnrealDef_16 → valuationAlgHomNnrealDef_7 → auxDef_10701

def submoduleFinsetDef_12 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
  AuxNs420 b (fun q => Finset.univ.sup fun i => V.v i (q * s i)) W

def auxDef_13233 : Prop := ValuationNormNnrealStruct → valuationSubmoduleNnrealDef_5 → auxDef_10701 → submoduleFinsetDef_12

def polyAevalSumDef : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, auxDef_269 b V.v f → ∀ a ∈ V.A Ω f,
  ∃ (n : ℕ) (p : Fin n → Polynomial Ω), (∀ j, aux_sym_10007 b (p j) ≤ 1) ∧ a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0

def auxDef_8109 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationAlgHomNnrealDef_16 → valuationPolyNnrealDef_2 → valuationTraceLinearMapDef → polyAevalSumDef

def valuationAlgHomNnrealDef_22 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, auxDef_269 b V.v f → ∀ a ∈ V.A Ω f,
  (∀ β, V.aux_sym_8954 f β → V.aux_sym_8954 a β) ∧ (∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - aux_sym_2745 Ω l) < 1 → ∃ l' : L, w (a - aux_sym_2745 Ω l') < 1

def auxDef_3053 : Prop := AuxNs2638 → valuationNnrealDef_22 → auxDef_10701 → polyAevalSumDef → valuationAlgHomNnrealDef_22

def auxDef_5440 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, auxDef_269 b V.v f → V.ValuationPolyAlgHomStruct b f

def auxDef_8947 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationAlgHomNnrealDef_16 → auxDef_10701 → valuationAlgHomNnrealDef_22 → auxDef_5440

def normProdDef : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  [∀ i, FiniteDimensional k (K i)] (α : ∀ i, K i), Algebra.norm k α = ∏ i, Algebra.norm k (α i)

def auxDef_7024 : Prop := normProdDef

def polyMatrixDetDef : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (y α : ∀ i, K i) (d : ℕ) (ε : Fin d → ∀ i, K i) (m : Matrix (Fin d) (Fin d) (Polynomial k)) (q : Polynomial k),
  (∀ i, Transcendental k (y i)) →
  (∀ p : Fin d → Polynomial k, (∀ i, ∑ j, aeval (y i) (p j) * ε j i = 0) → p = 0) →
  (∀ u : ∀ i, K i, ∃ (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 ∧
    ∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
  q ≠ 0 → (∀ j i, aeval (y i) q * α i * ε j i = ∑ l, aeval (y i) (m l j) * ε l i) →
    ∃ P Q : ι → Polynomial k, m.det * ∏ i, Q i = q ^ d * ∏ i, P i ∧
      ∀ i, Q i ≠ 0 ∧ (Algebra.norm k⟮y i⟯ (α i) : K i) * aeval (y i) (Q i) = aeval (y i) (P i)

def auxDef_9129 : Prop := normProdDef → polyMatrixDetDef

def auxDef_10955 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, auxDef_269 b V.v f → ∃ (d : ℕ) (e : Fin d → F), (∀ i j, V.v i (e j) ≤ 1) ∧
  (∀ p : Fin d → Polynomial Ω, ∑ j, aeval f (p j) * e j = 0 → p = 0) ∧
  (∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), aux_sym_10007 b q = 1 ∧
    ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, aux_sym_10007 b (p k j) ≤ valuationNnrealFinsetDef_2 V.v (a k)) ∧
  (∀ p : Fin d → Polynomial L, (∀ i, ∑ j, aeval (V.red i f) (p j) * V.red i (e j) = 0) → p = 0) ∧
  ∀ u : ∀ i, S.K i, ∃ (p : Fin d → Polynomial L) (s : Polynomial L), s ≠ 0 ∧
    ∀ i, aeval (V.red i f) s * u i = ∑ j, aeval (V.red i f) (p j) * V.red i (e j)

def auxDef_5940 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationAlgHomNnrealDef_16 → valuationPolyNnrealDef_2 → aux_sym_49 → valuationSubmoduleAlgHomDef_2 → auxDef_10701 → auxDef_10955

def polyNormAevalDef : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a, auxDef_269 b V.v f → (∀ i, V.v i a ≤ 1) →
  ∃ (p q : Polynomial Ω) (p' q' : Polynomial L) (P Q : S.ι → Polynomial L), aux_decl_898 b p p' ∧ aux_decl_898 b q q' ∧ q' ≠ 0 ∧
    (Algebra.norm Ω⟮f⟯ a : F) * aeval f q = aeval f p ∧ p' * ∏ i, Q i = q' * ∏ i, P i ∧ ∀ i, Q i ≠ 0 ∧
      (Algebra.norm L⟮V.red i f⟯ (V.red i a) : S.K i) * aeval (V.red i f) (Q i) = aeval (V.red i f) (P i)

def auxDef_13566 : Prop := valuationNnrealDef_22 → valuationPolyNnrealDef_2 → auxDef_10701 → polyMatrixDetDef → auxDef_10955 → polyNormAevalDef

def polyAlgHomNormDef : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (f a : F) (p q : Polynomial k),
  (∀ c : k, f ≠ algebraMap k F c) → a ≠ 0 → q ≠ 0 → (Algebra.norm k⟮f⟯ a : F) * aeval f q = aeval f p → p ≠ 0 ∧
    ∀ c : k, ∑ᶠ (x : aux_sym_9762 k F) (_ : x.aux_decl_218 0 f ∧ x.val f = c), x.aux_sym_61 a = p.rootMultiplicity c - q.rootMultiplicity c

def auxDef_3473 : Prop := AuxNs2638 → polyAlgHomNormDef

def valuationPolyAlgHomDef : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), AuxNs2722 L b →
  ∀ (p : Polynomial Ω) (p' : Polynomial L) (l : L), aux_decl_898 b p p' → p' ≠ 0 →
    ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ) = p'.rootMultiplicity l

def auxDef_7133 : Prop := valuationNnrealDef_22 → valuationPolyAlgHomDef

def aux_sym_2892 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a (l : L), auxDef_269 b V.v f → (∀ i, V.v i a = 1) →
  ∑ᶠ (x : aux_sym_9762 Ω F) (_ : x.aux_decl_218 0 f ∧ b (x.val f - algebraMap L Ω l) < 1), x.aux_sym_61 a =
    ∑ᶠ (β : S.aux_sym_10325) (_ : V.aux_sym_8954 f β ∧ V.ev β f = l), β.2.aux_sym_61 (V.red β.1 a)

def auxDef_4377 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationAlgHomNnrealDef_16 → auxDef_10701 → polyNormAevalDef → polyAlgHomNormDef → valuationPolyAlgHomDef → aux_sym_2892

def sumDef_56 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, auxDef_269 b V.v f →
  (aux_decl_448 Ω f).aux_sym_5160 = ∑ i, (aux_decl_448 L (V.red i f)).aux_sym_5160

def auxDef_10838 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → auxDef_10701 → aux_sym_2892 → sumDef_56

end aux_sym_5167.AuxNs6291.AuxNs6813
