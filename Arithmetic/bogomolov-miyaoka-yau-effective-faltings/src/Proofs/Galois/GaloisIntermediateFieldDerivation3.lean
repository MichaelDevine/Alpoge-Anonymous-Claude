import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs3

namespace aux_sym_5167.AuxNs6291

open scoped Classical
open Polynomial

def AuxNs84.aux_sym_5160 {k F : Type} [Field k] [Field F] [Algebra k F] (D : AuxNs84 k F) : ℤ :=
  D.sum fun _ n => max 0 (-n)

def AuxNs1877.ringHomAlgHomDef {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (σ : E ≃ₐ[F] E) : AuxNs1877 k E E where
  σ := σ.toRingEquiv
  τ := RingEquiv.refl k
  comm c := by
    simp only [AlgEquiv.coe_ringEquiv, RingEquiv.refl_apply]
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def intermediateFieldAlgHomDef_14 (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] : Prop :=
  IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ ∧
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))

def auxDef_6758 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (a b : F), a ≠ 0 → b ≠ 0 → P.aux_sym_61 (a * b) = P.aux_sym_61 a + P.aux_sym_61 b

def auxDef_4433 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (n : ℤ) (a b : F), P.aux_decl_218 n a → P.aux_decl_218 n b → P.aux_decl_218 n (a + b)

def algHomDef_173 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (c : k), c ≠ 0 → P.aux_sym_61 (algebraMap k F c) = 0

def auxDef_6227 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (a : F), a ∈ P.R ↔ P.aux_decl_218 0 a

def auxDef_7035 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F), ∃ z : F, P.aux_sym_61 z = 1

def algHomDef_121 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (a : F), P.aux_decl_218 0 a → P.aux_decl_218 1 (a - algebraMap k F (P.val a))

def auxDef_9554 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (a : F), a ≠ 0 → {P : aux_sym_9762 k F | P.aux_sym_61 a ≠ 0}.Finite

def auxDef_6839 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (a : F), a ≠ 0 → (aux_decl_448 k a).aux_sym_377 = 0

def algHomDef_188 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (a : F), (∀ P : aux_sym_9762 k F, P.aux_decl_218 0 a) → ∃ c : k, a = algebraMap k F c

def auxDef_6208 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F],
  Infinite (aux_sym_9762 k F)

def intermediateFieldFinrankAlgHomDef_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
    (aux_decl_448 k x).aux_sym_5160 = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def auxDef_7911 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) → ∃ D : Derivation k F F, D x = 1

def derivationDef_38 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (D D' : Derivation k F F) (x : F), D x = 1 → D' = D' x • D

def auxDef_3804 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (E : AuxNs84 k F), FiniteDimensional k (aux_sym_2217 k E)

def auxDef_4706 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (E : AuxNs84 k F) (f : F), f ∈ aux_sym_2217 k E ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(E P)) f

def auxDef_12509 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (E : AuxNs84 k F),
    (Module.finrank k (aux_sym_2217 k E) : ℤ) - Module.finrank k (aux_sym_2217 k (Φ.K - E)) = E.aux_sym_377 + 1 - aux_sym_2928 k F

def auxDef_6064 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F), Φ.K.aux_sym_377 = 2 * (aux_sym_2928 k F : ℤ) - 2

def auxDef_7198 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  AuxNs699 k (RatFunc k) ∧ aux_sym_2928 k (RatFunc k) = 0

def algHomDef_201 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  (∀ P : aux_sym_9762 k (RatFunc k),
    (∃ a : k, P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∨ P.aux_sym_61 RatFunc.X = -1) ∧
  (∀ a : k, ∃! P : aux_sym_9762 k (RatFunc k), P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∧
  (∃! P : aux_sym_9762 k (RatFunc k), P.aux_sym_61 RatFunc.X = -1)

def laurentAlgHomDef_11 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (z : F), P.aux_sym_61 z = 1 →
    ∃ φ : F →ₐ[k] LaurentSeries k, (∀ f, φ f = P.aux_decl_412 z f) ∧
      φ z = HahnSeries.single (1 : ℤ) (1 : k)

def auxDef_5980 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (z f : F), P.aux_sym_61 z = 1 → f ≠ 0 →
    (∀ i < P.aux_sym_61 f, P.aux_decl_4 z i f = 0) ∧ P.aux_decl_4 z (P.aux_sym_61 f) f ≠ 0

def algHomFinsetSumDef_5 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (z f g : F) (m N : ℤ) (c : ℤ → k), P.aux_sym_61 z = 1 → P.aux_decl_218 0 g → m ≤ N →
    f = (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g →
    (∀ i < m, P.aux_decl_4 z i f = 0) ∧ ∀ i ∈ Finset.Ico m N, P.aux_decl_4 z i f = c i

def derivationAlgHomFinsetDef : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (z : F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    P.aux_sym_61 z = 1 → (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ((∀ f ∈ P.R, a f ∈ P.R) ↔ a z ∈ P.R) ∧
    ∀ (f : F) (i : ℤ), P.aux_decl_4 z i (a f) = b (P.aux_decl_4 z i f) +
      ∑ j ∈ Finset.Icc (P.aux_sym_61 (a z)) (i + 1 - P.aux_sym_61 f),
        P.aux_decl_4 z j (a z) * ((i - j + 1 : ℤ) : k) * P.aux_decl_4 z (i - j + 1) f

def auxDef_1102 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (P : aux_sym_9762 k F) (z z' f : F), P.aux_sym_61 z = 1 → P.aux_sym_61 z' = 1 →
    P.aux_decl_4 z (-1) (f / Φ.D z) = P.aux_decl_4 z' (-1) (f / Φ.D z')

def auxDef_6746 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ Ψ : Frame k F) (P : aux_sym_9762 k F) (f : F), Φ.aux_sym_81 P f = Ψ.aux_sym_81 P (f * Ψ.D Φ.x)

def finsetSumDef_14 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (f : F), ∃ S : Finset (aux_sym_9762 k F),
    (∀ P ∉ S, Φ.aux_sym_81 P f = 0) ∧ ∑ P ∈ S, Φ.aux_sym_81 P f = 0

def auxDef_7927 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (P : aux_sym_9762 k F) (g : F), g ≠ 0 → Φ.aux_sym_81 P (Φ.D g / g) = (P.aux_sym_61 g : k)

def AuxNs266 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (E : AuxNs84 k F) (S : Finset (aux_sym_9762 k F)) (h : aux_sym_9762 k F → F),
    (∃ f : F, (∀ P ∈ S, P.aux_decl_218 (-(E P)) (f - h P)) ∧ ∀ P ∉ S, P.aux_decl_218 (-(E P)) f) ↔
      ∀ q ∈ Φ.R 1 (-E), ∑ P ∈ S, Φ.aux_sym_81 P (h P * q) = 0

def finsetDef_17 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (S : Finset (aux_sym_9762 k F)) (h : aux_sym_9762 k F → F) (n : aux_sym_9762 k F → ℤ),
    ∃ f : F, ∀ P ∈ S, P.aux_decl_218 (n P) (f - h P)

def finsetDef_38 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (S : Finset (aux_sym_9762 k F)) (Q : aux_sym_9762 k F) (h : aux_sym_9762 k F → F) (n : aux_sym_9762 k F → ℤ), Q ∉ S →
    ∃ f : F, (∀ P ∈ S, P.aux_decl_218 (n P) (f - h P)) ∧ ∀ P ∉ S, P ≠ Q → P.aux_decl_218 0 f

def finrankFinsetSumDef : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]
  (P : aux_sym_9762 k F), ∃ S : Finset (aux_sym_9762 k E), (∀ Q, Q.aux_sym_277 F = P ↔ Q ∈ S) ∧
    ∑ Q ∈ S, Q.aux_sym_5212 F = Module.finrank F E

def algHomDef_252 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]
  (Q : aux_sym_9762 k E) (f : F), f ≠ 0 → Q.aux_sym_61 (algebraMap F E f) = Q.aux_sym_5212 F * (Q.aux_sym_277 F).aux_sym_61 f

def auxDef_13867 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E],
  ∃ S : Finset (aux_sym_9762 k E), (∀ Q ∉ S, Q.aux_sym_5212 F = 1) ∧
    2 * (aux_sym_2928 k E : ℤ) - 2 = Module.finrank F E * (2 * (aux_sym_2928 k F : ℤ) - 2) +
      ∑ Q ∈ S, ((Q.aux_sym_5212 F : ℤ) - 1)

def normFinsetSumDef : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]
  (P : aux_sym_9762 k F) (f : E), f ≠ 0 → ∃ S : Finset (aux_sym_9762 k E), (∀ Q, Q.aux_sym_277 F = P ↔ Q ∈ S) ∧
    P.aux_sym_61 (Algebra.norm F f) = ∑ Q ∈ S, Q.aux_sym_61 f

def polyLinearMapFinsetDef : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F]
  [AuxNs699 k E] (P : aux_sym_9762 k F) (f : E), (∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P → Q.aux_decl_218 0 f) →
    ∃ S : Finset (aux_sym_9762 k E), (∀ Q, Q.aux_sym_277 F = P ↔ Q ∈ S) ∧
      (∀ i, P.aux_decl_218 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.aux_sym_5212 F

def galoisAlgHomDef : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [AuxNs699 k F] [AuxNs699 k E] (Q Q' : aux_sym_9762 k E), Q.aux_sym_277 F = Q'.aux_sym_277 F →
    ∃ σ : E ≃ₐ[F] E, Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) = Q'

def algHomDef_12 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [AuxNs699 k F] [AuxNs699 k E] (Q : aux_sym_9762 k E) (z : E), Q.aux_sym_61 z = 1 →
    Nat.card {σ : E ≃ₐ[F] E // Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) = Q} = Q.aux_sym_5212 F ∧
    ∀ σ τ : E ≃ₐ[F] E, Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) = Q →
      Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef τ) = Q → Q.val (σ z / z) = Q.val (τ z / z) → σ = τ

def algHomDef_171 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (f g : F), (∀ c : k, f ≠ algebraMap k F c) →
    (g ∈ integralClosure (Algebra.adjoin k {f}) F ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 0 f → P.aux_decl_218 0 g)

def aux_decl_755 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (A B : AuxNs84 k F) (s t u v : F), s ∈ aux_sym_2217 k A → t ∈ aux_sym_2217 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : aux_sym_9762 k F, P.aux_sym_61 s + A P = 0 ∨ P.aux_sym_61 t + A P = 0) →
    u ∈ aux_sym_2217 k B → v ∈ aux_sym_2217 k B → s * u + t * v = 0 →
    ∃ w ∈ aux_sym_2217 k (B - A), u = t * w ∧ v = -(s * w)

def intermediateFieldDef_39 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (n : ℤ), (n = 2 ∧ 3 ≤ aux_sym_2928 k F) ∨ (n = 3 ∧ 2 ≤ aux_sym_2928 k F) →
    IntermediateField.adjoin k {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'} = ⊤

def auxDef_7317 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra k' F') (_ : Algebra F F')
    (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F'), AuxNs699 k' F' ∧ intermediateFieldAlgHomDef_14 k F k' F'

def AuxNs6409 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F],
  IsDomain (TensorProduct k F F)

def auxDef_1248 (Stmt : ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'], Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'],
    AuxNs699 k F → AuxNs699 k' F' → intermediateFieldAlgHomDef_14 k F k' F' → Stmt k F k' F'

def auxDef_9614 : Prop := auxDef_1248 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  aux_sym_2928 k' F' = aux_sym_2928 k F

def algHomComapDef_5 : Prop := auxDef_1248 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ P' : aux_sym_9762 k' F', (∃ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') = P.R ∧
      ∀ f : F, P'.aux_sym_61 (algebraMap F F' f) = P.aux_sym_61 f) ∨
    ∀ f : F, P'.aux_decl_218 0 (algebraMap F F' f)) ∧
  ∀ P : aux_sym_9762 k F, ∃! P' : aux_sym_9762 k' F', P'.R.comap (algebraMap F F') = P.R

def finrankAlgHomComapDef : Prop := auxDef_1248 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  ∀ (E : AuxNs84 k F) (E' : AuxNs84 k' F'),
    (∀ (P : aux_sym_9762 k F) (P' : aux_sym_9762 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P) →
    (∀ P' : aux_sym_9762 k' F', (∀ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') ≠ P.R) → E' P' = 0) →
    Module.finrank k' (aux_sym_2217 k' E') = Module.finrank k (aux_sym_2217 k E)

def derivationAlgHomDef_36 : Prop := auxDef_1248 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ D : Derivation k F F, ∃ D' : Derivation k' F' F',
      ∀ f, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
  ∀ (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    (∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) →
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c)

def auxDef_5780 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [AuxNs699 k F] (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) (f : F),
    (P.aux_sym_166 φ).aux_sym_61 (φ.σ f) = P.aux_sym_61 f ∧ (P.aux_sym_166 φ).val (φ.σ f) = φ.τ (P.val f)

def auxDef_11835 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [AuxNs699 k F], AuxNs1877 k F F' → AuxNs699 k F' ∧ aux_sym_2928 k F' = aux_sym_2928 k F


def auxDef_10702 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (P : aux_sym_9762 k F) (z : F), P.aux_sym_61 z = 1 → Φ.K P = -P.aux_sym_61 (Φ.D z)

def auxDef_4813 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F],
  AuxNs699 k E

def intermediateFieldDef_82 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (L : IntermediateField k F), L ≠ ⊥ → AuxNs699 k L ∧ FiniteDimensional L F

def algHomDef_197 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (P : aux_sym_9762 k F) (f g : F) (c : k),
    Φ.aux_sym_81 P (f + g) = Φ.aux_sym_81 P f + Φ.aux_sym_81 P g ∧ Φ.aux_sym_81 P (algebraMap k F c * f) = c * Φ.aux_sym_81 P f

def auxDef_8813 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (P : aux_sym_9762 k F) (f : F), P.aux_decl_218 (-(Φ.K P)) f → Φ.aux_sym_81 P f = 0

def auxDef_2947 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (P : aux_sym_9762 k F) (z f : F), P.aux_sym_61 z = 1 → P.aux_decl_218 (-(Φ.K P) - 1) f →
    Φ.aux_sym_81 P f = P.val (f * z / Φ.D z)

def auxDef_12901 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (E : AuxNs84 k F), E.aux_sym_377 < 0 → aux_sym_2217 k E = ⊥

def finrankDef_48 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (E : AuxNs84 k F), 2 * (aux_sym_2928 k F : ℤ) - 2 < E.aux_sym_377 →
    (Module.finrank k (aux_sym_2217 k E) : ℤ) = E.aux_sym_377 + 1 - aux_sym_2928 k F

def finrankFinsuppDef : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (E : AuxNs84 k F) (P : aux_sym_9762 k F), 2 * (aux_sym_2928 k F : ℤ) ≤ E.aux_sym_377 →
    Module.finrank k (aux_sym_2217 k (E - Finsupp.single P 1)) + 1 = Module.finrank k (aux_sym_2217 k E)

def finrankDef_60 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (E : AuxNs84 k F), 0 ≤ E.aux_sym_377 → (Module.finrank k (aux_sym_2217 k E) : ℤ) ≤ E.aux_sym_377 + 1

def intermediateFieldDef_28 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P Q : aux_sym_9762 k F), aux_sym_2928 k F = 0 → P ≠ Q →
    ∃ x : F, P.aux_sym_61 x = 1 ∧ Q.aux_sym_61 x = -1 ∧ (∀ R : aux_sym_9762 k F, R ≠ P → R ≠ Q → R.aux_sym_61 x = 0) ∧
      IntermediateField.adjoin k {x} = ⊤

def auxDef_2102 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (A B : AuxNs84 k F) (s t : F), s ∈ aux_sym_2217 k A → t ∈ aux_sym_2217 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : aux_sym_9762 k F, P.aux_sym_61 s + A P = 0 ∨ P.aux_sym_61 t + A P = 0) →
    2 * (aux_sym_2928 k F : ℤ) - 2 < (B - A).aux_sym_377 →
    ∀ f ∈ aux_sym_2217 k (A + B), ∃ u ∈ aux_sym_2217 k B, ∃ v ∈ aux_sym_2217 k B, f = s * u + t * v

def algHomDef_229 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F]
  [AuxNs699 k E] (D : AuxNs84 k F) (D' : AuxNs84 k E),
    (∀ Q : aux_sym_9762 k E, D' Q = (Q.aux_sym_5212 F : ℤ) * D (Q.aux_sym_277 F)) →
    ∀ f : F, algebraMap F E f ∈ aux_sym_2217 k D' ↔ f ∈ aux_sym_2217 k D

def derivationAlgHomDef_3 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
  [Algebra.IsAlgebraic K L] (a : Derivation ℤ K K),
    ∃! A : Derivation ℤ L L, ∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)

def intermediateFieldDerivationAlgHomDef_7 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x : L),
  Transcendental K x → IntermediateField.adjoin K {x} = ⊤ →
    ∀ (a : Derivation ℤ K K) (y : L), ∃ A : Derivation ℤ L L,
      (∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)) ∧ A x = y

structure AuxNs2638 : Prop where
  aux_sym_7194 : auxDef_6758
  aux_sym_3120 : auxDef_4433
  fld_124 : algHomDef_173
  aux_sym_1768 : auxDef_6227
  fld_1474 : auxDef_7035
  aux_sym_7926 : algHomDef_121
  fld_2726 : auxDef_9554
  fld_2902 : auxDef_6839
  fld_1799 : algHomDef_188
  fld_2430 : auxDef_6208
  aux_sym_5160 : intermediateFieldFinrankAlgHomDef_3
  aux_sym_4124 : auxDef_7911
  fld_949 : derivationDef_38
  fld_1753 : auxDef_3804
  aux_sym_3971 : auxDef_4706
  aux_sym_3234 : auxDef_12509
  fld_1093 : auxDef_6064
  fld_2544 : auxDef_7198
  aux_sym_675 : algHomDef_201
  fld_2096 : laurentAlgHomDef_11
  fld_1823 : auxDef_5980
  fld_1145 : algHomFinsetSumDef_5
  fld_264 : derivationAlgHomFinsetDef
  fld_775 : auxDef_1102
  fld_504 : auxDef_6746
  fld_1305 : finsetSumDef_14
  fld_1103 : auxDef_7927
  aux_sym_982 : AuxNs266
  fld_520 : finsetDef_17
  fld_2416 : finsetDef_38
  fld_2777 : finrankFinsetSumDef
  fld_1711 : algHomDef_252
  aux_sym_1956 : auxDef_13867
  fld_606 : normFinsetSumDef
  fld_1410 : polyLinearMapFinsetDef
  fld_2124 : galoisAlgHomDef
  inertia : algHomDef_12
  fld_1290 : algHomDef_171
  aux_sym_5631 : aux_decl_755
  fld_1789 : intermediateFieldDef_39
  fld_1594 : auxDef_7317
  aux_sym_2980 : AuxNs6409
  fld_2046 : auxDef_9614
  aux_sym_3803 : algHomComapDef_5
  fld_2782 : finrankAlgHomComapDef
  fld_1076 : derivationAlgHomDef_36
  fld_2163 : auxDef_5780
  fld_1310 : auxDef_11835
  fld_1197 : auxDef_10702
  fld_2813 : auxDef_4813
  fld_1821 : intermediateFieldDef_82
  fld_2548 : algHomDef_197
  fld_2770 : auxDef_8813
  fld_1124 : auxDef_2947
  fld_544 : auxDef_12901
  fld_1690 : finrankDef_48
  fld_2718 : finrankFinsuppDef
  fld_1456 : finrankDef_60
  fld_1930 : intermediateFieldDef_28
  fld_2876 : auxDef_2102
  fld_2275 : algHomDef_229
  fld_2684 : derivationAlgHomDef_3
  fld_1995 : intermediateFieldDerivationAlgHomDef_7

end aux_sym_5167.AuxNs6291
