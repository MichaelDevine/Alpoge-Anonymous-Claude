import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs9
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Height Module Real aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_279

def aux_sym_6047.aux_sym_57 {n : ℕ} (X : aux_sym_6047 n) {E : Type} [Field E] (val : X.K → E) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (ρ : E →+* L) (x : L), aux_sym_9536 s (ρ ∘ val ∘ X.τ) x → ∃ a, aux_sym_9536 s X.τ a ∧ ρ (val a) = x

namespace System
variable (Q : System) {n : ℕ} (X : aux_sym_6047 n)

def AuxNs1374 (s : ℕ) (x : Fin Q.N → X.K) : Prop := Q.AuxNs32 s ∧ AuxNs4866 s X.τ ∧ Q.auxDef_33 X s x ∧ ∀ z ∈ Q.aux_sym_4531 x,
  X.AuxStruct302 s z.2 ∧ ∀ p ∈ Q.aux_sym_8326, ∃ a, aux_sym_9536 s X.τ a ∧ a ^ Q.wt p = z.2 p

def AuxNs6166 (x : Fin Q.N → X.K) (s m j L : ℕ) (f : X.K) : Prop := ∀ p, ∀ a ≠ (0 : X.K), Q.pow x p ≠ 0 →
  aux_sym_9536 s X.τ a → (∀ (r : ℕ) (t : Fin r → X.K), X.AuxStruct302 s t → (∀ O, AuxNs711 O t → Q.AuxNs1162 x O a) →
    X.AuxNs4408 t m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ z ∈ Q.aux_sym_4531 x, ∀ l, aeval (Q.aux_sym_226 a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : aux_sym_6047 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (b : Y.K), Q.ringHomAevalDef_2 ι x a z l x' z' ∧
        gen (Fin.append x' z') = ⊤ ∧ ι b = Q.pow x p ^ L * a ^ j * f ∧
          Y.auxDef_6705 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') m b

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def galoisNumberFieldAlgHomDef_6 (x : Fin Q.N → F) (x' : Fin Q.N → E) : Prop := Q.aux_decl_954 x' ∧ Q.AuxNs55 x' ∧
  ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁) (_ : IsScalarTower F E E₁)
    (_ : IsGalois F E₁) (ν : E₁), ν ≠ 0 ∧ algebraMap F E₁ ∘ x = Q.aux_sym_226 ν (algebraMap E E₁ ∘ x')

variable (F) in
def AuxNs6688 (x : Fin Q.N → E) (v : FinitePlace E) : Prop := ∃ z ∈ Q.aux_sym_4531 x, ∃ p ∈ Q.aux_sym_8326, z.2 p ≠ 0 ∧
  ∀ a, a ^ Q.wt p = z.2 p → (∀ p', v (Q.aux_sym_226 a⁻¹ z.2 p') ≤ 1) ∧ (∃ l, v (aeval (Q.aux_sym_226 a⁻¹ z.2) (Q.δ z.1 l)) = 1) ∧
    intermediateFieldAlgHomDef_19 F v (Set.range (Fin.append (Q.aux_sym_226 a⁻¹ x) (Q.aux_sym_226 a⁻¹ z.2)))

def auxDef_9204 (x : Fin Q.N → E) (h : ℝ) : Prop := ∃ (a : InfinitePlace E → E) (b : FinitePlace E → E),
  (∀ v, Q.AuxNs4698 x v.1 (a v)) ∧ (∀ v, Q.AuxNs4698 x v.1 (b v)) ∧ {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
    ∑ v : InfinitePlace E, v.mult * log (v (a v)) + ∑ᶠ v : FinitePlace E, log (v (b v)) ≤ h

end System

def numberFieldPlaceDef_3 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (S : Set (FinitePlace F)), Q.AuxNs263 → Q.galoisNumberFieldAlgHomDef_6 x x' → Q.aux_decl_507 x S →
    ∀ v ∉ aux_sym_325 E S, v (Q.W : E) = 1 → Q.AuxNs6688 F x' v

def numberFieldFinrankAlgHomDef_23 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (h : ℝ), Q.AuxNs263 → Q.galoisNumberFieldAlgHomDef_6 x x' → Q.auxDef_9204 x' (finrank F E * h) →
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁), Q.auxDef_9204 (algebraMap F E₁ ∘ x) (finrank F E₁ * h)

def aux_decl_879 : Prop := ∀ (n : ℕ) (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E]
  (τ : Fin n → K) (t : Fin n → E), AlgebraicIndependent ℚ τ → ∃ z : aux_sym_3292 K E, (∀ l, τ l ∈ z.A ∧ z.val (τ l) = t l) ∧
    ∀ e, ¬ aux_sym_6190 e t → ∀ f, aux_sym_9536 e τ f → f ∈ z.A

variable (G G' : ℕ → ℕ)

def auxDef_8132 : Prop := ∀ (g N : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin N → F), N ≤ g →
  ∃ (s n : ℕ) (T : Fin n → Fin N), g ≤ s ∧ n ≤ N ∧ G^[99] s ≤ G' g ∧ ¬ aux_sym_6190 (G^[99] s) (y ∘ T) ∧
    ∀ p, aux_sym_9536 s (y ∘ T) (y p)

def auxDef_4370 : Prop := ∀ (s e n : ℕ) (F : Type) [Field F] [NumberField F] (t : Fin n → F), n < s → s ≤ e →
  ¬ aux_sym_6190 (G e) t → ∃ (X : aux_sym_6047 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : aux_sym_3292 X.K E),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.AuxNs4317 z e ∧ z.val ∘ X.τ = algebraMap F E ∘ t ∧
      X.aux_sym_57 id s ∧ X.aux_sym_57 z.val s

def mvpolyOptionAevalDef_3 : Prop := ∀ (s n : ℕ) (Q : System) (L : Type) [Field L] [CharZero L] (t : Fin n → L) (x : Fin Q.N → L),
  Q.AuxNs32 s → Q.AuxNs263 → n ≤ s → Q.aux_decl_954 x → (∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, aux_sym_388 s P ∧
    aeval (fun o : Option (Fin n) => o.elim (x p) t) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none P) ≠ 0) →
    ∀ S b, Q.AuxNs6072 x S b → ∀ l, aux_sym_9536 (G s) t (b l)

def auxDef_9086 : Prop := ∀ s : ℕ, ∃ s₁, s < s₁ ∧ s₁ ≤ G s ∧ ∀ (n : ℕ) (Q : System) (X : aux_sym_6047 n) (E : Type) [Field E]
  [CharZero E] (z : aux_sym_3292 X.K E) (x : Fin Q.N → X.K), Q.AuxNs32 s → Q.AuxNs263 → n ≤ s → X.AuxStruct302 s x → X.AuxNs4317 z (G s) →
  X.aux_sym_57 id s₁ → X.aux_sym_57 z.val s₁ → Q.aux_decl_954 (z.val ∘ x) → Q.aux_decl_954 x ∧ Q.AuxNs55 x ∧ Q.AuxNs55 (z.val ∘ x) ∧
    (Q.aux_sym_4531 x).encard ≤ G s ∧ Q.aux_sym_4531 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.aux_sym_4531 x ∧
      ∀ w ∈ Q.aux_sym_4531 x, X.AuxStruct302 s₁ w.2 ∧ ∀ p ∈ Q.aux_sym_8326, ∃ a, aux_sym_9536 s₁ X.τ a ∧ a ^ Q.wt p = w.2 p

def auxDef_520 : Prop := ∀ (s e n : ℕ) (Q : System) (F : Type) [Field F] [NumberField F] (x : Fin Q.N → F)
  (p₀ : Fin Q.N) (T : Fin n → Fin Q.N), Q.AuxNs32 s → Q.AuxNs263 → Q.aux_decl_954 x → 0 < Q.wt p₀ → x p₀ ≠ 0 → n ≤ s → s ≤ e →
  (¬ aux_sym_6190 (G e) fun l => Q.pow x (T l) / Q.pow x p₀) →
  (∀ p, aux_sym_9536 s (fun l => Q.pow x (T l) / Q.pow x p₀) (Q.pow x p / Q.pow x p₀)) →
  ∃ (X : aux_sym_6047 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : aux_sym_3292 X.K E) (x' : Fin Q.N → X.K),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.AuxNs4317 z e ∧ Q.AuxNs1374 X (G s) x' ∧
      Q.galoisNumberFieldAlgHomDef_6 x (z.val ∘ x') ∧ Q.aux_sym_4531 (z.val ∘ x') = (fun w => (w.1, z.val ∘ w.2)) '' Q.aux_sym_4531 x'

def auxDef_5033 : Prop := ∀ (s n : ℕ) (Q : System) (X : aux_sym_6047 n) (x : Fin Q.N → X.K) (Γ : Type) [LinearOrder Γ]
  (v : X.K → Γ), Q.AuxNs263 → Q.AuxNs1374 X s x → ∃ (a : X.K) (r : ℕ) (c : Fin r → X.K), a ≠ 0 ∧ aux_sym_9536 s X.τ a ∧
    X.AuxStruct302 s c ∧ (X.AuxStruct302 (G s) fun i => a / c i) ∧ (∀ i, c i ≠ 0 ∧ v a ≤ v (c i)) ∧
    (∀ O, (AuxNs711 O fun i => a / c i) → Q.AuxNs1162 x O a) ∧ ∃ z ∈ Q.aux_sym_4531 x, ∀ p ∈ Q.aux_sym_8326, z.2 p = 0 ∨
      ∃ a', aux_sym_9536 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v a

def auxDef_760 : Prop := ∀ (s n : ℕ) (Q : System) (X : aux_sym_6047 n) (x : Fin Q.N → X.K), Q.AuxNs263 → Q.AuxNs5246 → Q.AuxNs1374 X s x →
  ∃ (m j L : ℕ) (f : X.K), 0 < m ∧ 0 < j ∧ 0 < L ∧ m + j + L ≤ G s ∧ s * m ≤ (s + 1) * j ∧ f ≠ 0 ∧
    aux_sym_9536 (G s) X.τ f ∧ Q.AuxNs6166 X x s m j L f

def numberFieldPlaceDef_11 : Prop := ∀ s : ℕ, ∃ s₁, s ≤ s₁ ∧ s₁ ≤ G s ∧ ∀ (s₂ n m j L : ℕ) (Q : System) (X : aux_sym_6047 n) (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : aux_sym_3292 X.K E) (x : Fin Q.N → X.K) (f : X.K)
  (p : Fin Q.N), Q.AuxNs263 → Q.AuxNs1374 X s x → Q.AuxNs6166 X x s₁ m j L f → s₁ + j + L ≤ s₂ → f ≠ 0 → aux_sym_9536 s₂ X.τ f →
  X.AuxNs4317 z (G s₂) → Q.aux_sym_4531 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.aux_sym_4531 x → Q.pow x p ≠ 0 →
    (∀ v : InfinitePlace E, ∃ a, aux_sym_9536 s X.τ a ∧ Q.AuxNs4698 (z.val ∘ x) v.1 (z.val a) ∧
      X.aux_sym_6738 X.AuxNs4408 z.val (.inl v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ v : FinitePlace E,
    (∃ a, aux_sym_9536 s X.τ a ∧ Q.AuxNs4698 (z.val ∘ x) v.1 (z.val a) ∧
      X.aux_sym_6738 X.AuxNs4408 z.val (.inr v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ (Q.AuxNs6688 F (z.val ∘ x) v →
    ∃ a, aux_sym_9536 s X.τ a ∧ Q.AuxNs4698 (z.val ∘ x) v.1 (z.val a) ∧ X.auxDef_6210 z F v (G s₂) m (Q.pow x p ^ L * a ^ j * f))

def galoisNumberFieldPlaceDef_2 : Prop := ∀ (s n : ℕ) (Q : System) (X : aux_sym_6047 n) (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] [IsGalois F E] (z : aux_sym_3292 X.K E) (x : Fin Q.N → X.K) (S : Set (FinitePlace F)), Q.AuxNs263 →
  Q.AuxNs5246 → Q.AuxNs1374 X s x → X.Over z F s → finrank ℚ E ≤ s → X.AuxNs4317 z (G s) → S.Finite →
  Q.aux_sym_4531 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.aux_sym_4531 x →
  (∀ v ∉ aux_sym_325 E S, v (Q.W : E) = 1 → Q.AuxNs6688 F (z.val ∘ x) v) →
    Q.auxDef_9204 (z.val ∘ x) (finrank F E * ((1 + 1 / (s + 1)) * (primeSum_2 S + log |(discr F : ℝ)|) + G s))

def auxDef_2552 : Prop := numberFieldPlaceAlgHomDef_4 → auxDef_1866 → AuxNs206 → intermediateFieldNumberFieldPlaceDef_2 → numberFieldPlaceDef_3
def auxDef_4649 : Prop := AuxNs1230 → numberFieldPlaceAlgHomDef_4 → auxDef_1866 → AuxNs206 → numberFieldFinrankAlgHomDef_23
def auxDef_1409 : Prop := ∀ G, aux_sym_8606 G → auxDef_8132 G (aux_sym_1727 G)
def auxDef_12081 : Prop := V.AuxNs5957.intermediateFieldDerivationDef_9 → V.AuxNs5957.intermediateFieldDerivationDef_13 → aux_decl_879 → ∀ G G', Lift G G' →
  AuxNs32.AuxNs263 G → auxDef_3752 G → AuxNs1781 G → auxDef_4370 G'
def auxDef_4312 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → mvpolyOptionAevalDef_3 G'
def auxDef_7206 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → AuxNs1781 G → mvpolyOptionAevalDef_3 G → auxDef_9086 G'
def AuxNs691 : Prop := auxDef_1866 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → auxDef_4370 G →
  auxDef_9086 G → auxDef_520 G'
def auxDef_11440 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_5033 G'
def auxDef_3601 : Prop := intermediateFieldRingHomComapDef_2 → auxDef_1866 → ringHomAevalDef_3 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → ringHomDef_186 G →
  auxDef_5033 G → auxDef_1919 G → auxDef_760 G'
def auxDef_3396 : Prop := intermediateFieldRingHomComapDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → auxDef_5033 G → numberFieldPlaceDef_11 G'
def auxDef_7390 : Prop := AuxNs1230 → numberFieldPlaceAlgHomDef_4 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → AuxNs1781 G →
  auxDef_760 G → numberFieldPlaceDef_11 G → galoisNumberFieldPlaceDef_3 G → galoisNumberFieldPlaceDef_2 G'
def auxDef_10010 : Prop := numberFieldPlaceAlgHomDef_4 → numberFieldPlaceDef_3 → numberFieldFinrankAlgHomDef_23 → ∀ G G', aux_sym_8606 G → auxDef_8132 G G' →
  auxDef_520 G → galoisNumberFieldPlaceDef_2 G → auxDef_14184 G'

end aux_sym_5167.aux_sym_7962.Cone
