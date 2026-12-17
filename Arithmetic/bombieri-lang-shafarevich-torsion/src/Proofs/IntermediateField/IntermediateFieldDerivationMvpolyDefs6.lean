import Proofs.Measure.MeasurableMeasureIntegral21
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646

structure aux_decl_954 {N n : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] (G : J → aux_sym_123 N E) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R) : Prop where
  aux_sym_7162 : AuxNs4317 G x
  one : x l = 1
  top : IntermediateField.adjoin E (Set.range x) = ⊤
  frame : aux_sym_9017.AuxStruct153 (x ∘ S) D

def auxDef_7465 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : aux_sym_6570 s N K), AuxNs2921 n d a b F →
  AuxNs6188 n d a b (aux_sym_407 d F)

def auxDef_298 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → aux_sym_123 N E),
  (∀ j, (G j).IsHomogeneous d) → AuxNs6188 n d a b (aux_decl_279 (gen G)) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R), aux_decl_954 G l S x D

def derivationDef_37 (Q : ∀ (N n _d : ℕ) (E R J : Type) [Field E] [Field R] [Algebra E R] (_ : J → aux_sym_123 N E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin N → R) (_ : Fin n → Derivation E R R), Prop) : Prop :=
  ∀ (N n d : ℕ) (E R J : Type) [Field E] [CharZero E] [Field R] [Algebra E R] [Fintype J] (G : J → aux_sym_123 N E) l S
    (x : Fin N → R) D, (∀ j, (G j).IsHomogeneous d) → aux_decl_954 G l S x D → Q N n d E R J G l S x D

def auxDef_2640 : Prop := derivationDef_37 fun _ n d E R _ _ _ _ G _ _ _ _ => ∀ a b, AuxNs6188 n d a b (aux_decl_279 (gen G)) → aux_sym_9017.AuxNs360 E R

def aevalDef_27 : Prop := derivationDef_37 fun N n _ E R _ _ _ _ G l S x D => ∀ a b e γ, AuxNs3658 n a b e (gen G) γ →
  (∀ (k : ℕ) (f : aux_sym_123 N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
    aux_sym_9017.aux_sym_6738 D O (a * k) (aeval x f / aeval x (aux_sym_9676 γ l S) ^ k) 1) ∧ (0 < a → 0 < b → GT.auxDef_13048 E R)

def subalgebraDef_7 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Subalgebra k L), Prop) : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L], B.FG → Q k L B

def auxDef_13400 : Prop := subalgebraDef_7 fun _ L _ _ _ B => Module.Finite B (integralClosure B L)

def derivationDef_26 : Prop := subalgebraDef_7 fun k L _ _ _ B => ∀ D : Derivation k L L, (∀ x ∈ B, D x ∈ B) →
  ∀ x, IsIntegral B x → IsIntegral B (D x)

def aux_sym_8435 : Prop := subalgebraDef_7 fun k L _ _ _ B => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : σ → Derivation k L L) (m : ℕ)
  (g : L), (∀ i, ∀ x ∈ B, D i x ∈ B) → aux_sym_9017.AuxStruct77 D m (fun _ => 1) g → IsIntegral B g

def Integral : Prop := ∀ (N n d a b e q m : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L]
  [Algebra k L] [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → aux_sym_123 N A)
  (γ : aux_decl_973 N n a A) (l : Fin N) (S : Fin n → Fin N) (t : T → L) (y : Fin q → L) (x : I → Fin N → L)
  (D : T ⊕ I × Fin n → Derivation k L L) (g : L), (∀ j, (G j).IsHomogeneous d) → AuxNs3658 n a b e (gen G) γ →
  (∀ i, aux_sym_7508 (gen G) φ (x i) ∧ x i l = 1) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ Set.range fun u : I × Fin N => x u.1 u.2) = ⊤ →
  aux_sym_9017.AuxStruct153 (Sum.elim t fun u => x u.1 (S u.2)) D → aux_sym_9017.AuxStruct77 D m (fun _ => 1) g →
    ∀ (O : ValuationSubring L) (l' : I → Fin N), Over k O → (∀ i, y i ∈ O) →
      (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) →
        g ^ a * (∏ i, eval₂ φ (x i) (aux_sym_9676 γ l S) / x i (l' i) ^ b) ^ m ∈ O

def aevalDef_33 : Prop := derivationDef_37 fun N n _ E _ _ _ _ _ G l S x D => ∀ a b e γ, 0 < a → 0 < b →
  ringHomEvalDef_3 (N - (n + 1)) G → AuxNs3658 n a b e (gen G) γ → ∃ k₀, ∀ k ≥ k₀, ∀ g, aux_sym_9017.AuxStruct77 D (a * k) (fun _ => 1) g →
    ∃ f : aux_sym_123 N E, f.IsHomogeneous (b * k) ∧ aeval x f = g * aeval x (aux_sym_9676 γ l S) ^ k

def AuxNs324 : Prop := ∀ (s N n d a b : ℕ) (k E R : Type) [Field k] [CharZero k] [Field E] [Field R] [Algebra k E]
  [Algebra E R] (F F' : aux_sym_6570 s N E) (l l' : Fin N) (S S' : Fin n → Fin N) (x x' : Fin N → R) D D' (δ : Derivation k E E),
  0 < a → 0 < b → AuxNs2921 n d a b F → AuxNs2921 n d a b F' → aux_decl_954 (aux_sym_6351 d F) l S x D → aux_decl_954 (aux_sym_6351 d F') l' S' x' D' →
    derivationCoeffSumDef δ F = 0 → ∃ Y, derivationCoeffSumDef δ F' = mvpolyMatrixSumDef_6 Y F'

def algHomDef_30 {E R Ω R' : Type} [Field E] [Field R] [Field Ω] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (j : R →+* R') : Prop := (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ c)) ∧
  IntermediateField.adjoin Ω (Set.range j) = ⊤ ∧ Algebra.trdeg Ω R' = Algebra.trdeg E R

def AuxNs6310 : Prop := ∀ (E R : Type) [Field E] [CharZero E] [Field R] [Algebra E R] (r : ℕ) (ψ : Fin r → R),
  aux_sym_9017.AuxNs360 E R → aux_sym_9017.auxDef_6619 E ψ → ∃ s₀, ∀ (L Ω I : Type) [Field L] [Algebra E L] [Field Ω] [Fintype I]
    (ι : I → R →ₐ[E] L) (i j : L →+* Ω) (g : Matrix (Fin r) (Fin r) Ω), s₀ ≤ Fintype.card I → aux_sym_9017.AuxNs216 ι → g.det ≠ 0 →
    (∀ z, ∃ c : Ω, (fun u => j (ι z (ψ u))) = c • g.mulVec fun u => i (ι z (ψ u))) →
      ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' j' : R →+* R'),
        algHomDef_30 (i.comp (algebraMap E L)) i' ∧ algHomDef_30 (j.comp (algebraMap E L)) j'

def ringHomDef_36 : Prop := derivationDef_37 fun _ _ _ E R _ _ _ _ G l S x _ => ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R']
  (φ : E →+* Ω) (j : R →+* R'), aux_sym_9017.AuxNs360 E R → algHomDef_30 φ j → ∃ D', aux_decl_954 (aux_sym_10091 φ G) l S (j ∘ x) D'

def algHomDef_218 (E R : Type) [Field E] [Field R] [Algebra aux_sym_4014 E] [Algebra E R] : Prop := ∀ (r : ℕ) (ψ : Fin r → R),
  aux_sym_9017.auxDef_6619 E ψ → ∃ s₀, aux_sym_9017.auxDef_3532 aux_sym_4014 E R (Fin s₀ × Fin r) fun L _ _ _ _ ι =>
    ∀ w : E, IsAlgebraic (aux_sym_9017.Φ aux_sym_4014 ψ ι) (algebraMap E L w)

def auxDef_1943 : Prop := derivationDef_97 fun _ N n d _ _ _ E _ _ _ _ F => ∀ (R : Type) [Field R] [Algebra E R] (l : Fin N)
  (S : Fin n → Fin N) (x : Fin N → R) D, aux_decl_954 (aux_sym_6351 d F) l S x D → aux_sym_9017.AuxNs360 E R → algHomDef_218 E R

def intermediateFieldMvpolyAevalDef_8 : Prop := ∀ (k K ι κ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] (z : ι → K) (w : κ → K),
  (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) → ∃ (P : MvPolynomial ι k) (l : ℕ), 0 < l ∧
    aeval z P ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O → O.valuation (aeval z P) * aux_sym_9017.ht w O ≤ aux_sym_9017.ht z O ^ l

def AuxNs468 : Prop := aux_sym_9017.auxDef_9744 aux_sym_4014 fun E R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => algHomDef_218 E R → ∀ (q κ : ℕ) (w : Fin q → E),
  ∃ (r M : ℕ) (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra aux_sym_4014 L) (_ : IsScalarTower aux_sym_4014 E L)
    (ι : Fin r → R →ₐ[E] L) (s : L), 0 < M ∧ aux_sym_9017.AuxNs216 ι ∧ s ≠ 0 ∧ ∀ D, aux_sym_9017.AuxStruct153 (k := aux_sym_4014) (aux_sym_9017.Z t y ι) D →
      ∀ i, aux_sym_9017.AuxStruct77 D M (fun _ => 1) (s * (algebraMap E L (aux_sym_62 w i) ^ κ) ^ M)

def AuxNs153 : Prop := aux_sym_9017.auxDef_8161 fun k L σ _ _ _ _ _ _ D => ∀ (M : ℕ) (s : L), 0 < M → ∃ (L' : Type) (_ : Field L')
  (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (D' : σ → Derivation k L' L') (ω : L'),
    FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s ∧ (∀ i x, D' i (algebraMap L L' x) = algebraMap L L' (D i x)) ∧
      ∀ h : L, aux_sym_9017.AuxStruct77 D M (fun _ => 1) (s * h ^ M) → AuxNs315 D' (ω * algebraMap L L' h)

end aux_sym_7646
