import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs
import Proofs.Derivation.DerivationMvpolyPoly12
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial IntermediateField AuxNs Matrix
open aux_sym_10583 (aux_sym_138 aux_sym_79)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 auxDef_3446 Lift aux_sym_7939 auxDef_4243 auxDef_12274 auxDef_13449 auxDef_6681 auxDef_692)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

def AuxStruct325 (f : aux_sym_328 κ 2) (q : aux_sym_7951 κ 2) : Prop := Prime q ∧ AuxNs781 q ∧ ∃ l, 0 < l ∧ q ∣ (f.pow l).pull q
def AuxNs3358 (f : aux_sym_328 κ 2) (A : aux_sym_7951 κ 2) : Prop := AuxNs781 A ∧ ∀ E, Prime E → E ∣ A → ∃ q m, AuxStruct325 f q ∧ E ∣ (f.pow m).pull q
def auxDef_4963 (f : aux_sym_328 κ 2) : Prop := ∀ G : aux_sym_7951 κ 2, G ≠ 0 → ∃ E, Prime E ∧ AuxNs3358 f E ∧ ¬ E ∣ G
def AuxNs848 (f : aux_sym_328 κ 2) : Prop := ∃ (l m : ℕ) (A : Fin 2 → aux_sym_7951 κ 2) (ψ : aux_sym_328 κ 1), 0 < l ∧ 2 ≤ ψ.d ∧
  (∀ i, (A i).IsHomogeneous m) ∧ LinearIndependent κ A ∧ ∀ i, (f.pow l).pull (A i) = bind₁ A (ψ.F i)
structure AuxStruct23 (f : aux_sym_328 κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (u : Ω) : Prop where
  lift : Lift f.F x φ
  alg : IsAlgebraic (adjoin κ (aux_sym_138 x)) u
  aux_sym_6519 : Transcendental κ u
  keep : IsAlgebraic κ⟮u⟯ (φ u)
def up (Ω : Type) [Field Ω] [Algebra κ Ω] (f : aux_sym_328 κ 2) : aux_sym_7951 Ω 2 →ₐ[Ω] aux_sym_7951 Ω 2 := bind₁ fun i => map (algebraMap κ Ω) (f.F i)
def auxDef_76 (f : aux_sym_328 κ 2) (b : ℕ) (q : aux_sym_7951 Ω 2) : Prop :=
  Prime q ∧ AuxNs781 q ∧ ∀ i, ∃ r, AuxNs781 r ∧ r.totalDegree ≤ b ∧ q ∣ up Ω (f.pow i) r
def aux_decl_138 (q : aux_sym_7951 Ω 2) : Set Ω := {c | ∃ α β, c = q.coeff α / q.coeff β}
def Base (x : Fin 3 → Ω) (u : Ω) (y : Fin 3 → κ) : Prop := ∀ P : MvPolynomial (Option (Fin 3)) κ,
  aeval (fun o => o.elim u x) P = 0 → aeval (fun o => o.elim u fun i => algebraMap κ Ω (y i)) P = 0
structure aux_sym_7730 (m : ℕ) (ι : Fin 3 → aux_sym_7951 κ 1) (q : aux_sym_7951 κ 2) : Prop where
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  nz : ∀ t, (∀ i, eval t (ι i) = 0) → t = 0
  prime : Prime q
  on : bind₁ ι q = 0
def aux_sym_283 (ι : Fin 3 → aux_sym_7951 κ 1) (t : Fin 2 → Ω) : Fin 3 → Ω := fun i => aeval t (ι i)
abbrev aux_sym_3077 : Type := Fin 3 ⊕ Fin 2
def AuxNs6196 (P : MvPolynomial aux_sym_3077 κ) (e : ℕ × ℕ) : Prop :=
  P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)) e
def aux_sym_5085 (R : Finset (MvPolynomial aux_sym_3077 κ)) (y : Fin 3 → Ω) (s : Fin 2 → Ω) : Prop := ∀ P ∈ R, aeval (Sum.elim y s) P = 0
structure AuxNs1361 (f : aux_sym_328 κ 2) (l : ℕ) (ψ : aux_sym_328 κ 1) (R : Finset (MvPolynomial aux_sym_3077 κ)) : Prop where
  pos : 0 < l ∧ 2 ≤ ψ.d
  fld_2771 : ∀ P ∈ R, ∃ e, AuxNs6196 P e
  fwd : ∀ (y : Fin 3 → κ) s, aux_sym_5085 R y s → aux_sym_5085 R ((f.pow l).aux_sym_387 y) (ψ.aux_sym_387 s)
  base : ∀ y : Fin 3 → κ, (∀ s, aux_sym_5085 R ((f.pow l).aux_sym_387 y) s) → ∀ s, aux_sym_5085 R y s
def auxDef_10044 (f : aux_sym_328 κ 2) (Y : Set (aux_sym_3077 → κ)) : Prop := ∀ l ψ R (A : Fin 2 → MvPolynomial aux_sym_3077 κ) e, AuxNs1361 f l ψ R →
  (∀ i, AuxNs6196 (A i) e) → (∀ z ∈ Y, aux_sym_5085 R (z ∘ .inl) fun i => eval z (A i)) →
  (∀ z ∈ Y, ∀ s, aux_sym_5085 R (z ∘ .inl) s) ∨ ∃ c : Fin 2 → κ, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * eval z (A i) = 0
def AuxNs534 (Y : Set (aux_sym_3077 → κ)) : Prop := ∀ G : aux_sym_7951 κ 2, AuxNs781 G → ∃ z ∈ Y, eval (z ∘ .inl) G ≠ 0
def aux_sym_4230 (f : aux_sym_328 κ 2) (kt : Subfield κ) (Y : Set (aux_sym_3077 → κ)) : Prop := ∀ A B, AuxNs3358 f A → AuxNs3358 f B →
  A.totalDegree = B.totalDegree → ∀ z ∈ Y, ∀ z' ∈ Y,
    eval (z ∘ .inl) A * eval (z' ∘ .inl) B / (eval (z ∘ .inl) B * eval (z' ∘ .inl) A) ∈ kt

structure AuxNs796 (f : aux_sym_328 κ 2) {P : Type} (p : ℤ → P → Fin 3 → Ω) (φ : ℤ → P → P) (e : ℤ → ℕ) (N : ℤ → Set P → Prop)
    (Z₂ : ℤ → aux_sym_7951 κ 2 → Set P) : Prop where
  ne : ∀ j a, p j a ≠ 0
  app : ∀ j a, ∃ c : Ω, p (j + 1) (φ j a) = c • f.aux_sym_387 (p j a)
  deg : (∀ j, 0 < e j ∧ e j ≤ f.d ^ 2) ∧ ∀ i : ℕ, f.d ^ i ≤ f.d * ∏ l ∈ Finset.range i, e l
  mono : ∀ j s s', s ⊆ s' → N j s' → N j s
  union : ∀ j s s', N j s → N j s' → N j (s ∪ s')
  pre : ∀ j s, N (j + 1) s ↔ N j (φ j ⁻¹' s)
  aux_sym_4418 : ∀ j s, N j s → N (j + 1) (φ j '' s)
  card : ∀ j, N (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ e j}
  inj : ∀ j a a', φ j a = φ j a' → (∃ c : Ω, p j a' = c • p j a) → aeval (p j a) f.aux_sym_211 ≠ 0 → a = a'
  sub : ∀ j A, ∀ a ∈ Z₂ j A, aeval (p j a) A = 0
  mul : ∀ j A B a, AuxNs781 A → AuxNs781 B →
    (a ∈ Z₂ j (A * B) ↔ a ∈ Z₂ j A ∨ a ∈ Z₂ j B ∨ aeval (p j a) A = 0 ∧ aeval (p j a) B = 0)
  pull : ∀ j, ∃ s, N j s ∧ ∀ A, AuxNs781 A → ∀ a ∉ s, (a ∈ Z₂ j (f.pull A) ↔ φ j a ∈ Z₂ (j + 1) A)
  aux_sym_1175 : ∀ j (A B : aux_sym_7951 κ 2), AuxNs781 A → AuxNs781 B → IsRelPrime A B → N j {a | aeval (p j a) A = 0 ∧ aeval (p j a) B = 0}
  sq : ∀ j H, AuxNs781 H → (∀ u, Squarefree ((f.pow u).pull H)) → N j (Z₂ j H)
abbrev aux_sym_2504 (κ : Type) [Field κ] : Type := FractionRing (aux_sym_7951 κ 2)
def aux_sym_53 (A B : aux_sym_7951 κ 2) : aux_sym_2504 κ := algebraMap _ _ A / algebraMap _ _ B
def aux_sym_7579 (κ : Type) [Field κ] : IntermediateField κ (aux_sym_2504 κ) := adjoin κ (Set.range fun i : Fin 3 × Fin 3 => aux_sym_53 (X i.1) (X i.2))
structure AuxNs1704 (f : aux_sym_328 κ 2) (T : Set (aux_sym_7951 κ 2)) (O : IntermediateField κ (aux_sym_2504 κ)) : Prop where
  lt : O < aux_sym_7579 κ
  aux_sym_9845 : ∀ a ∈ aux_sym_7579 κ, IsAlgebraic O a → a ∈ O
  pull : ∀ A B, aux_sym_53 A B ∈ O → aux_sym_53 (f.pull A) (f.pull B) ∈ O
  aux_sym_2756 : ∀ (r m : ℕ) (A : Fin (r + 1) → aux_sym_7951 κ 2), (∀ i, A i ∈ T ∧ A i ≠ 0 ∧ (A i).IsHomogeneous m) → ∑ i, A i = 0 →
    LinearIndependent κ (fun i : Fin r => A i.succ) → ∀ i, aux_sym_53 (A i) (A 0) ∈ O

structure AlgHomStruct4 (f : aux_sym_328 κ 2) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → aux_sym_7951 Ω 1) (q : ℕ → aux_sym_7951 Ω 2) (φ : ℕ → aux_sym_328 Ω 1) : Prop where
  pr : ∀ j, m j ≤ b ∧ aux_sym_7730 (m j) (ι j) (q j)
  step : ∀ j, ∃ c : Ω, ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (map (algebraMap κ Ω) (f.F i))
def One (f : aux_sym_328 κ 2) (ι : Fin 3 → aux_sym_7951 Ω 1) : Prop := ∀ (l : ℕ) (Z : Finset (aux_sym_7951 κ 2)), 0 < l → Z.Nonempty →
  (∀ G ∈ Z, AuxNs781 G) → (∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).aux_sym_387 y) G = 0) →
  ∀ t t' : Fin 2 → Ω, t ≠ 0 → (∀ G ∈ Z, aeval (aux_sym_283 ι t) G = 0 ∧ aeval (aux_sym_283 ι t') G = 0) → ∃ c : Ω, t' = c • t
structure AuxNs1071 (f : aux_sym_328 κ 2) (kt : Subfield κ) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → aux_sym_7951 κ 1) (q : ℕ → aux_sym_7951 κ 2)
    (φ : ℕ → aux_sym_328 κ 1) (Y : ℕ → Set (aux_sym_3077 → κ)) : Prop where
  aux_sym_1457 : AlgHomStruct4 f b m ι q φ
  aux_sym_4140 : ∀ j i, AuxStruct101 kt ((φ j).F i)
  ne : ∀ i j, q i ∣ q j → i = j
  one : ∀ j, One f (ι j)
  aux_sym_10810 : ∀ j, (∀ z ∈ Y j, z ∘ .inl = aux_sym_283 (ι j) (z ∘ .inr)) ∧ ∀ G : aux_sym_7951 κ 1, AuxNs781 G → ∃ z ∈ Y j, eval (z ∘ .inr) G ≠ 0
  fx : ∀ j, auxDef_10044 f (Y j)
structure aux_sym_9917 (f : aux_sym_328 κ 2) (kt : Subfield κ) (h_step_25607 : Subfield Ω) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → aux_sym_7951 Ω 1)
    (q : ℕ → aux_sym_7951 Ω 2) (φ : ℕ → aux_sym_328 Ω 1) : Prop where
  aux_sym_1457 : AlgHomStruct4 f b m ι q φ
  aux_sym_9845 : AuxNs2883 h_step_25607
  aux_sym_4140 : ∀ j i, AuxStruct101 h_step_25607 ((φ j).F i)
  aux_sym_8060 : aux_sym_7939 kt (Subtype.val : h_step_25607 → Ω)
  gen : ∀ G : aux_sym_7951 κ 2, q 0 ∣ map (algebraMap κ Ω) G → G = 0
  one : One f (ι 0)
  fx : ∀ l ψ R (M : Matrix (Fin 2) (Fin 2) Ω), AuxNs1361 f l ψ R → M.det ≠ 0 → (∀ t, aux_sym_5085 R (aux_sym_283 (ι 0) t) (M *ᵥ t)) → ∀ P ∈ R, P = 0
def comp (φ : ℕ → aux_sym_328 Ω 1) : ℕ → aux_sym_328 Ω 1
  | 0 => aux_sym_328.aux_sym_62 Ω 1
  | n + 1 => (comp φ n).auxDef_36 (φ n)
def AuxNs258 (Φ : aux_sym_328 Ω 1) : Prop := ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧
  ∀ t ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M *ᵥ t) Φ.aux_sym_211 = 0

def AuxNs76 (P : ∀ (κ : Type) [Field κ], aux_sym_328 κ 2 → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (f : aux_sym_328 κ 2), 2 ≤ f.d → P κ f
def aux_sym_10 (P : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], aux_sym_328 κ 2 → Prop) : Prop :=
  ∀ (κ Ω : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (f : aux_sym_328 κ 2), 2 ≤ f.d → P κ Ω f

def algHomPrimeDef_11 : Prop := (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ) (f : aux_sym_328 κ N), (∀ p, Prime p → ∃ q, Prime q ∧
    (AuxNs781 p → AuxNs781 q) ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a) ∧ ∀ a b, IsRelPrime a b → IsRelPrime (f.pull a) (f.pull b)) ∧
  aux_sym_10 fun κ Ω _ _ _ f => ∀ x : Fin 3 → Ω, AlgebraicIndependent κ x → (∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a) →
    ∃ φ : Ω →ₐ[κ] Ω, Function.Bijective φ ∧ ∀ l, Lift (f.pow l).F x (φ ^ l)
def auxDef_2537 : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] m (ι : Fin 3 → aux_sym_7951 κ 1) q, aux_sym_7730 m ι q →
  (∀ G, AuxNs781 G → (bind₁ ι G = 0 ↔ q ∣ G)) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (t : Fin 2 → Ω), Transcendental κ (t 0 / t 1) → t 0 / t 1 ∈ adjoin κ (aux_sym_138 (aux_sym_283 ι t))) ∧
  (∀ ι', aux_sym_7730 m ι' q → ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧ ∀ t : Fin 2 → κ, aux_sym_283 ι' t = aux_sym_283 ι (M *ᵥ t)) ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω], aux_sym_7730 m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q)) ∧
  ∀ (f : aux_sym_328 κ 2) (φ : aux_sym_328 κ 1) (ι' : Fin 3 → aux_sym_7951 κ 1) m' (c : κ), (∀ i, (ι' i).IsHomogeneous m') → c ≠ 0 →
    (∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) → ∀ (t t' : Fin 2 → κ) (a a' : κ), φ.aux_sym_387 t' = a • φ.aux_sym_387 t →
      aux_sym_283 ι t' = a' • aux_sym_283 ι t → eval (aux_sym_283 ι t) f.aux_sym_211 ≠ 0 → ∃ a'' : κ, t' = a'' • t
def primeDef_63 : Prop := AuxNs76 fun _ _ f => ∀ q c, Prime q → q.IsHomogeneous 3 → f.pull q ≠ C c * q ^ f.d
def auxDef_5665 : Prop := AuxNs76 fun _ _ f => AuxNs3358 f f.aux_sym_211 → auxDef_4963 f ∨ AuxNs848 f
def auxDef_12057 : Prop := aux_sym_10 fun κ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → AuxStruct23 (f.pow l) x φ u → u ∈ adjoin κ (aux_sym_138 x) → AuxNs848 f
def auxDef_8510 : Prop := aux_sym_10 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  ∃ G : aux_sym_7951 Ω 2, G ≠ 0 ∧ ∀ q, auxDef_76 f b q → eval x q = 0 → q ∣ G
def auxDef_2554 : Prop := aux_sym_10 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  (∀ q, auxDef_76 f b q → eval x q = 0 → (∀ c ∈ aux_decl_138 q, IsAlgebraic (adjoin κ (aux_sym_138 x)) c) ∧ aux_sym_79 κ (aux_decl_138 q) = 1) ∧
  ∀ φ : Ω →ₐ[κ] Ω, (∀ i, φ (x i) = f.aux_sym_387 x i) → Function.Bijective φ → ∃ l, 0 < l ∧ ∀ q, auxDef_76 f b q → eval x q = 0 →
    q ∣ up Ω (f.pow l) (map ((φ ^ l : Ω →ₐ[κ] Ω) : Ω →+* Ω) q) ∧ ∀ c ∈ aux_decl_138 q, (φ ^ l) c ∈ adjoin κ (aux_decl_138 q)
def auxDef_1957 : Prop := aux_sym_10 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ (q : aux_sym_7951 Ω 2), Lift f.F x φ → Prime q → AuxNs781 q → eval x q = 0 →
  aux_sym_79 κ (aux_decl_138 q) = 1 → q ∣ up Ω f (map (φ : Ω →+* Ω) q) → ∀ x', f.aux_sym_387 x' = f.aux_sym_387 x →
    ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = x' ∧ ∀ c ∈ aux_decl_138 q, σ (φ c) = φ c
def auxDef_369 : Prop := aux_sym_10 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ u, AuxStruct23 f x φ u → ∀ y : Fin 3 → κ, Base x u (f.aux_sym_387 y) → Base x u y
def auxDef_6072 : Prop := aux_sym_10 fun _ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → AuxStruct23 (f.pow l) x φ u → auxDef_4963 f
def auxDef_9071 : Prop := AuxNs76 fun κ _ f => ∀ b (E : aux_sym_7951 κ 2), auxDef_76 f b E → AuxNs3358 f E ∨ auxDef_4963 f
def primeFinsetProdDef_4 : Prop := AuxNs76 fun κ _ f => ∀ (T : Set (aux_sym_7951 κ 2)) O E, AuxNs1704 f T O → Prime E → AuxNs781 E → ¬ AuxNs3358 f E →
  (∀ A n u, A ∣ (∏ i ∈ Finset.range u, (f.pow i).pull E) ^ n → A ∈ T) → AuxNs848 f
def primeAevalDef : Prop := aux_sym_10 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ E j, AuxNs796 f p φ e N Z₂ → Prime E →
  E ∣ f.aux_sym_211 → ¬ AuxNs3358 f E → ¬ N j {a | aeval (p j a) E = 0} → ∃ b, auxDef_76 f b E
def auxDef_9718 : Prop := AuxNs76 fun _ _ f => ∀ kt Y, AuxNs2883 kt → auxDef_4963 f → AuxNs534 Y → aux_sym_4230 f kt Y → auxDef_3446 kt f.d f.F ∨ AuxNs848 f
def auxDef_9389 : Prop := aux_sym_10 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ O kt Y, AuxNs796 f p φ e N Z₂ →
  AuxNs1704 f {A | ∀ j, N j {a | aeval (p j a) A = 0}} O → AuxNs2883 kt → AuxNs534 Y → aux_sym_4230 f kt Y → auxDef_10044 f Y → auxDef_3446 kt f.d f.F
def aux_sym_8992 : Prop := AuxNs76 fun κ _ f => ∀ kt b m ι q φ Y, AuxNs2883 kt → AuxNs1071 f kt b m ι q φ Y → ∃ (Ω : Type) (_ : Field Ω)
  (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (h_step_25607 : Subfield Ω), ∃ m ι q φ, aux_sym_9917 f kt h_step_25607 b m ι q φ
def auxDef_12860 : Prop := aux_sym_10 fun _ Ω _ _ _ f => ∀ kt (h_step_25607 : Subfield Ω) b m ι q φ, aux_sym_9917 f kt h_step_25607 b m ι q φ → ∃ n, AuxNs258 (comp φ n)
def auxDef_4007 : Prop := aux_sym_10 fun _ Ω _ _ _ f => ∀ kt (h_step_25607 : Subfield Ω) b m ι q φ n, AuxNs2883 kt → aux_sym_9917 f kt h_step_25607 b m ι q φ →
  AuxNs258 (comp φ n) → auxDef_3446 kt f.d f.F

def auxDef_2280 : Prop := algHomPrimeDef_11 → primeDef_63 → auxDef_5665
def auxDef_6466 : Prop := algHomPrimeDef_11 → auxDef_12057
def auxDef_9898 : Prop := algHomPrimeDef_11 → auxDef_8510
def auxDef_2288 : Prop := algHomPrimeDef_11 → auxDef_8510 → auxDef_2554
def auxDef_765 : Prop := algHomPrimeDef_11 → auxDef_1957 → auxDef_369
def auxDef_9524 : Prop := algHomPrimeDef_11 → auxDef_4243 → auxDef_369 → auxDef_6072
def auxDef_7531 : Prop := algHomPrimeDef_11 → auxDef_2554 → auxDef_6072 → auxDef_9071
def auxDef_309 : Prop := algHomPrimeDef_11 → auxDef_12057 → primeFinsetProdDef_4
def auxDef_10894 : Prop := algHomPrimeDef_11 → primeAevalDef
def auxDef_9095 : Prop := algHomPrimeDef_11 → auxDef_13449 → auxDef_12057 → auxDef_9718
def auxDef_5049 : Prop := auxDef_5665 → auxDef_9071 → primeFinsetProdDef_4 → primeAevalDef → auxDef_9718 → auxDef_9389
def aux_decl_589 : Prop := auxDef_2537 → aux_sym_8992
def auxDef_8840 : Prop := algHomPrimeDef_11 → auxDef_2537 → auxDef_2554 → auxDef_1957 → auxDef_12860
def auxDef_11216 : Prop := algHomPrimeDef_11 → auxDef_2537 → auxDef_2554 → auxDef_369 → auxDef_12274 → auxDef_692 → auxDef_4007

end
end aux_sym_10004.AuxNs3998
