import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly30
import Proofs.NumberField.NumberFieldMvpolyMatrix68
import Proofs.General.AuxLemmas371
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.C
open MvPolynomial Module Matrix aux_sym_10004.AuxNs3998
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372)
noncomputable section

abbrev aux_sym_5412 (N : ℕ) : Type := AuxNs.aux_sym_328 aux_sym_7787 N
abbrev aux_sym_123 (N : ℕ) : Type := aux_sym_7951 aux_sym_7787 N
abbrev auxDef_7064 (N : ℕ) : Type := Fin (N + 1) → aux_sym_7787
def AuxStruct28 (f : aux_sym_5412 2) (y : auxDef_7064 2) : Prop := ∃ (m n : ℕ) (c : aux_sym_7787), m < n ∧ f.aux_sym_387^[n] y = c • f.aux_sym_387^[m] y
def aux_sym_6424 (f : aux_sym_5412 2) (g : GL (Fin 3) aux_sym_7787) (U : ℝ) : Prop := ∀ y, AuxStruct28 f y → aux_decl_372 (g.1 *ᵥ y) ≤ U
def aux_decl_427 (A : aux_sym_123 2) : ℝ := aux_decl_372 fun α : A.support => A.coeff α
def aux_sym_10453 (f : aux_sym_5412 2) (H : ℝ) : Prop := 2 ≤ f.d ∧ 1 ≤ H ∧ aux_sym_6424 f 1 H ∧ ∀ i α, aux_decl_372 ![1, (f.F i).coeff α] ≤ H
def aux_sym_789 (k : ℕ) (A : aux_sym_123 2) : Prop := AuxNs781 A ∧ A.totalDegree ≤ k
def aux_sym_10576 (e : ℕ) (A : Fin 2 → aux_sym_123 2) : Prop := ∀ i, (A i).IsHomogeneous e
def aux_sym_4373 (f : aux_sym_5412 2) (e : ℕ) (A : Fin 2 → aux_sym_123 2) (ψ : aux_sym_5412 1) : Prop := aux_sym_10576 e A ∧ ψ.d = f.d ∧ ∀ i, f.pull (A i) = bind₁ A (ψ.F i)
def aux_sym_2032 {κ : Type} [Field κ] (A B : Fin 2 → aux_sym_7951 κ 2) : Prop := ¬ AlgebraicIndependent κ ![aux_sym_53 (A 0) (A 1), aux_sym_53 (B 0) (B 1)]
def aux_sym_235 (k : ℕ) (ι : Fin 3 → aux_sym_123 1) (A : Fin 2 → aux_sym_123 2) : Prop := ∃ (k' : ℕ) (a : Fin 2 → aux_sym_123 1), k' ≤ k ∧ a ≠ 0 ∧
  (∀ i, (a i).IsHomogeneous k') ∧ ∑ i, a i * bind₁ ι (A i) = 0
def aux_sym_4529 (ι : Fin 3 → aux_sym_123 1) (A : aux_sym_123 2) : Set aux_sym_918 := {a | eval (aux_sym_283 ι a.rep) A = 0}
def AuxNs3719 (ι : Fin 3 → aux_sym_123 1) (t : auxDef_7064 1) : Prop := ¬ LinearIndependent aux_sym_7787 fun (s : Fin 2) (i : Fin 3) => eval t (pderiv s (ι i))
def AuxNs5337 (f : aux_sym_5412 2) (E : aux_sym_123 2) (L : ℕ) : Prop := Prime E ∧ AuxNs781 E ∧
  ∀ s t, s < t → t ≤ L → ∀ V, Prime V → E ∣ (f.pow s).pull V → ¬ E ∣ (f.pow t).pull V
def AuxNs391 (β : ℕ) (E : Fin 4 → aux_sym_123 2) : Prop := (∀ i, Prime (E i) ∧ aux_sym_789 β (E i)) ∧ ∀ i j, E i ∣ E j → i = j
def AuxNs4464 (f : aux_sym_5412 2) (J β : ℕ) (H : ℝ) : Prop := ∃ E V : Fin 4 → aux_sym_123 2, AuxNs391 β E ∧
  ∀ i, aux_sym_789 β (V i) ∧ aux_decl_427 (V i) ≤ H ∧ E i ∣ (f.pow J).pull (V i)
def aux_sym_8252 {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (f : AuxNs.aux_sym_328 κ 2) (b n : ℕ) (q : aux_sym_7951 Ω 2) : Prop :=
  AuxNs781 q ∧ ∀ i ≤ n, ∃ r, AuxNs781 r ∧ r.totalDegree ≤ b ∧ q ∣ aux_sym_10004.AuxNs3998.up Ω (f.pow i) r
structure AuxStruct242 (E : Fin 4 → aux_sym_123 2) (e r : ℕ) (M : Fin (r + 3) → aux_sym_123 2) : Prop where
  mon : ∀ k, ∃ (c : aux_sym_7787) (a : Fin 4 → ℕ), c ≠ 0 ∧ M k = C c * ∏ i, E i ^ a i
  hom : ∀ k, (M k).IsHomogeneous e
  sum : ∑ k, M k = 0
  ind : LinearIndependent aux_sym_7787 fun k : Fin (r + 2) => M k.succ
def aux_sym_105 {r : ℕ} (M : Fin (r + 3) → aux_sym_123 2) : Fin 2 → aux_sym_123 2 := ![M 1, M 2]
def aux_sym_6817 (A : Fin 2 → aux_sym_123 2) (G : aux_sym_123 2) : aux_sym_123 2 := (of fun i j : Fin 3 => pderiv j (![A 0, A 1, G] i)).det
def aux_sym_4002 (A H : Fin 2 → aux_sym_123 2) : Fin 2 → aux_sym_123 2 := ![aux_sym_6817 A (H 0) * H 1, aux_sym_6817 A (H 1) * H 0]
def auxDef_8210 (A : Fin 2 → aux_sym_123 2) (E : aux_sym_123 2) : Prop := ∃ c : Fin 2 → aux_sym_7787, c ≠ 0 ∧ E ∣ ∑ i, c i • A i
def AuxNs1722 (A H : Fin 2 → aux_sym_123 2) : Prop := (∀ i, Prime (H i) ∧ AuxNs781 (H i) ∧ ¬ H i ∣ aux_sym_6817 A (H i)) ∧ ¬ H 0 ∣ H 1

def ex (δ : ℕ) : ℕ := T (220 * δ) δ
structure AuxStruct54 (δ n : ℕ) : Type 1 where
  K : Type
  [aux_sym_4696 : Field K]
  [aux_sym_1319 : NumberField K]
  f : aux_sym_10004.AuxNs1847 K δ
  σ : K →+* aux_sym_7787
  (D J : ℕ)
  C : aux_sym_10004.MvpolyRingHomEvalStruct f σ n D (n * (finrank ℚ K * D) ^ ex δ) (3 * J)
  g : GL (Fin 3) aux_sym_7787
  (U τ : ℝ)
  aux_sym_7269 : n * D ^ ex δ ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : aux_sym_10004.Flat f σ g U
  low : ∀ j ≤ 3 * J, aux_sym_10004.AuxNs1402 τ (C.X j)
  aux_sym_8494 : ¬ ∃ g', aux_sym_10004.Flat f σ g' (n * (D : ℝ) ^ ex δ * (τ + U / (δ : ℝ) ^ J))
attribute [instance] AuxStruct54.aux_sym_4696 AuxStruct54.aux_sym_1319
structure AuxStruct76 (f : aux_sym_5412 2) (R : ℕ) where
  m : ℕ → ℕ
  ι : ℕ → Fin 3 → aux_sym_123 1
  q : ℕ → aux_sym_123 2
  φ : ℕ → aux_sym_5412 1
  pr : ∀ j, aux_sym_7730 (m j) (ι j) (q j)
  step : ∀ j < R, (φ j).d * m (j + 1) = f.d * m j ∧ (φ j).d ≤ f.d ^ 2 ∧
    ∃ c : aux_sym_7787, c ≠ 0 ∧ ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (f.F i)
  ne : ∀ i ≤ R, ∀ j ≤ R, q i ∣ q j → i = j
structure aux_sym_2554 (f : aux_sym_5412 2) (n J : ℕ) extends AuxStruct76 f (3 * J) where
  D : ℕ
  (U θ : ℝ)
  X : ℕ → Set (auxDef_7064 1)
  aux_sym_10448 : aux_sym_10453 f U
  le : ∀ j ≤ 3 * J, m j ≤ D
  aux_sym_7269 : n * D ^ ex f.d ≤ f.d ^ J
  pos : 1 ≤ θ
  gen : ∀ j ≤ 3 * J, aux_sym_10004.AuxStruct27 (n * D) (X j)
  maps : ∀ j < 3 * J, ∀ t ∈ X j, ∃ c : aux_sym_7787, c ≠ 0 ∧ c • (φ j).aux_sym_387 t ∈ X (j + 1)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, aux_decl_372 t ≤ θ
  t1 : ∀ j ≤ 2 * J, ∀ (k : ℕ) V, aux_sym_789 k V → aux_decl_427 V ≤ k * U → ¬ q (j + J) ∣ V → ∀ t,
    eval (aux_sym_283 (ι j) t) ((f.pow J).pull V) = 0 → aux_decl_372 t ≤ (k + 2) ^ 3 * θ
  t2 : ∀ i ≤ 2 * J, ∀ j ≤ 2 * J, i ≠ j → ∀ t, eval (aux_sym_283 (ι j) t) (q i) = 0 → aux_decl_372 t ≤ θ
  aux_sym_9222 : ∀ j ≤ 2 * J, ∀ k ≤ J, ∀ t, AuxNs3719 (fun i => bind₁ (ι j) ((f.pow k).F i)) t → aux_decl_372 t ≤ θ
  one : ∀ j ≤ 3 * J, ∀ (l k : ℕ) (G : aux_sym_123 2) (Z : Set (auxDef_7064 2)), 0 < l → aux_sym_789 k G → k * f.d ^ l ≤ n → (∀ y ∈ Z, eval y G = 0) →
    (∀ y ∈ Z, ∀ c : aux_sym_7787, c • y ∈ Z) → (∀ y, y ∈ Z ↔ (f.pow l).aux_sym_387 y ∈ Z) → {a : aux_sym_918 | aux_sym_283 (ι j) a.rep ∈ Z}.Subsingleton
  fx : ∀ l e A ψ, 0 < l → T 40 (f.d + l + e) ≤ n → aux_sym_4373 (f.pow l) e A ψ → ∀ j ≤ 3 * J, aux_sym_235 0 (ι j) A
  aux_sym_8494 : ∀ g, ¬ aux_sym_6424 f g (n * D * θ)
def aux_sym_2554.aux_sym_6522 {f n J} (c : aux_sym_2554 f n J) (k : ℕ) (A : Fin 2 → aux_sym_123 2) (j : ℕ) : Prop :=
  aux_sym_10004.aux_sym_10349 k (c.X j) fun t => aux_decl_372 (fun i => eval (aux_sym_283 (c.ι j) t) (A i)) ≤ k * c.D * c.θ

def auxDef_10044 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ n D m l e : ℕ) (f : aux_sym_10004.AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (C : aux_sym_10004.aux_sym_5591 σ m)
  (X : Set (aux_sym_10004.auxDef_270 K 1)) (F : aux_sym_5412 2) A ψ, 2 ≤ δ → F.d = δ → (∀ i, F.F i = map σ (f.F i)) → m ≤ D →
  aux_sym_10004.AuxStruct27 (n * (finrank ℚ K * D) ^ 1100) X → (∀ t ∈ X, f.AuxStruct28 fun i => eval t (C.ι i)) → 0 < l → T 40 (δ + l + e) ≤ n →
  aux_sym_4373 (F.pow l) e A ψ → aux_sym_235 0 (fun i => map σ (C.ι i)) A
def aux_sym_5368 : Prop := ∀ δ n, 2 ≤ δ → T 30 δ ≤ n → ∀ d : AuxStruct54 δ (n * n), ∃ f : aux_sym_5412 2, f.d = δ ∧ Nonempty (aux_sym_2554 f n d.J)
def auxDef_10406 : Prop := ∀ f R (c : AuxStruct76 f R) j k, j + k ≤ R → (comp (fun i => c.φ (j + i)) k).d * c.m (j + k) = f.d ^ k * c.m j ∧
  ∃ a : aux_sym_7787, a ≠ 0 ∧ ∀ i, (comp (fun i => c.φ (j + i)) k).pull (c.ι (j + k) i) = C a * bind₁ (c.ι j) ((f.pow k).F i)
def aux_sym_605 : Prop := ∀ (F : aux_sym_5412 2) (Φ : aux_sym_5412 1) m ι q (ι' : Fin 3 → aux_sym_123 1) (a : aux_sym_7787), aux_sym_7730 m ι q → a ≠ 0 →
  (∀ i, Φ.pull (ι' i) = C a * bind₁ ι (F.F i)) → (aux_sym_4529 ι F.aux_sym_211).Subsingleton → Φ.d < 2 * m
def aux_sym_4211 : Prop := ∀ (κ : Type) [Field κ] (e : ℕ) (A B : Fin 3 → aux_sym_7951 κ 2) (d : Fin 3 → ℕ), (∀ i, d i ≤ e ∧ B i ≠ 0 ∧
  (A i).IsHomogeneous (d i) ∧ (B i).IsHomogeneous (d i)) → ∃ R : MvPolynomial (Fin 3) κ, R ≠ 0 ∧ R.totalDegree ≤ T 2 e ∧
    aeval (fun i => aux_sym_53 (A i) (B i)) R = 0
def auxDef_3543 : Prop := ∀ e d d' A B, d ≤ e → d' ≤ e → aux_sym_10576 d A → aux_sym_10576 d' B → ¬ aux_sym_2032 A B → ∃ G, aux_sym_789 (T 4 e) G ∧
  ∀ m ι q k, aux_sym_7730 m ι q → ¬ q ∣ G → aux_sym_235 k ι A → aux_sym_235 k ι B → m ≤ T 4 e * k
def linIndepPrimeDef : Prop := ∀ (f : aux_sym_5412 2) e P, 2 ≤ f.d → aux_sym_10576 e P → LinearIndependent aux_sym_7787 P → aux_sym_2032 P (fun i => f.pull (P i)) →
  (∃ e' ≤ e, ∃ A ψ, aux_sym_4373 f e' A ψ ∧ ∃ (ρ : aux_sym_5412 1) (h : aux_sym_123 2), ∀ i, P i = h * bind₁ A (ρ.F i)) ∧
    (Prime (P 0) → ∃ ψ, aux_sym_4373 f e P ψ)
def auxDef_2992 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k₀ : Subfield k) (f : AuxNs.aux_sym_328 k 2) (e : ℕ)
  (P : Fin 2 → aux_sym_7951 k 2) (Y : Set (Fin 3 → k)), aux_sym_10004.AuxNs6173.AuxNs2883 k₀ → 2 ≤ f.d → (∀ i, (P i).IsHomogeneous e) →
  ¬ aux_sym_2032 P (fun i => f.pull (P i)) → aux_sym_10004.AuxStruct27 (T 4 (e + f.d)) Y →
  (∀ y ∈ Y, ∀ i ≤ 2, ∃ a ∈ k₀, eval (f.aux_sym_387^[i] y) (P 0) = a * eval (f.aux_sym_387^[i] y) (P 1)) → aux_sym_10004.AuxNs6173.auxDef_3446 k₀ f.d f.F
def auxDef_10884 : Prop := ∀ (f : aux_sym_5412 2) (H : ℝ), 2 ≤ f.d → 1 ≤ H → (∀ i α, aux_decl_372 ![1, (f.F i).coeff α] ≤ H) → aux_sym_6424 f 1 ((T 10 f.d : ℕ) * H)
def evalDef_34 : Prop := ∀ (f : aux_sym_5412 2) e P (Y : Set (auxDef_7064 2)) (H : ℝ), 2 ≤ f.d → 1 ≤ H → aux_sym_10576 e P → ¬ aux_sym_2032 P (fun i => f.pull (P i)) →
  aux_sym_10004.AuxStruct27 (T 6 (e + f.d)) Y → (∀ y ∈ Y, ∀ i ≤ 2, aux_decl_372 (fun s => eval (f.aux_sym_387^[i] y) (P s)) ≤ H) →
    ∃ g, aux_sym_6424 f g ((T 50 (e + f.d) : ℕ) * H)
def linIndepDef_7 : Prop := ∀ f n J (c : aux_sym_2554 f n J) l e P, 0 < l → T 40 (f.d + l + e) ≤ n → aux_sym_10576 e P → LinearIndependent aux_sym_7787 P →
  aux_sym_2032 P (fun i => (f.pow l).pull (P i)) → ∀ j ≤ 3 * J, aux_sym_235 0 (c.ι j) P
def auxDef_14138 : Prop := ∀ f n J (c : aux_sym_2554 f n J) l e k P (S : Finset ℕ), 0 < l → T 60 (f.d + l + e + k) ≤ n → aux_sym_10576 e P →
  LinearIndependent aux_sym_7787 P → T 10 (f.d + l + e) < ∑ j ∈ S, c.m j → (∀ j ∈ S, j + 2 * l ≤ 3 * J ∧ ∀ i ≤ 2, c.aux_sym_6522 k P (j + i * l)) →
    ∀ j ≤ 3 * J, aux_sym_235 0 (c.ι j) P
def auxDef_1578 : Prop := ∀ β E, AuxNs391 β E → ∃ e r M, e + r ≤ T 4 β ∧ AuxStruct242 E e r M
def auxDef_7219 : Prop := ∀ (τ : Type) [Fintype τ] (N : ℕ) (G : τ → aux_sym_123 1) (H : ℝ), 0 ≤ H → (∀ k, G k ≠ 0 ∧ (G k).IsHomogeneous N ∧
  ∀ t, eval t (G k) = 0 → aux_decl_372 t ≤ H) → ∃ a : τ → aux_sym_7787, (∀ k, a k ≠ 0 ∧ ∀ α, aux_decl_372 ![1, a k * (G k).coeff α] ≤ N * (H + 1)) ∧
    ∀ t, aux_decl_372 (fun k => a k * eval t (G k)) ≤ Fintype.card τ * N * (H + aux_decl_372 t + 1)
def evalDef_27 : Prop := ∀ E e r M (Y : Set (auxDef_7064 2)) (a : Fin (r + 3) → aux_sym_7787) (H : ℝ), AuxStruct242 E e r M → aux_sym_10004.AuxStruct27 e Y → 1 ≤ H → (∀ k, a k ≠ 0) →
  (∀ y ∈ Y, aux_decl_372 (fun k => a k * eval y (M k)) ≤ H) → ∀ y ∈ Y, aux_decl_372 (fun s => eval y (aux_sym_105 M s)) ≤ (r + 5) ^ 3 * H
def aux_sym_1358 : Prop := ∀ b m ι q, aux_sym_7730 m ι q → aux_sym_8248 (T 20 b) 1 ≤ m → ∀ A, aux_sym_789 b A →
  (∀ B, aux_sym_789 b B → IsRelPrime A B → (aux_sym_4529 ι A ∩ aux_sym_4529 ι B).encard ≤ (8 * m : ℕ)) ∧
    (Squarefree A → {a : aux_sym_918 | auxDef_9118 (bind₁ ι A) a.rep}.encard ≤ (8 * m : ℕ))
def AuxStruct76.aux_sym_1456 {f R} (c : AuxStruct76 f R) (L j₀ : ℕ) : Prop :=
  L ≤ j₀ ∧ j₀ + L ≤ R ∧ aux_sym_8248 (T 25 L) 1 ≤ c.m j₀ ∧ ∀ i ≤ L, c.m (j₀ + i) ≤ f.d * c.m j₀
structure aux_sym_10933 {f R} (c : AuxStruct76 f R) (j₀ w b u : ℕ) (N : ℕ → ℕ → Set aux_sym_918 → Prop) (φ : ℕ → aux_sym_918 → aux_sym_918) : Prop where
  app : ∀ j < j₀ + w, ∀ a, ∃ x : aux_sym_7787, aux_sym_283 (c.ι (j + 1)) (φ j a).rep = x • f.aux_sym_387 (aux_sym_283 (c.ι j) a.rep)
  mono : ∀ k k' j s s', k ≤ k' → s ⊆ s' → N k j s' → N k' j s
  union : ∀ k k' j s s', N k j s → N k' j s' → N (k + k') j (s ∪ s')
  pre : ∀ k, ∀ j < j₀ + w, ∀ s, N k (j + 1) s → N (f.d * k) j (φ j ⁻¹' s)
  aux_sym_4418 : ∀ k, ∀ j < j₀ + w, ∀ s, N k j s → N (f.d * k) (j + 1) (φ j '' s)
  card : ∀ j < j₀ + w, j₀ ≤ j → N 1 (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ (c.φ j).d}
  inj : ∀ j < j₀ + w, ∀ a a', φ j a = φ j a' → (∃ x : aux_sym_7787, aux_sym_283 (c.ι j) a'.rep = x • aux_sym_283 (c.ι j) a.rep) → a ∉ aux_sym_4529 (c.ι j) f.aux_sym_211 → a = a'
  pull : ∀ j < j₀ + w, j₀ ≤ j → ∃ s, N 1 j s ∧ ∀ A, AuxNs781 A → ∀ a ∉ s,
    (auxDef_9118 (bind₁ (c.ι j) (f.pull A)) a.rep ↔ auxDef_9118 (bind₁ (c.ι (j + 1)) A) (φ j a).rep)
  aux_sym_1175 : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A B, aux_sym_789 b A → aux_sym_789 b B → IsRelPrime A B → N 1 j (aux_sym_4529 (c.ι j) A ∩ aux_sym_4529 (c.ι j) B)
  sq : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A, aux_sym_789 b A → Squarefree ((f.pow u).pull A) → N 1 j {a | auxDef_9118 (bind₁ (c.ι j) A) a.rep}
def auxDef_6409 : Prop := ∀ f R (c : AuxStruct76 f R) L j₀ w b ω, 2 ≤ f.d → c.aux_sym_1456 L j₀ → f.d + w + b + ω + 5 ≤ L →
  ∃ φ, aux_sym_10933 c j₀ w b (ω + 5) (fun k j s => ω * s.encard ≤ (k * c.m j : ℕ)) φ
def aux_sym_5200 : Prop := ∀ f R (c : AuxStruct76 f R) ω L j₀ j E, 2 ≤ f.d → T (200 * f.d) (f.d + ω) ≤ L → c.aux_sym_1456 L j₀ → j₀ ≤ j → j ≤ j₀ + 4 →
  AuxNs5337 f E L → E ∣ f.aux_sym_211 → (c.m j : ℕ∞) < ω * (aux_sym_4529 (c.ι j) E).encard → ∃ B, T 40 (B + f.d) ≤ L ∧ aux_sym_8252 f B (T 40 (B + f.d)) E
def aux_sym_10471 : Prop := ∀ f R (c : AuxStruct76 f R) j E, 2 ≤ f.d → j + 4 ≤ R → AuxNs5337 f E 4 → E ∣ f.aux_sym_211 → T 30 f.d ≤ c.m j →
  (∀ i ≤ 4, (T 20 f.d : ℕ) * (aux_sym_4529 (c.ι (j + i)) E).encard ≤ c.m (j + i)) →
    ∃ e ≤ T 10 f.d, ∃ P, aux_sym_10576 e P ∧ LinearIndependent aux_sym_7787 P ∧ aux_sym_2032 P fun i => f.pull (P i)
def auxDef_4493 : Prop := aux_sym_10 fun κ Ω _ _ _ f => ∀ b (q : aux_sym_7951 Ω 2), Prime q → aux_sym_8252 f b (T 10 (b + f.d)) q →
  (∃ a ∈ aux_decl_138 q, Transcendental κ a) → auxDef_76 f b q
def auxDef_4761 : Prop := ∀ f (H : ℝ) B E J, aux_sym_10453 f H → AuxNs5337 f E (T 40 (B + f.d)) → aux_sym_8252 f B (T 40 (B + f.d)) E →
  AuxNs4464 f J B ((T 50 (B + f.d) : ℕ) * H)
def evalDef_26 : Prop := ∀ f (H : ℝ) L J, aux_sym_10453 f H → 4 ≤ J → (∀ E, E ∣ f.aux_sym_211 → ¬ AuxNs5337 f E L) →
  AuxNs4464 f J (T 5 (L + f.d)) ((T 32 (L + f.d) : ℕ) * H) ∨ ∃ G, aux_sym_789 (T 3 f.d) G ∧ f.aux_sym_211 ∣ G ∧ ∀ y, eval y G = 0 ↔ eval (f.aux_sym_387 y) G = 0
def aux_sym_6087 : Prop := ∀ f n J (c : aux_sym_2554 f n J) β j, f.d ≤ β → T 80 β ≤ n → j + 15 * β ≤ 2 * J → AuxNs4464 f J β (β * c.U) →
  T 20 β ≤ c.m j → False
def auxDef_9921 : Prop := ∀ f n J (c : aux_sym_2554 f n J) j₀, T (300 * f.d) f.d ≤ n → j₀ ≤ J → ¬ c.aux_sym_1456 (T (220 * f.d) f.d) j₀
def AuxStruct76.AuxStruct17 {f R} (c : AuxStruct76 f R) (G : aux_sym_123 2) (i j : ℕ) : Prop := i ≠ j ∧ ∃ y, eval y (c.q i) = 0 ∧ eval y (c.q j) = 0 ∧ eval y G ≠ 0
def auxDef_8244 : Prop := ∀ m (ι : Fin 3 → aux_sym_123 1) q (y : auxDef_7064 2), aux_sym_7730 m ι q → eval y q = 0 → ∃ t, aux_sym_283 ι t = y
def auxDef_10349 : Prop := ∀ f n J (c : aux_sym_2554 f n J) (a : Fin 4 → ℕ) e r M j (S : Finset ℕ), AuxStruct242 (c.q ∘ a) e r M → e ≤ n → (∀ i, a i ≤ 2 * J) →
  j ≤ 2 * J → e < S.card → (∀ i ∈ S, i ≤ 2 * J ∧ c.AuxStruct17 (∏ k, c.q (a k)) i j) →
    c.aux_sym_6522 (T 5 (e + r)) (aux_sym_105 M) j ∧ ¬ ∀ i ≤ 3 * J, aux_sym_235 0 (c.ι i) (aux_sym_105 M)
def auxDef_1768 : Prop := ∀ f R (c : AuxStruct76 f R) Q j₀ w G (S : Finset ℕ), f.d ≤ Q → T 40 Q ≤ w → j₀ + w ≤ R → aux_sym_789 Q G → w ≤ Q * S.card →
  (∀ j ∈ S, j₀ ≤ j ∧ j < j₀ + w ∧ c.m j ≤ Q ∧ ¬ c.q j ∣ G ∧ {i | i ∈ S ∧ c.AuxStruct17 G i j}.ncard ≤ Q) →
  ∃ a ∈ S, ∃ a' ∈ S, ∃ l ≤ T 10 Q, 0 < l ∧ a ≠ a' ∧ c.m a = c.m a' ∧
    aux_sym_2032 ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def primeEvalDef : Prop := ∀ (f : aux_sym_5412 2) e A ψ, aux_sym_4373 f e A ψ → IsRelPrime (A 0) (A 1) → 0 < e → (∃ H, AuxNs1722 A H ∧ ∀ i, H i ∣ (f.pow 2).aux_sym_211) ∨
  ∃ H, aux_sym_789 (3 * f.d) H ∧ (∀ y, eval y H = 0 ↔ eval (f.aux_sym_387 y) H = 0) ∧ ∀ k E, Prime E → E ∣ (f.pow k).aux_sym_211 → E ∣ H ∨ auxDef_8210 A E
def aux_sym_5880 : Prop := ∀ e A H, aux_sym_10576 e A → AuxNs1722 A H → LinearIndependent aux_sym_7787 (aux_sym_4002 A H) ∧ ¬ aux_sym_2032 A (aux_sym_4002 A H) ∧
  aux_sym_10576 (2 * e + (H 0).totalDegree + (H 1).totalDegree - 3) (aux_sym_4002 A H)
def auxDef_2354 : Prop := ∀ f n J (c : aux_sym_2554 f n J) l a a' ψ H β, l ≤ J → a' ≤ 2 * J → a ≤ 2 * J → a ≠ a' → f.d ^ l + c.m a ≤ β →
  aux_sym_4373 (f.pow l) (c.m a) ![c.q a, c.q a'] ψ → AuxNs1722 ![c.q a, c.q a'] H → (∀ i, H i ∣ (f.pow l).aux_sym_211) → ∃ G, aux_sym_789 (T 4 β) G ∧
    ∀ j ≤ 2 * J, aux_sym_235 0 (c.ι j) ![c.q a, c.q a'] → ¬ c.q j ∣ G → c.aux_sym_6522 (T 8 β) (aux_sym_4002 ![c.q a, c.q a'] H) j
def auxDef_11671 : Prop := ∀ f n J (c : aux_sym_2554 f n J) l a a' β, 0 < l → a ≤ 2 * J → a' ≤ 2 * J → a ≠ a' → c.m a = c.m a' →
  f.d + l + c.m a ≤ β → T 90 β ≤ n → ¬ aux_sym_2032 ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def auxDef_9806 : Prop := ∀ f n J (c : aux_sym_2554 f n J) b j₀, f.d ≤ b → T 120 b ≤ n → j₀ + T 60 b ≤ 2 * J → ∃ i ≤ T 60 b, b < c.m (j₀ + i)
def auxDef_11673 : Prop := ∀ δ, 2 ≤ δ → ∃ n ≤ aux_sym_8248 (T (220 * δ + 27) δ) 1, IsEmpty (AuxStruct54 δ n)
def auxDef_1786 : Prop := aux_sym_5368 → auxDef_9921 → auxDef_9806 → auxDef_11673

end
end AuxNs3482.C
