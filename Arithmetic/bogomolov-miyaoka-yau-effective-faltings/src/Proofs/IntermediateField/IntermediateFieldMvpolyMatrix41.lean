import Proofs.IntermediateField.IntermediateFieldValuationPoly30
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102
import Proofs.NumberField.NumberFieldPlaceMvpoly85

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 MvPolynomial
open scoped Classical

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

def aux_sym_5600 {r M : ℕ} (Q : Fin M → aux_sym_9762 k K) (f : Fin r → K) : Matrix (Fin r) (Fin M) k := .of fun i j => (Q j).val (f i)

def wt (v : k → ℝ) {s M : ℕ} (b : Fin s → k) (ξ : Fin M → k) (w : ℕ) (j : Fin M) : ℝ := (⨅ l, v (ξ j - b l)) ^ w

def AuxNs3805 (X : Frame k K) (s w L : ℕ) : Prop := s * w * aux_sym_377 X + s + aux_sym_377 X ≤ L

def mvpolyLinIndepAevalDef {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k) (u : Fin r → Fin s → k) : Prop :=
  n' + r = s ∧ LinearIndependent k u ∧ LinearIndependent k (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

theorem iff_of_mvpoly_lem_11 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → AuxNs5946.aux_sym_7787)
    (u : Fin r → Fin s → AuxNs5946.aux_sym_7787) : AuxNs4866 p b u ↔ mvpolyLinIndepAevalDef p b u := Iff.rfl

structure AuxNs38 where
  (g n₀ n₁ A m s r M M' M₁ L L' L₁ : ℕ)
  σ : Fin (dim g (2 * n₀ + n₁ + 1)) → Fin M
  σ' : Fin (dim g m) → Fin M'
  σ₁ : Fin g → Fin M₁

variable (S : AuxNs38)

variable (k) in
structure AuxNs204 where
  q : k
  A : Matrix (Fin (dim S.g 2)) (Fin S.M) k
  (B B' : Matrix (Fin (dim S.g S.n₀)) (Fin S.M) k)
  C : Matrix (Fin (dim S.g S.n₁)) (Fin S.M) k
  D : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) (Fin S.M) k
  E : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (Fin S.M) k
  p : Matrix (Fin S.r) (Fin (dim S.g 2)) k

abbrev AuxNs6542 : Type := (Fin (dim S.g S.n₀) × Fin (dim S.g S.n₀) × Fin (dim S.g S.n₁)) ⊕
  (Fin (dim S.g 2) × Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) ⊕ Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))

abbrev auxDef_12348 : Type := Fin (dim S.g 2) ⊕ (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1)) ×
  (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → AuxNs6542 S) × Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)))

variable (k) in
structure aux_sym_25 where
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  ξ : Fin S.M → k
  aux_sym_444 : Fin S.M' → k
  ξ₁ : Fin S.M₁ → k
  V : Matrix (Fin (dim S.g S.m)) (Fin S.M') k
  V₁ : Matrix (Fin S.g) (Fin S.M₁) k
  c : Fin S.g → AuxNs204 k S

variable (k K) in
structure aux_sym_2482 where
  X : Frame k K
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  q : Fin S.g → k
  G : Fin S.g → ∀ w, Fin (dim S.g w) → K
  f : Fin (dim S.g S.m) → K
  f₁ : Fin S.g → K
  Q : Fin S.M → aux_sym_9762 k K
  Q' : Fin S.M' → aux_sym_9762 k K
  Q₁ : Fin S.M₁ → aux_sym_9762 k K

variable {S}

namespace AuxNs204

variable (z : AuxNs204 k S) (v : k → ℝ) (ν : ℕ)

def map (φ : k → k') : AuxNs204 k' S :=
  ⟨φ z.q, z.A.map φ, z.B.map φ, z.B'.map φ, z.C.map φ, z.D.map φ, z.E.map φ, z.p.map φ⟩

def auxDef_76 (T : Set k) : Prop := z.q ∈ T ∧ (∀ i j, z.A i j ∈ T) ∧ (∀ i j, z.B i j ∈ T ∧ z.B' i j ∈ T) ∧
  (∀ i j, z.C i j ∈ T) ∧ (∀ i j, z.D i j ∈ T) ∧ (∀ i j, z.E i j ∈ T) ∧ ∀ i j, z.p i j ∈ T

def aux_sym_1281 : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (AuxNs6542 S) k := .of fun j => Sum.elim
  (fun t => (z.B t.1 (S.σ j) * z.B' t.2.1 (S.σ j) - z.B t.2.1 (S.σ j) * z.B' t.1 (S.σ j)) * z.C t.2.2 (S.σ j))
  (Sum.elim (fun t => if ν ≤ t.1 then z.A t.1 (S.σ j) * z.D t.2 (S.σ j) else 0) fun t => z.q * z.E t (S.σ j))

def auxDef_10440 : Matrix (Fin (dim S.g 2)) (auxDef_12348 S) k := .of fun a => Sum.elim (fun j => if a = j then 1 else 0)
  fun t => (((z.aux_sym_1281 ν).submatrix id t.2.1).updateCol t.2.2 fun j => z.A a (S.σ j) * z.D t.1 (S.σ j)).det

def auxDef_9817 : auxDef_12348 S → ℝ := Sum.elim (fun _ => 1) fun _ => (detISupProdDef v (z.aux_sym_1281 ν) 1)⁻¹

def aux_sym_153 : ℝ := Real.log (max 1 (⨆ a, aux_sym_10587 v (z.auxDef_10440 ν) (z.auxDef_9817 v ν) (z.p a)))

def delta (ω : ℕ → Fin S.M → ℝ) : ℝ := Real.log (auxDef_245 v z.A (ω 2) * auxDef_245 v z.B (ω S.n₀) * auxDef_245 v z.C (ω S.n₁) *
  auxDef_245 v z.D (ω (2 * S.n₀ + S.n₁ - 1)) * auxDef_245 v z.E (ω (2 * S.n₀ + S.n₁ + 1)))

end AuxNs204

namespace aux_sym_25

variable (z : aux_sym_25 k S) (v : k → ℝ)

def map (φ : k → k') : aux_sym_25 k' S := ⟨fun i => φ (z.b i), fun a i => φ (z.u a i), fun j => φ (z.ξ j), fun j => φ (z.aux_sym_444 j),
  fun j => φ (z.ξ₁ j), z.V.map φ, z.V₁.map φ, fun ν => (z.c ν).map φ⟩

def auxDef_76 (T : Set k) : Prop := (∀ i, z.b i ∈ T) ∧ (∀ a i, z.u a i ∈ T) ∧ (∀ j, z.ξ j ∈ T) ∧ (∀ j, z.aux_sym_444 j ∈ T) ∧
  (∀ j, z.ξ₁ j ∈ T) ∧ (∀ i j, z.V i j ∈ T) ∧ (∀ i j, z.V₁ i j ∈ T) ∧ ∀ ν, (z.c ν).auxDef_76 T

def aux_sym_118 (ν : Fin S.g) : ℝ := (2 * S.g - 2) * ((z.c ν).aux_sym_153 v ν + aux_sym_308 v z.b z.u S.r - aux_sym_308 v z.b z.u 1) +
  3 * ν * aux_sym_358 v (z.c ν).q + S.A * (z.c ν).delta v (wt v z.b z.ξ)

def aux_sym_4185 : ℝ := min ((2 * S.g - 2) * aux_sym_308 v z.b z.u S.r) (⨅ ν, z.aux_sym_118 v ν)

def aux_sym_10069 : ℝ := Real.log (detISupProdDef v z.V (wt v z.b z.aux_sym_444 S.m))

def logDef_53 : ℝ := Real.log (detISupProdDef v z.V₁ (wt v z.b z.ξ₁ 1))

def aux_sym_5421 : ℝ := S.m * (S.m - 1) / 2 * z.aux_sym_4185 v + z.aux_sym_10069 v - z.logDef_53 v

end aux_sym_25

namespace aux_sym_2482

variable (D : aux_sym_2482 k K S)

def aux_decl_164 (ν : Fin S.g) : AuxNs204 k S := ⟨D.q ν, aux_sym_5600 D.Q (D.G ν _), aux_sym_5600 D.Q (D.G ν _),
  aux_sym_5600 D.Q fun i => D.X.D (D.G ν _ i), aux_sym_5600 D.Q (D.G ν _), aux_sym_5600 D.Q (D.G ν _), aux_sym_5600 D.Q (D.G ν _),
  .of fun a i => aux_sym_352 D.X D.b (D.u a) (D.G ν 2 i)⟩

def aux_sym_373 : aux_sym_25 k S := ⟨D.b, D.u, fun j => (D.Q j).val D.X.x, fun j => (D.Q' j).val D.X.x,
  fun j => (D.Q₁ j).val D.X.x, aux_sym_5600 D.Q' D.f, aux_sym_5600 D.Q₁ D.f₁, D.aux_decl_164⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : aux_sym_9762 k K → aux_sym_9762 k' K') : aux_sym_2482 k' K' S :=
  ⟨X, fun i => φ (D.b i), fun a i => φ (D.u a i), fun ν => φ (D.q ν), fun ν w i => Φ (D.G ν w i), fun i => Φ (D.f i),
    fun i => Φ (D.f₁ i), fun j => sp (D.Q j), fun j => sp (D.Q' j), fun j => sp (D.Q₁ j)⟩

structure aux_sym_7050 : Prop where
  low : 2 ≤ S.g ∧ 2 ≤ S.n₀ ∧ 2 ≤ S.n₁ ∧ 2 ≤ S.m
  aux_sym_2928 : aux_sym_2928 k K = S.g
  branch : AuxNs364 D.X D.b
  aux_sym_7090 : Set.range D.Q = aux_sym_7090 D.X D.b S.L ∧ Set.range D.Q' = aux_sym_7090 D.X D.b S.L' ∧
    Set.range D.Q₁ = aux_sym_7090 D.X D.b S.L₁
  aux_sym_3124 : AuxNs3805 D.X S.s (2 * S.n₀ + S.n₁ + 1) S.L ∧ AuxNs3805 D.X S.s S.m S.L' ∧ AuxNs3805 D.X S.s 1 S.L₁
  cell : ∀ ν, D.q ν ≠ 0 ∧ ((D.aux_decl_164 ν).E.submatrix id S.σ).det ≠ 0 ∧ ∀ w ∈ aux_decl_303 S.n₀ S.n₁, AuxNs146 D.X w (D.G ν w)
  basis : AuxNs146 D.X S.m D.f ∧ AuxNs146 D.X 1 D.f₁
  unit : D.aux_sym_373.V.submatrix id S.σ' = 1 ∧ D.aux_sym_373.V₁.submatrix id S.σ₁ = 1

end aux_sym_2482

structure AuxNs177 (g n₀ n₁ N L : ℕ) (z : Fin 2 → K) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (e : ∀ w, Fin (dim g w) → K) : Prop where
  low : 2 ≤ g ∧ 2 ≤ n₀ ∧ 2 ≤ n₁
  aux_sym_2928 : aux_sym_2928 k K = g
  x : ∃ (j : Fin 2) (l l' : ℕ), l ≤ N ∧ l' ≤ N ∧ X.x = l' + (z j - l)⁻¹
  branch : AuxNs364 X b
  ne : ∀ i, b i ≠ 0
  aux_sym_3124 : AuxNs3805 X s (2 * n₀ + n₁ + 1) L ∧ L ≤ N
  basis : ∀ w ∈ aux_decl_303 n₀ n₁, AuxNs146 X w (e w) ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
    (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, aux_sym_7527 X z (J j) (e w i) = if i = j then 1 else 0

def linearMapDef_91 (g n₀ n₁ A : ℕ) : Prop := valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => aux_sym_2928 Ω F = g →
  ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ),
    0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) → AuxNs306 (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      AuxNs5434 L X β ξ ((2 * g - 2) * (θ + aux_sym_308 (fun a => β a) b u r - aux_sym_308 (fun a => β a) b u 1) +
        3 * ν * aux_sym_358 (fun a => β a) q + A * δ)

end aux_sym_5167.AuxNs6225.AuxStruct29
