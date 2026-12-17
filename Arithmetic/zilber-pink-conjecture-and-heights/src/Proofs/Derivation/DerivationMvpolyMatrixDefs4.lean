import Proofs.Derivation.DerivationMvpolyMatrix95

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix MvPolynomial Filter Topology Complex
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_4014)
open AuxNs6498 (AuxNs38 Frame aux_decl_38)
open aux_sym_2962 (AuxStruct76 complexEventuallyNhdsDef_25)

structure aux_sym_601 {D : AuxStruct54} (K : AuxStruct76 D) where
  M : Type
  [aux_sym_4696 : Field M]
  [alg : Algebra ℂ M]
  O : aux_sym_3583 D.n ℝ → Subalgebra ℂ M
  val : aux_sym_3583 D.n ℝ → M → ℂ
  ξ : aux_sym_3583 D.n ℂ →ₗ[ℂ] Derivation ℂ M M
  v : Fin K.N → M
  aux_sym_1028 : ∀ x z a, ξ x (ξ z a) - ξ z (ξ x a) = -ξ (ad D.L ℂ x *ᵥ z) a
  ch : ∀ x a, ξ x a = ∑ p, ξ x (v p) * ξ (K.Bᵀ p) a
  aux_sym_1878 : ∀ x, let Z := ad D.L M (K.B.map (algebraMap ℂ M) *ᵥ v)
    (fun p => ξ x (v p)) = K.A.map (algebraMap ℂ M) *ᵥ ((1 - Z + (2 : M)⁻¹ • Z ^ 2) *ᵥ (algebraMap ℂ M ∘ x))
  hom : ∀ y ∈ D.X, (∃ ε : O y →ₐ[ℂ] ℂ, ∀ a, ε a = val y a) ∧ (∀ p, v p ∈ O y ∧ val y (v p) = K.cd y p) ∧
    (∀ a, ∃ b ∈ O y, b ≠ 0 ∧ b * a ∈ O y) ∧ ∀ a ∈ O y, (val y a ≠ 0 → a⁻¹ ∈ O y) ∧ (∀ x, ξ x a ∈ O y) ∧
      (∀ᶠ x in 𝓝[D.X] y, a ∈ O x) ∧ complexEventuallyNhdsDef_25 D (val · a) y ∧ ((val · a) =ᶠ[𝓝[D.X] y] 0 → a = 0) ∧
      ∀ w, fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (ξ (K.B *ᵥ w) a)
  pull : ∀ g, aux_sym_10665.aux_sym_4497 D g → ∃ π : M ≃ₐ[ℂ] M, ∀ a, (∀ x, ξ x (π a) = π (ξ (g.map ofReal *ᵥ x) a)) ∧
    ∀ y ∈ D.X, (π a ∈ O y ↔ a ∈ O (g *ᵥ y)) ∧ (π a ∈ O y → val y (π a) = val (g *ᵥ y) a)
  aux_sym_10745 : ∀ f ∈ D.aux_sym_4913, ∀ g ∈ D.aux_sym_4913, ∃ a, ∀ y ∈ D.X, g y ≠ 0 → a ∈ O y ∧ val y a * g y = f y
  aux_sym_7649 : ∀ N k, 0 < N → 3 ∣ N → 0 < k → ∀ y ∈ D.X, ∀ a ∈ O y,
    (∀ γ ∈ D.aux_sym_5807 N, ∀ x ∈ D.X, a ∈ O x → a ∈ O (aux_sym_47 γ x) → val (aux_sym_47 γ x) a = val x a) → ∃ j f g, D.AuxStruct153 N (k * j) f ∧
      D.AuxStruct153 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ O x → val x a * g x = f x
attribute [instance] aux_sym_601.aux_sym_4696 aux_sym_601.alg
def aux_sym_2312 (D : AuxStruct54) (x : aux_sym_3583 D.n ℂ) : Prop := ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0
section
variable {D : AuxStruct54} {K : AuxStruct76 D} (μ : aux_sym_601 K) {n N : ℕ}
def aux_sym_601.AuxNs1905 (g : aux_sym_5046 D.n ℚ) (π : μ.M ≃ₐ[ℂ] μ.M) : Prop := ∀ a, (∀ x, μ.ξ x (π a) = π (μ.ξ (aux_decl_38 g *ᵥ x) a)) ∧
  ∀ y ∈ D.X, (π a ∈ μ.O y ↔ a ∈ μ.O (aux_sym_4062 g *ᵥ y)) ∧ (π a ∈ μ.O y → μ.val y (π a) = μ.val (aux_sym_4062 g *ᵥ y) a)
variable (n) in
structure AuxNs165 where
  t : Fin n → μ.M
  δ : Fin n → Derivation ℂ μ.M μ.M
  dt : ∀ i j, δ i (t j) = if i = j then 1 else 0
  ch : ∀ x a, μ.ξ x a = ∑ b, μ.ξ x (t b) * δ b a
  sp : ∀ b a, δ b a = ∑ p, δ b (μ.v p) * μ.ξ (K.Bᵀ p) a
variable {μ} (c : AuxNs165 μ n)
def AuxNs165.aux_sym_8954 (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ b, c.t b ∈ μ.O y ∧ ∀ a ∈ μ.O y, c.δ b a ∈ μ.O y
def AuxNs165.row (w : List (Fin n)) (b : Fin n) : aux_sym_3583 D.n μ.M := fun k => w.foldr (c.δ · ·) (μ.ξ (Pi.single k 1) (c.t b))
def AuxNs165.AuxNs6495 (y : aux_sym_3583 D.n ℝ) (k : ℕ) (x : aux_sym_3583 D.n ℂ) : Prop := ∀ w b, w.length ≤ k → (μ.val y ∘ c.row w b) ⬝ᵥ x = 0
structure Real {A : Type} [CommRing A] (P : aux_sym_6279 A N n) (φ : A →+* μ.M) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  co : ∀ b, φ (P.t b) = c.t b ∧ (∀ a, φ (P.d b a) = c.δ b (φ a)) ∧ (φ ∘ P.l b) ᵥ* 𝓔 = c.row [] b ∧
    𝓔.map (c.δ b) = (P.Γ b).map φ * 𝓔
  lie : 𝓔.rank = N ∧ ∀ x, 𝓔 * ad D.L μ.M x = P.ad φ (𝓔 *ᵥ x) * 𝓔
def AuxNs2181 {A : Type} [CommRing A] (τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A) (φ : A →+* μ.M)
    (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (E₀ : Matrix (Fin N) (Fin D.n) ℂ) : Prop :=
  ∀ Q ∈ 𝒬, aux_sym_6682 φ 𝓔 (τ Q) = aux_sym_6682 (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M)) Q
variable (μ) {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412)
structure aux_decl_878 (ψ : T.F →+* μ.M) : Prop where
  val : ∀ x a z, Val ⊥ x a z ↔ ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z
  aux_sym_2866 : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F), LinearIndependent aux_sym_4014 z → ∑ i, z i • ψ (a i) = 0 → a = 0
  pull : ∀ g π, aux_sym_5800 g π → ∃ π', μ.AuxNs1905 (o.mat g) π' ∧ ∀ a, ψ (π a) = π' (ψ a)
  inv : ∀ x, ∀ a ∈ μ.O (o.pr x), (∀ γ ∈ m.Γ, ∀ π, μ.AuxNs1905 (o.mat γ) π → π a = a) →
    let S := Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}); ∃ g ∈ S, μ.val (o.pr x) g ≠ 0 ∧ a * g ∈ S
  co : ∀ n (a : AuxStruct245 m n), ∃ c : AuxNs165 μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.AuxStruct101 x → c.aux_sym_8954 (o.pr x)
  cm : ∀ x, D.aux_sym_3590 (o.pr x) → aux_sym_9507 x
  aux_sym_5807 : ∀ γ ∈ m.Γ, ∃ β ∈ D.aux_sym_5807 3, o.mat γ = aux_sym_5088 β
end
def aux_sym_5171 (D : AuxStruct54) (s : AuxNs38) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop :=
  s.m = aux_sym_3558 D.L D.y₀ ∧ Frame s D.y₀ E₀ ∧ E₀ * (-I • D.aux_sym_905 D.y₀) = aux_sym_5325 s ℂ * E₀
def auxDef_13530 (Q : ∀ {D : AuxStruct54} {K : AuxStruct76 D} (μ : aux_sym_601 K) {n : ℕ}, AuxNs165 μ n → Prop) : Prop := ∀ D K μ n c, @Q D K μ n c
def auxDef_1665 (Q : ∀ {T : aux_sym_6157} {D : AuxStruct54} (_ : AuxNs895 T D) (m : T.aux_sym_6412) {K : AuxStruct76 D} (μ : aux_sym_601 K) (_ : T.F →+* μ.M) {n : ℕ} (_ : AuxStruct245 m n),
    AuxNs165 μ n → T.X → Subring T.F → Prop) : Prop := ∀ T D o m K μ ψ n (a : AuxStruct245 m n) (c : AuxNs165 μ n) x L, aux_decl_878 μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) → (∀ x, a.AuxStruct101 x → c.aux_sym_8954 (o.pr x)) → a.AuxStruct101 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → @Q T D o m K μ ψ n a c x L

def AuxNs1543 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D), Nonempty (aux_sym_601 K)
def auxDef_7493 : Prop := auxDef_11751 fun {_ D} o m => ∀ (K : AuxStruct76 D) (μ : aux_sym_601 K), ∃ ψ, aux_decl_878 μ o m ψ
def auxDef_12405 : Prop := ∀ (D : AuxStruct54) x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) ∨ (∀ y ∈ D.X, D.aux_sym_68 y *ᵥ x = 0) → aux_sym_2312 D x
def auxDef_1838 : Prop := auxDef_13530 fun {_ _} μ {n} c => (∀ i j a, c.δ i (c.δ j a) = c.δ j (c.δ i a)) ∧ ∀ n' (c' : AuxNs165 μ n') (B : Subring μ.M),
  (∀ i, (∀ a ∈ B, c.δ i a ∈ B) ∧ ∀ j, c.δ i (c'.t j) ∈ B ∧ c'.δ j (c.t i) ∈ B) → ∀ k (w : Fin k → Fin n') b,
    c'.row (List.ofFn w) b - ∑ u : Fin k → Fin n, ∑ a, ((∏ j, c'.δ (w j) (c.t (u j))) * c.δ a (c'.t b)) • c.row (List.ofFn u) a ∈
      Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a}
def auxDef_1437 : Prop := auxDef_13530 fun {D _} μ {_} c => (∀ x, aux_sym_2312 D x → ∀ w b, c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) ∧ ∀ y, c.aux_sym_8954 y →
  (∀ x, (c.AuxNs6495 y 0 x ↔ D.pm y *ᵥ x = 0) ∧ (c.AuxNs6495 y 1 x ↔ aux_sym_2312 D (x - D.aux_sym_68 y *ᵥ x)) ∧ (c.AuxNs6495 y 2 x ↔ aux_sym_2312 D x)) ∧
    ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ aux_sym_135 y = if i = b then -I else 0
def matrixSubringComplexDef : Prop := auxDef_13530 fun {D _} μ {n} c => ∀ y (B : Subring μ.M), D.aux_sym_3590 y → c.aux_sym_8954 y →
  (∀ a ∈ B, a ∈ μ.O y ∧ IsAlgebraic ℚ (μ.val y a) ∧ (μ.val y a ≠ 0 → a⁻¹ ∈ B) ∧ ∀ i, c.δ i a ∈ B) →
  (∀ α, D.AuxNs199 D α → aux_sym_4062 α *ᵥ y = y → ∃ π, μ.AuxNs1905 α π ∧ ∀ b, π (c.t b) ∈ B) → ∃ (Ξ : Matrix (Fin D.n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin D.n) ℂ), Ξ * G = D.pm y ∧ ∀ w b a, IsAlgebraic ℚ (((μ.val y ∘ c.row w b) ᵥ* Ξ) a)
def algHomComplexEventuallyDef_2 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) (μ : aux_sym_601 K) (r : aux_sym_3583 D.n μ.M), (∀ x, aux_sym_2312 D x → r ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) →
  ∀ y ∈ D.X, (∀ k, r k ∈ μ.O y) → (∀ᶠ x in 𝓝[D.X] y, D.aux_sym_3590 x → (μ.val x ∘ r) ᵥ* D.pm x = 0) → r = 0
def auxDef_4220 : Prop := auxDef_1665 fun {_ _} _ _ {_} _ ψ {n} _ c _ L => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → ℂ) (f : ι → κ → L)
  (w : κ → List (Fin n)) (b : κ → Fin n), LinearIndependent aux_sym_4014 z → ∑ i, z i • ∑ j, ψ (f i j) • c.row (w j) (b j) = 0 →
    ∀ i, ∑ j, ψ (f i j) • c.row (w j) (b j) = 0
def auxDef_3558 : Prop := auxDef_1665 fun {_ D} o _ {_} μ ψ {n} _ c x L => ∀ s E₀, aux_sym_5171 D s E₀ → ∃ (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n)
  (r : List (Fin n) → Fin n → aux_sym_3583 s.N L), ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧ ∀ u a,
    c.row u a = (fun i => ψ (r u a i)) ᵥ* (of fun i => c.row (w i) (b i)) ∧ ∀ i, u.length < (w i).length → r u a i = 0
def aux_sym_8992 : Prop := auxDef_1665 fun {_ D} _ _ {_} _ ψ {n} a c _ L => ∀ s E₀, aux_sym_5171 D s E₀ → ∃ (P : aux_sym_6279 L s.N n), ∃ 𝓔,
  P.AuxNs149 ∧ a.AuxNs346 P ∧ Real c P (ψ.comp L.subtype) 𝓔
def auxDef_6810 : Prop := ∀ D : AuxStruct54, ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l), ∃ ν 𝒬 E₀, AuxStruct242 s H ν 𝒬 ∧ aux_sym_5171 D s E₀
def auxDef_2564 (Q : ∀ (D : AuxStruct54) (s : AuxNs38) {l : ℕ}, aux_sym_7836.AuxNs4060 s.N l → Finset (MvPolynomial (Fin s.N) ℤ) → Matrix (Fin s.N) (Fin D.n) ℂ → Prop) :
    Prop := ∀ D s l H ν 𝒬 E₀, AuxStruct242 s H ν 𝒬 → aux_sym_5171 D s E₀ → @Q D s l H 𝒬 E₀
def auxDef_4023 : Prop := auxDef_2564 fun D _ {_} _ 𝒬 E₀ => ∀ γ ∈ D.aux_sym_5807 3, ∀ Q ∈ 𝒬,
  aux_sym_6682 (Int.castRingHom ℂ) (E₀ * aux_sym_10665.aux_sym_364 D γ) Q = aux_sym_6682 (Int.castRingHom ℂ) E₀ Q
def auxDef_9268 : Prop := auxDef_2564 fun D s {_} H 𝒬 E₀ => ∀ (K : AuxStruct76 D) (μ : aux_sym_601 K) (c : AuxNs165 μ s.m) (A : Type) [CommRing A] (P : aux_sym_6279 A s.N s.m) φ 𝓔 y
  (ε : A →+* ℂ), P.AuxNs149 → Real c P φ 𝓔 → c.aux_sym_8954 y → (∀ a, φ a ∈ μ.O y ∧ μ.val y (φ a) = ε a) → (∀ i k, 𝓔 i k ∈ μ.O y) ∧
    (∃ g, ∃ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), aux_sym_5294 P ε g ∧ g * 𝓔.map (μ.val y) = k * E₀) ∧ ∀ g, aux_sym_5294 P ε g →
      Frame s y (g * 𝓔.map (μ.val y)) ∧ (AuxNs2181 P.τ φ 𝓔 𝒬 E₀ →
        (AuxNs199 P 𝒬 ε g ↔ ∃ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), g * 𝓔.map (μ.val y) = k * E₀))
def auxDef_8584 : Prop := auxDef_2564 fun D s {_} _ 𝒬 E₀ => ∀ T (o : AuxNs895 T D) m (K : AuxStruct76 D) (μ : aux_sym_601 K) ψ (a : AuxStruct245 m s.m) (c : AuxNs165 μ s.m) x
  (L : Subring T.F) (P : aux_sym_6279 L s.N s.m) 𝓔, aux_decl_878 μ o m ψ → (∀ x, a.AuxStruct101 x → c.aux_sym_8954 (o.pr x)) → a.AuxStruct101 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → P.AuxNs149 → Real c P (ψ.comp L.subtype) 𝓔 → ∃ τ, AuxNs2181 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀
def algHomSubringComplexDef : Prop := ∀ T D (o : AuxNs895 T D) m (K : AuxStruct76 D) (μ : aux_sym_601 K) ψ N n (a a' : AuxStruct245 m n) (c c' : AuxNs165 μ n) (A A' : Subring T.F)
  (P : aux_sym_6279 A N n) (P' : aux_sym_6279 A' N n) 𝓔 h_step_38375 g π π', aux_decl_878 μ o m ψ → P.AuxNs149 → P'.AuxNs149 → a.AuxNs346 P → a'.AuxNs346 P' →
    (∀ b f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → Real c P (ψ.comp A.subtype) 𝓔 →
    Real c' P' (ψ.comp A'.subtype) h_step_38375 → aux_sym_5800 g π → μ.AuxNs1905 (o.mat g) π' → (∀ f, ψ (π f) = π' (ψ f)) → ∃ e,
      P.aux_sym_328 A.subtype P' (π.comp A'.subtype) a.d e ∧ h_step_38375.map π' * (aux_decl_38 (o.mat g)).map (algebraMap ℂ μ.M) = e.map ψ * 𝓔
def auxDef_11559 : Prop := aux_sym_2962.auxDef_8715 → aux_sym_2902.auxDef_7869 → AuxNs2474 → auxDef_5558 → auxDef_1194 → auxDef_663 → finsetDef_402 → auxDef_2992 → AuxNs1543 → auxDef_7493 → aux_sym_8992 → auxDef_6810 → auxDef_9268 → auxDef_8584 → algHomSubringComplexDef → aux_sym_2010

end aux_sym_6671.aux_sym_7961
