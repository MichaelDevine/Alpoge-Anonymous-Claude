import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly136
import Proofs.Derivation.DerivationPolyMatrix5
import Proofs.MvPolynomial.MvpolyPolyMatrix214

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix MvPolynomial Filter Topology
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_4014)
open AuxNs6498 (AuxNs38 Frame auxDef_9587 AuxNs6441 aux_decl_38)

section
variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {N N' n : ℕ}
def aux_decl_296 (c : Fin N → aux_sym_5046 N A) (x : aux_sym_3583 N A) : aux_sym_5046 N A := ∑ i, x i • c i
def Lie (c : Fin N → aux_sym_5046 N A) : Prop := (∀ i j k, c i k j = -c j k i) ∧ ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
def aux_sym_6682 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) : MvPolynomial (Fin N') B :=
  eval₂ (C.comp φ) (g.map C *ᵥ X) Q
variable (A N n) in
structure aux_sym_6279 where
  t : Fin n → A
  d : Fin n → Derivation ℤ A A
  c : Fin N → aux_sym_5046 N A
  h : aux_sym_3583 N A
  Γ : Fin n → aux_sym_5046 N A
  l : Matrix (Fin n) (Fin N) A
  τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A
namespace aux_sym_6279
variable (P : aux_sym_6279 A N n) (φ : A →+* B)
def ad (x : aux_sym_3583 N B) : aux_sym_5046 N B := aux_decl_296 (fun i => (P.c i).map φ) x
def aux_sym_3864 (w : List (Fin n)) (b : Fin n) : aux_sym_3583 N A := w.foldr (fun i r => P.d i ∘ r + r ᵥ* P.Γ i) (P.l b)
def aux_sym_281 (d : Derivation ℤ B B) : aux_sym_5046 N B := ∑ j, d (φ (P.t j)) • (P.Γ j).map φ
def aux_sym_7783 (d : Derivation ℤ B B) : Prop := ∀ a, d (φ a) = ∑ j, d (φ (P.t j)) * φ (P.d j a)
structure AuxNs149 : Prop where
  dt : ∀ i j, P.d i (P.t j) = (if i = j then 1 else 0) ∧ ∀ a, P.d i (P.d j a) = P.d j (P.d i a)
  lie : Lie P.c
  aux_sym_8744 : aux_decl_296 P.c P.h ^ 3 = aux_decl_296 P.c P.h ∧ P.l * aux_decl_296 P.c P.h = -P.l
  aux_sym_1508 : ∀ i j, P.Γ i * P.c j - P.c j * P.Γ i = (P.c j).map (P.d i) + aux_decl_296 P.c ((P.Γ i)ᵀ j)
  aux_sym_7285 : ∀ i j, (P.Γ j).map (P.d i) - (P.Γ i).map (P.d j) = P.Γ i * P.Γ j - P.Γ j * P.Γ i
  aux_sym_1211 : ∀ i b, P.aux_sym_3864 [i] b ⬝ᵥ P.h = if i = b then -1 else 0
  gen : Submodule.span A {r | ∃ w b, r = P.aux_sym_3864 w b} = ⊤
structure aux_sym_328 (P' : aux_sym_6279 A' N n) (φ' : A' →+* B) (D : Fin n → Derivation ℤ B B) (c : aux_sym_5046 N B) : Prop where
  ext : ∀ i, (∀ a, D i (φ a) = φ (P.d i a)) ∧ P'.aux_sym_7783 φ' (D i)
  lie : IsUnit c ∧ ∀ x, c * P.ad φ x = P'.ad φ' (c *ᵥ x) * c
  aux_sym_4638 : P'.ad φ' (φ' ∘ P'.h) *ᵥ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h
  flat : ∀ i, c.map (D i) + c * (P.Γ i).map φ = P'.aux_sym_281 φ' (D i) * c
  jac : P'.l.map φ' * c = (of fun b i => D i (φ' (P'.t b))) * P.l.map φ
def aux_sym_10408 (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (P' : aux_sym_6279 B N n) : Prop := P'.h = φ ∘ P.h ∧ P'.l = P.l.map φ ∧
  (∀ i, P'.c i = (P.c i).map φ) ∧ (∀ Q ∈ 𝒬, P'.τ Q = MvPolynomial.map φ (P.τ Q)) ∧
    ∀ i, P'.t i = φ (P.t i) ∧ P'.Γ i = (P.Γ i).map φ ∧ ∀ a, P'.d i (φ a) = φ (P.d i a)
end aux_sym_6279
def aux_sym_5325 (s : AuxNs38) (B : Type) [CommRing B] : aux_sym_5046 s.N B := diagonal fun a => ((s.w a : ℕ) : B) - 1
variable {s : AuxNs38} (P : aux_sym_6279 A s.N n) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (φ : A →+* B) (g : aux_sym_5046 s.N B)
def aux_sym_5294 : Prop := IsUnit g ∧ (∀ x, g * P.ad φ x = ad s.L B (g *ᵥ x) * g) ∧ g * P.ad φ (φ ∘ P.h) = aux_sym_5325 s B * g
def AuxNs199 : Prop := aux_sym_5294 P φ g ∧ ∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q)
def aux_sym_10149 (d : Derivation ℤ B B) (a : aux_sym_3583 s.N B) : Prop := P.aux_sym_7783 φ d ∧ g.map d + g * P.aux_sym_281 φ d = ad s.L B a * g
def ringHomPrimeDef_7 : Prop := ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
  (x : A →+* k), (∀ a, x a ^ p ^ e = x a) → ∃ (R : Type) (_ : CommRing R) (ι : A →+* R) (g : aux_sym_5046 s.N R) (y : R →+* k),
    ι.Etale ∧ AuxNs199 P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
end
def aux_sym_3254 (s : AuxNs38) (B : Type) [CommRing B] : Prop := IsUnit (2 : B) ∧ IsUnit (aux_sym_9261 s.L B).det
def auxDef_5044 (Q : ∀ (s : AuxNs38) {A B : Type} [CommRing A] [CommRing B], aux_sym_6279 A s.N s.m → (A →+* B) → Prop) : Prop :=
  ∀ (s : AuxNs38) (A B : Type) [CommRing A] [CommRing B] (P : aux_sym_6279 A s.N s.m) (φ : A →+* B), P.AuxNs149 → aux_sym_3254 s B → Q s P φ
def idealDef_46 : Prop := auxDef_5044 fun s {_ B} _ _ P φ => ∀ (I : Ideal B) (g : aux_sym_5046 s.N B), I * I = ⊥ →
  aux_sym_5294 P ((Ideal.Quotient.mk I).comp φ) (g.map (Ideal.Quotient.mk I)) → ∃ g', aux_sym_5294 P φ g' ∧ ∀ i j, (g' - g) i j ∈ I
def auxDef_13077 : Prop := auxDef_5044 fun s {_ B} _ _ P φ => ∀ g, aux_sym_5294 P φ g → (∀ d, P.aux_sym_7783 φ d → ∃! a, aux_sym_10149 P φ g d a) ∧
  (∀ d d' a a', aux_sym_10149 P φ g d a → aux_sym_10149 P φ g d' a' → (∀ b, d (d' b) = d' (d b)) → d ∘ a' - d' ∘ a = ad s.L B a *ᵥ a') ∧
  ∀ (d : Fin s.m → Derivation ℤ B B) (a : Fin s.m → aux_sym_3583 s.N B), (∀ i, aux_sym_10149 P φ g (d i) (a i)) →
    IsUnit (of fun i j => d i (φ (P.t j))).det → IsUnit (of fun i j => a i (s.low j).1).det
def ringHomSumDef_4 : Prop := ∀ (s : AuxNs38) (A A' B R : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing R] (P : aux_sym_6279 A s.N s.m)
  (P' : aux_sym_6279 A' s.N s.m) φ φ' D (c : aux_sym_5046 s.N B) (β : B →+* R) g g', aux_sym_3254 s R → P.aux_sym_328 φ P' φ' D c → aux_sym_5294 P (β.comp φ) g →
    aux_sym_5294 P' (β.comp φ') g' → AuxNs6441 (g' * c.map β * g⁻¹) ∧ auxDef_9587 s 1 (g' * c.map β * g⁻¹) ∧ ∀ d a a', aux_sym_10149 P (β.comp φ) g d a →
      aux_sym_10149 P' (β.comp φ') g' d a' → (∀ b, d (β b) = ∑ j, d (β (φ (P.t j))) * β (D j b)) →
        (g' * c.map β * g⁻¹).map d + g' * c.map β * g⁻¹ * ad s.L R a = ad s.L R a' * (g' * c.map β * g⁻¹)
def AuxNs2474 : Prop := ∀ (N n : ℕ) (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] (P : aux_sym_6279 A N n) (P' : aux_sym_6279 A' N n) φ φ' D
  (c : aux_sym_5046 N B) (J : aux_sym_5046 n B), P.AuxNs149 → P'.AuxNs149 → P.aux_sym_328 φ P' φ' D c → (of fun b i => D i (φ' (P'.t b))) * J = 1 →
    (∀ c', P.aux_sym_328 φ P' φ' D c' → c' = c) ∧ ∀ S : Subring B, φ.range ≤ S → φ'.range ≤ S → (∀ i, ∀ a ∈ S, D i a ∈ S) →
      (∀ i j, J i j ∈ S) → ∀ i j, c i j ∈ S ∧ c⁻¹ i j ∈ S
def auxDef_5558 : Prop := ∀ (N n : ℕ) (B : Type) [CommRing B] (P' : aux_sym_6279 B N n) 𝒬, P'.AuxNs149 → ∃ S : Finset B, ∀ (A : Type) [CommRing A]
  (φ : A →+* B), Function.Injective φ → (∀ a ∈ S, a ∈ φ.range) → (∀ i a, P'.d i (φ a) ∈ φ.range) → ∃ P : aux_sym_6279 A N n, P.AuxNs149 ∧ P.aux_sym_10408 φ 𝒬 P'
def AuxNs262 {N l : ℕ} (H : aux_sym_7836.AuxNs4060 N l) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := (∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k],
    aux_sym_5566.AuxNs149 c (⊤ : Subring k) → ∀ g : aux_sym_5046 N k, (g ∈ aux_sym_5566.G H ⊤ ⊤ ↔ Lie.AuxNs120 H.L g ∧
      ∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) ∧ ∀ μ, g ∈ aux_sym_5566.G H (aux_sym_5566.aux_sym_1389 ⊤ μ) ⊤ ↔
        g ∈ aux_sym_5566.G H ⊤ ⊤ ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ) ∧
  (∃ S : Finset (aux_sym_5046 N ℚ), ∀ g, Lie.AuxNs120 H.L g → ∃ δ ∈ S, ∃ k ∈ aux_sym_5566.G H ⊤ ⊤, g = k * aux_decl_38 δ) ∧
  ∀ Z, ad H.L ℂ Z ^ 3 = 0 → Lie.aux_sym_1440 H.L Z ∈ aux_sym_5566.G H ⊤ ⊤
def auxDef_13993 : Prop := ∀ N l (H : aux_sym_7836.AuxNs4060 N l), aux_sym_5566.Std H → ∃ 𝒬, AuxNs262 H 𝒬
structure AuxStruct242 (s : AuxNs38) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop where
  aux_sym_8325 : s.L = H.L ∧ aux_sym_5566.Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ
  inv : AuxNs262 H 𝒬
def auxDef_8165 (Q : ∀ (s : AuxNs38) {A : Type} [CommRing A], aux_sym_6279 A s.N s.m → Finset (MvPolynomial (Fin s.N) ℤ) → Prop) : Prop :=
  ∀ (s : AuxNs38) l (H : aux_sym_7836.AuxNs4060 s.N l) μ 𝒬 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : aux_sym_6279 A s.N s.m), AuxStruct242 s H μ 𝒬 → P.AuxNs149 → (∀ ε : A →+* ℂ, ∃ g, AuxNs199 P 𝒬 ε g) → Q s P 𝒬
def auxDef_13361 : Prop := ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R], Algebra.Smooth A R → IsReduced R
def auxDef_11570 : Prop := auxDef_8165 fun s {A} _ P 𝒬 => ∃ (N₀ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : aux_sym_5046 s.N R), 0 < N₀ ∧ ι.Smooth ∧
  AuxNs199 P 𝒬 ι g₀ ∧ ∀ (k : Type) [Field k] (x : A →+* k), (N₀ : k) ≠ 0 → (IsAlgClosed k → ∃ g, AuxNs199 P 𝒬 x g) ∧
    ∀ g, AuxNs199 P 𝒬 x g → ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g
def ringHomPrimeDef_4 : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] (ι : A →+* R) (y : R →+* k) (p e : ℕ) [CharP k p], p.Prime →
  0 < e → ι.Smooth → (∀ r, y r ^ p ^ e = y r) → ∃ (R' : Type) (_ : CommRing R') (ψ : R →+* R') (y' : R' →+* k),
    (ψ.comp ι).Etale ∧ y'.comp ψ = y ∧ ∀ r, y' r ^ p ^ e = y' r
def auxDef_1194 : Prop := auxDef_8165 fun _ {_} _ P 𝒬 => ringHomPrimeDef_7 P 𝒬
def auxDef_5063 : Prop := aux_sym_5566.auxDef_4223 → auxDef_11570 → ringHomPrimeDef_4 → auxDef_1194
def detTraceComplexDef_3 : Prop := ∀ N (c : Fin N → aux_sym_5046 N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 → aux_decl_296 c h ^ 3 = aux_decl_296 c h →
  (∀ z, aux_decl_296 c z * aux_decl_296 c h = 0 → z = 0) → ∃ (l : ℕ) (H : aux_sym_7836.AuxNs4060 N l) (μ : Fin l → ℤ) (g : aux_sym_5046 N ℂ), aux_sym_5566.Std H ∧ IsUnit g ∧
    (∀ x, g * aux_decl_296 c x = ad H.L ℂ (g *ᵥ x) * g) ∧ g * aux_decl_296 c h = (diagonal fun i => ((-(H.wt i ⬝ᵥ μ) : ℤ) : ℂ)) * g
def auxDef_4762 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [StarModule ℂ E] (n : ℕ)
  (ρ Q : E → Fin n → ℂ) v, AnalyticAt ℂ ρ v → Differentiable ℂ Q → (∀ᶠ u in 𝓝 v, ρ u ⬝ᵥ Q (star u) = 0) → ∀ u, ρ v ⬝ᵥ Q u = 0

section
variable {T : aux_sym_6157} (m : T.aux_sym_6412)
def Val (A : Subgroup T.G) (x : T.X) (a : T.F) (c : ℂ) : Prop := ∃ j, ∃ f ∈ T.aux_sym_35 A, ∃ g ∈ T.aux_sym_35 A, T.aux_sym_235 j f ∧ T.aux_sym_235 j g ∧
  T.ev x g ≠ 0 ∧ T.φ a * T.ι g = T.ι f ∧ c * T.ev x g = T.ev x f
def aux_sym_5800 (g : T.G) (π : T.F →+* T.F) : Prop := ∀ a, T.φ (π a) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ a)
def aux_sym_9507 (x : T.X) : Prop := ∀ a c, Val ⊥ x a c → IsAlgebraic ℚ c
structure AuxStruct245 (n : ℕ) where
  I : Fin (T.n + 1) → m.κ
  hn : n = T.n
  t : Fin n → T.F
  d : Fin n → Derivation ℤ T.F T.F
  ht : ∀ b, T.φ (t b) = T.ι (m.z (I (b.cast hn).succ)) / T.ι (m.z (I 0)) ∧ ∀ i, d i (t b) = if i = b then 1 else 0
structure AuxStruct8 (n : ℕ) extends AuxStruct245 m n where
  e : ℕ
  u : T.R
  cs : Finset aux_sym_4014
  A : Subring T.F
  hu : T.aux_sym_235 e u ∧ ∃ c ∈ m.χ, ∃ u', u = m.z (I 0) * m.J I * m.aux_sym_176 c * u' ∧
    {u', m.J I} ⊆ (Subring.closure (algebraMap aux_sym_4014 T.R '' cs ∪ Set.range m.z) : Set T.R)
  hA : A.map T.φ = .closure (insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap aux_sym_4014 T.R q)) '' cs ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0))))
  st : ∀ i, ∀ a ∈ A, d i a ∈ A
variable {m} {n : ℕ}
def AuxStruct245.AuxStruct101 (c : AuxStruct245 m n) (x : T.X) : Prop := T.ev x (m.z (c.I 0) * m.J c.I) ≠ 0
def AuxStruct245.AuxNs346 (c : AuxStruct245 m n) {A : Subring T.F} {N : ℕ} (P : aux_sym_6279 A N n) : Prop := ∀ b, P.t b = c.t b ∧ ∀ a, P.d b a = c.d b a
def AuxStruct8.aux_sym_6738 (a : AuxStruct8 m n) (x : T.X) (ε : a.A →+* ℂ) : Prop := T.ev x a.u ≠ 0 ∧ ∀ f : a.A, Val m.Γ x f (ε f)
end
def auxDef_663 : Prop := ∀ T : aux_sym_6157, (∀ A x, ∃ (L : Subring T.F) (ε : L →+* ℂ), (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧
    ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L) ∧ (∀ g : T.G, ∃ π, aux_sym_5800 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) ∧ ∀ (m : T.aux_sym_6412) n,
  (n = T.n → ∀ x, ∃ c : AuxStruct245 m n, c.AuxStruct101 x) ∧ ∀ c : AuxStruct245 m n, (∀ (d : Derivation ℤ T.F T.F) a, d a = ∑ j, d (c.t j) * c.d j a) ∧
    ∀ x, c.AuxStruct101 x → ∀ i a z, Val m.Γ x a z → ∃ z', Val m.Γ x (c.d i a) z'
def finsetDef_402 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) n (c : AuxStruct245 m n) x (S : Finset T.F), c.AuxStruct101 x → (∀ a ∈ S, ∃ z, Val m.Γ x a z) →
  ∃ a : AuxStruct8 m n, a.toAuxStruct245 = c ∧ T.ev x a.u ≠ 0 ∧ ∀ f ∈ S, f ∈ a.A
def auxDef_2992 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) n, (∀ a : AuxStruct8 m n, Algebra.FiniteType ℤ a.A ∧ (∀ x, T.ev x a.u ≠ 0 → ∃ ε, a.aux_sym_6738 x ε) ∧
    (a.u ≠ 0 → ∀ ε : a.A →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.aux_sym_6738 x (σ.toRingHom.comp ε))) ∧
  ∀ u : T.X → T.R, (∀ x, u x ∈ T.aux_sym_35 m.Γ ∧ T.ev x (u x) ≠ 0) → ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.aux_sym_35 m.Γ) ∧ m.aux_sym_176 c ^ k = ∑ j, b j * u (x j)

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) (m : T.aux_sym_6412) {s : AuxNs38} {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l)
  (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ)
structure AuxStruct28 extends AuxStruct8 m s.m where
  P : aux_sym_6279 A s.N s.m
  ok : P.AuxNs149 ∧ toAuxStruct245.AuxNs346 P ∧ ringHomPrimeDef_7 P 𝒬
  E : aux_sym_3583 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  fr : ∀ x ε, toAuxStruct8.aux_sym_6738 x ε → (∃ g, AuxNs199 P 𝒬 ε g) ∧ (∀ g, aux_sym_5294 P ε g → Frame s (o.pr x) (g * E (o.pr x)) ∧
      (AuxNs199 P 𝒬 ε g → ∃ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), g * E (o.pr x) = k * E₀)) ∧
    (∀ γ ∈ m.Γ, E (o.pr (γ • x)) * aux_decl_38 (o.mat γ) = E (o.pr x)) ∧
    (aux_sym_9507 x → ∀ a, aux_sym_2902.aux_sym_8701 D (o.pr x) a → ∀ i, IsAlgebraic ℚ ((E (o.pr x) *ᵥ aux_sym_135 (aux_sym_8218 a)) i))
  aux_sym_8474 : ∀ x w, T.ev x u ≠ 0 → D.AuxNs4853 w → w 0 = o.pr x → ∃ ε : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), toAuxStruct8.aux_sym_6738 (o.sec (w z)) (ε z) ∧
    (∀ a, HasDerivAt (ε · a) (∑ j, deriv (ε · (P.t j)) z * ε z (P.d j a)) z) ∧ ∀ i k, HasDerivAt (fun z => E (w z) i k)
      (((∑ j, deriv (ε · (P.t j)) z • (P.Γ j).map (ε z)) * E (w z)) i k) z
variable {o m H 𝒬 E₀}
def aux_sym_10430 (a b : AuxStruct28 o m H 𝒬 E₀) : Prop := ∀ g π, aux_sym_5800 g π → ∃ c, a.P.aux_sym_328 a.A.subtype b.P (π.comp b.A.subtype) a.d c ∧
  ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) b.u ≠ 0 → ∃ c₀ : aux_sym_5046 s.N ℂ, (∀ i j, Val ⊥ x (c i j) (c₀ i j)) ∧
    b.E (o.pr (g • x)) * aux_decl_38 (o.mat g) = c₀ * a.E (o.pr x)
end
def auxDef_11751 (Q : ∀ {T : aux_sym_6157} {D : AuxStruct54}, AuxNs895 T D → T.aux_sym_6412 → Prop) : Prop :=
  ∀ (T : aux_sym_6157) (D : AuxStruct54) (o : AuxNs895 T D) (C : D.AuxNs171) m, Is o 1 C 3 m → Q o m
def aux_sym_2010 : Prop := auxDef_11751 fun {T D} o m => ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l), ∃ μ 𝒬 E₀, ∃ (r : ℕ) (a : Fin r → AuxStruct28 o m H 𝒬 E₀),
  AuxStruct242 s H μ 𝒬 ∧ (∀ x, D.aux_sym_3590 (o.pr x) → aux_sym_9507 x) ∧ (∀ i j, aux_sym_10430 (a i) (a j)) ∧ ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.aux_sym_35 m.Γ) ∧ m.aux_sym_176 c ^ k = ∑ j, b j * (a j).u

end aux_sym_6671.aux_sym_7961
