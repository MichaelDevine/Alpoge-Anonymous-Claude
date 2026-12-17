import Proofs.PowerSeries.PowerSeriesLaurentMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix MvPowerSeries aux_sym_4504
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open Ideal (span)

section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
abbrev aux_sym_6695 (A : Type) [CommRing A] : Ideal A := span {(p : A)}
def AuxNs2954 (η : R →+* S) : Prop := ∃ f : R ⧸ aux_sym_6695 p R →+* S ⧸ aux_sym_6695 p S, f.Etale ∧ f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp η
def aux_sym_4396 (W : Type) [CommRing W] : Prop := p.Prime ∧ AuxNs4262 p W ∧ (aux_sym_6695 p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a
def aux_sym_8272 (φ : R →+* R) (φ' : S →+* S) (i : R →+* S) : Prop :=
  AuxNs4262 p S ∧ (aux_sym_6695 p S).IsMaximal ∧ Lift p φ' ∧ φ'.comp i = i.comp φ ∧ AuxNs2954 p i
structure aux_sym_8950 (W : Type) [CommRing W] (m : ℕ) where
  S : Type
  [ring : CommRing S]
  j : W →+* S
  t : Fin m → S
  pad : AuxNs4262 p S
  aux_sym_4369 : AuxNs2954 p (MvPolynomial.eval₂Hom j t)
attribute [instance] aux_sym_8950.ring
variable {p} {m : ℕ} (U V : aux_sym_8950 p W m)
def aux_sym_10576 (π : U.S →+* V.S) : Prop := π.comp U.j = V.j ∧ ∀ i, π (U.t i) = V.t i
def aux_sym_8950.aux_sym_4509 : Set (U.S →+* W) := {z | z.comp U.j = RingHom.id W}
def aux_sym_8950.aux_sym_10647 (𝒪 : Set (U.S →+* W)) : Prop := ∀ f, (∀ z ∈ U.aux_sym_4509, z ∈ 𝒪 → (p : W) ∣ z f) → (p : U.S) ∣ f
abbrev aux_sym_8950.aux_sym_9049 : Prop := (aux_sym_6695 p U.S).IsPrime
def aux_sym_8950.aux_sym_2678 (z : U.S →+* W) (θ : U.S →+* aux_sym_4890 m W) : Prop :=
  θ.comp U.j = C ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (U.t i) = C (z (U.t i)) + X i
variable {U V}
def aux_sym_4191 (π : U.S →+* V.S) (z : U.S →+* W) (s : Set V.S) : Prop := ∃ (B Q : Type) (_ : CommRing B) (_ : CommRing Q) (θ : U.S →+* B)
  (r : B →+* aux_sym_4890 m W) (β : B →+* Q) (F : V.S →+* Q), U.aux_sym_2678 z (r.comp θ) ∧ aux_sym_305 p β ∧ IsRegular (p : Q) ∧ F.comp π = β.comp θ ∧
    ∀ u ∈ s, F u ∈ β.range
end
def auxDef_7066 (Q : ∀ (p : ℕ) {W : Type} [CommRing W] {m : ℕ}, aux_sym_8950 p W m → Prop) : Prop :=
  ∀ p (W : Type) [CommRing W] m (U : aux_sym_8950 p W m), aux_sym_4396 p W → Q p U
def ringHomPrimeDef_3 (Q : ∀ (_ : ℕ) {R S : Type} [CommRing R] [CommRing S], (R →+* S) → ∀ (A : Type) [CommRing A], Prop) : Prop :=
  ∀ (p : ℕ) (R S A : Type) [CommRing R] [CommRing S] [CommRing A] (η : R →+* S), p.Prime → AuxNs4262 p S → AuxNs2954 p η → Q p η A

def aux_sym_8539 : Prop := ringHomPrimeDef_3 fun p R S _ _ η B _ => ∀ I : Ideal B, IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
  y.comp η = (Ideal.Quotient.mk I).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk I).comp y' = y ∧ y'.comp η = x
def aux_sym_9697 : Prop := ∀ (p : ℕ) (A T : Type) [CommRing A] [CommRing T] (f : A ⧸ aux_sym_6695 p A →+* T), IsRegular (p : A) → f.Etale →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T), AuxNs4262 p B ∧ Function.Surjective q ∧ RingHom.ker q = aux_sym_6695 p B ∧
    q.comp i = f.comp (Ideal.Quotient.mk _)
def aux_sym_8415 : Prop := ringHomPrimeDef_3 fun p R S _ _ η A _ => ∀ x : R →+* A, IsRegular (p : A) → ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
  (y : S →+* B), AuxNs4262 p B ∧ AuxNs2954 p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
    IsAdicComplete (aux_sym_6695 p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v
def ringHomSumDef : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S), f.Etale → ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
  ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0
def auxDef_12116 : Prop := auxDef_7066 fun p W _ m U => IsNoetherianRing U.S ∧ (aux_sym_6695 p U.S).IsRadical ∧
  (∀ 𝔪 : Ideal U.S, 𝔪.IsMaximal → ∃ z ∈ U.aux_sym_4509, 𝔪 = (aux_sym_6695 p W).comap z) ∧ U.aux_sym_10647 Set.univ ∧
  (∀ h, ∃ (V : aux_sym_8950 p W m) (π : U.S →+* V.S), aux_sym_10576 U V π ∧ IsUnit (π h) ∧ (∀ b, ∃ a k, (p : V.S) ∣ π h ^ k * b - π a) ∧
    (∀ a, (p : V.S) ∣ π a → ∃ k, (p : U.S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (aux_sym_6695 p T) T → IsUnit (u h) → ∃! w : V.S →+* T, w.comp π = u) ∧
  ∃ (n : ℕ) (ε : Fin n → U.S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : U.S), 1 - ε i}).IsPrime
def auxDef_13114 : Prop := auxDef_7066 fun p _ _ _ U => ∀ z ∈ U.aux_sym_4509, (∃! θ, U.aux_sym_2678 z θ) ∧ ∀ θ, U.aux_sym_2678 z θ → ∀ r h,
  θ r ∈ span {(p : aux_sym_4890 _ _), θ h} → ∃ s, IsUnit (z s) ∧ s * r ∈ span {(p : U.S), h}
def mvpolyDetRingHomDef : Prop := auxDef_7066 fun p _ _ m U => (∀ V π, aux_sym_10576 U V π → AuxNs2954 p π) ∧ ∃ d : Fin m → aux_sym_10287 U.S,
  (∀ i, (∀ w, d i (U.j w) = 0) ∧ ∀ l, d i (U.t l) = if i = l then 1 else 0) ∧
  (∀ (T : Type) [CommRing T] (u : U.S →+* T) (δ : aux_sym_10287 T), IsHausdorff (aux_sym_6695 p T) T → ∀ f, δ (u f) = ∑ i, u (d i f) * δ (u (U.t i))) ∧
  ∀ τ : Fin m → U.S, IsUnit (of fun i l => d i (τ l)).det → AuxNs2954 p (MvPolynomial.eval₂Hom U.j τ)
def aux_sym_7947 : Prop := auxDef_7066 fun p W _ _ U => (∀ 𝒪, U.aux_sym_10647 𝒪 → ∀ (i : ℕ) f, (∀ z ∈ U.aux_sym_4509, z ∈ 𝒪 → (p : W) ^ i ∣ z f) → (p : U.S) ^ i ∣ f) ∧
  ∀ V π, aux_sym_10576 U V π → (∀ 𝒪, U.aux_sym_10647 𝒪 → V.aux_sym_10647 {z | z.comp π ∈ 𝒪}) ∧ (∀ 𝒪, V.aux_sym_9049 → U.aux_sym_10647 ((·.comp π) '' 𝒪) → V.aux_sym_10647 𝒪) ∧
    (U.aux_sym_9049 → Nontrivial V.S → aux_sym_305 p π ∧ ∃ h, ¬ (p : U.S) ∣ h ∧ ∀ z ∈ U.aux_sym_4509, IsUnit (z h) → ∃ z' : V.S →+* W, z'.comp π = z) ∧
    ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap π = P
def auxDef_7142 : Prop := auxDef_7066 fun p W _ m U => U.aux_sym_9049 → ∀ P : Polynomial U.S, P ≠ 0 → ∃ (h : U.S) (V : aux_sym_8950 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ aux_sym_10576 U V π ∧ ∀ z ∈ U.aux_sym_4509, IsUnit (z h) → ∀ θ u, U.aux_sym_2678 z θ → P.eval₂ θ u = 0 →
    ∃ θ' : V.S →+* aux_sym_4890 m W, θ'.comp π = θ ∧ θ' y = u
def auxDef_2625 : Prop := auxDef_7066 fun p W _ _ U => ∀ V π u, aux_sym_10576 U V π → U.aux_sym_9049 → Nontrivial V.S →
  ((∀ z ∈ V.aux_sym_4509, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.aux_sym_4509, aux_sym_4191 π z {u} →
    ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r) ∧
  ((∀ z ∈ V.aux_sym_4509, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) → (∀ z ∈ U.aux_sym_4509, aux_sym_4191 π z {u}) → u ∈ π.range)
def auxDef_3369 : Prop := auxDef_7066 fun p W _ m U => ∀ (κ O : Type) [CommRing O] (y : U.S →+* O) (w : κ → O) (𝒪 : Set ((Fin m → W) × (κ → W))) (i : ℕ),
  (aux_sym_6695 p O).IsMaximal → (∀ f : MvPolynomial (Fin m ⊕ κ) W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ MvPolynomial.eval (Sum.elim o.1 o.2) f) →
    (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y ∘ U.t) w)) → ∀ F : MvPolynomial κ U.S,
      (∀ o ∈ 𝒪, ∀ z ∈ U.aux_sym_4509, z ∘ U.t = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) → (p : O) ^ i ∣ F.eval₂ y w
def auxDef_7272 : Prop := (ringHomPrimeDef_3 fun p R S _ _ η O _ => ∀ φ (x : R →+* O) (Q : Ideal S), aux_sym_8272 p φ φ (RingHom.id O) → Q.IsPrime →
    Q.comap η = (aux_sym_6695 p O).comap x → ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T) (y : S →+* T), aux_sym_8272 p φ ψ i ∧
      y.comp η = i.comp x ∧ Q = (aux_sym_6695 p T).comap y) ∧
  ∀ (p : ℕ) (O S : Type) [CommRing O] [CommRing S] φ ψ (i : O →+* S) u, p.Prime → aux_sym_8272 p φ φ (RingHom.id O) → aux_sym_8272 p φ ψ i →
    (∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T), aux_sym_8272 p ψ χ γ → aux_sym_8272 p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u) → u ∈ i.range
abbrev aux_sym_6886 (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
def laurentRingHomAlgHomDef_4 : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (LaurentSeries k) K]
  [FiniteDimensional (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K], ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap _ K (aux_sym_6886 k (.C c))) = aux_sym_6886 k (.C c)) ∧
    ∀ u, ρ u ∈ (aux_sym_6886 k).range ↔ ((algebraMap _ K).comp (aux_sym_6886 k)).IsIntegralElem u
def ringHomDef_25 : Prop := auxDef_6063 fun {p} e r _ => ∀ m (U V : aux_sym_8950 p e.W m) π, aux_sym_10576 U V π → U.aux_sym_9049 → Nontrivial V.S → ∀ z ∈ U.aux_sym_4509,
  ∃ (f : U.S →+* aux_sym_4890 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f

section
variable (p : ℕ) {n l m : ℕ} (H : AuxNs4060 n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
def ringHomSubringDef (g : aux_sym_5046 n A) : Prop := AuxNs120 H.L g ∧ ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ aux_sym_5566.G H ⊤ (⊤ : Subring F)
abbrev aux_sym_7783 (k : ℕ) : aux_sym_5046 n A → aux_sym_5046 n A → Prop := aux_sym_5566.idealDef_9 (span {(p : A) ^ k})
def aux_sym_7044 : Set (aux_sym_5046 n W) := {g | g ∈ aux_sym_5566.G H (aux_sym_5566.aux_sym_1389 ⊤ μ) ⊤ ∧ g.map σ = g}
def aux_sym_2809 (N : ℕ) (ν : Fin l → ℤ) (A : Type) [CommRing A] : aux_sym_5046 n A := diagonal fun i => (p : A) ^ (2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat
def AuxNs420 (N : ℕ) : Set (aux_sym_5046 n W) := {x | ∃ ν, ∃ g ∈ aux_sym_7044 H μ σ, (∀ i, |H.wt i ⬝ᵥ ν| ≤ N) ∧ x = aux_sym_2809 p H μ N ν W * g}
def aux_sym_6941 (π : aux_sym_5046 n A) (i : Fin n) : Prop := π * π = π ∧ (∀ y, Commute π (ad H.L A y)) ∧ π *ᵥ Pi.single i 1 = Pi.single i 1
def aux_sym_10459 (π : aux_sym_5046 n A) (i : Fin n) (ν : Fin l → ℤ) : Prop := H.wt i ⬝ᵥ ν = 0 ∧ ∀ j, π *ᵥ Pi.single j 1 = 0 → H.wt j ⬝ᵥ ν = 0
def AuxNs4126 (k : ℕ) (G : aux_sym_5046 n A) : Prop := ∃ u, auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u ∧ aux_sym_7783 p k u 1 ∧ G = aux_sym_2935 p H μ A * u
structure aux_sym_4592 (k : ℕ) (a : AuxStruct76 n m R) (U : aux_sym_8950 p W m) where
  x : R →+* U.S
  c : AuxStruct76 n m U.S
  e : aux_sym_5046 n U.S
  aux_sym_6249 : ∀ i, x (a.t i) = U.t i ∧ c.t i = U.t i
  ok : c.AuxNs149 p H μ ⊤ ∧ c.φ.comp U.j = U.j.comp σ ∧ AuxNs4126 p H μ k c.G
  fr : ringHomSubringDef H e ∧ AuxNs6441 H μ e ∧ (∀ d, derivationRingHomSumDef H a c d x (RingHom.id _) e) ∧ ∃ G, aux_sym_7528 p H a c.φ x G ∧ AuxNs4985 c.φ G c.G e
variable {p H μ σ} {k : ℕ} {a : AuxStruct76 n m R} {U J : aux_sym_8950 p W m}
structure aux_decl_886 (I : aux_sym_4592 p H μ σ k a J) (π : U.S →+* J.S) (x : R →+* U.S) : Prop where
  hm : aux_sym_10576 U J π ∧ I.x = π.comp x ∧ π.Finite ∧ aux_sym_305 p π
  un : ∀ (A : Type) [CommRing A] φ (y : U.S →+* A) G G' ε, AuxNs4262 p A → Lift p φ → aux_sym_7528 p H a φ (y.comp x) G → ringHomSubringDef H ε → AuxNs6441 H μ ε →
    AuxNs4126 p H μ k G' → AuxNs4985 φ G G' ε → ∃! z : J.S →+* A, z.comp π = y ∧ aux_sym_7783 p k (I.e.map z) ε
  tr : ∀ (A : Type) [CommRing A] (z z' : J.S →+* A), AuxNs4262 p A → (aux_sym_6695 p A).IsPrime → z.comp π = z'.comp π →
    ∃ g ∈ aux_sym_7044 H μ σ, aux_sym_7783 p k (I.e.map z') (g.map (z.comp J.j) * I.e.map z)
def aux_sym_4592.AuxNs1905 (I : aux_sym_4592 p H μ σ k a U) (I' : aux_sym_4592 p H μ σ k a J) (π : U.S →+* J.S) : Prop := aux_sym_10576 U J π ∧ I'.x = π.comp I.x ∧
  I'.e = I.e.map π ∧ I'.c.φ.comp π = π.comp I.c.φ ∧ I'.c.G = I.c.G.map π ∧ ∀ i, I'.c.A i = π ∘ I.c.A i
end
def ringHomDef_101 (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : AuxNs4060 n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → AuxStruct76 n m R →
    aux_sym_8950 p W m → Prop) : Prop := auxDef_10235 fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : aux_sym_8950 p W m), aux_sym_4396 p W → Lift p σ → Q p H μ σ a U
def ringHomDef_184 : Prop := auxDef_4276 fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : aux_sym_5046 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  AuxNs120 H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ aux_sym_5566.G H ⊤ (⊤ : Subring F) → ringHomSubringDef H g
def auxDef_6595 : Prop := auxDef_4276 fun p _ _ H _ Λ _ => ∀ (A : Type) [CommRing A] (g : aux_sym_5046 _ A) (k : ℕ), AuxNs4262 p A → 0 < k →
  auxDef_3608 H Λ (g.map (Ideal.Quotient.mk (span {(p : A) ^ k}))) → ∃ g', auxDef_3608 H Λ g' ∧ aux_sym_7783 p k g' g
def ringHomDef_172 : Prop := ringHomDef_101 fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (aux_decl_814 H μ (a.G.map x)) →
    ∃ I : aux_sym_4592 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : aux_sym_4592 p H μ σ k a U), (∀ V π, aux_sym_10576 U V π → ∃ I', I.AuxNs1905 I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, AuxNs4262 p A → Lift p φ → aux_sym_7528 p H a φ (z.comp I.x) G → (AuxNs6441 H μ G ↔ z.comp I.c.φ = φ.comp z)
def auxDef_12068 : Prop := auxDef_4276 fun p n _ H μ _ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) (u : aux_sym_5046 n A) (k : ℕ), AuxNs4262 p A → Lift p φ →
  auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u → ringHomSubringDef H u → ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : aux_sym_5046 n B), AuxNs4262 p B ∧ AuxNs2954 p i ∧
    i.Finite ∧ (∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap i = P) ∧ Lift p ψ ∧
    ψ.comp i = i.comp φ ∧ auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) h ∧ aux_sym_7783 p k (h.map ψ * u.map i) h ∧ ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε,
      AuxNs4262 p T → Lift p χ → χ.comp y = y.comp φ → auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) ε → aux_sym_7783 p k (ε.map χ * u.map y) ε →
        ∃! z : B →+* T, z.comp i = y ∧ aux_sym_7783 p k (h.map z) ε
def ringHomDef_82 : Prop := ringHomDef_101 fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : aux_sym_4592 p H μ σ 0 a U) k,
  (∀ u : aux_sym_5046 n U.S, I₀.c.G = aux_sym_2935 p H μ U.S * u → ringHomSubringDef H u) →
  ∃ (J : aux_sym_8950 p W m) (I : aux_sym_4592 p H μ σ k a J) (π : U.S →+* J.S), aux_decl_886 I π I₀.x
def ringHomDef_58 : Prop := ringHomDef_101 fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : aux_sym_4592 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, AuxNs4262 p A →
  Lift p φ → aux_sym_7528 p H I.c φ z G → (∃ Z u, AuxNs1402 H μ ⊤ Z ∧ auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u ∧ aux_sym_7783 p k u 1 ∧ G = aux_sym_2935 p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ AuxNs420 p H μ σ N, ∃ G', aux_sym_1456 p H μ ⊤ G' ∧ AuxNs4985 φ G G' (x.map (z.comp U.j))
def ringHomDef_86 : Prop := auxDef_10235 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : AuxStruct76 _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.AuxNs149 p H μ Λ' → (∀ i, derivationRingHomSumDef H a a' (a.d i) (RingHom.id R) η Γ) → aux_sym_7528 p H a' a.φ η G' → AuxNs4985 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    AuxNs4262 p A → Lift p φ → aux_sym_7528 p H a φ z G₁ → aux_sym_7528 p H a' φ (z.comp η) G₂ → AuxNs4985 φ G₁ G₂ (Γ.map z)
def auxDef_12274 : Prop := auxDef_10235 fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : AuxStruct76 n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → aux_sym_5046 n (MvPowerSeries ι A)) Γ', AuxNs4262 p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, AuxNs6441 H μ (Γ s) ∧ ∀ d : aux_sym_10287 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → derivationRingHomSumDef H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def auxDef_11946 : Prop := auxDef_3532 fun {p} e _ => ∀ N, (∀ Γ : aux_sym_5046 e.s.N e.W, aux_sym_10408 p e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) N Γ → aux_sym_7783 p (2 * N + 1) (Γ.map e.ringHomDef_149) Γ →
    ∃ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃ g, AuxNs120 e.H.L g ∧ Γ * aux_sym_2935 p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (aux_sym_5046 e.s.N e.W), ↑s ⊆ AuxNs420 p e.H e.μ e.ringHomDef_149 N ∧ ∀ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃! x', x' ∈ s ∧
    ∃ g : aux_sym_5046 e.s.N e.W, IsUnit g ∧ x = g * x'
def auxDef_12031 : Prop := auxDef_3532 fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, aux_sym_8272 p φ φ (RingHom.id O) →
  AuxNs1402 e.H e.μ ⊤ Z → auxDef_3608 e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) u → aux_sym_7783 p (4 * N + 1) u 1 → IsUnit (aux_decl_814 e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (aux_sym_2935 p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃ g, AuxNs120 e.H.L g ∧
    aux_sym_7757 φ (aux_sym_2935 p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def aux_sym_6270 : Prop := auxDef_6063 fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : AuxStruct76 _ m R) (a' : AuxStruct76 _ m R') (U V : aux_sym_8950 p e.W m) N
  (I : aux_sym_4592 p e.H e.μ e.ringHomDef_149 (4 * N + 1) a U) (I' : aux_sym_4592 p e.H e.μ e.ringHomDef_149 (4 * N + 1) a V) π, ∀ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* aux_sym_4890 1 e.W) (F : V.S →+* r.O), a.AuxNs149 p e.H e.μ ⊤ → a'.AuxNs149 p e.H e.μ ⊤ → I.AuxNs1905 I' π →
    AuxNs120 e.H.L g → AuxNs6441 e.H e.μ g → (∀ d, derivationRingHomSumDef e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → aux_sym_7528 p e.H a' I'.c.φ y G' →
    AuxNs4985 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → AuxNs3229 r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      aux_sym_4191 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
def submonoidDef_3 : Prop := auxDef_3532 fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (aux_sym_5046 e.s.N e.W)), ↑S ⊆ aux_sym_7044 e.H e.μ e.ringHomDef_149 →
  (∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, aux_sym_7783 p k g 1 ∨ g ∈ aux_sym_5566.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    aux_sym_6941 e.H π i ∧ (∀ ν (u : e.Wˣ), aux_sym_10459 e.H π i ν → e.ringHomDef_149 u = u → aux_sym_7783 p 1 (h * e.H.aux_sym_9569 ν u) (e.H.aux_sym_9569 ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = aux_sym_7044 e.H e.μ e.ringHomDef_149
def ringHomDef_138 : Prop := auxDef_4276 fun p _ _ H μ Λ _ => ∀ (W : Type) [CommRing W] (σ : W →+* W) m (c : AuxStruct76 _ m (aux_sym_4890 m W)), AuxNs4262 p W → c.AuxNs149 p H μ Λ →
  (∀ i, c.t i = X i ∧ constantCoeff (c.φ (X i)) = 0 ∧ ∀ w, c.d i (C w) = 0) → c.φ.comp C = C.comp σ → c.G = aux_sym_2935 p H μ _ →
  (∀ i, AuxNs1402 H μ Λ (c.A i)) ∧ ∀ b, ∃! q, constantCoeff q = 1 ∧ c.φ q = q ^ p ∧ ∀ i, c.d i q = q * c.A i b

end aux_sym_6671.aux_sym_6390
