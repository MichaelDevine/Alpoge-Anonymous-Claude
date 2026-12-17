import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent3
import Proofs.Matrix.MatrixDetRingHom40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix MvPowerSeries
open aux_sym_7836 (AuxNs4060)

abbrev aux_sym_4890 (m : ℕ) (A : Type) := MvPowerSeries (Fin m) A
def auxDef_5292 (p : ℕ) (A : Type) [CommRing A] : Prop := ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
def aux_sym_305 {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (β : A →+* B) : Prop := ∀ a, (p : B) ∣ β a → (p : A) ∣ a
section
variable (p : ℕ) {n l m : ℕ} (H : AuxNs4060 n l) (μ : Fin l → ℤ) (Λ : aux_sym_5566.AuxStruct24 l) {A R : Type} [CommRing A] [CommRing R]
def aux_sym_10408 (N : ℕ) (Γ : aux_sym_5046 n A) : Prop := (∀ x, (p : A) ^ N • (Γ * ad H.L A x) = ad H.L A (Γ *ᵥ x) * Γ) ∧
  (∃ Γ', Γ * Γ' = (p : A) ^ (2 * N) • 1) ∧ ∀ i j, Γ i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def aux_sym_7757 (φ : A →+* A) (G Γ₀ : aux_sym_5046 n A) (N : ℕ) : aux_sym_5046 n A := Γ₀.map (φ ^ N : A →+* A) * aux_decl_495 φ G N
structure Pair (φ : A →+* A) (N : ℕ) (G G' γ : aux_sym_5046 n A) : Prop where
  wn : aux_sym_1456 p H μ Λ G ∧ aux_sym_1456 p H μ Λ G'
  up : aux_sym_10408 p H Λ N γ
  aux_sym_1126 : AuxNs4985 φ G G' γ
def AuxNs4853 (φ : aux_sym_4890 m A →+* aux_sym_4890 m A) (G₀ G₀' γ : aux_sym_5046 n A) (G G' Γ : aux_sym_5046 n (aux_sym_4890 m A)) : Prop := ∃ g₀ α α' β β', G₀ = aux_sym_2935 p H μ A * g₀ ∧
  (∀ k ∈ ({α, α', β, β'} : Set _), auxDef_3608 H Λ k ∧ k.map constantCoeff = 1) ∧ α' * γ.map C = γ.map C * α ∧
  β' * (γ.map C * aux_sym_2935 p H μ _) = γ.map C * aux_sym_2935 p H μ _ * β ∧ G = aux_sym_2935 p H μ _ * ((β.map φ)⁻¹ * g₀.map C * α) ∧
  G' * β' = G₀'.map C * α' ∧ Γ = β' * γ.map C
def AuxNs6552 (d : ℕ) (G : aux_sym_5046 n (aux_sym_4890 1 A)) : Prop := ∀ i j (s : Fin 1 →₀ ℕ), d < s 0 → coeff s (G i j) = 0
def AuxStruct302 (a : AuxStruct76 n m R) (φ : A →+* A) (G : aux_sym_5046 n A) (x : R →+* A) (k : aux_sym_5046 n A) : Prop :=
  auxDef_3608 H Λ k ∧ AuxNs6441 H μ k ∧ ∃ G₁, aux_sym_7528 p H a φ x G₁ ∧ AuxNs4985 φ G₁ G k
def AuxStruct76.aux_sym_10453 (a : AuxStruct76 n m R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (a.t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (a.t i) = τ i
end
structure aux_sym_7723 {p : ℕ} (e : Loc p) where
  O : Type
  [ring : CommRing O]
  ι : aux_sym_4890 1 e.W →+* O
  φ₁ : aux_sym_4890 1 e.W →+* aux_sym_4890 1 e.W
  φ : O →+* O
  τ : Oˣ
  ρ : O →+* LaurentSeries (IsLocalRing.ResidueField e.W)
  A : ℕ → Subring O
  aux_sym_9569 : ringHomDef_14 p e.ringHomDef_149 φ₁ ∧ φ.comp ι = ι.comp φ₁ ∧ τ.1 = ι (X 0)
  aux_sym_3807 : AuxNs4262 p O ∧ Lift p φ ∧ (Ideal.span {(p : O)}).IsMaximal ∧ aux_sym_305 p ι
  res : Function.Surjective ρ ∧ ρ p = 0 ∧ ρ τ = HahnSeries.single 1 1 ∧
    ∀ y, (∃ f, HahnSeries.ofPowerSeries ℤ _ f = ρ y) ↔ ∃ s, (p : O) ∣ y - ι s
  mem : ∀ d, ∃ θ : aux_sym_4890 1 (aux_sym_4890 1 e.W) →+* O, θ.comp C = ι ∧ θ (X 0) = p * τ⁻¹.1 ^ d ∧ A d = θ.range
  sg : ∃ s : O →+* O, s.comp ι = ι.comp (MvPowerSeries.map e.ringHomDef_149) ∧ s.comp φ = φ.comp s
attribute [instance] aux_sym_7723.ring
def aux_sym_7723.aux_sym_9184 {p : ℕ} {e : Loc p} (r : aux_sym_7723 e) (d : ℕ) (t : e.w.V) (ev : r.A d →+* e.w.V) : Prop := e.v.ν t.1 < 1 ∧
  (p : ℝ)⁻¹ < e.v.ν t.1 ^ d ∧ (∀ c h, ev ⟨r.ι (C c), h⟩ = e.ι c) ∧ ∀ h, ev ⟨r.τ.1, h⟩ = t
def auxDef_6063 (Q : ∀ {p : ℕ} (e : Loc p), aux_sym_7723 e → ℕ → Prop) : Prop := auxDef_3532 fun e c => ∀ r, Q e r c

def powerSeriesIdealRingHomDef : Prop := ∀ (p m : ℕ) (A : Type) [CommRing A] (φ₀ : A →+* A), p.Prime → AuxNs4262 p A → Lift p φ₀ →
  (∃! φ : aux_sym_4890 m A →+* aux_sym_4890 m A, ringHomDef_14 p φ₀ φ) ∧ (∀ φ : aux_sym_4890 m A →+* aux_sym_4890 m A, ringHomDef_14 p φ₀ φ → Lift p φ) ∧ AuxNs4262 p (aux_sym_4890 m A) ∧
  (auxDef_5292 p A → auxDef_5292 p (aux_sym_4890 m A)) ∧ (∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : Fin m → B),
    (∀ i, τ i ∈ I) → ∃! f : aux_sym_4890 m A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i) ∧
  IsAdicComplete (Ideal.span (Set.range (X : _ → aux_sym_4890 m A))) (aux_sym_4890 m A) ∧ IsAdicComplete (Ideal.span (insert (p : aux_sym_4890 m A) (Set.range X))) (aux_sym_4890 m A) ∧
  AuxNs4262 p (PowerSeries A) ∧ ∃ φ : PowerSeries A →+* PowerSeries A, Lift p φ ∧ φ .X = .X ^ p ∧ ∀ c, φ (.C c) = .C (φ₀ c)
def auxDef_13510 : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (φ : A →+* A) (h : A), p.Prime → IsRegular (p : A) → Lift p φ →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B), AuxNs4262 p B ∧ Lift p ψ ∧ ψ.comp i = i.comp φ ∧ IsUnit (i h) ∧
    (∀ b, ∃ a k, (p : B) ∣ i h ^ k * b - i a) ∧ (∀ a, (p : B) ∣ i a → ∃ k, (p : A) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! g : B →+* T, g.comp i = f
def auxDef_721 : Prop := auxDef_3532 fun e _ => Nonempty (aux_sym_7723 e)
def idealDef_100 : Prop := auxDef_6063 fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ aux_sym_6279 p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.aux_sym_9184 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.aux_sym_9184 d t ev → ev y = 0) → y = 0
def coeffFinsuppDef : Prop := auxDef_6063 fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : aux_sym_4890 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def auxDef_10730 : Prop := auxDef_6063 fun {p} _ r _ => ∀ n (c : aux_sym_5046 n r.O) (B B' : aux_sym_5046 n (aux_sym_4890 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : aux_sym_5046 n (aux_sym_4890 1 _), c = c₀.map r.ι
def aux_sym_7009 : Prop := auxDef_6063 fun {p} e r _ => ∃ (φ₂ : aux_sym_4890 2 e.W →+* _) (aux_sym_3354 : Fin 2 → aux_sym_4890 2 e.W →+* aux_sym_4890 1 e.W) (pr : Fin 2 → aux_sym_4890 1 e.W →+* aux_sym_4890 2 e.W)
  (β : aux_sym_4890 2 e.W →+* PowerSeries r.O), ringHomDef_14 p e.ringHomDef_149 φ₂ ∧ aux_sym_305 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (aux_sym_3354 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (aux_sym_3354 i) = (aux_sym_3354 i).comp φ₂ ∧ constantCoeff.comp (aux_sym_3354 i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (aux_sym_3354 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff

def ringHomDef_157 : Prop := auxDef_4276 fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : aux_sym_5046 n A), AuxNs4262 p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (aux_sym_7757 φ G γ N) ∧
    (∀ k, auxDef_3608 H Λ k → AuxNs6441 H μ γ → (AuxNs6441 H μ (k * γ) ↔ AuxNs6441 H μ k)) ∧
    ∀ m (ψ : aux_sym_4890 m A →+* aux_sym_4890 m A) G₁ aux_sym_3778 Γ, ringHomDef_14 p φ ψ → AuxNs4853 p H μ Λ ψ G G' γ G₁ aux_sym_3778 Γ → Pair p H μ Λ ψ N G₁ aux_sym_3778 Γ ∧
      G₁.map constantCoeff = G ∧ aux_sym_3778.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def localRingSubringDef : Prop := aux_sym_5566.AuxNs366 fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], aux_sym_5566.AuxNs149 c (⊤ : Subring A) → ∀ g : aux_sym_5046 _ A,
  auxDef_3608 H Λ g → aux_sym_5566.idealDef_9 (IsLocalRing.maximalIdeal A) g 1 → g ∈ aux_sym_5566.G H Λ ⊤
def ringHomDef_155 : Prop := auxDef_4276 fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : aux_sym_5046 n B), AuxNs4262 p B → Lift p φ →
  auxDef_5292 p B → Pair p H μ Λ φ N G G' Γ → IsUnit (aux_decl_814 H μ G) → IsUnit (aux_decl_814 H μ G') →
  ∃ Z, AuxNs1402 H μ Λ Z ∧ AuxNs6441 H μ (ex H ((p : B) • Z) * aux_sym_7757 φ G Γ N)
variable {p : ℕ} (e : Loc p)
def Loc.aux_sym_7879 (Λ : aux_sym_5566.AuxStruct24 e.l) (b h : aux_sym_5046 e.s.N e.K) (G : aux_sym_5046 e.s.N e.W) : Prop := h ∈ aux_sym_5566.G e.H Λ ⊤ ∧ aux_sym_1456 p e.H e.μ Λ G ∧
  b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
def auxDef_1028 (r : aux_sym_7723 e) (Λ : aux_sym_5566.AuxStruct24 e.l) (N : ℕ) (b h h' : aux_sym_5046 e.s.N e.K) (G G' Γ : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)) : Prop := ∃ G₀ G₀' γ,
  e.aux_sym_7879 Λ b h G₀ ∧ e.aux_sym_7879 Λ b h' G₀' ∧ h' * γ.map e.W.subtype = (p : e.K) ^ N • h ∧ Pair p e.H e.μ Λ e.ringHomDef_149 N G₀ G₀' γ ∧
  AuxNs4853 p e.H e.μ Λ r.φ₁ G₀ G₀' γ G G' Γ ∧ ¬ (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ G ∧ ¬ (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ G'
variable {e} in
def aux_sym_7723.AuxNs6116 (r : aux_sym_7723 e) (Λ : aux_sym_5566.AuxStruct24 e.l) (j : ℕ) (Γ : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)) : Prop := ∃ Z, AuxNs1402 e.H e.μ Λ Z ∧
  AuxNs6441 e.H e.μ (ex e.H ((p : r.O) • Z) * Γ.map r.ι) ∧ ∀ i, r.τ.1 ^ j * Z i ∈ r.A j
def auxDef_7544 : Prop := auxDef_6063 fun {p} e r c => ∀ Λ b, (∀ h, e.aux_sym_7894 Λ e.μ b h → ∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, ∃ G, e.aux_sym_7879 Λ b (h * k) G) ∧
  (∀ h G, e.aux_sym_7879 Λ b h G → b ∈ aux_sym_5566.G e.H Λ ⊤ → e.aux_sym_7894 Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.aux_sym_7894 Λ e.μ b h → e.aux_sym_7879 Λ b h G₀ → e.aux_sym_7879 Λ b h' G₀' → e.aux_sym_1601 N (h⁻¹ * h') →
    ∃ G G' Γ, auxDef_1028 e r Λ N b h h' G G' Γ ∧ AuxNs6552 (c * p) G ∧ AuxNs6552 c Γ
def auxDef_10915 : Prop := ∀ c₀ : ℕ, auxDef_6063 fun {p} e r c => ∀ Λ N b h h' G G' Γ, auxDef_1028 e r Λ N b h h' G G' Γ →
  ∃ j, r.AuxNs6116 Λ j (aux_sym_7757 r.φ₁ G Γ N) ∧ (AuxNs6552 (c₀ * p) G → AuxNs6552 c₀ Γ → j ≤ c * p ^ N)
def idealDef_74 : Prop := auxDef_6063 fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : AuxStruct76 _ m R) x G₂ (G : aux_sym_5046 _ (aux_sym_4890 1 e.W)) g, a.AuxNs149 p e.H e.μ ⊤ →
  a.aux_sym_10453 p → AuxNs3229 r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.AuxNs120 e.H.L g →
  aux_sym_1456 p e.H e.μ ⊤ G → aux_sym_7528 p e.H a r.φ x G₂ → AuxNs4985 r.φ (G.map r.ι) G₂ g → ∃ f k, AuxStruct302 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    aux_sym_6522 e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)

end aux_sym_6671.aux_sym_4504
