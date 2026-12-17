import Proofs.Galois.GaloisIntermediateFieldNumberField55
import Proofs.IntermediateField.IntermediateFieldPowerSeriesLaurent

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs4060)
open Lie (AuxNs120)

section
variable (p : ℕ) {n l m : ℕ} (H : AuxNs4060 n l) (μ : Fin l → ℤ) (Λ : aux_sym_5566.AuxStruct24 l) {A R : Type} [CommRing A] [CommRing R]
def auxDef_3608 (g : aux_sym_5046 n A) : Prop := AuxNs120 H.L g ∧ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def AuxNs6441 (g : aux_sym_5046 n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → g i j = 0
def aux_sym_2935 (A : Type) [CommRing A] : aux_sym_5046 n A := diagonal fun i => (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat
def aux_sym_1456 (G : aux_sym_5046 n A) : Prop := ∃ g, auxDef_3608 H Λ g ∧ G = aux_sym_2935 p H μ A * g
def AuxNs4985 (φ : A →+* A) (G G' c : aux_sym_5046 n A) : Prop := G' * c = c.map φ * G
def aux_decl_814 (G : aux_sym_5046 n A) : A := (G.submatrix (fun i : {i // H.wt i ⬝ᵥ μ = 1} => i.1) fun i => i.1).det
def AuxNs1402 (X : aux_sym_3583 n A) : Prop := ∀ i, X i ≠ 0 → H.wt i ⬝ᵥ μ = -1 ∧ H.wt i ∈ Λ
def ex (X : aux_sym_3583 n A) : aux_sym_5046 n A := 1 + ad H.L A X + Ring.inverse (2 : A) • ad H.L A X ^ 2
def AuxNs462 (I : Ideal A) (x x' : R →+* A) : Prop := ∀ f, x' f - x f ∈ I
def AuxNs4262 (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (Ideal.span {(p : A)}) A
def Lift (φ : A →+* A) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : A)}
def aux_sym_6279 (I : Ideal A) (π : A) : Prop := IsRegular (p : A) ∧ IsRegular π ∧ IsAdicComplete I A ∧ (p : A) ∈ I ∧ π ∈ I ∧
  ∃ q : ℕ → A, (∀ j, (j + 1).factorial • q j = π ^ j) ∧ (∀ j, q (j + 1) ∈ I) ∧ ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ I ^ k
structure AuxStruct76 (n m : ℕ) (R : Type) [CommRing R] where
  t : Fin m → R
  d : Fin m → Derivation ℤ R R
  A : Fin m → aux_sym_3583 n R
  φ : R →+* R
  G : aux_sym_5046 n R
variable (a : AuxStruct76 n m R)
structure AuxStruct76.AuxNs149 : Prop where
  pad : AuxNs4262 p R ∧ Lift p a.φ
  aux_sym_4369 : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (τ : Fin m → B),
    (∀ i, τ i - x (a.t i) ∈ I) → ∃! x', AuxNs462 I x x' ∧ ∀ i, x' (a.t i) = τ i
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  aux_sym_7285 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
  aux_sym_1211 : ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (Matrix.of fun i j => a.A i (e j).1).det
  flat : ∀ i, a.G.map (a.d i) + a.G * ad H.L R (a.A i) =
    ad H.L R (∑ j, a.d i (a.φ (a.t j)) • fun c => a.φ (a.A j c)) * a.G
  wn : aux_sym_1456 p H μ Λ a.G
def aux_sym_3864 : List (Fin m) → aux_sym_5046 n R
  | [] => 1
  | i :: s => (aux_sym_3864 s).map (a.d i) + aux_sym_3864 s * ad H.L R (a.A i)
def aux_sym_6522 (I : Ideal A) (x x' : R →+* A) (Y : aux_sym_5046 n A) : Prop := AuxNs462 I x x' ∧ ∃ q : (Fin m → ℕ) → A,
  (∀ J, (∏ i, (J i).factorial) • q J = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i) ∧ ∀ k, ∀ᶠ N in Filter.atTop,
    aux_sym_5566.idealDef_9 (I ^ k) Y (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      q J • (aux_sym_3864 H a ((List.finRange m).flatMap fun i => List.replicate (J i) i)).map x)
def aux_sym_7528 (φ : A →+* A) (x : R →+* A) (G : aux_sym_5046 n A) : Prop :=
  ∃ Y, aux_sym_6522 H a (Ideal.span {(p : A)}) (x.comp a.φ) (φ.comp x) Y ∧ G = Y * a.G.map x
end
def auxDef_4276 (Q : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop) : Prop :=
  aux_sym_5566.AuxNs366 fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c

instance (q : Nat.Primes) : Fact q.1.Prime := ⟨q.2⟩
abbrev aux_sym_1633 (p : ℕ) := ∀ q : {q : Nat.Primes // q.1 ≠ p}, ℚ_[q.1.1]
structure AuxStruct242 where
  s : AuxNs6498.AuxNs38
  l : ℕ
  H : AuxNs4060 s.N l
  μ : Fin l → ℤ
  hH : aux_sym_5566.Std H ∧ H.L = s.L ∧ ∀ a, H.wt a ⬝ᵥ μ + 1 = (s.w a : ℕ)
structure Loc (p : ℕ) extends AuxStruct242 where
  v : AuxNs5604 p
  cp : AuxNs2424.aux_sym_7783 v
  w : AuxNs6498.aux_sym_360 p
  aux_sym_3482 : ∀ x, x ∈ w.V ↔ v.ν x ≤ 1
  K : Subfield ℂ
  σ : K ≃+* K
  hK : (∀ x, (σ x : ℂ) = v.σ x) ∧ ∀ x, x ∈ K ↔ ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}, v.ν (x - b) < ε
  ϖ : Kˣ
  hϖ : ϖ.1 = p
section
variable {p : ℕ} (e : Loc p)
def Loc.W : ValuationSubring e.K := e.w.V.comap e.K.subtype
def Loc.ι : e.W →+* e.w.V := (e.K.subtype.comp e.W.subtype).codRestrict e.w.V fun a => a.2
def Loc.ringHomDef_149 : e.W →+* e.W := (e.σ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
  (e.aux_sym_3482 _).2 (((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1).trans_le ((e.aux_sym_3482 _).1 a.2))
def Loc.aux_sym_7894 (Λ : aux_sym_5566.AuxStruct24 e.l) (μ' : Fin e.l → ℤ) (b h : aux_sym_5046 e.s.N e.K) : Prop := h ∈ aux_sym_5566.G e.H Λ ⊤ ∧
  AuxNs2424.AuxNs6111 e.H Λ e.W.toSubring e.ϖ μ' (h⁻¹ * b * h.map e.σ)
def Loc.aux_sym_6220 (b : aux_sym_5046 e.s.N e.K) : ℕ → aux_sym_5046 e.s.N e.K → aux_sym_5046 e.s.N e.K
  | 0, h => h
  | N + 1, h => b * (Loc.aux_sym_6220 b N h).map e.σ
def Loc.aux_sym_1601 (N : ℕ) (g : aux_sym_5046 e.s.N e.K) : Prop := ∀ i j, (p : e.K) ^ N * g i j ∈ e.W
def Loc.AuxNs4741 (h h' : aux_sym_5046 e.s.N e.K) : Prop := ∃ k ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, h' = h * k
end
structure AuxStruct292 (D : AuxStruct54) (C : D.AuxNs171) extends AuxStruct242 where
  r : ℕ
  N₀ : ℕ
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (AuxNs6498.DerivationMatrixDetStruct C s K₁ N₀)
  𝔱 : aux_sym_5898 D.n
  aux_sym_7269 : AuxNs6498.aux_sym_6058 D D.y₀ 𝔱
  aux_sym_7617 : r.Prime ∧ 0 < N₀ ∧ 3 * r ∣ N₀ ∧ AuxNs6498.AuxNs1678 C s 𝒢
  l₀ : ℕ
  H₀ : AuxNs4060 D.n l₀
  P₀ : aux_sym_5046 D.n ℂ
  aux_sym_8571 : aux_sym_5566.Std H₀ ∧ IsUnit P₀ ∧ (∀ i j, IsAlgebraic ℚ (P₀ i j)) ∧ (∀ x, P₀ * ad H₀.L ℂ x = ad D.L ℂ (P₀ *ᵥ x) * P₀) ∧
    ∀ x, aux_sym_5566.AuxStruct67 H₀ x → P₀ *ᵥ x ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ)))
structure aux_sym_6649 (D : AuxStruct54) (C : D.AuxNs171) (p : ℕ) [Fact p.Prime] extends Loc p, AuxStruct292 D C where
  δ : aux_sym_5046 D.n ℚ
  𝒜 : ∀ M, Set (AuxNs6498.AuxStruct121 w C s M)
  Φ : ∀ {M} (a : AuxNs6498.AuxStruct121 w C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R
  fix : ¬ p ∣ N₀ ∧ (∀ a ∈ K₁, v.σ a = a) ∧ ∀ i j, v.σ (P₀ i j) = P₀ i j
  aux_sym_9828 : AuxNs6498.CoprimeStruct2 w C r 3 D.y₀ 𝔱 δ
  fld_1150 : AuxNs6498.IntermediateFieldIdealRingHomStruct w C s H 𝒜 Φ 𝒢 r 3 D.y₀ 𝔱 δ
  aux_sym_2926 : ∀ d α y, AuxNs6498.aux_sym_10430 D D d α → AuxNs6498.auxDef_8790 w C y → AuxNs6498.auxDef_8790 w C (AuxNs6498.aux_sym_79 α y)
  cm : ∀ y ∈ D.X, D.sd y = 0 → AuxNs6498.auxDef_8790 w C y
  aux_sym_1252 : ¬ r ∣ 3
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p)
abbrev AuxStruct153 := Matrix (Fin e.s.N) (Fin D.n) ℂ
def aux_sym_6649.aux_sym_78 {M : ℕ} (a : AuxNs6498.AuxStruct121 e.w C e.s M) (φ : a.R →+* a.R) : AuxStruct76 e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, e.Φ a φ⟩
def aux_sym_4055 {n : ℕ} (p : ℕ) (α : aux_sym_5046 n ℚ) : aux_sym_5046 n (aux_sym_1633 p) := α.map fun x _ => (x : ℚ_[_])
def normDef_41 {n : ℕ} (M : ℕ) (a b : aux_sym_5046 n (aux_sym_1633 p)) : Prop := ∀ i j q, ‖(a - b) i j q‖ ≤ ‖(M : ℚ_[q.1.1])‖
def AuxNs6770 {n : ℕ} (u : ℕ → aux_sym_5046 n ℤ) (a : aux_sym_5046 n (aux_sym_1633 p)) : Prop := ∀ M, 0 < M → M.Coprime p → normDef_41 M (aux_sym_4055 p (AuxNs6498.aux_sym_3395 (u M))) a
variable (D p) in
def aux_sym_2902 : Set (aux_sym_5046 D.n (aux_sym_1633 p)) := {a | ∃ d α k, AuxNs6498.aux_sym_10430 D D d α ∧ a = aux_sym_4055 p α * k ∧
  ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.aux_sym_5807 3, normDef_41 M (aux_sym_4055 p (aux_sym_5088 γ)) k}
variable (D p) in
def aux_sym_8795 (M : ℕ) : Set (aux_sym_5046 D.n (aux_sym_1633 p)) := {k | k ∈ aux_sym_2902 D p ∧ normDef_41 M k 1 ∧ normDef_41 1 k⁻¹ 0}
def aux_sym_6649.aux_sym_6952 : Set (aux_sym_5046 D.n (aux_sym_1633 p)) := {a | ∃ d α, ∃ k ∈ aux_sym_8795 D p 3, AuxNs6498.aux_sym_10430 D D d α ∧ a = aux_sym_4055 p α * k ∧
  ∀ c ∈ e.𝒜 3, ∀ x y E, c.aux_sym_7508 x y E → ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E * AuxNs6498.aux_decl_38 α = g * E}
structure aux_sym_3628 where
  y : aux_sym_3583 D.n ℝ
  a : aux_sym_5046 D.n (aux_sym_1633 p)
  E : AuxStruct153 e
variable {e}
def aux_sym_3628.AuxNs149 (P : aux_sym_3628 e) : Prop := AuxNs6498.auxDef_8790 e.w C P.y ∧ P.a ∈ aux_sym_2902 D p
def aux_sym_3628.aux_decl_212 (P : aux_sym_3628 e) (η : aux_sym_5046 D.n (aux_sym_1633 p)) : aux_sym_3628 e := ⟨P.y, P.a * η, P.E⟩
def aux_sym_3628.aux_sym_53 (g : aux_sym_5046 e.s.N e.K) (P : aux_sym_3628 e) : aux_sym_3628 e := ⟨P.y, P.a, g.map e.K.subtype * P.E⟩
def aux_sym_8306 (d : ℕ) (P Q : aux_sym_3628 e) : Prop := ∃ α, AuxNs6498.aux_sym_10430 D D d α ∧ Q.y = AuxNs6498.aux_sym_79 α P.y ∧ Q.a = aux_sym_4055 p α * P.a ∧ Q.E * AuxNs6498.aux_decl_38 α = P.E
def Eq (P Q : aux_sym_3628 e) : Prop := ∃ d, d.Coprime p ∧ aux_sym_8306 d P Q
def aux_sym_6738 (P : aux_sym_3628 e) (c : AuxNs6498.AuxStruct121 e.w C e.s 3) (x : c.R →+* e.w.V) (h : aux_sym_5046 e.s.N ℂ) : Prop := c ∈ e.𝒜 3 ∧ P.AuxNs149 ∧
  ∃ Q, Eq P Q ∧ Q.a ∈ aux_sym_8795 D p 3 ∧ ∃ E₀, c.aux_sym_7508 x Q.y E₀ ∧ Q.E = h * E₀
def aux_sym_22 (P Q : aux_sym_3628 e) : Prop := ∃ P' Q', Eq P P' ∧ Eq Q Q' ∧ P'.a ∈ aux_sym_8795 D p 3 ∧ ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.aux_sym_5807 3,
  AuxNs6498.aux_sym_5458 e.w C (3 * M) 0 (aux_sym_47 γ P'.y) Q'.y ∧ normDef_41 (3 * M) (aux_sym_4055 p (aux_sym_5088 γ) * P'.a) Q'.a
def aux_sym_7106 (P Q : aux_sym_3628 e) : Prop := aux_sym_22 P Q ∧ ∃ c x x' h φ, ∃ (π : e.w.V) (Y : aux_sym_5046 e.s.N e.w.V), aux_sym_6738 P c x (h * Y.map e.w.V.subtype) ∧
  aux_sym_6738 Q c x' h ∧ e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹ ∧ aux_sym_6522 e.H (e.aux_sym_78 c φ) (Ideal.span {π}) x x' Y
def aux_sym_7954 (P : aux_sym_3628 e) (h b : aux_sym_5046 e.s.N e.K) : Prop := h ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ ∃ (c : AuxNs6498.AuxStruct121 e.w C e.s 3) (x : c.R →+* e.W),
  aux_sym_6738 P c (e.ι.comp x) (h.map e.K.subtype) ∧ ∃ φ G, AuxNs6498.Lift c φ ∧ aux_sym_7528 p e.H (e.aux_sym_78 c φ) e.ringHomDef_149 x G ∧
    b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
structure AuxNs444 (Λ : aux_sym_5566.AuxStruct24 e.l) (P : aux_sym_3628 e) where
  m : ℕ
  a : AuxStruct76 e.s.N m (MvPowerSeries (Fin m) e.W)
  ok : a.AuxNs149 p e.H e.μ Λ ∧ (∀ i, a.t i = .X i ∧ a.φ (.X i) = .X i ^ p) ∧ ∀ x, a.φ (.C x) = .C (e.ringHomDef_149 x)
  c : AuxNs6498.AuxStruct121 e.w C e.s 3
  F : c.R →+* MvPowerSeries (Fin m) e.W
  k : aux_sym_5046 e.s.N (MvPowerSeries (Fin m) e.W)
  iso : AuxNs120 e.H.L k ∧ AuxNs6441 e.H e.μ k ∧ ∃ φ G, AuxNs6498.Lift c φ ∧ aux_sym_7528 p e.H (e.aux_sym_78 c φ) a.φ F G ∧ AuxNs4985 a.φ G a.G k
  h : aux_sym_5046 e.s.N e.K
  aux_sym_3947 : h ∈ aux_sym_5566.G e.H Λ ⊤ ∧ ∃ P₀, aux_sym_7106 P P₀ ∧ aux_sym_6738 P₀ c (e.ι.comp (MvPowerSeries.constantCoeff.comp F))
    (h.map e.K.subtype * k.map fun f => ((MvPowerSeries.constantCoeff f : e.W) : e.K).1)
def AuxNs444.aux_sym_7508 {Λ : aux_sym_5566.AuxStruct24 e.l} {P : aux_sym_3628 e} (Δ : AuxNs444 Λ P) (ρ : ℝ) (U : aux_sym_3628 e) (ev : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V)
    (g : aux_sym_5046 e.s.N ℂ) : Prop := aux_sym_22 P U ∧ (∀ x, ev (.C x) = e.ι x) ∧ (∀ i, e.v.ν (ev (.X i)).1 ≤ ρ) ∧ ρ < 1 ∧
  g ∈ aux_sym_5566.G e.H Λ ⊤ ∧ aux_sym_6738 U Δ.c (ev.comp Δ.F) (g * Δ.k.map fun f => (ev f).1)
def aux_sym_8668 (τ : ℂ ≃+* ℂ) (P Q : aux_sym_3628 e) : Prop := ∃ c x x' h, aux_sym_6738 P c x h ∧ aux_sym_6738 Q c x' (h.map τ) ∧ (∀ f, (x' f : ℂ) = τ (x f)) ∧
  ∃ y' u u' E, C.AuxNs1714 τ P.y y' u ∧ AuxNs6770 u u' ∧ Eq ⟨y', u' * P.a, E⟩ Q
variable (e)
structure aux_sym_7938 (c : ℕ) (Y : ℕ → aux_sym_3628 e → aux_sym_5046 e.s.N e.K → aux_sym_3628 e → Prop) : Prop where
  ex : ∀ N P h b h', aux_sym_7954 P h b → e.aux_sym_7894 ⊤ e.μ b h' → e.aux_sym_1601 N (h⁻¹ * h') → ∃ Q, Y N P h' Q
  mk' : ∀ N P h b h' Q, aux_sym_7954 P h b → Y N P h' Q → ∃ h'', aux_sym_7954 Q h'' b ∧ e.AuxNs4741 (e.aux_sym_6220 b N h') h''
  uniq : ∀ N P P' h' h'' Q Q', Y N P h' Q → Y N P' h'' Q' → aux_sym_7106 P P' → e.AuxNs4741 h' h'' → aux_sym_7106 Q Q'
  hk : ∀ N P h' Q, ∀ η ∈ e.aux_sym_6952, Y N P h' Q → Y N (P.aux_decl_212 η) h' (Q.aux_decl_212 η)
  fr : ∀ N P h' Q, ∀ g ∈ aux_sym_5566.G e.H ⊤ ⊤, Y N P h' Q → Y N (P.aux_sym_53 g) (g * h') (Q.aux_sym_53 g)
  aux_sym_4629 : ∀ N P h' Q P' Q', Y N P h' Q → aux_sym_8668 e.v.σ P P' → aux_sym_8668 e.v.σ Q Q' → Y N P' (h'.map e.σ) Q'
  aux_sym_8492 : ∀ N P h b h' Q Λ (Δ : AuxNs444 Λ P) (Δ' : AuxNs444 Λ Q), aux_sym_7954 P h b → Y N P h' Q → e.aux_sym_7894 Λ e.μ b Δ.h → e.aux_sym_7894 Λ e.μ b h' →
    ∃ U U' ev aux_sym_6025 g, Δ.aux_sym_7508 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧ Δ'.aux_sym_7508 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' aux_sym_6025 g ∧
      aux_sym_8306 (p ^ (2 * N)) U U' ∧ ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def primeDef_117 (Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) (g : AuxStruct292 D C), Top.auxDef_13952 D → ∃ c, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D C p), e.toAuxStruct292 = g → c < p → Q e c
def auxDef_4256 : Prop := primeDef_117 fun e c => ∃ Y, aux_sym_7938 e c Y

end aux_sym_6671.aux_sym_4504
