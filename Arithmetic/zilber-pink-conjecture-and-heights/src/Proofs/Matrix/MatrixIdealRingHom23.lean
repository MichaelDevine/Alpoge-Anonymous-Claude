import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix MvPowerSeries aux_sym_4504
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open Ideal (span)
section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
variable {p} {m : ℕ} (U V : aux_sym_8950 p W m)
variable {U V}
end
def ringHomDef_34 : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e r _ => ∀ m (U V : aux_sym_8950 p e.W m) π, aux_sym_10576 U V π → U.aux_sym_9049 → Nontrivial V.S → ∀ z ∈ U.aux_sym_4509,
  ∃ (f : U.S →+* aux_sym_4890 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f
section
variable (p : ℕ) {n l m : ℕ} (H : AuxNs4060 n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
variable {p H μ σ} {k : ℕ} {a : AuxStruct76 n m R} {U J : aux_sym_8950 p W m}
end
def AuxNs6651 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.Y.AuxStruct232) (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : AuxNs4060 n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → AuxStruct76 n m R →
    aux_sym_8950 p W m → Prop) : Prop := AuxNs945 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : aux_sym_8950 p W m), aux_sym_4396 p W → Lift p σ → Q p H μ σ a U
theorem AuxNs6651.up {h_step_22843 h_step_10426 h_step_18191 : ℕ} {Sₜ h_step_35028 : aux_sym_4729.Y.AuxStruct232} {Q} (h_step_38883 : AuxNs6651 (h_step_10426 := h_step_22843) (Sₜ := h_step_35028) Q) [h_step_33965 : aux_sym_4729.Y.aux_sym_5701 Sₜ h_step_35028 h_step_18191]
    [aux_sym_4729.Y.Le (Nat.add h_step_22843 h_step_18191) h_step_10426] : AuxNs6651 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) Q := aux_sym_6671.aux_sym_4504.AuxNs945.up h_step_38883
def idealRingHomSubringDef_4 : Prop := AuxNs3454 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : aux_sym_5046 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  AuxNs120 H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ aux_sym_5566.G H ⊤ (⊤ : Subring F) → ringHomSubringDef H g
def ringHomDef_80 : Prop := AuxNs6651 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (aux_decl_814 H μ (a.G.map x)) →
    ∃ I : aux_sym_4592 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : aux_sym_4592 p H μ σ k a U), (∀ V π, aux_sym_10576 U V π → ∃ I', I.AuxNs1905 I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, AuxNs4262 p A → Lift p φ → aux_sym_7528 p H a φ (z.comp I.x) G → (AuxNs6441 H μ G ↔ z.comp I.c.φ = φ.comp z)
def ringHomDef_56 : Prop := AuxNs6651 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 6)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : aux_sym_4592 p H μ σ 0 a U) k,
  (∀ u : aux_sym_5046 n U.S, I₀.c.G = aux_sym_2935 p H μ U.S * u → ringHomSubringDef H u) →
  ∃ (J : aux_sym_8950 p W m) (I : aux_sym_4592 p H μ σ k a J) (π : U.S →+* J.S), aux_decl_886 I π I₀.x
def ringHomDef_125 : Prop := AuxNs6651 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : aux_sym_4592 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, AuxNs4262 p A →
  Lift p φ → aux_sym_7528 p H I.c φ z G → (∃ Z u, AuxNs1402 H μ ⊤ Z ∧ auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u ∧ aux_sym_7783 p k u 1 ∧ G = aux_sym_2935 p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ AuxNs420 p H μ σ N, ∃ G', aux_sym_1456 p H μ ⊤ G' ∧ AuxNs4985 φ G G' (x.map (z.comp U.j))
def ringHomDef_61 : Prop := AuxNs945 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : AuxStruct76 _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.AuxNs149 p H μ Λ' → (∀ i, derivationRingHomSumDef H a a' (a.d i) (RingHom.id R) η Γ) → aux_sym_7528 p H a' a.φ η G' → AuxNs4985 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    AuxNs4262 p A → Lift p φ → aux_sym_7528 p H a φ z G₁ → aux_sym_7528 p H a' φ (z.comp η) G₂ → AuxNs4985 φ G₁ G₂ (Γ.map z)
def ringHomDef_97 : Prop := AuxNs945 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : AuxStruct76 n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → aux_sym_5046 n (MvPowerSeries ι A)) Γ', AuxNs4262 p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, AuxNs6441 H μ (Γ s) ∧ ∀ d : aux_sym_10287 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → derivationRingHomSumDef H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def finsetDef_333 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e _ => ∀ N, (∀ Γ : aux_sym_5046 e.s.N e.W, aux_sym_10408 p e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) N Γ → aux_sym_7783 p (2 * N + 1) (Γ.map e.ringHomDef_149) Γ →
    ∃ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃ g, AuxNs120 e.H.L g ∧ Γ * aux_sym_2935 p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (aux_sym_5046 e.s.N e.W), ↑s ⊆ AuxNs420 p e.H e.μ e.ringHomDef_149 N ∧ ∀ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃! x', x' ∈ s ∧
    ∃ g : aux_sym_5046 e.s.N e.W, IsUnit g ∧ x = g * x'
def ringHomDef_162 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, aux_sym_8272 p φ φ (RingHom.id O) →
  AuxNs1402 e.H e.μ ⊤ Z → auxDef_3608 e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) u → aux_sym_7783 p (4 * N + 1) u 1 → IsUnit (aux_decl_814 e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (aux_sym_2935 p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃ g, AuxNs120 e.H.L g ∧
    aux_sym_7757 φ (aux_sym_2935 p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def submonoidDef : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (aux_sym_5046 e.s.N e.W)), ↑S ⊆ aux_sym_7044 e.H e.μ e.ringHomDef_149 →
  (∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, aux_sym_7783 p k g 1 ∨ g ∈ aux_sym_5566.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    aux_sym_6941 e.H π i ∧ (∀ ν (u : e.Wˣ), aux_sym_10459 e.H π i ν → e.ringHomDef_149 u = u → aux_sym_7783 p 1 (h * e.H.aux_sym_9569 ν u) (e.H.aux_sym_9569 ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = aux_sym_7044 e.H e.μ e.ringHomDef_149
end aux_sym_6671.aux_sym_6390
