import Proofs.PowerSeries.PowerSeriesLaurentMatrix2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Derivation.DerivationMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix MvPowerSeries
open aux_sym_7836 (AuxNs4060)
section
variable (p : ℕ) {n l m : ℕ} (H : AuxNs4060 n l) (μ : Fin l → ℤ) (Λ : aux_sym_5566.AuxStruct24 l) {A R : Type} [CommRing A] [CommRing R]
end
def AuxNs5224 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.Y.AuxStruct232) (Q : ∀ {p : ℕ} (e : Loc p), aux_sym_7723 e → ℕ → Prop) : Prop := AuxNs6407 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem AuxNs5224.up {h_step_22843 h_step_10426 h_step_18191 : ℕ} {Sₜ h_step_35028 : aux_sym_4729.Y.AuxStruct232} {Q} (h_step_38883 : AuxNs5224 (h_step_10426 := h_step_22843) (Sₜ := h_step_35028) Q) [h_step_33965 : aux_sym_4729.Y.aux_sym_5701 Sₜ h_step_35028 h_step_18191]
    [aux_sym_4729.Y.Le (Nat.add h_step_22843 h_step_18191) h_step_10426] : AuxNs5224 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) Q := aux_sym_6671.aux_sym_4504.AuxNs6407.up h_step_38883
def auxDef_7733 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => Nonempty (aux_sym_7723 e)
def idealDef_6 : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ aux_sym_6279 p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.aux_sym_9184 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.aux_sym_9184 d t ev → ev y = 0) → y = 0
def coeffFinsuppDef_2 : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : aux_sym_4890 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def auxDef_10153 : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} _ r _ => ∀ n (c : aux_sym_5046 n r.O) (B B' : aux_sym_5046 n (aux_sym_4890 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : aux_sym_5046 n (aux_sym_4890 1 _), c = c₀.map r.ι
def powerSeriesRingHomDef : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e r _ => ∃ (φ₂ : aux_sym_4890 2 e.W →+* _) (aux_sym_3354 : Fin 2 → aux_sym_4890 2 e.W →+* aux_sym_4890 1 e.W) (pr : Fin 2 → aux_sym_4890 1 e.W →+* aux_sym_4890 2 e.W)
  (β : aux_sym_4890 2 e.W →+* PowerSeries r.O), ringHomDef_14 p e.ringHomDef_149 φ₂ ∧ aux_sym_305 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (aux_sym_3354 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (aux_sym_3354 i) = (aux_sym_3354 i).comp φ₂ ∧ constantCoeff.comp (aux_sym_3354 i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (aux_sym_3354 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff
def ringHomDef_143 : Prop := AuxNs3454 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : aux_sym_5046 n A), AuxNs4262 p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (aux_sym_7757 φ G γ N) ∧
    (∀ k, auxDef_3608 H Λ k → AuxNs6441 H μ γ → (AuxNs6441 H μ (k * γ) ↔ AuxNs6441 H μ k)) ∧
    ∀ m (ψ : aux_sym_4890 m A →+* aux_sym_4890 m A) G₁ aux_sym_3778 Γ, ringHomDef_14 p φ ψ → AuxNs4853 p H μ Λ ψ G G' γ G₁ aux_sym_3778 Γ → Pair p H μ Λ ψ N G₁ aux_sym_3778 Γ ∧
      G₁.map constantCoeff = G ∧ aux_sym_3778.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def localRingSubringDef_2 : Prop := aux_sym_5566.AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], aux_sym_5566.AuxNs149 c (⊤ : Subring A) → ∀ g : aux_sym_5046 _ A,
  auxDef_3608 H Λ g → aux_sym_5566.idealDef_9 (IsLocalRing.maximalIdeal A) g 1 → g ∈ aux_sym_5566.G H Λ ⊤
def ringHomDef_12 : Prop := AuxNs3454 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : aux_sym_5046 n B), AuxNs4262 p B → Lift p φ →
  auxDef_5292 p B → Pair p H μ Λ φ N G G' Γ → IsUnit (aux_decl_814 H μ G) → IsUnit (aux_decl_814 H μ G') →
  ∃ Z, AuxNs1402 H μ Λ Z ∧ AuxNs6441 H μ (ex H ((p : B) • Z) * aux_sym_7757 φ G Γ N)
variable {p : ℕ} (e : Loc p)
def auxDef_13819 : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e r c => ∀ Λ b, (∀ h, e.aux_sym_7894 Λ e.μ b h → ∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, ∃ G, e.aux_sym_7879 Λ b (h * k) G) ∧
  (∀ h G, e.aux_sym_7879 Λ b h G → b ∈ aux_sym_5566.G e.H Λ ⊤ → e.aux_sym_7894 Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.aux_sym_7894 Λ e.μ b h → e.aux_sym_7879 Λ b h G₀ → e.aux_sym_7879 Λ b h' G₀' → e.aux_sym_1601 N (h⁻¹ * h') →
    ∃ G G' Γ, auxDef_1028 e r Λ N b h h' G G' Γ ∧ AuxNs6552 (c * p) G ∧ AuxNs6552 c Γ
def auxDef_7667 : Prop := ∀ c₀ : ℕ, AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.aux_sym_10453 c₀) fun {p} e r c => ∀ Λ N b h h' G G' Γ, auxDef_1028 e r Λ N b h h' G G' Γ →
  ∃ j, r.AuxNs6116 Λ j (aux_sym_7757 r.φ₁ G Γ N) ∧ (AuxNs6552 (c₀ * p) G → AuxNs6552 c₀ Γ → j ≤ c * p ^ N)
def idealDef_93 : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : AuxStruct76 _ m R) x G₂ (G : aux_sym_5046 _ (aux_sym_4890 1 e.W)) g, a.AuxNs149 p e.H e.μ ⊤ →
  a.aux_sym_10453 p → AuxNs3229 r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.AuxNs120 e.H.L g →
  aux_sym_1456 p e.H e.μ ⊤ G → aux_sym_7528 p e.H a r.φ x G₂ → AuxNs4985 r.φ (G.map r.ι) G₂ g → ∃ f k, AuxStruct302 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    aux_sym_6522 e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)
end aux_sym_6671.aux_sym_4504
