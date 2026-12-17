import Proofs.PowerSeries.PowerSeriesMatrixIdeal
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix MvPowerSeries
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
section
variable {L : ℕ} (a a' : AuxNs6498.AuxStruct121 e.w 𝒞 e.s L) {A : Type} [CommRing A]
variable (r : aux_sym_7723 e.toLoc)
end
variable {r : aux_sym_7723 e.toLoc} {N : ℕ} (𝔞 : aux_sym_7833 r N)
def AuxNs4825 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.Y.AuxStruct232) (Q : ∀ {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D 𝒞 p), aux_sym_7723 e.toLoc → ℕ → Prop) : Prop :=
  AuxNs5550 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem AuxNs4825.up {h_step_22843 h_step_10426 h_step_18191 : ℕ} {Sₜ h_step_35028 : aux_sym_4729.Y.AuxStruct232} {Q} (h_step_38883 : AuxNs4825 (h_step_10426 := h_step_22843) (Sₜ := h_step_35028) Q) [h_step_33965 : aux_sym_4729.Y.aux_sym_5701 Sₜ h_step_35028 h_step_18191]
    [aux_sym_4729.Y.Le (Nat.add h_step_22843 h_step_18191) h_step_10426] : AuxNs4825 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) Q := aux_sym_6671.aux_sym_4504.AuxNs5550.up h_step_38883
def ringHomDef_166 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 9)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => auxDef_8836 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  AuxNs6498.Over c a' η g 1 → AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) → aux_sym_7730 e c j x' →
  AuxNs5395 e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → AuxNs5395 e N a c κ j x x' Γ
def ringHomCoprimeDef_2 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (AuxNs14 e N a a' κ j x x' Γ → AuxNs14 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → AuxNs14 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → AuxNs14 e N a a' κ j x x' Γ) ∧
    (aux_sym_305 p β → IsRegular (p : B) → AuxNs5395 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → AuxNs5395 e N a a' κ j x x' Γ)) ∧
  (AuxNs5395 e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), AuxNs5395 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (AuxNs4262 p A → AuxNs14 e N a a' κ j x x' Γ ∧ AuxNs6441 e.H e.μ Γ) ∧ (∀ κ', normDef_41 L κ κ' → AuxNs5395 e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ aux_sym_8795 D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ aux_sym_8795 D p 3 →
      AuxNs6498.aux_sym_10430 D D d α → AuxNs6498.aux_sym_10430 D D d α' → AuxNs6498.Over a b η g α → AuxNs6498.Over a' b' η' g' α' → κ' * aux_sym_4055 p α = aux_sym_4055 p α' * κ →
      AuxNs5395 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def idealRingHomCoprimeDef : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → AuxNs6498.aux_sym_10430 D D d α →
  AuxNs6498.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, AuxNs4262 p A → Lift p φ →
    (ringHomDef_135 a φ G x (k * g.1.map x) ↔ ringHomDef_135 b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, aux_sym_6279 p I π → AuxNs462 (Ideal.span {π}) x x' →
    idealRingHomDef_20 a I x x' Y → idealRingHomDef_20 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def idealRingHomCoprimeDef_4 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e r _ => aux_decl_714 e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, ringHomDef_179 a a' r N κ f f' (k'⁻¹ * Γ * k) → aux_sym_10408 p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), auxDef_3608 e.H ⊤ l ∧ AuxNs6441 e.H e.μ l) →
  r.AuxNs6116 ⊤ j Γ → 2 * j ≤ d → ∀ (i : aux_sym_4890 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, AuxNs462 (Ideal.span {π}) (i.comp f') x' ∧ idealRingHomDef_20 a' (Ideal.span {u}) (i.comp f') x' Y ∧
    AuxNs5395 e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.aux_sym_9184 d t ev → ∃ α y, AuxNs2322 e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def coprimeDef : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e r _ => aux_decl_714 e → ∀ N (𝔞 : aux_sym_7833 r N) (P : aux_sym_3628 e), aux_sym_2504 P 𝔞.h 𝔞.b → P.a ∈ aux_sym_8795 D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.aux_sym_7508 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.AuxNs57 a a' x x' P Q
def coprimeDef_16 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 17)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e r _ => aux_decl_714 e → ∀ N (𝔞 : aux_sym_7833 r N) (M : ℕ) (P Q : aux_sym_3628 e), M.Coprime p → aux_sym_2504 P 𝔞.h 𝔞.b → 𝔞.aux_sym_6738 M P Q →
  P.a ∈ aux_sym_8795 D p 3 → Q.a ∈ aux_sym_8795 D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.aux_sym_7508 x P.y E → a'.aux_sym_7508 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.AuxNs57 a a' x₀ x₀' P Q
def auxDef_6225 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 21)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e r _ => aux_decl_714 e → ∀ N (𝔞 : aux_sym_7833 r N) (P : aux_sym_3628 e), aux_sym_2504 P 𝔞.h 𝔞.b → (∃ Q, 𝔞.AuxStruct23 P Q) ∧
  ∀ Q Q', 𝔞.AuxStruct23 P Q → 𝔞.AuxStruct23 P Q' → Eq Q Q'
def powerSeriesRingHomDef_2 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => aux_decl_714 e → auxDef_8836 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ aux_sym_8795 D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, AuxNs4262 p B → Lift p ψ →
  aux_sym_305 p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  AuxNs3051 e a ψ x G → AuxNs3051 e a' ψ x' G' → IsUnit (aux_decl_814 e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → AuxNs1402 e.H e.μ ⊤ Z →
  AuxNs6441 e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  aux_decl_878 a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → aux_decl_878 a a' N κ i x x' Γ
def auxDef_7071 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 12)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e r _ => aux_decl_714 e → ∀ N (𝔞 𝔟 : aux_sym_7833 r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.AuxStruct23 P Q → 𝔟.AuxStruct23 P Q
def auxDef_9081 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e r _ => aux_decl_714 e → ∀ N (𝔞 : aux_sym_7833 r N) P Q P' Q' h h' G₀', 𝔞.AuxStruct23 P Q → aux_sym_7106 P P' → aux_sym_7106 Q Q' → aux_sym_2504 P' h 𝔞.b →
  e.aux_sym_7879 ⊤ 𝔞.b h' G₀' → e.AuxNs4741 𝔞.h' h' → aux_sym_2504 Q' (e.aux_sym_6220 𝔞.b N h') 𝔞.b → ∃ 𝔟 : aux_sym_7833 r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.AuxStruct23 P' Q'
def ringHomDef_53 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ (P : aux_sym_3628 e) h b, (aux_sym_2504 P h b → (∃ G, e.aux_sym_7879 ⊤ b h G) ∧ (∀ Q, Eq P Q → aux_sym_2504 Q h b) ∧
    (∀ η ∈ e.aux_sym_6952, aux_sym_2504 (P.aux_decl_212 η) h b) ∧ ∀ N h' G, e.aux_sym_7879 ⊤ b h' G → e.aux_sym_7879 ⊤ b (e.aux_sym_6220 b N h') (G.map (e.ringHomDef_149 ^ N : _ →+* _))) ∧
  ∀ h' G, aux_sym_7954 P h b → e.AuxNs4741 h h' → e.aux_sym_7879 ⊤ b h' G → ∃ Q, aux_sym_7106 P Q ∧ aux_sym_2504 Q h' b
def auxDef_6333 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 19)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e r _ => aux_decl_714 e → ∀ N (𝔞 : aux_sym_7833 r N) P Q, 𝔞.AuxStruct23 P Q → (∀ η ∈ e.aux_sym_6952, 𝔞.AuxStruct23 (P.aux_decl_212 η) (Q.aux_decl_212 η)) ∧
  ∀ g ∈ aux_sym_5566.G e.H ⊤ ⊤, ∃ 𝔟 : aux_sym_7833 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.AuxStruct23 (P.aux_sym_53 g) (Q.aux_sym_53 g)
def auxDef_10864 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 12)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e r _ => ∀ N (𝔞 : aux_sym_7833 r N) P Q P' Q', 𝔞.AuxStruct23 P Q → aux_sym_8668 e.v.σ P P' → aux_sym_8668 e.v.σ Q Q' →
  ∃ 𝔟 : aux_sym_7833 r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.AuxStruct23 P' Q'
def auxDef_14103 : Prop := AuxNs4825 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 20)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e r c => aux_decl_714 e → ∀ N P h b h' Q Λ (Δ : AuxNs444 Λ P) (Δ' : AuxNs444 Λ Q), aux_sym_7954 P h b → aux_sym_8376 r N P h' Q →
  e.aux_sym_7894 Λ e.μ b Δ.h → e.aux_sym_7894 Λ e.μ b h' → ∃ U U' ev aux_sym_6025 g, Δ.aux_sym_7508 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.aux_sym_7508 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' aux_sym_6025 g ∧ aux_sym_8306 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
end aux_sym_6671.aux_sym_4504
