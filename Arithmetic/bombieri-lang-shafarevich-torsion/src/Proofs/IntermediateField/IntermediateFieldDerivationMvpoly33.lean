import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
set_option autoImplicit false

namespace AuxNs6005.P
end AuxNs6005.P
namespace AuxNs3345.P
open AuxNs6005 AuxNs6005.P
variable [AuxNs51]
open MvPolynomial IntermediateField aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037
open Fintype (card)
noncomputable section
def aux_sym_403 {A : Type} [CommRing A] {M e : ℕ} (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) : A :=
  ∑ μ, c μ * if ∑ l, (μ l : ℕ) = e then ∏ l, x l ^ (μ l : ℕ) else 0
variable {M κ δ k j G : ℕ} {U : ℝ} {D : aux_sym_9860 M κ δ} (R : aux_sym_9034 D k j G U)
def aux_sym_212 {A : Type} [CommRing A] {m : ℕ} (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o : Option (Fin R.s) × (Fin m → Fin (M + 1))) : A :=
  o.1.elim 1 (v ∘ .inl) ^ ((R.s + 1) * δ ^ ν) * ∏ i, (fun x l => aux_sym_403 (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) (o.2 i) ^ w
def aux_sym_9982 (m : ℕ) : Fin R.q ⊕ Fin m × Fin κ → Fin R.s ⊕ Fin m × Fin (M + 1) := Sum.map R.S fun p => (p.1, R.e p.2.succ)
structure aux_sym_9917 (m g₁ g : ℕ) where
  L : Type
  [aux_sym_4696 : Field L]
  [cl : IsAlgClosed L]
  [aux_sym_6144 : CharZero L]
  v : Fin R.s ⊕ Fin m × Fin (M + 1) → L
  n : ℕ
  aux_sym_4569 : Fin (n + 1) → Derivation ℚ L L
  S : Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ
  aux_sym_1184 : AuxNs6671 ℚ aux_sym_4569 (v ∘ aux_sym_9982 R m ∘ S)
  aux_sym_425 : B.AuxStruct302 g (v ∘ aux_sym_9982 R m ∘ S) v
  spec : ∀ z : Fin m → auxDef_7064 M, (∀ i, D.I ≤ aux_sym_407 aux_sym_7787 (z i) ∧ z i (R.e 0) = 1 ∧ eval (z i) R.Δ ≠ 0) →
    AuxNs3351 v (Sum.elim (fun i => (R.b i : aux_sym_7787)) z.uncurry)
  E : ℕ
  (r w : Fin 2 → ℕ)
  le : E + r 0 + r 1 ≤ g₁
  pos : 0 < r 0
  aux_sym_9586 : ∀ a, w a ≤ (M + 1) * (R.t + δ + 3)
  c : ∀ a, Fin (r a) → (Fin (M + 1) → Fin (E + 1 + a + 1)) → MvPolynomial (Fin R.s) ℚ
  P : ∀ a, Fin (r a) → Fin m → L
  hP : ∀ a l i, P a l i = aux_sym_403 (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l))
  i₀ : Fin m
  aux_sym_10991 : Fin (r 1) → Fin (M + 1) × Fin (r 0)
  aux_sym_9291 : ∀ l, P 1 l i₀ = v (.inr (i₀, (aux_sym_10991 l).1)) * P 0 (aux_sym_10991 l).2 i₀
  d : Fin (M + 1) × Fin (r 0) → Option (Fin (r 1)) → MvPolynomial (Fin R.s) ℚ
  hd : ∀ u, aeval (v ∘ .inl) (d u none) ≠ 0 ∧ aeval (v ∘ .inl) (d u none) * (v (.inr (i₀, u.1)) * P 0 u.2 i₀) =
    ∑ l, aeval (v ∘ .inl) (d u (some l)) * P 1 l i₀
  em : ∀ a, Fin (r a) → Fin m
  ind : ∀ a, (of fun i l => P a l (em a i)).det ≠ 0
  C : ∀ a, (Fin m → Fin (r a)) → (Fin m → Fin (r a)) → MvPolynomial (Fin R.s) ℚ
  det : ∀ a, (of fun J J' => aeval (v ∘ .inl) (C a J J')).det ≠ 0
  p : Option (Σ a, Fin m → Fin (r a)) → MvPolynomial (Fin R.s ⊕ Fin m × Fin (M + 1)) ℚ
  ne : ∀ o, aeval v (p o) ≠ 0
  prop : ∀ a J J', aeval v (p (some ⟨a, J⟩)) * ∑ T, aeval (v ∘ .inl) (C a J' T) * ∏ i, P a (T i) i =
    aeval v (p (some ⟨a, J'⟩)) * ∑ T, aeval (v ∘ .inl) (C a J T) * ∏ i, P a (T i) i
  deg : (∀ a l μ, (c a l μ).totalDegree ≤ g) ∧ (∀ u o, (d u o).totalDegree ≤ g) ∧ (∀ a J J', (C a J J').totalDegree ≤ g) ∧
    ∀ o, (p o).totalDegree ≤ g
  reg : ∀ a J, aux_sym_8954 aux_sym_4569 (aeval v (p (some ⟨a, J⟩)) / aeval v (p none)) (δ ^ m) (aux_sym_9734 · (aux_sym_212 R (w a) m v))
attribute [instance] aux_sym_9917.aux_sym_4696 aux_sym_9917.cl aux_sym_9917.aux_sym_6144
def aux_sym_1573 (e l : ℕ) (x : Fin l → auxDef_7064 M) : Prop := ∃ (c : Fin l → aux_sym_7787) (z : Fin l → Fin (M + 1) → auxDef_177), (∀ i, c i ≠ 0 ∧
  (x i = c i • fun l => (z i l : aux_sym_7787)) ∧ (fun l => (z i l : aux_sym_7787)) ∈ D.P e ∧ z i (R.e 0) = 1 ∧ eval (fun l => (z i l : aux_sym_7787)) R.Δ ≠ 0) ∧
    ¬ aux_sym_6190 e (Sum.elim R.b z.uncurry ∘ aux_sym_9982 R l)
def auxDef_4789 (P : ∀ {M κ δ k j G : ℕ} {U : ℝ} {D : aux_sym_9860 M κ δ}, aux_sym_9034 D k j G U → Prop) : Prop :=
  ∀ M κ δ k j G U (D : aux_sym_9860 M κ δ) (R : aux_sym_9034 D k j G U), M + δ ≤ k → k ≤ j → P R
def matrixDef_269 (g : ℕ) : Prop := ∃ (A : AuxStruct17 R.I) (w : Fin 2 → ℕ), A.e + A.r 0 + A.r 1 ≤ g ∧ (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧
  (∀ a l α, ∃ p : MvPolynomial (Fin R.s) ℚ, p.totalDegree ≤ g ∧ (A.P a l).coeff α = aeval R.β p) ∧ (∀ l, ∃ i l', A.P 1 l = X i * A.P 0 l') ∧
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) R.Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L]
    [CharZero L] n aux_sym_4569 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), AuxNs6671 ℚ aux_sym_4569 y → AuxNs292 R.I κ x →
    (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      aux_sym_8954 aux_sym_4569 (η * (C.map (algebraMap R.Ω L) *ᵥ aux_sym_4751 (A.P a) x) J) (δ ^ ν) (aux_sym_9734 · (aux_sym_212 R (w a) ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
def auxDef_6805 : Prop := auxDef_4789 fun {_ _ _ _ j _ _ _} R => matrixDef_269 R (T 50 j)
def aux_sym_8992 : Prop := auxDef_4789 fun {_ _ _ _ j _ _ _} R => ∀ m, T 50 j ≤ m → matrixDef_269 R (T 50 j) → Nonempty (aux_sym_9917 R m (T 50 j) (T (9 * m + 120) m))
def AuxNs4987 : Prop := auxDef_4789 fun {M _ _ k _ G _ D} R => ∀ e ≤ G, aux_sym_1573 R e 0 Fin.elim0 ∧ ∀ l x, aux_sym_1573 R e l x →
  ∃ H, D.aux_sym_10349 (T 14 (e + k + (l + 1) * M)) H ∧ ∀ z ∈ D.P e, eval z H ≠ 0 → aux_sym_1573 R e (l + 1) (Fin.snoc x z)
def mvpolyAevalDef_98 : Prop := ∀ (L κ B₀ A₁ A₂ ι 𝒜 τ : Type) (ρ : 𝒜 → Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype B₀] [Fintype A₁]
  [Fintype A₂] [Finite ι] [Fintype 𝒜] [Fintype τ] [∀ a, Fintype (ρ a)] (n g e : ℕ) D (w : B₀ ⊕ κ → L) (S : Fin (n + 1) → B₀ ⊕ κ)
  (π₁ : A₁ → MvPolynomial B₀ ℚ) (π₂ : A₂ → MvPolynomial (B₀ ⊕ κ) ℚ) (F : Option ι → MvPolynomial ((B₀ ⊕ κ) ⊕ A₁ ⊕ A₂) ℤ)
  (p : ∀ a, ρ a → A₂) (q : A₂) (s : 𝒜 → τ → MvPolynomial (B₀ ⊕ κ) ℤ) (b : B₀ → auxDef_177), Module.finrank ℚ auxDef_177 + aux_sym_10004.numberFieldLogDef_14 auxDef_177 ≤ AuxNs51.ω → AuxNs6671 ℚ D (w ∘ S) → B.AuxStruct302 g (w ∘ S) w →
  card A₁ + card A₂ + e + ∑ a, (card (ρ a) + card τ) ≤ g → 0 < e → (∀ a, (π₁ a).totalDegree ≤ g) → (∀ a, (π₂ a).totalDegree ≤ g) →
  (∀ a, aux_sym_388 g (F a)) → (∀ a i, aux_sym_388 g (s a i)) →
  (∀ a, aeval (Sum.elim w (Sum.elim (fun a => aeval (w ∘ .inl) (π₁ a)) fun a => aeval w (π₂ a))) (F a) = 0 ↔ a ≠ none) → aeval w (π₂ q) ≠ 0 →
  (∀ a i, aux_sym_8954 D (aeval w (π₂ (p a i)) / aeval w (π₂ q)) e (aux_sym_9734 · fun k => aeval w (s a k))) →
  ∃ (c : A₁ → aux_sym_7787) (φ : (κ → auxDef_177) → A₂ → aux_sym_7787), ∀ (x : κ → auxDef_177) (u : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → aux_sym_7787),
    u = Sum.elim (fun l => ((Sum.elim b x l : auxDef_177) : aux_sym_7787)) (Sum.elim c (φ x)) → AuxNs3351 w (u ∘ .inl) → (∀ a, aeval u (F (some a)) = 0) ∧
      ∀ H : ℝ, 1 ≤ H → ¬ aux_sym_6190 (W (T 9 g)) (Sum.elim b x ∘ S) → (∀ l, aux_decl_372 ![1, u (.inl l)] ≤ H) → aeval u (F none) ≠ 0 ∧ ∀ a,
        (∀ O : ValuationSubring auxDef_177, (∀ l, b l ∈ O) → ∃ ξ : MvPolynomial (B₀ ⊕ κ) ℤ,
          aux_sym_9734 O (fun k => aeval (Sum.elim b x) (s a k)) = O.valuation (aeval (Sum.elim b x) ξ) ^ e) →
        e * aux_decl_372 (φ x ∘ p a) ≤ aux_decl_372 (fun k => aeval (u ∘ .inl) (s a k)) + e * ((card B₀ + 1) * H + (W (T 9 g) : ℕ) * AuxNs51.ω)
def aux_decl_891 : Prop := auxDef_6805 → aux_sym_8992 → AuxNs4987 → mvpolyAevalDef_98 → aux_sym_7320

end
end AuxNs3345.P
