module

public import Proofs.Finset.FinsetCardOptionDefs5

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X aux_sym_3723 : Type} [Fintype X] [Fintype aux_sym_3723]

def aux_sym_7322 {D : Type} [Fintype D] (𝒜 : AuxNs6218) (c nR N : ℕ) (en : D → Bool → aux_sym_3723 → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → aux_sym_3723 → (R → F) → ℕ) (aux_sym_5829 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.aux_sym_5128 → 𝒜.W) → aux_sym_7418), card R ≤ nR ∧
    AuxNs62 𝒜.P 𝒜.k 𝒜.f aux_sym_5829 V ∧
    AuxStruct23 𝒜 c N (aux_sym_8606 𝒜.σ₁ aux_sym_5829) V (fun ω (a : X → Λ → 𝒜.W) => aux_sym_294 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, aux_sym_3631 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, aux_sym_8606 𝒜.σ₁ aux_sym_5829 ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def aux_sym_4958 (𝒜 : AuxNs6218) (c : ℕ) (D : Type) [Fintype D] (nR N K aux_sym_4386 s : ℕ) (aux_sym_10766 Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ aux_sym_10766 ∧ auxDef_200 aux_sym_4386 s π ∧ aux_sym_7322 𝒜 c nR N (aux_sym_9551 π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def auxDef_9173 (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def aux_sym_3695 (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev aux_sym_4547 (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (aux_sym_3695 row s) → W) → aux_sym_7418
def sumProdDef_8 {W : Type} [Fintype W] (D j : ℕ) (p : AuxNs841) (A : aux_sym_4547 W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → aux_sym_7418,
    (∀ x, AuxNs2322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (auxDef_9173 row side p.1) p.2) θ)
def aux_sym_7695 (𝓕 : AuxNs3363) (p : AuxNs841) (j : ℕ) : Prop :=
  ∃ A : aux_sym_4547 𝓕.W, sumProdDef_8 𝓕.D j p A ∧ ∀ row s side, 𝓕.aux_sym_6738 (j + 1) _ (A row s side)

def auxDef_6900 (h β ld : ℕ) (s : optionDef_97) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev aux_sym_8605 (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : optionDef_97, H → (Bool × Fin β ⊕ (Bool × G) × Fin (auxDef_6900 (card H) β ld s) → W) → aux_sym_7418
def cardSumProdDef_3 {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : AuxNs841) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : aux_sym_8605 W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, AuxNs2322 D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (auxDef_6900 (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def aux_sym_7051 (𝓕 : AuxNs3363) (p : AuxNs841) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : aux_sym_8605 𝓕.W H G β ld, cardSumProdDef_3 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.aux_sym_6738 (j + 1) _ (A s v)
def auxDef_5585 {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def aux_sym_995 {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, aux_sym_5 (a · = u) ^ 2 + ∑ u, aux_sym_5 (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : AuxNs4427) (Λ : Type) (cl h_step_55972 : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → aux_sym_7418,
      aux_sym_8586 (c * (card J + 1)) (auxDef_5585 f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, aux_sym_294 (∀ j, x (a j) (cl j) = x (b j) (h_step_55972 j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, aux_sym_294 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def AuxNs1576 : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (zmodDef k), aux_sym_995 f₁ d β ld lam

def AuxNs6218.AuxNs327 (𝒜 : AuxNs6218) (hyp : AuxNs3363 → AuxNs841 → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def aux_sym_8306 (hyp : AuxNs3363 → AuxNs841 → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : AuxNs6218) nR N K aux_sym_4386 s (B : ℕ) (aux_sym_10766 Φ : ℝ), 𝒜.AuxNs149 → 𝒜.AuxNs327 hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * aux_sym_4386 < 2 ^ s → aux_sym_10766 ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.aux_decl_53 c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ aux_sym_10766 → aux_sym_4958 𝒜 c D nR N K aux_sym_4386 (s + f) aux_sym_10766 Φ →
    aux_sym_4958 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * aux_sym_4386) s (w * aux_sym_10766) (l * Φ + c' * aux_sym_10766 ^ 2)
def AuxNs4126 (hyp : AuxNs3363 → AuxNs841 → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : AuxNs6218) (nR N K aux_sym_4386 s B : ℕ), 𝒜.AuxNs149 → 𝒜.AuxNs327 hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * aux_sym_4386 < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → aux_sym_4958 𝒜 0 D nR N K aux_sym_4386 (s + f * I) B (B ^ 2) →
    ∃ Γ : aux_sym_190 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      aux_sym_4958 { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * aux_sym_4386) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def auxDef_1158 : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (zmodDef k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    AuxNs4126 (fun 𝓕 p j => aux_sym_7695 𝓕 p j ∧ aux_sym_7051 𝓕 p j fl β ld) D c f e

end
end aux_sym_4249.AuxNs385.AuxNs429
