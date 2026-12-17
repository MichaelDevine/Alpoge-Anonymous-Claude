module
public import Proofs.WittVector.WittNumberFieldMvpoly22

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349

def auxDef_4097 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def auxDef_3824 (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def auxDef_2581 (s m κ d q t : ℕ) : ℕ := aux_decl_644 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ
def auxDef_26 (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d + 2 * Q + 1) * cF d q (auxDef_4097 q t) + J₀ + Q + 1

def auxDef_10494 (q r : ℕ) (h o A J : ℝ) (w : AuxNs4792 r → ℝ) (x : AuxNs4792 r) : ℝ :=
  if x = AuxNs4792.aux_sym_1845 ∨ x = AuxNs4792.aux_decl_84 then (h + o) / J
  else if x = AuxNs4792.beta then (q * h - A + o) / (r * J)
  else if x = AuxNs4792.aux_sym_216 then (A + o) / J else w x

def aux_decl_797 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * auxDef_2895 q m + 9 * d * q) * h

def auxDef_10115 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : AuxNs4792 (auxDef_4097 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) 0 ∧
    auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) 0 +
        1 / (auxDef_2581 s m κ d q t : ℝ) ≤
      auxDef_11499 s (auxDef_3824 s q t) m *
        (d * (auxDef_2895 q m * (h - o) + (1 - 2 / (auxDef_4097 q t : ℝ)) * A - N - o) / aux_decl_797 d q m h)

def auxDef_12579 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : AuxNs4792 (auxDef_4097 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) j ∧
      auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) j +
          1 / (auxDef_2581 s m κ d q t : ℝ) ≤
        auxDef_4798 d q s (auxDef_3824 s q t) m κ j * (d * (h - o) / aux_decl_797 d q m h)

def AuxNs4279 : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, auxDef_4798 d q s (auxDef_3824 s q t) m κ j ≤ auxDef_2581 s m κ d q t) ∧
    Fintype.card (AuxNs4792 (auxDef_4097 q t)) ≤ auxDef_2581 s m κ d q t ∧ 5 ≤ auxDef_2581 s m κ d q t ∧ d + 1 ≤ auxDef_2581 s m κ d q t ∧
    m + 1 ≤ auxDef_2581 s m κ d q t ∧ q + (auxDef_4097 q t) ^ 4 + auxDef_2895 q m + 1 ≤ auxDef_2581 s m κ d q t ∧
    2 ≤ auxDef_4097 q t ∧ 5 * s + 2 ≤ auxDef_3824 s q t ∧
    10 * d * (2 * auxDef_2895 q m + 9 * d * q) ≤ auxDef_2581 s m κ d q t

def AuxNs5583 : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (aux_sym_282 R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def AuxNs2822 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, aux_sym_2211 (G.coeff c) ≤ o) → r * aux_sym_17 s₀ ≤ o → aux_sym_17 n₀ ≤ o → aux_sym_17 M ≤ o →
    ∀ i c, aux_sym_2211 ((aux_sym_282 (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def AuxNs3665 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : AuxNs3964 p K d q),
    (∀ i, L.aux_sym_198 i = map (σ i) G) → (∀ i, L.witt_fld i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* AuxStruct4 K (auxDef_654 d r m))).comp (σ x.2))
        (fun y => aux_sym_3790 p (auxDef_654 d r m) K (y, x.2)) (aux_sym_282 (𝓞 F) r K' G s₀ n₀ M x.1)) =
      wittMvpolyRingHomDef_3 p K d r m (L.aux_decl_31 r K')

def AuxNs3312 : Prop :=
  AuxNs5376 → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ h_step_54303 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = auxDef_426 G 0 1 * h_step_54303 →
      u * mvpolyPolyAevalDef_5 G + w * Polynomial.derivative (mvpolyPolyAevalDef_5 G) = Polynomial.C h_step_54303 →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : AuxNs3964 p (aux_sym_1256.aux_sym_7932 p) d q, (∀ i, L.aux_sym_198 i = map (σ i) G) ∧
        ∀ i, L.witt_fld i = ![(s₀ : WittVector p (aux_sym_1256.aux_sym_7932 p)), n₀, M]

def wittNumberFieldRingHomDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (z : AuxNs4792 r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z AuxNs4792.aux_sym_1845) →
    ev (aux_sym_1256.aux_sym_7932 p) (auxDef_654 d r m) (fun x => σ x.2 (z x.1))
      (aux_sym_2528 p (auxDef_654 d r m) (aux_sym_1256.aux_sym_7932 p) (∏ i, X (AuxNs4792.aux_sym_1845, i) ^ e i)) ≠ 0

def AuxNs1830 : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, numberFieldFinrankDef_95 cF → primeProdDef_3 → AuxNs5376 → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    wittMvpolyPrimeDef_10 q s (auxDef_3824 s q t) m κ →
    wittNumberFieldMvpolyDef_16 d (AuxNs4792 (auxDef_4097 q t)) (Fin 5) (m + 1) (d + 1) (auxDef_2581 s m κ d q t) J₀ Q →
    numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (auxDef_26 cF s m d q t J₀ Q)

def auxDef_2728 : Prop :=
  auxDef_10115 → auxDef_12579 → AuxNs4279 → AuxNs5583 → AuxNs2822 → AuxNs3665 → AuxNs3312 → wittNumberFieldRingHomDef_2 → AuxNs1830

end aux_sym_5167.AuxNs477
