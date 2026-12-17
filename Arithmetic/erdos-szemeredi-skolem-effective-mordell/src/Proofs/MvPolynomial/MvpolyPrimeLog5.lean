module
public import Proofs.MvPolynomial.MvpolyPolyLog
public import Proofs.MvPolynomial.MvpolyPrimeLog4

@[expose] public section

namespace aux_sym_5167.AuxNs191

def auxDef_12719 (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def aux_decl_936 (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def auxDef_5366 (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (auxDef_12719 n d t + 1)

def aux_sym_2643 (n d t : ℕ) : ℕ := aux_decl_936 (2 * (n - 1)) (auxDef_12719 n d t) + auxDef_5366 n d t + 4 * n

def auxDef_8466 (n d t : ℕ) : ℕ := 6 * aux_sym_2643 n d t + auxDef_12719 n d t + 8 * (d + 2)

def auxDef_4321 (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def auxDef_12041 (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def auxDef_7870 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := auxDef_12041 (auxDef_4321 (B (auxDef_8466 n d t)) (B (auxDef_8466 n d t)) (auxDef_8466 n d t)) d

def logDef_85 (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def auxDef_2416 (t : ℕ) : ℕ := 12 * t + 11

def auxDef_3812 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (logDef_85 d t) d (auxDef_2416 t) + 8 * (d + 2) * (t + 1))

end aux_sym_5167.AuxNs191

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def mvpolyDef_280 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def auxDef_7907 (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def auxDef_3299 (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def mvpolyPrimeAevalDef_9 (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (fun j => aeval (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_72 F j)) τ
      (auxDef_3299 γ₀ γ₁)
      (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 j f)) ^ auxDef_7907 K (3 * h) j f) 2,
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 3 => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_833 F x y)) P ≠ 0

def mvpolyPrimeLogDef_9 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ aux_sym_17 D ≤ k * (1 + Real.log (aux_sym_9593 F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → aux_sym_2598 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    mvpolyPrimeAevalDef_9 p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def auxDef_1075 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def auxDef_9995 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, auxDef_1075 n d (auxDef_8466 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      mvpolyPrimeLogDef_9 n d (auxDef_8466 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def auxDef_8395 : Prop := auxDef_9995 auxDef_6605

def mvpolyDef_46 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → auxDef_2045 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def auxDef_6770 (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → aux_sym_2598 F x y ≠ 0 →
    C * (1 + Real.log (aux_sym_9593 F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(aux_sym_2598 F x y : ℝ)|

def mvpolyDef_60 : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → auxDef_1075 n d k K h e t₀ κ → mvpolyPrimeLogDef_9 n d k K h e t₀ κ →
    AuxStruct12 (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 → auxDef_6770 d κ (auxDef_4321 J₀ Q k) F

def mvpolyDef_91 : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 → auxDef_6770 d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → auxDef_2045 d κ 0 (auxDef_12041 C d) F

def auxDef_11940 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, mvpolyDef_118 C → auxDef_372 (auxDef_3812 C)

end aux_sym_5167.AuxNs191
