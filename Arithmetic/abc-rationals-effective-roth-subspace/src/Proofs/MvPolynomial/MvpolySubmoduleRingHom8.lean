import Proofs.WittVector.WittMvpolyMatrix20
import Proofs.NumberField.NumberFieldFinrankIdeal23
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.WittVector.WittMvpolySubmodule34

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_6479
open aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

abbrev auxDef_13443 (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev aux_sym_9762 (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def aux_sym_198 (r : ℕ) : Fin 3 → MvPolynomial (auxDef_13443 r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def aux_sym_282 (r : ℕ) (v : Fin 3) : MvPolynomial (auxDef_13443 r) ℤ :=
  aux_sym_198 r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def aux_sym_195 (r : ℕ) : ℕ → aux_sym_9762 r → MvPolynomial (auxDef_13443 r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => aux_sym_198 r i.succ
  | _, _ => 1
def aux_sym_203 (r m D κ : ℕ) : ℕ → aux_sym_9762 r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def auxDef_13068 {r : ℕ} (D N κ : ℕ) (τ : auxDef_13443 r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def auxDef_5837 (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def submoduleIInfDef (D N : ℕ) : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  submoduleDef_45 p _ K 1 N ⊓ (⨅ i : Fin 2, submoduleDef_45 p _ K (aux_sym_5845 {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleComapIInfDef_2 p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def auxDef_5853 : AuxStruct4 K (auxDef_2553 2 (m + 1)) →ₐ[K] AuxStruct4 K fun _ : auxDef_13443 r => m + 1 :=
  ev K _ fun i => aux_sym_3790 p (fun _ : auxDef_13443 r => m + 1) K (.inl i)
def aevalDef_23 : aux_sym_3628 p (Fin 3) (AuxStruct4 K fun _ : auxDef_13443 r => m + 1) :=
  fun v => aeval (aux_sym_3790 p (fun _ : auxDef_13443 r => m + 1) K) (aux_sym_282 r v)
def aux_sym_2280 (D N κ k : ℕ) (τ : auxDef_13443 r → ℝ) : ℕ → Submodule K (AuxStruct4 K fun _ : auxDef_13443 r => m + 1) :=
  null p K (m + 1) k (aevalDef_23 p K r m) τ (auxDef_13068 D N κ τ)
    fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom K) (aux_sym_195 r j f)) ^ aux_sym_203 r m D κ j f
end Prime

def AuxNs5881 (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ aux_sym_2528 p _ (aux_sym_7932 p) h ∈ submoduleIInfDef p (aux_sym_7932 p) r m D N * submoduleDef_45 p _ (aux_sym_7932 p) 1 δ

def auxDef_12009 : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  AuxNs2379.AuxNs1240 3 m D i N T → AuxNs5881 r m D N (aux_sym_9444.aux_decl_936 2 m N)

def mvpolyPrimeDef_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : auxDef_13443 r → ℝ) (γ : ℝ) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))), P ∈ submoduleDef_45 p _ K (fun i => τ (.inl i)) γ →
    auxDef_5853 p K r m P ∈ submoduleDef_45 p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, auxDef_5853 p K r m (aux_sym_2528 p _ K f) = aux_sym_2528 p _ K (rename Sum.inl f)

def ringHomAlgHomPrimeDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →ₐ[K] AuxStruct4 K fun _ : auxDef_13443 r => m + 1,
    ψ (X (aux_decl_227 m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : AuxStruct4 K (auxDef_2553 3 (m + 1))), 0 ≤ γ → Q ∈ submoduleDef_45 p _ K 1 γ → ψ Q ∈ submoduleDef_45 p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : AuxStruct4 K (auxDef_2553 2 (m + 1)), auxDef_5853 p K r m P =
      ev K _ (aux_sym_3628.map (ψ : _ →+* _) (aux_sym_3591 p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (aevalDef_23 p K r m v)) P

def primeDef_23 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))), 0 ≤ γ → P ∈ submoduleDef_45 p _ K 1 γ →
    ev K _ (aux_sym_3591 p K m v e) P ∈ submoduleDef_45 p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : AuxStruct4 K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ submoduleDef_45 p _ K 1 γ →
    ev K _ (aevalDef_23 p K r m) Q ∈ submoduleDef_45 p _ K 1 ((r ^ 2 + 1) * γ)

def auxDef_12889 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : AuxStruct4 K (auxDef_2553 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ submoduleDef_45 p _ K 1 N → P ∈ submoduleComapIInfDef_2 p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → auxDef_5853 p K r m P ∈
    (Submodule.span K {aux_sym_2528 p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ aux_sym_8787 p K (m + 1) k (aevalDef_23 p K r m)) *
      submoduleDef_45 p _ K 1 k

def primeDef_193 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : auxDef_13443 r → ℝ), 1 ≤ m →
  2 * D ≤ N → auxDef_5837 r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ submoduleIInfDef p K r m D N,
    auxDef_5853 p K r m P ∈ aux_sym_2280 p K r m D N κ k τ 1

def primeDef_143 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : auxDef_13443 r → ℝ), AuxNs5881 r m D N κ →
  1 ≤ m → 2 * D ≤ N → auxDef_5837 r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  aux_sym_2528 p _ (aux_sym_7932 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ aux_sym_2280 p (aux_sym_7932 p) r m D N κ k τ 2

def logSumProdDef : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (aux_sym_4157.aux_sym_9553 x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def auxDef_12640 : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, AuxNs296 k Q J (aux_sym_282 r v)) ∧ ∀ j f, AuxNs296 k Q J (aux_sym_195 r j f)

def AuxNs4035 (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def coprimeLogEvalDef : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → AuxNs4035 j r m D N → auxDef_5837 r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (aux_sym_4157.aux_sym_9553 (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : auxDef_13443 r → ℤ) (τ : auxDef_13443 r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ aux_sym_5167.aux_sym_17 (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (aux_sym_282 r v) = 0) ∧
    ∀ s < 2, (∀ f, aux_sym_203 r m D κ s f ≤ k ∧ 0 < eval z (aux_sym_195 r s f) ∧ aux_sym_5167.aux_sym_17 (eval z (aux_sym_195 r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (aux_sym_195 r s f)) (eval z (aux_sym_195 r s f'))) ∧ 0 ≤ auxDef_13068 D N κ τ s ∧
      auxDef_13068 D N κ τ s + 1 / k ≤ ∑ f, aux_sym_203 r m D κ s f * (aux_sym_5167.aux_sym_17 (eval z (aux_sym_195 r s f)) / (4 * Real.log c))

def coprimeLogDef_4 (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (aux_sym_4157.aux_sym_9553 (a * b * c))

def auxDef_6854 : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → AuxNs4035 j r m D N → auxDef_5837 r N κ ≤ k →
  2 ≤ B → AuxNs5881 r m D N κ → AuxStruct12 (auxDef_13443 r) (Fin 3) (aux_sym_9762 r) (m + 1) 2 k B B → coprimeLogDef_4 j B

def AuxNs2236 : Prop := AuxNs2379.AuxNs3761 → aux_sym_9444.AuxNs5078 → auxDef_12009
def auxDef_9407 : Prop := ringHomAlgHomPrimeDef_3 → primeDef_23 → auxDef_12889
def AuxNs1623 : Prop := mvpolyPrimeDef_29 → auxDef_12889 → primeDef_193
def auxDef_3984 : Prop := mvpolyPrimeDef_29 → primeDef_193 → primeDef_143
def auxDef_3617 : Prop := logSumProdDef → coprimeLogEvalDef
def auxDef_300 : Prop := auxDef_12640 → coprimeLogEvalDef → primeDef_143 → auxDef_6854

end aux_sym_5167.aux_sym_6479
