module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace96
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.MvpolyFinrankNs7
open Filter MvPolynomial aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_340

variable {n R : ℕ}

def AuxNs332 (F : Fin R → MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) (V : Fin n → ℚ) : Prop :=
  ∀ k, ∑ j, (eval x (pderiv j (F k)) : ℚ) * V j = 0

structure MvpolyPrimeFinsetStruct2 (F : Fin R → MvPolynomial (Fin n) ℤ) (par : Finset (Fin n)) (c : ℤ) (x V : Fin n → ℤ) :
    Prop where
  param : ∀ j ∈ par, V j = 0
  zero : ∀ j, x j = 0 → V j = 0
  tangent : AuxNs332 F x fun j => (V j : ℚ)
  divides : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → ∀ j, V j = 0 ∨ padicValInt q (x j) ≤ padicValInt q (V j)

structure AuxNs96 (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n) (C J : ℝ)
    (r : Fin n → ℝ) (T : Set (Fin n → ℤ)) : Prop where
  zeros : ∀ x ∈ T, ∀ k, eval x (F k) = 0
  size : ∀ x ∈ T, ∀ j, |(x j : ℝ)| ≤ Real.exp (C * J)
  param : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ par, x j = y j
  close : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ zc, |((x j - y j : ℤ) : ℝ)| ≤ r j
  modulus : ∀ x ∈ T, x i₀ ≠ 0

def mvpolyLinIndepFinsetDef (d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (b : Fin n → ℝ) (x : Fin n → ℤ) : Prop :=
  ∃ V : Fin d → Fin n → ℤ, (∀ a, MvpolyPrimeFinsetStruct2 F par (x i₀) x (V a)) ∧ (∀ a, ∀ j ∈ zc, |(V a j : ℝ)| ≤ b j) ∧
    LinearIndependent ℚ fun a (j : zc) => (V a j : ℚ)

def mvpolyExpFinsetDef_3 {d : ℕ} (aux_sym_7980 : Fin d → Fin n) (D : ℕ) (δ J : ℝ) (T : Finset (Fin n → ℤ)) : Prop :=
  ∀ G : MvPolynomial (Fin d) ℚ, G ≠ 0 → G.totalDegree ≤ D →
    ((T.filter fun x => eval (fun a => (x (aux_sym_7980 a) : ℚ)) G = 0).card : ℝ) ≤ Real.exp (δ * J / 3)

def mvpolyExpFinsetDef_5 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (aux_sym_7980 : Fin d → Fin n) (C δ γ : ℝ), 0 < δ → 0 < γ → i₀ ∈ par → (∀ a, aux_sym_7980 a ∈ zc) →
    ∃ D : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (T : Finset (Fin n → ℤ)), AuxNs96 F par zc i₀ C J r T →
      Real.exp (δ * J) ≤ T.card → mvpolyExpFinsetDef_3 aux_sym_7980 D δ J T →
        ∃ x ∈ T, mvpolyLinIndepFinsetDef d F par zc i₀ (fun j => Real.exp (γ * J) * r j) x

def mvpolyExpCoeffDef_2 {σ : Type} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : σ → ℚ) : Prop := ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e →
  (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → aeval t P = 0 → P = 0

def Choice : Prop := ∀ (n d k : ℕ) (aux_sym_7980 : Fin d → Fin n), ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ e, 0 < ρ e) ∧ ∀ e : ℕ,
  ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ T : Finset (Fin n → ℤ), Real.exp (δ * J) ≤ T.card → mvpolyExpFinsetDef_3 aux_sym_7980 e δ J T →
    ∃ x : Fin k → Fin n → ℤ, (∀ l, x l ∈ T) ∧ mvpolyExpCoeffDef_2 ρ e J fun p : Fin k × Fin d => (x p.1 (aux_sym_7980 p.2) : ℚ)

def mvpolyExpFinsetDef {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (aux_sym_7980 : Fin d → Fin n) (C γ : ℝ) (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (r : Fin n → ℝ) {k : ℕ}
    (y : Fin (k + 1) → Fin n → ℤ) : Prop :=
  AuxNs96 F par zc i₀ C J r (Set.range y) ∧
    (∀ l : Fin k, ¬ mvpolyLinIndepFinsetDef d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)) ∧
    mvpolyExpCoeffDef_2 ρ e J fun p : Fin k × Fin d => (y p.1.succ (aux_sym_7980 p.2) : ℚ)

def AuxNs185 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (aux_sym_7980 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, aux_sym_7980 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (r : Fin n → ℝ) (y : Fin (k + 1) → Fin n → ℤ),
      ¬ mvpolyExpFinsetDef F par zc i₀ aux_sym_7980 C γ ρ e J r y

structure MvpolyEventuallyFinsetStruct {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (aux_sym_7980 : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : AuxNs1802
  x : Fin (k + 1) → Fin n → 𝒮.𝔸.L
  y : ℕ → Fin (k + 1) → Fin n → ℤ
  r : ℕ → Fin n → ℝ
  val : ∀ l j, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (x l j) = y i l j
  aux_sym_8494 : ∀ e : ℕ, ∀ᶠ i in 𝒮.U, mvpolyExpFinsetDef F par zc i₀ aux_sym_7980 C γ ρ e (𝒮.J i) (r i) (y i)

def auxDef_485 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (aux_sym_7980 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, aux_sym_7980 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → IsEmpty (MvpolyEventuallyFinsetStruct F par zc i₀ aux_sym_7980 C γ k ρ)

def mvpolyCoeffEvalDef_4 : Prop := ∀ {n R d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n))
  (i₀ : Fin n) (aux_sym_7980 : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (Z : MvpolyEventuallyFinsetStruct F par zc i₀ aux_sym_7980 C γ k ρ),
    (∀ e, 0 < ρ e) → ∀ P : MvPolynomial (Fin k × Fin d) Z.𝒮.𝔸.L, (∀ a, Z.𝒮.𝔸.AuxNs296 (P.coeff a)) →
      eval (fun p => Z.x p.1.succ (aux_sym_7980 p.2)) P = 0 → P = 0

def AuxNs4459 {k s : ℕ} (Λ : ℝ) (y : Fin (k + 1) → Fin n → ℤ) (D : Fin s → Fin (k + 1) → Fin n → ℚ) : Prop :=
  (∀ a l j, |(D a l j : ℝ)| ≤ Real.exp Λ * |(y l j : ℝ)| ∧
    |((D a l j - D a 0 j : ℚ) : ℝ)| ≤ Real.exp Λ * |((y l j - y 0 j : ℤ) : ℝ)|) ∧
  ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ a l j,
    (y l j ≠ 0 → padicNorm q (D a l j / y l j - padicValRat q (y l j) * ρ a) ≤ 1) ∧
    (y l j ≠ y 0 j → padicNorm q ((D a l j - D a 0 j) / (y l j - y 0 j : ℤ) -
      padicValRat q ((y l j - y 0 j : ℤ) : ℚ) * ρ a) ≤ 1)

def auxDef_27 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (aux_sym_7980 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, aux_sym_7980 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ η > (0 : ℝ),
    ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (s : ℕ) (y : Fin (k + 1) → Fin n → ℤ)
      (D : Fin s → Fin (k + 1) → Fin n → ℚ), AuxNs96 F par zc i₀ C J r (Set.range y) → AuxNs4459 (η * J) y D →
      (∀ a l, AuxNs332 F (y l) (D a l)) →
      LinearIndependent ℚ (fun (p : Fin k × Fin d) (a : Fin s) => D a p.1.succ (aux_sym_7980 p.2)) →
        ∃ l : Fin k, mvpolyLinIndepFinsetDef d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)

def finrankSubmoduleDef_3 : Prop := ∀ (N H M : ℕ) (cl : (Fin N → Fin (H + 1)) → Fin M), 0 < M →
  ∃ c : Fin M, (H + 1) ^ N ≤ M * (H + 1) ^ Module.finrank ℚ (Submodule.span ℚ
    {v : Fin N → ℚ | ∃ x y, cl x = c ∧ cl y = c ∧ v = fun b => ((x b : ℕ) : ℚ) - ((y b : ℕ) : ℚ)})

def finrankSubmoduleLinearMapDef_3 : Prop := ∀ (k d : ℕ) (W : Submodule ℚ (Fin k → Fin d → ℚ)), (d - 1) * k < Module.finrank ℚ W →
  ∃ l : Fin k, W.map (LinearMap.proj l) = ⊤

def auxDef_12122 : Prop := ∀ (f : ℤ) (v : ℚ), f ≠ 0 → (∀ q : Nat.Primes, ∃ ρ : ℚ, padicNorm q ρ ≤ (q : ℕ) ∧
  padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1) → v.den = 1 ∧ ∀ q : Nat.Primes, ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
    padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1 → v = 0 ∨ padicValInt q f ≤ padicValInt q v.num

def auxDef_8447 : Prop := finrankSubmoduleDef_3 → finrankSubmoduleLinearMapDef_3 → auxDef_12122 → auxDef_27
def auxDef_13771 : Prop := AuxNs370.AuxNs1781 → mvpolyCoeffEvalDef_4
def auxDef_12905 : Prop := AuxNs370.AuxNs1781 → auxDef_8798 → AuxNs5821 → V.AuxNs219.mvpolyLinIndepCoeffDef → mvpolyCoeffEvalDef_4 →
  auxDef_27 → auxDef_485
def auxDef_11641 : Prop := numberFieldTendstoFilterDef → auxDef_485 → AuxNs185
def auxDef_9262 : Prop := Choice → AuxNs185 → mvpolyExpFinsetDef_5

theorem aux_lem_29826 (values : AuxNs370.AuxNs1781) (aux_sym_2645 : numberFieldTendstoFilterDef) (aux_sym_8886 : auxDef_8798)
    (pole : AuxNs5821) (rank : V.AuxNs219.mvpolyLinIndepCoeffDef) (choice : Choice) (box : finrankSubmoduleDef_3)
    (component : finrankSubmoduleLinearMapDef_3) (integral : auxDef_12122) (h_step_30080 : auxDef_8447) (aux_sym_4420 : auxDef_13771)
    (sequence : auxDef_12905) (relation : auxDef_11641) (frames : auxDef_9262) : mvpolyExpFinsetDef_5 :=
  frames choice (relation aux_sym_2645 (sequence values aux_sym_8886 pole rank (aux_sym_4420 values) (h_step_30080 box component integral)))

end aux_sym_5167.AuxNs6785.MvpolyFinrankNs7
