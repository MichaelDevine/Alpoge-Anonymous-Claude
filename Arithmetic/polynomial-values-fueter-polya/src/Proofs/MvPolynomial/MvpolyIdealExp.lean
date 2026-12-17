module
public import Proofs.Finset.FinsetCard23
public import Proofs.MvPolynomial.MvpolyPolyIdeal42
public import Proofs.MvPolynomial.MvpolyIdeal5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 aux_sym_5167.AuxNs6785.AuxNs100 aux_sym_5167.AuxNs6785.AuxNs66

def auxDef_6039 : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def auxDef_4054 : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 10 :=
  ![![.inr 0, .inl 0, .inl 1], ![.inl 0, .inr 0, .inl 1], ![.inl 0, .inl 1, .inr 0]]

def mvpolyDef_341 (c : Fin 3) : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ :=
  let y : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun i => X (.inr (auxDef_4054 c i))
  let w : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun k => X (.inr (.inr k))
  let z : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun j => X (.inl j)
  ![y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - z 0,
    w 1 - y 0 + z 1, w 2 - y 1 + z 2, w 3 - y 2 + z 3,
    w 4 - y 0 - 1, w 5 - y 1 - 1, w 6 - y 2 - 1,
    w 7 - y 0 + z 1 - 1, w 8 - y 1 + z 2 - 1, w 9 - y 2 + z 3 - 1]

def auxDef_7766 (m : ℕ) (x₀ : Fin 3 → ℤ) : Fin 4 → ℚ := ![(m : ℚ), x₀ 0, x₀ 1, x₀ 2]

def auxDef_10181 (c : Fin 3) (x x₀ : Fin 3 → ℤ) : Fin 2 ⊕ Fin 10 → ℤ :=
  Sum.elim (fun a => x (auxDef_6039 c a))
    ![x c, x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, x 0 + 1, x 1 + 1, x 2 + 1,
      x 0 - x₀ 0 + 1, x 1 - x₀ 1 + 1, x 2 - x₀ 2 + 1]

def auxDef_12197 : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ), aux_sym_3072 x = m → x c ≠ 0 →
  ∃ v, auxDef_11051 (mvpolyDef_341 c) (auxDef_7766 m x₀) (fun l => (auxDef_10181 c x x₀ l : ℚ)) v

def AuxNs1371 : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ) (ρ : ℝ), 0 < m → 1 ≤ ρ → aux_sym_3072 x = m →
  aux_sym_552 x = 1 → (∀ i, |x i| ≤ |x c|) → (∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) →
    ∀ v, auxDef_11051 (mvpolyDef_341 c) (auxDef_7766 m x₀) (fun l => (auxDef_10181 c x x₀ l : ℚ)) v →
      ∃ (I : Fin 2 → Fin 2 ⊕ Fin 10) (b : Nat.Primes → Fin 2 → Fin 2 ⊕ Fin 10),
        matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v I ≠ 0 ∧
        (∀ q, matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v (b q) ≠ 0) ∧
        Real.log m / 2 - 2 * Real.log ρ - 1 ≤ logSumDef_15 (auxDef_7766 m x₀) (fun l => (auxDef_10181 c x x₀ l : ℚ)) v I b

def AuxNs5651 : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ)
  (y : Fin (2 + 10) → ℤ), ¬ mvpolyPolyAevalDef_8 (auxDef_7928 (mvpolyDef_341 c) (auxDef_7766 m x₀) H) y

def AuxNs1744 : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ), H ≠ 0 →
  ringKrullDim (MvPolynomial (Fin (2 + 10)) ℚ ⧸ Ideal.span (auxDef_7928 (mvpolyDef_341 c) (auxDef_7766 m x₀) H)) ≤ 1

def auxDef_10780 (δ : ℝ) : ℕ := ⌈40 / min δ (1 / 4)⌉₊ + 40

def expDef_63 (G : ℕ → ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.exp ((4 + 4 * G (auxDef_10780 δ + 1)) / min δ (1 / 4))⌉₊ +
    ⌈((6 * G (G (auxDef_10780 δ) + auxDef_10780 δ) + 6 : ℕ) : ℝ) ^ (2 / δ)⌉₊

def AuxNs4636 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → auxDef_1089 G → AuxNs5628 G → finsetCardDef_9 → auxDef_12197 →
  AuxNs1371 → AuxNs5651 → AuxNs1744 → finsetCardDef_44 (expDef_63 G)

def auxDef_5189 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ, ⌈auxDef_13940 (expDef_63 G) (1 / (n + 1))⌉₊ ≤ G' n

def auxDef_1958 : Prop := ∀ K K' : ℕ → ℕ, (∀ n, K n ≤ K' n) → finsetCardDef_56 K → finsetCardDef_56 K'

def auxDef_1508 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → auxDef_1089 G → AuxNs5628 G → finsetCardDef_56 G'

theorem aux_lem_30401 (divisors : Pair.AuxNs6130) (aux_sym_5798 : AuxNs5927) (aux_sym_9494 : auxDef_4061)
    (aux_sym_4421 : auxDef_7420) (count : finsetCardDef_9) (vertical : auxDef_12197) (score : AuxNs1371)
    (aux_sym_3265 : AuxNs5651) (aux_sym_9145 : AuxNs1744) (aux_sym_3750 : AuxNs4636) (le : auxDef_5189)
    (mono : auxDef_1958) : auxDef_1508 := fun G G' lift fibre aux_sym_5632 =>
  mono _ G' (le G G' lift) (aux_lem_8189 divisors aux_sym_5798 (expDef_63 G)
    (aux_sym_3750 G lift.1 fibre aux_sym_5632 count vertical score aux_sym_3265 aux_sym_9145) aux_sym_9494 aux_sym_4421)

end aux_sym_5167.AuxNs6785.AuxNs6869
