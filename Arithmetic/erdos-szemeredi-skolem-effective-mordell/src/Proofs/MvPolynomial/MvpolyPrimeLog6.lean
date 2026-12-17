module
public import Proofs.MvPolynomial.MvpolySqrtComputable
public import Proofs.MvPolynomial.MvpolyPrimeLog5

@[expose] public section

namespace aux_sym_5167.AuxNs191

def auxDef_4531 (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)

def auxDef_1964 (n d t : ℕ) : ℕ :=
  (auxDef_4531 n d t ^ 2 + 1) * (auxDef_8466 n d t + (d + 2 * auxDef_11119 d t + 2) ^ 8 + 1) + 2 * auxDef_4531 n d t ^ 2 + 7

def auxDef_8970 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := auxDef_12041 (auxDef_4321 (B (auxDef_1964 n d t)) (B (auxDef_1964 n d t)) (auxDef_1964 n d t)) d

def auxDef_8614 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * logDef_85 (d + 2) t

def auxDef_11950 (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10

end aux_sym_5167.AuxNs191

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

abbrev auxDef_7383 (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)

abbrev auxDef_9981 (R : ℕ) : Type := Fin 2 ⊕ Fin R

abbrev auxDef_9974 (R : ℕ) : Type := Fin 2 ⊕ Fin R

def auxDef_2752 (R : ℕ) (i : Fin 2) : auxDef_7383 R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))

def mvpolyDef_196 (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : auxDef_9981 R → MvPolynomial (auxDef_7383 R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (auxDef_2752 R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))

def mvpolyDef_119 (R : ℕ) : ℕ → auxDef_9974 R → MvPolynomial (auxDef_7383 R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1

def auxDef_1303 (R μ K g t₀ : ℕ) : ℕ → auxDef_9974 R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0

def aux_sym_3369 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l

def aux_sym_4107 (a₀ y m : ℤ) : ℕ := y.natAbs / aux_sym_3369 a₀ y m

def prodDef_27 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ aux_sym_4107 a₀ y m), l ^ m.natAbs.factorization l

def aux_decl_945 (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r

def aux_decl_552 (r v : ℕ) : ℕ := v / aux_decl_945 r v

def prodDef_25 (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (prodDef_27 a₀ y m).primeFactors.filter (fun l => aux_decl_552 r (m.natAbs.factorization l) = e),
    l ^ aux_decl_945 r (m.natAbs.factorization l)

def mvpolyDef_198 (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : auxDef_7383 (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, aux_sym_2598 F x y, aux_sym_4107 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y), aux_sym_3369 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y)]
    fun q => if q.2 = 0 then (prodDef_25 r q.1 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ)
      else aux_sym_2598 F x y / (prodDef_25 r q.1 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) ^ (q.1 : ℕ)

def mvpolyPrimeAevalDef_22 (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : auxDef_7383 R → ℤ)
    (τ : auxDef_7383 R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (aux_sym_1256.aux_sym_7932 p) n k
      (fun j => aeval (aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_196 F R j)) τ (auxDef_3299 γ₀ γ₁)
      (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R j f)) ^
        auxDef_1303 R (n - 1) K (3 * h) t₀ j f) 2,
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_7383 R => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P ≠ 0

def mvpolyPrimeLogDef_2 (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ aux_sym_17 D ≤ k * (1 + Real.log (aux_sym_9593 F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → aux_sym_2598 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * aux_sym_2598 F x y * D →
  ∀ (lam s M : ℝ) (τ : auxDef_7383 (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    mvpolyPrimeAevalDef_22 p n k (r ^ 2 + 1) K h t₀ F (mvpolyDef_198 r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))

def auxDef_7718 (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)

def auxDef_11936 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, auxDef_7718 n d (auxDef_1964 n d t) (auxDef_4531 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      mvpolyPrimeLogDef_2 n d (auxDef_1964 n d t) (auxDef_4531 n d t) K h e t₀

def auxDef_5291 : Prop := auxDef_11936 sqrtDef_21

def mvpolyLogDef_2 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → aux_sym_2598 F x y ≠ 0 →
    C * (1 + Real.log (aux_sym_9593 F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < logSumDef_13 (n - 1) (aux_sym_2598 F x y)

def mvpolyDef_110 : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → auxDef_7718 n d k r K h e t₀ (κ + β) β →
    mvpolyPrimeLogDef_2 n d k r K h e t₀ →
    AuxStruct12 (auxDef_7383 (r ^ 2 + 1)) (auxDef_9981 (r ^ 2 + 1)) (auxDef_9974 (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 → mvpolyLogDef_2 n d κ β (auxDef_4321 J₀ Q k) F

def mvpolyDef_211 : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 → mvpolyLogDef_2 n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyLogDef n d κ β (auxDef_12041 C d) F

def auxDef_13812 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), mvpolyDef_354 adm C → mvpolyDef_10 adm C

def auxDef_11400 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), mvpolyDef_10 adm C → mvpolyDef_83 adm C

def auxDef_10572 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, mvpolyDef_10 sqrtDef_29 C → RidoutWithInternal (auxDef_8614 C)

def auxDef_7187 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, mvpolyDef_354 sqrtDef_29 C → auxDef_11247 (auxDef_11950 C)

def auxDef_7740 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, mvpolyDef_354 sqrtDef_29 C → mvpolyDef_10 sqrtDef_29 C →
  mvpolyDef_351 logDef_85 (fun d t => C (logDef_85 d t) d (auxDef_2416 t)) ∧ mvpolyDef_70 logDef_85 (fun d t => C (logDef_85 d t) d (auxDef_2416 t))

def auxDef_11228 : Prop := ∀ (n d : ℕ) (κ : ℝ), sqrtDef_29 n d κ → sqrtDef_21 n d κ

end aux_sym_5167.AuxNs191
