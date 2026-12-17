module
public import Proofs.NumberField.NumberFieldFinrankIdeal6
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real Filter Topology WeierstrassCurve

def weierstrassDef_71 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def aux_sym_2112 (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

noncomputable def logDef_64 (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

abbrev auxDef_2138 (A B : ℤ) : Type := (weierstrassDef_71 A B).toAffine.Point

noncomputable def filterDef_7 {A B : ℤ} (P : auxDef_2138 A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

def auxDef_12862 {A B : ℤ} : auxDef_2138 A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

def auxDef_12976 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P → c * logDef_64 A B ≤ filterDef_7 P

def logDef_22 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(aux_sym_2112 A B : ℝ)| ≤ filterDef_7 P

def auxDef_7808 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

def finsetCardDef_36 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ s : Finset (auxDef_2138 A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def finrankFinsetCardDef : Prop :=
  ∃ C : ℕ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ G : AddSubgroup (auxDef_2138 A B), G.FG → ∀ s : Finset (auxDef_2138 A B),
      (∀ P ∈ s, P ∈ G ∧ auxDef_12862 P) → s.card ≤ C ^ (1 + Module.finrank ℤ G)

def auxDef_347 : Prop := auxDef_9751 → auxDef_12976

def auxDef_12907 : Prop := auxDef_9751 → logDef_22

def auxDef_9215 : Prop := auxDef_9751 → auxDef_7808

def auxDef_11814 : Prop := auxDef_9751 → finsetCardDef_36

def auxDef_8177 : Prop := auxDef_9751 → logDef_65 → finrankFinsetCardDef

def tendstoNhdsFilterDef_2 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (filterDef_7 P))

def auxDef_1755 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ (P : auxDef_2138 A B) (n : ℤ),
    filterDef_7 (n • P) = (n : ℝ) ^ 2 * filterDef_7 P

def auxDef_3177 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P Q : auxDef_2138 A B,
    filterDef_7 (P + Q) + filterDef_7 (P - Q) = 2 * filterDef_7 P + 2 * filterDef_7 Q

def auxDef_4690 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B,
    |filterDef_7 P - P.naiveHeight| ≤ C * logDef_64 A B

def auxDef_12938 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B, filterDef_7 P = 0 ↔ IsOfFinAddOrder P

def auxDef_10552 : Prop :=
  tendstoNhdsFilterDef_2 ∧ auxDef_1755 ∧ auxDef_3177 ∧ auxDef_12938

def aux_sym_689 {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

def auxDef_9523 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • aux_sym_689 A B P.xRep

def auxDef_9383 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (aux_sym_689 A B ![a, b] 0) (aux_sym_689 A B ![a, b] 1) : ℤ) ∣ 4 * aux_sym_2112 A B

def normLogDef_5 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖aux_sym_689 A B v‖ - 4 * Real.log ‖v‖| ≤ C * logDef_64 A B

noncomputable def aux_sym_7298 (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => aux_sym_689 A B (aux_sym_7298 A B i)

noncomputable def mvpolyProdDef_2 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, aux_sym_7298 A B i 0 ^ (a i : ℕ) * aux_sym_7298 A B i 1 ^ (3 - (a i : ℕ))

def mvpolyLinIndepDef : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (mvpolyProdDef_2 A B j a))

noncomputable def aux_sym_1471 (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (mvpolyProdDef_2 A B j a)

def detDef_20 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (aux_sym_1471 A B j v).det ≠ 0

def auxDef_2275 : Prop := mvpolyLinIndepDef → detDef_20

def auxDef_7693 (p : ℕ) (q : ℚ) : Prop := 0 ≤ padicValRat p q

def auxDef_2529 (p : ℕ) (q : ℚ) : Prop := q = 0 ∨ 0 < padicValRat p q

def auxDef_1959 {A B : ℤ} (p : ℕ) : auxDef_2138 A B → Prop
  | .zero => False
  | .some x y _ => auxDef_7693 p x ∧ auxDef_2529 p y ∧ auxDef_2529 p (3 * x ^ 2 + A)

def detPrimeDef : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ aux_sym_2112 A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (aux_sym_1471 A B j v).det

def primeDef_149 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : auxDef_2138 A B,
    ¬ auxDef_1959 p P → ∀ a b : ℤ, IsCoprime a b → (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (aux_sym_689 A B ![a, b] 0) (aux_sym_689 A B ![a, b] 1) : ℤ)

def primeLogFinsetDef_5 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → auxDef_2138 A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ aux_sym_2112 A B ∧
          ∀ b (i : ℕ), ¬ auxDef_1959 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, filterDef_7 (P b) + C * 4 ^ j * j * logDef_64 A B

def auxDef_2003 : Prop :=
  tendstoNhdsFilterDef_2 → auxDef_9523 → auxDef_9383 → normLogDef_5 → detDef_20 →
    detPrimeDef → primeDef_149 → primeLogFinsetDef_5

def primeDef_98 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : auxDef_2138 A B,
    ¬ auxDef_1959 p P → ¬ auxDef_1959 p Q → ¬ auxDef_1959 p (P - Q)

def primeDef_88 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ aux_sym_2112 A B →
    ¬ (p : ℤ) ∣ A → ∀ P : auxDef_2138 A B,
      ¬ auxDef_1959 p ((padicValInt p (aux_sym_2112 A B) + 2).factorial • P)

def primeDef_7 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ aux_sym_2112 A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : auxDef_2138 A B,
      ¬ auxDef_1959 p (12 • P)

def finsetDef_144 (A B : ℤ) : Finset ℕ :=
  (aux_sym_2112 A B).natAbs.primeFactors.filter fun p => 5 ≤ p ∧ padicValInt p (aux_sym_2112 A B) ≤ 56

def logSumDef_25 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    logDef_64 A B / 20 - C ≤ ∑ p ∈ finsetDef_144 A B, Real.log p

def auxDef_11344 : Prop := auxDef_9751 → logSumDef_25

def auxDef_10607 : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → J₀ ≤ logDef_64 A B →
    ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P → c * logDef_64 A B ≤ filterDef_7 P

def auxDef_4360 : Prop :=
  auxDef_1755 → primeLogFinsetDef_5 → primeDef_98 → primeDef_88 → primeDef_7 →
    logSumDef_25 → auxDef_10607

def auxDef_1506 : Prop :=
  auxDef_4690 → auxDef_12938 → auxDef_10607 → auxDef_12976

def auxDef_5262 : Prop := auxDef_12976 → logDef_22

def auxDef_1485 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ P : auxDef_2138 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def auxDef_10984 : Prop :=
  auxDef_12938 → primeLogFinsetDef_5 → primeDef_98 → primeDef_88 → primeDef_7 →
    logSumDef_25 → auxDef_4690 → auxDef_1485

def auxDef_452 : Prop :=
  ∀ A B u : ℤ, u ≠ 0 → aux_sym_2112 A B ≠ 0 →
    Nonempty (auxDef_2138 A B ≃+ auxDef_2138 (u ^ 4 * A) (u ^ 6 * B))

def auxDef_10018 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∃ A' B' u : ℤ, u ≠ 0 ∧ aux_sym_1463 A' B' ∧
    A = u ^ 4 * A' ∧ B = u ^ 6 * B'

def auxDef_9731 : Prop :=
  auxDef_452 → auxDef_10018 → auxDef_1485 → auxDef_7808

def auxDef_1814 : Prop :=
  auxDef_9523 → auxDef_7808 → finsetCardDef_36

def auxDef_6269 : Prop :=
  logDef_65 → auxDef_12976 → auxDef_4690 → auxDef_3177 → auxDef_1755 →
    finsetCardDef_36 → finrankFinsetCardDef

theorem aux_lem_30383 (hH : auxDef_10552) (hF : auxDef_9523) (hC : auxDef_9383)
    (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (h_step_12838 : auxDef_2003) : primeLogFinsetDef_5 :=
  h_step_12838 hH.1 hF hC hA (aux_sym_8433 hI) aux_sym_5308 hN

theorem aux_lem_29637 (hH : auxDef_10552) (h_step_38974 : auxDef_4690) (h_step_20398 : primeLogFinsetDef_5)
    (h_step_14704 : primeDef_98) (aux_sym_9303 : primeDef_88) (hL2 : primeDef_7)
    (hS : auxDef_11344) (hE : auxDef_4360) (h_step_42058 : auxDef_1506) :
    auxDef_347 :=
  fun h_step_7039 => h_step_42058 h_step_38974 hH.2.2.2 (hE hH.2.1 h_step_20398 h_step_14704 aux_sym_9303 hL2 (hS h_step_7039))

theorem aux_lem_14843 (hL : auxDef_347) (hD : auxDef_5262) :
    auxDef_12907 :=
  fun h_step_7039 => hD (hL h_step_7039)

theorem aux_lem_32973 (hH : auxDef_10552) (h_step_38974 : auxDef_4690)
    (h_step_20398 : primeLogFinsetDef_5) (h_step_14704 : primeDef_98) (aux_sym_9303 : primeDef_88)
    (hL2 : primeDef_7) (hS : auxDef_11344) (hT : auxDef_10984)
    (h_step_18817 : auxDef_452) (h_step_21885 : auxDef_10018) (aux_sym_6767 : auxDef_9731) :
    auxDef_9215 :=
  fun h_step_7039 => aux_sym_6767 h_step_18817 h_step_21885 (hT hH.2.2.2 h_step_20398 h_step_14704 aux_sym_9303 hL2 (hS h_step_7039) h_step_38974)

theorem aux_lem_19032 (hO : auxDef_9215) (hF : auxDef_9523)
    (hC : auxDef_1814) : auxDef_11814 :=
  fun h_step_7039 => hC hF (hO h_step_7039)

theorem aux_lem_988 (hH : auxDef_10552) (h_step_38974 : auxDef_4690)
    (hL : auxDef_347) (hT : auxDef_11814) (hI : auxDef_6269) :
    auxDef_8177 :=
  fun h_step_7039 hHL => hI hHL (hL h_step_7039) h_step_38974 hH.2.2.1 hH.2.1 (hT h_step_7039)

end AuxNs3019
