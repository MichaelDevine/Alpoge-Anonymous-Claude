module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def mvpolyPrimeSqrtDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), AuxNs477 d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → aux_sym_9507.AuxNs712 p 1 1 F → ¬ (p : ℤ) ∣ x * y * aux_sym_2598 F x y →
    ∃ (E : ℝ) (B : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ submoduleDef_45 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈ submoduleDef_85 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) 1 E ∧
      aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 2) 2 (wittMvpolyPrimeDef_30 p 2 F) ν ∧
      ev (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 2) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ![x, y])
        (aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0

def mvpolyPrimeEvalDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : auxDef_7383 R → ℤ)
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n), 1 ≤ n → (∀ j, eval z (mvpolyDef_196 F R j) = 0) →
    P ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k →
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_7383 R => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P = 0

def mvpolyPrimeDef_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)),
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_7383 (r ^ 2 + 1) => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (mvpolyDef_198 r F x y))
      (algHomPrimeDef_12 p n (r ^ 2 + 1) A) = ev (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ![x, y]) A

def sqrtDef_15 : Prop :=
  aux_sym_9507.mvpolyPrimeLogDef_8 → mvpolyPrimeSqrtDef → mvpolyPrimeDef_22 → mvpolySubmodulePrimeDef_3 → mvpolySubmodulePrimeDef_2 → mvpolyPrimeEvalDef_4 → mvpolyPrimeDef_20 → auxDef_1131 → primeCoprimeDef → coprimeDef_3 →
    mvpolyPrimeDef_30 → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      mvpolyPrimeLogDef_2 2 d k r ((d + ν + 2) ^ 3) h e ν

def sqrtDef_24 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, auxDef_7718 2 d (auxDef_1964 2 d t) (auxDef_4531 2 d t) ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ auxDef_1964 2 d t ∧ 8 * d * (d + 1) ≤ auxDef_1964 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e

theorem aux_lem_17698 (hN : sqrtDef_24) (hA : sqrtDef_15) (hB : aux_sym_9507.mvpolyPrimeLogDef_8) (hR : mvpolyPrimeSqrtDef)
    (hS : mvpolyPrimeDef_22) (hY : mvpolySubmodulePrimeDef_3) (hE : mvpolySubmodulePrimeDef_2) (aux_sym_5944 : mvpolyPrimeEvalDef_4) (hM : mvpolyPrimeDef_20) (h1 : auxDef_1131)
    (h2 : primeCoprimeDef) (h3 : coprimeDef_3) (h4 : mvpolyPrimeDef_30) : sqrtDef_13 := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, h_step_21241, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE aux_sym_5944 hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 h_step_21241 hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩

end aux_sym_5167.AuxNs191
