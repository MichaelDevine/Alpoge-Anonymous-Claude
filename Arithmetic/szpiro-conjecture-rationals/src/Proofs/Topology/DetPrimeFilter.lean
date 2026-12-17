module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

@[expose] public section

namespace AuxNs3019

open Filter Topology

def detNormLogDef : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((aux_sym_1471 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(aux_sym_689 A B)^[m] (v b)‖ +
          3 * j * C * logDef_64 A B)

def auxDef_7285 : Prop := normLogDef_5 → auxDef_9383 → detNormLogDef

def detPrimeSumDef : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (aux_sym_1471 A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((aux_sym_689 A B)^[m] (v b) 0) ((aux_sym_689 A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * aux_sym_2112 A B) : ℝ)) ≤
          (padicValInt p (aux_sym_1471 A B j v).det : ℝ)

def auxDef_12500 : Prop := auxDef_9383 → detPrimeSumDef

def auxDef_5301 : Prop :=
  tendstoNhdsFilterDef_2 → auxDef_9523 → auxDef_9383 → detNormLogDef → detPrimeSumDef → detDef_20 →
    detPrimeDef → primeDef_149 → primeLogFinsetDef_5

def auxDef_10107 : Prop :=
  tendstoNhdsFilterDef_2 → auxDef_9523 → auxDef_9383 → normLogDef_5 → auxDef_4690

theorem aux_lem_6899 (hU : auxDef_7285) (hL : auxDef_12500)
    (hP : auxDef_5301) : auxDef_2003 :=
  fun hC hF h_step_35790 hA h_step_25364 hDiv hN ↦ hP hC hF h_step_35790 (hU hA h_step_35790) (hL h_step_35790) h_step_25364 hDiv hN

end AuxNs3019
