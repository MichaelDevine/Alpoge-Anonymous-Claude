module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

def auxDef_8433 (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure AuxNs4950 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  aux_sym_4386 : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  aux_sym_10092 : 0 < η
  aux_sym_6187 : η ≤ 1 / 10000
  fld_2754 : 2 ≤ n

def aux_sym_6372 (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def aux_sym_1670 (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * aux_sym_6372 N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def aux_sym_10285 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (aux_sym_1670 C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def aux_sym_1384 (C A : ℝ) (r N₀ κ : ℕ) (h_step_52831 T o ε : ℝ) : ℝ :=
  C * (C * ε + auxDef_8433 T) + C * r ^ 2 * aux_sym_6372 N₀ κ T o + h_step_52831 ^ (-A)

def aux_sym_5370 (C A : ℝ) (r N₀ κ : ℕ) (h_step_52831 T o ε : ℝ) : ℝ := C * (aux_sym_1384 C A r N₀ κ h_step_52831 T o ε + auxDef_8433 T)

def aux_sym_8429 (C A : ℝ) (r N₀ κ : ℕ) (h_step_52831 T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + auxDef_8433 T) + C * r ^ 2 * aux_sym_6372 N₀ κ T o + h_step_52831 ^ (-A) + auxDef_8433 T)

def sqrtDef_14 (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * aux_sym_6372 N₀ κ T o + auxDef_8433 T + C / T + auxDef_8433 T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def aux_sym_3095 (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)


def aux_sym_10046 (C : ℝ) : ℕ := ⌈Real.logb 2 C⌉₊ + 3

def aux_decl_138 (C cp : ℝ) : ℝ := 100 * C ^ 4 * (1 + 1 / cp) + aux_sym_10046 C + 10

def aux_decl_362 (a : ℝ) : ℝ := max a 4 + 2

def aux_sym_2730 (C A₁ : ℝ) : ℕ := ⌈C⌉₊ + 2 * ⌈A₁⌉₊ + 30

def auxDef_14283 (a x : ℝ) : ℝ := x ^ aux_decl_362 a

def auxDef_12874 (C A₁ a x : ℝ) : ℝ := auxDef_14283 a x ^ aux_sym_2730 C A₁

def aux_sym_6284 (C A₁ a x : ℝ) : ℝ := auxDef_12874 C A₁ a x ^ aux_sym_2730 C A₁

def auxDef_10750 (C A₁ a x : ℝ) : ℝ := aux_sym_6284 C A₁ a x ^ (30 * aux_sym_2730 C A₁)

def aux_sym_10288 (A₁ x : ℝ) : ℕ := ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊

def aux_decl_457 (a x : ℝ) : ℕ := ⌈auxDef_14283 a x ^ 25⌉₊

def aux_decl_242 (C A₁ a x : ℝ) : ℕ := ⌈aux_sym_6284 C A₁ a x ^ (25 * C)⌉₊

def aux_sym_6544 (C A₁ a x : ℝ) : ℕ := ⌈(10 * (aux_sym_6284 C A₁ a x ^ C * aux_decl_242 C A₁ a x) + auxDef_10750 C A₁ a x ^ C) ^ 2⌉₊

def aux_sym_7430 (C A₁ a : ℝ) : ℝ := 200 * C * aux_decl_362 a * (aux_sym_2730 C A₁ : ℝ) ^ 3 + 2 * A₁ + 20

structure LogStruct5 (C cp ϑ A₁ a x η : ℝ) (n m L side : ℕ) : Prop where
  fld_1604 : 1 ≤ C
  fld_1333 : 0 < cp
  fld_2641 : 0 < ϑ
  fld_131 : 20 ≤ A₁
  fld_157 : 1 ≤ x
  fld_2507 : x ^ (-a) ≤ η
  fld_1681 : η ≤ x ^ (-(4 : ℝ))
  fld_2754 : x ^ ϑ ≤ n
  aux_sym_9024 : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  m_ge : cp * n ≤ m
  aux_sym_2600 : m ≤ n
  fld_25 : 1 ≤ L
  fld_1412 : (L : ℝ) ≤ x ^ a
  log_fld_29 : n * Real.log x ^ 3 ≤ side
  aux_sym_936 : (side : ℝ) ≤ 2 * n * Real.log x ^ 3

structure LogStruct2 (aux_sym_4323 : ℕ) (B x a : ℝ) (n : ℕ) (T h Y E ρ o ε U δ : ℝ) : Prop where
  aux_sym_5686 : x ^ aux_sym_4323 ≤ T
  fld_2143 : T ^ aux_sym_4323 ≤ h
  log_fld_17 : aux_sym_4323 * Real.log (h * T) ≤ B * Real.log x
  log_fld_51 : Real.log Y ≤ B * Real.log x
  fld_19 : 1 ≤ Y
  fld_807 : 0 ≤ E
  aux_sym_5133 : E ≤ (n : ℝ) ^ 3
  fld_1432 : ρ ≤ x ^ a
  fld_2075 : 0 ≤ o
  aux_sym_3641 : o ≤ T ^ (-(7 / 10 : ℝ))
  fld_412 : 0 ≤ ε
  aux_sym_4997 : ε ≤ (n : ℝ) ^ (-(2 : ℝ))
  fld_2500 : 0 ≤ δ
  aux_sym_9825 : T ^ (1 / 1000 : ℝ) / 4 ≤ U
  aux_sym_2393 : U ≤ T ^ (1 / 1000 : ℝ) / 2

structure aux_decl_874 (C cp A₁ a x η : ℝ) (n m side : ℕ) (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ)
    (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ) : Prop where
  fld_393 : aux_sym_2554 = aux_decl_138 C cp
  aux_sym_7428 : A = A₁ + 4
  r_eq : r = ⌊cp * m / 2⌋₊
  k₀_eq : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋
  fld_74 : N₀ = aux_decl_457 a x
  fld_690 : κ = aux_sym_10288 A₁ x
  fld_2330 : N' = aux_decl_242 C A₁ a x
  fld_1597 : N'' = aux_sym_6544 C A₁ a x
  eq_eq : eq' = side - 4 * n
  fld_444 : e₁ = eq' - aux_sym_10046 C * n
  fld_2354 : eq₂ = eq' - n
  fld_1058 : e₁' = e₁ - n
  fld_728 : e₃ = e₁' - n
  fld_725 : h_step_39495 = auxDef_14283 a x
  fld_45 : h_step_52831 = auxDef_12874 C A₁ a x
  fld_1371 : h_step_9651 = aux_sym_6284 C A₁ a x
  fld_616 : h_step_42305 = auxDef_10750 C A₁ a x

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
