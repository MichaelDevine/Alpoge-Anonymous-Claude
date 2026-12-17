module
public import Mathlib
public import Proofs.General.NnrealLe5
public import Proofs.Topology.EventuallyFilterLogLe7
public import Proofs.General.LogNnreal2
public import Proofs.General.ExpLogNnrealLe18
public import Proofs.General.ExpLogNnrealEq3
public import Proofs.General.LogNnrealLe9
public import Proofs.General.LogNnrealLe10
public import Proofs.General.LogNnrealLe8
public import Proofs.General.LogNnrealLe4
public import Proofs.General.SqrtNnrealLe
public import Proofs.General.LogSqrtNnrealLe3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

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

structure ExpLogSqrtStruct (C aux_sym_2554 A A₁ cp : ℝ) (c : ℕ) (x η : ℝ) (n m r L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ)
    (k₀ : ℤ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 T h Y E ρ o ε U δ : ℝ) : Prop where
  fld_157 : 1 ≤ x
  aux_sym_5686 : 100 ≤ T
  fld_2143 : 1 ≤ h
  clog : c * Real.log (h * T) ≤ n / 100
  log_fld_54 : c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20
  fld_215 : 1 ≤ r
  aux_sym_1154 : r < m
  aux_sym_7422 : cp * m ≤ 3 * r
  aux_sym_2600 : m ≤ n
  fld_2018 : x ^ (-A₁) ≤ 1 / 10
  fld_690 : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊
  fld_2185 : k₀ ≤ 0
  fld_1744 : 1 ≤ N₀
  fld_2543 : AuxNs4950 c h_step_39495 T h Y η n (L * (m + 1))
  aux_sym_3267 : h_step_39495 ^ 25 ≤ (N₀ * κ : ℕ)
  aux_sym_9794 : ((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  log_fld_4 : side * Real.log 2 ≤ h_step_39495
  fld_2080 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side
  log_fld : η ≤ (side * Real.log 2) ^ (-3 : ℝ)
  aux_sym_3809 : ((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4
  fld_1432 : ρ ≤ h_step_39495
  aux_sym_4997 : ε ≤ 1 / 4
  aux_sym_3641 : o ≤ T ^ (-(6 / 10 : ℝ))
  aux_sym_9825 : T ^ (1 / 1000 : ℝ) / 10 ≤ U
  aux_sym_2393 : U ≤ T ^ (1 / 1000 : ℝ) / 2
  fld_153 : AuxNs4950 c h_step_52831 T h Y η n (L * (r + 1) * N₀ * κ)
  fld_2296 : C ≤ h_step_52831
  fld_352 : (x ^ (-A₁))⁻¹ ≤ h_step_52831
  side_eq : side ≤ eq' + 4 * n
  fld_904 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side
  log_fld_45 : side * Real.log 2 ≤ h_step_52831
  fld_1316 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq'
  fld_444 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq'
  fld_487 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁
  fld_82 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₁
  R₁ : h_step_39495 ^ C * (N₀ * κ : ℕ) ≤ h_step_52831
  D₁ : h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T
  fld_2867 : aux_sym_6372 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))
  fld_799 : C * ε + auxDef_8433 T ≤ 1
  log_fld_36 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T
  fld_1246 : AuxNs4950 c h_step_9651 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))
  exp_fld_9 : Real.exp (-(k₀ * η)) ≤ h_step_9651
  fld_2608 : h_step_9651 ^ (25 * C) ≤ N'
  N'_le : (N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  fld_590 : (2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq'
  fld_2366 : (2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq'
  fld_2490 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁
  fld_1021 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂
  fld_1120 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁'
  fld_724 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃
  fld_1080 : eq' ≤ eq₂ + n
  log_fld_33 : eq' * Real.log 2 ≤ h_step_9651
  log_fld_27 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)
  R₂ : h_step_52831 ^ C ≤ h_step_9651
  D₂ : (N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * (r + 1)) * aux_sym_3095 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2
  fld_1232 : aux_sym_1670 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2
  aux_sym_6644 : aux_sym_1384 C A r N₀ κ h_step_52831 T o ε ≤ 1 / 4
  log_fld_62 : aux_sym_1384 C A r N₀ κ h_step_52831 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2
  log_fld_10 : T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T
  fld_1063 : (120 : ℝ) ≤ T ^ (1 / 100 : ℝ)
  fld_2991 : AuxNs4950 c h_step_42305 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))
  exp_fld_17 : Real.exp (-(k₀ * η)) ≤ h_step_42305
  fld_243 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂
  fld_2825 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃
  log_fld_5 : eq₂ * Real.log 2 ≤ h_step_42305
  R₃ : h_step_9651 ^ C * N' ≤ h_step_42305
  D₃ : h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) ≤ h * T
  fld_2532 : (10 * (h_step_9651 ^ C * N') + h_step_42305 ^ C) ^ 2 ≤ N''
  fld_1661 : (N'' : ℝ) ≤ T
  log_fld_13 : (N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
      h * T ^ 2 / 10 ^ 9
  fld_2536 : aux_sym_10285 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))
  fld_2911 : aux_sym_5370 C A r N₀ κ h_step_52831 T o ε ≤ 1
  log_fld_14 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T
  fld_146 : C * N' * (100 + h_step_9651 ^ C) ≤ T ^ (1 / 100 : ℝ)
  fld_792 : C * (aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + 1) ≤ aux_sym_2554 * (E + n ^ 2)
  log_sqrt_fld : C * Real.sqrt (r + 1) * Real.log T ≤ x
  aux_sym_1355 : 10 * Real.sqrt N'' * (aux_sym_10285 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))
  fld_2835 : C ^ 2 * (r + 1) ≤ aux_sym_2554 * r
  log_fld_7 : U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T
  fld_2519 : 10 * aux_sym_8429 C A r N₀ κ h_step_52831 T o δ + auxDef_8433 T ≤ aux_sym_2554 * δ + x ^ (-(A₁ / 3))
  fld_693 : C * sqrtDef_14 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + auxDef_8433 T ≤ x ^ (-(A₁ / 3))
  fld_2518 : N'' * (10 * (C * N' * (100 + h_step_9651 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)
  fld_1599 : 10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))
  fld_2008 : 10 * aux_sym_5370 C A r N₀ κ h_step_52831 T o ε + auxDef_8433 T ≤ aux_sym_2554 * ε + x ^ (-(A₁ / 3))

theorem AuxNs4950.aux_lem_7872 {c : ℕ} {Θ T h Y η : ℝ} {n M : ℕ} (hS : AuxNs2853.AuxNs4950 c Θ T h Y η n M) :
    AuxNs4950 c Θ T h Y η n M :=
  ⟨hS.ge, hS.pow_le, hS.names, hS.eta, hS.aux_sym_4386, hS.hT, hS.aux_sym_10092, hS.aux_sym_6187, hS.fld_2754⟩

theorem log_le_lem_386 : ∀ C : ℝ, 1 ≤ C → ∀ cp : ℝ, 0 < cp → ∃ aux_sym_2554 : ℝ, 1 ≤ aux_sym_2554 ∧
    ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∀ c₀ : ℕ, ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧ ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(4 : ℝ)) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ x ^ a → ∀ side : ℕ, n * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 →
    ∃ (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
      1 ≤ N₀ * κ * N' * N'' ∧ ((N₀ * κ * N' * N'' : ℕ) : ℝ) ≤ x ^ a' ∧ e₃ ≤ eq₂ ∧ eq₂ ≤ side ∧
      (side : ℝ) - eq₂ ≤ aux_sym_2554 * n ∧ (eq₂ : ℝ) - e₃ ≤ aux_sym_2554 * n ∧
    ∀ T h Y E ρ o ε U δ : ℝ, x ^ c ≤ T → T ^ c ≤ h → c * Real.log (h * T) ≤ B * Real.log x →
      Real.log Y ≤ B * Real.log x → 1 ≤ Y → 0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      0 ≤ o → o ≤ T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-(2 : ℝ)) → 0 ≤ δ →
      T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ T ^ (1 / 1000 : ℝ) / 2 →
      ExpLogSqrtStruct C aux_sym_2554 (A₁ + 4) A₁ cp c₀ x η n m ⌊cp * m / 2⌋₊ L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
        ⌊Real.log (x ^ (-A₁)) / η⌋ h_step_39495 h_step_52831 h_step_9651 h_step_42305 T h Y E ρ o ε U δ := by
  intro C hC cp hcp
  have h_step_8279 : (0 : ℝ) ≤ AuxNs2853.aux_sym_10046 C := Nat.cast_nonneg _
  have h_step_14091 : 0 ≤ 100 * C ^ 4 * (1 + 1 / cp) := by positivity
  refine ⟨AuxNs2853.aux_decl_138 C cp, by unfold AuxNs2853.aux_decl_138; linarith, ?_⟩
  intro ϑ A₁ aux_sym_4395 hA₁ c₀ a
  obtain ⟨h_step_45291, h_step_46907⟩ := AuxNs2853.log_sqrt_le_lem_22 C cp ϑ A₁ a c₀
  obtain ⟨h_step_14566, h_step_10708⟩ := AuxNs2853.aux_le_lem_81 C cp ϑ A₁ a c₀
  obtain ⟨h_step_29276, h_step_50388⟩ := AuxNs2853.exp_log_le_lem_111 C cp ϑ A₁ a c₀
  obtain ⟨h_step_17340, h_step_6709⟩ := AuxNs2853.log_le_lem_713 C cp ϑ A₁ a c₀
  obtain ⟨h_step_8334, h_step_32538⟩ := AuxNs2853.aux_le_lem_5081 C cp ϑ A₁ a c₀
  obtain ⟨h_step_22004, h_step_763⟩ := AuxNs2853.log_le_lem_684 C cp ϑ A₁ a c₀
  obtain ⟨h_step_23511, h_step_3840⟩ := AuxNs2853.log_le_lem_460 C cp ϑ A₁ a c₀
  obtain ⟨h_step_43307, h_step_5876⟩ := AuxNs2853.log_le_lem_825 C cp ϑ A₁ a c₀
  obtain ⟨h_step_54345, h_step_6713⟩ := AuxNs2853.sqrt_le_lem_26 C cp ϑ A₁ a c₀
  obtain ⟨h_step_37339, h_step_41254⟩ := AuxNs2853.log_le_lem_323 C cp ϑ A₁ a c₀
  obtain ⟨h_step_45651, h_step_4323⟩ := AuxNs2853.aux_le_lem_1438 C cp ϑ A₁ a
  refine ⟨AuxNs2853.aux_sym_7430 C A₁ a, c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339, by omega, ?_⟩
  intro B
  obtain ⟨h_step_39714, h_step_49688⟩ := h_step_46907 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_7445, h_step_1757⟩ := h_step_10708 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_24358, h_step_7563⟩ := h_step_50388 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_33166, h_step_5783⟩ := h_step_6709 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_34130, h_step_54535⟩ := h_step_32538 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_13789, h_step_8776⟩ := h_step_763 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_24200, h_step_19850⟩ := h_step_3840 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_31165, h_step_25924⟩ := h_step_5876 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_14154, h_step_46676⟩ := h_step_6713 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  obtain ⟨h_step_10868, h_step_26282⟩ := h_step_41254 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) (by omega) B
  refine ⟨1 + |h_step_45651| + |h_step_39714| + |h_step_7445| + |h_step_24358| + |h_step_33166| + |h_step_34130| + |h_step_13789| + |h_step_24200| + |h_step_31165| + |h_step_14154| + |h_step_10868|, ?_, ?_⟩
  · linarith [abs_nonneg h_step_45651, abs_nonneg h_step_39714, abs_nonneg h_step_7445, abs_nonneg h_step_24358, abs_nonneg h_step_33166, abs_nonneg h_step_34130, abs_nonneg h_step_13789, abs_nonneg h_step_24200, abs_nonneg h_step_31165, abs_nonneg h_step_14154, abs_nonneg h_step_10868]
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m hm₁ hm₂ L hL₁ hL₂ side hs₁ hs₂
  have habs : ∀ y : ℝ, 0 ≤ |y| := fun y => abs_nonneg y
  have hx' : 1 + |h_step_45651| + |h_step_39714| + |h_step_7445| + |h_step_24358| + |h_step_33166| + |h_step_34130| + |h_step_13789| + |h_step_24200| + |h_step_31165| + |h_step_14154| + |h_step_10868| ≤ x := hx
  have hx1 : 1 ≤ x := by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868]
  have H0 : AuxNs2853.LogStruct5 C cp ϑ A₁ a x η n m L side :=
    ⟨hC, hcp, aux_sym_4395, hA₁, hx1, hη₁, hη₂, hn₁, hn₂, hm₁, hm₂, hL₁, hL₂, hs₁, hs₂⟩
  obtain ⟨hP1, hP2⟩ := h_step_4323 x (by linarith [le_abs_self h_step_45651, habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868]) η n m L side H0
  refine ⟨AuxNs2853.aux_decl_457 a x, AuxNs2853.aux_sym_10288 A₁ x, AuxNs2853.aux_decl_242 C A₁ a x, AuxNs2853.aux_sym_6544 C A₁ a x, side - 4 * n,
    side - 4 * n - AuxNs2853.aux_sym_10046 C * n, side - 4 * n - AuxNs2853.aux_sym_10046 C * n - n, side - 4 * n - n,
    side - 4 * n - AuxNs2853.aux_sym_10046 C * n - n - n, AuxNs2853.auxDef_14283 a x, AuxNs2853.auxDef_12874 C A₁ a x, AuxNs2853.aux_sym_6284 C A₁ a x,
    AuxNs2853.auxDef_10750 C A₁ a x, hP1, hP2, ?_, ?_, ?_, ?_, ?_⟩
  · generalize AuxNs2853.aux_sym_10046 C * n = k
    omega
  · omega
  · have hle : side ≤ side - 4 * n - n + 5 * n := by omega
    have hle' : (side : ℝ) ≤ ((side - 4 * n - n : ℕ) : ℝ) + 5 * n := by exact_mod_cast hle
    have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (5 : ℝ) ≤ AuxNs2853.aux_decl_138 C cp := by unfold AuxNs2853.aux_decl_138; linarith
    nlinarith
  · have hle : side - 4 * n - n ≤ side - 4 * n - AuxNs2853.aux_sym_10046 C * n - n - n + (AuxNs2853.aux_sym_10046 C * n + n) := by
      generalize AuxNs2853.aux_sym_10046 C * n = k
      omega
    have hle' : ((side - 4 * n - n : ℕ) : ℝ) ≤ ((side - 4 * n - AuxNs2853.aux_sym_10046 C * n - n - n : ℕ) : ℝ) +
        (AuxNs2853.aux_sym_10046 C * n + n) := by exact_mod_cast hle
    have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (AuxNs2853.aux_sym_10046 C : ℝ) + 1 ≤ AuxNs2853.aux_decl_138 C cp := by unfold AuxNs2853.aux_decl_138; linarith
    nlinarith
  intro T h Y E ρ o ε U δ hT hh h_step_36435 hY h_step_1081 h_step_35869 hE hρ h_step_48948 ho hε₀ hε hδ hU₁ hU₂
  have W : AuxNs2853.aux_decl_874 C cp A₁ a x η n m side (AuxNs2853.aux_decl_138 C cp) (A₁ + 4) ⌊cp * m / 2⌋₊
      ⌊Real.log (x ^ (-A₁)) / η⌋ (AuxNs2853.aux_decl_457 a x) (AuxNs2853.aux_sym_10288 A₁ x) (AuxNs2853.aux_decl_242 C A₁ a x)
      (AuxNs2853.aux_sym_6544 C A₁ a x) (side - 4 * n) (side - 4 * n - AuxNs2853.aux_sym_10046 C * n)
      (side - 4 * n - AuxNs2853.aux_sym_10046 C * n - n) (side - 4 * n - n) (side - 4 * n - AuxNs2853.aux_sym_10046 C * n - n - n)
      (AuxNs2853.auxDef_14283 a x) (AuxNs2853.auxDef_12874 C A₁ a x) (AuxNs2853.aux_sym_6284 C A₁ a x) (AuxNs2853.auxDef_10750 C A₁ a x) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have aux_sym_1631 : AuxNs2853.LogStruct2 (c₀ + h_step_45291 + h_step_14566 + h_step_29276 + h_step_17340 + h_step_8334 + h_step_22004 + h_step_23511 + h_step_43307 + h_step_54345 + h_step_37339) B x a n T h Y E ρ o ε U δ :=
    ⟨hT, hh, h_step_36435, hY, h_step_1081, h_step_35869, hE, hρ, h_step_48948, ho, hε₀, hε, hδ, hU₁, hU₂⟩
  have hle : ∀ y : ℝ, y ≤ 1 + |h_step_45651| + |h_step_39714| + |h_step_7445| + |h_step_24358| + |h_step_33166| + |h_step_34130| + |h_step_13789| + |h_step_24200| + |h_step_31165| + |h_step_14154| + |h_step_10868| → y ≤ x := fun y hy => hy.trans hx'
  clear hx
  obtain ⟨h_step_21761, h_step_33270, h_step_27848, h_step_48899, h_step_49884, h_step_11588, h_step_23982, h_step_24946, h_step_11225, h_step_18559, h_step_30029, h_step_18416, h_step_4780, h_step_42820, h_step_40772, h_step_50618, h_step_37745, h_step_21774, h_step_37286, h_step_31359, h_step_23193, h_step_4063⟩ := h_step_49688 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_39714])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_24633, h_step_15969, h_step_8130, h_step_15594⟩ := h_step_1757 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_7445])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_54814, h_step_9705, h_step_34231, h_step_43029, h_step_35742, h_step_21225, h_step_34503, h_step_20096, h_step_34008, h_step_20544, h_step_28741, h_step_12607, h_step_53730, h_step_2466⟩ := h_step_7563 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_24358])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_31973, h_step_24681, h_step_40980, h_step_34284, h_step_31188, h_step_11476, h_step_22045, h_step_56167, h_step_29998⟩ := h_step_5783 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_33166])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_47491, h_step_34551, h_step_51819, h_step_7871, h_step_23185, h_step_29077, h_step_19707, h_step_12229, h_step_33085⟩ := h_step_54535 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_34130])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_38529, h_step_51838, h_step_3539, h_step_10065, h_step_13606, h_step_34588, h_step_641, h_step_10536⟩ := h_step_8776 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_13789])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_7698, h_step_5673, h_step_38907⟩ := h_step_19850 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_24200])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_54422, h_step_26689, h_step_30463, h_step_14403, h_step_18903⟩ := h_step_25924 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_31165])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_31647, h_step_1089, h_step_46025, h_step_15006⟩ := h_step_46676 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_14154])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631
  obtain ⟨h_step_36121, h_step_48825, h_step_44893, h_step_33027, h_step_33754, h_step_45303⟩ := h_step_26282 x (hle _ (by linarith [habs h_step_45651, habs h_step_39714, habs h_step_7445, habs h_step_24358, habs h_step_33166, habs h_step_34130, habs h_step_13789, habs h_step_24200, habs h_step_31165, habs h_step_14154, habs h_step_10868, le_abs_self h_step_10868])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ aux_sym_1631

  exact
    { fld_157 := h_step_21761
      aux_sym_5686 := h_step_33270
      fld_2143 := h_step_27848
      clog := h_step_48899
      log_fld_54 := h_step_49884
      fld_215 := h_step_11588
      aux_sym_1154 := h_step_23982
      aux_sym_7422 := h_step_24946
      aux_sym_2600 := h_step_11225
      fld_2018 := h_step_18559
      fld_690 := h_step_30029
      fld_2185 := h_step_18416
      fld_1744 := h_step_4780
      fld_2543 := AuxNs4950.aux_lem_7872 h_step_24633
      aux_sym_3267 := h_step_54814
      aux_sym_9794 := h_step_38529
      log_fld_4 := h_step_9705
      fld_2080 := h_step_31973
      log_fld := h_step_24681
      aux_sym_3809 := h_step_10065
      fld_1432 := h_step_42820
      aux_sym_4997 := h_step_40772
      aux_sym_3641 := h_step_50618
      aux_sym_9825 := h_step_37745
      aux_sym_2393 := h_step_21774
      fld_153 := AuxNs4950.aux_lem_7872 h_step_15969
      fld_2296 := h_step_34231
      fld_352 := h_step_43029
      side_eq := h_step_40980
      fld_904 := h_step_34284
      log_fld_45 := h_step_35742
      fld_1316 := h_step_31188
      fld_444 := h_step_11476
      fld_487 := h_step_22045
      fld_82 := h_step_56167
      R₁ := h_step_21225
      D₁ := h_step_13606
      fld_2867 := h_step_31647
      fld_799 := h_step_37286
      log_fld_36 := h_step_54422
      fld_1246 := AuxNs4950.aux_lem_7872 h_step_8130
      exp_fld_9 := h_step_34503
      fld_2608 := h_step_20096
      N'_le := h_step_51838
      fld_590 := h_step_47491
      fld_2366 := h_step_34551
      fld_2490 := h_step_51819
      fld_1021 := h_step_7871
      fld_1120 := h_step_23185
      fld_724 := h_step_29077
      fld_1080 := h_step_19707
      log_fld_33 := h_step_34008
      log_fld_27 := h_step_29998
      R₂ := h_step_20544
      D₂ := h_step_7698
      fld_1232 := h_step_1089
      aux_sym_6644 := h_step_36121
      log_fld_62 := h_step_48825
      log_fld_10 := h_step_26689
      fld_1063 := h_step_31359
      fld_2991 := AuxNs4950.aux_lem_7872 h_step_15594
      exp_fld_17 := h_step_28741
      fld_243 := h_step_12229
      fld_2825 := h_step_33085
      log_fld_5 := h_step_12607
      R₃ := h_step_53730
      D₃ := h_step_5673
      fld_2532 := h_step_2466
      fld_1661 := h_step_3539
      log_fld_13 := h_step_38907
      fld_2536 := h_step_46025
      fld_2911 := h_step_44893
      log_fld_14 := h_step_30463
      fld_146 := h_step_34588
      fld_792 := h_step_18903
      log_sqrt_fld := h_step_4063
      aux_sym_1355 := h_step_15006
      fld_2835 := h_step_23193
      log_fld_7 := h_step_14403
      fld_2519 := h_step_33754
      fld_693 := h_step_45303
      fld_2518 := h_step_641
      fld_1599 := h_step_10536
      fld_2008 := h_step_33027 }

end aux_sym_10207.AuxNs259.AuxNs1498
