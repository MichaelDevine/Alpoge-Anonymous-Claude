module

public import Proofs.Finset.FinsetCardOption86
public import Proofs.Finset.FinsetCardOption67
public import Proofs.Finset.FinsetCardFinsuppDefs
public import Proofs.Finset.LogFinsetCard32

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure aux_sym_584 where
  (a e K n₀ cp : ℕ)
structure AuxStruct72 where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure aux_sym_25 where
  (T' l H π b q aux_sym_4644 aux_sym_9152 aux_sym_4055 k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co aux_sym_8608 no γ₁ fld_1238 σ₁ q₁ I₂ aux_sym_1212 fld_1923 aux_sym_7974 γ₂ fld_2379 σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ fld_2249 fld_1787 fld_2833 fld_2287 Λ aux_sym_1473 x₂ d aux_sym_2730 W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n aux_sym_10735 c₁ c c₂ g m₁ m₃ aux_sym_1749 w aux_sym_8567 : ℕ)
  aux_sym_10774 : 0 < D

namespace aux_sym_25
variable (k : aux_sym_584) (aux_sym_9236 : AuxStruct72) (P : aux_sym_25)
abbrev T := P.T' + (P.l + 1)
abbrev aux_sym_5425 := Fin P.W₀ × zmodDef (P.T₂ + P.l₂)
abbrev auxDef_3278 := aux_sym_567 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.fld_1238 (P.l + 1) (0 + k.a + 1)
abbrev auxDef_13422 := auxDef_3888 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev auxDef_4035 := P.auxDef_3278 k ⊕ P.auxDef_13422 k × zmodDef (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev auxDef_9171 := aux_sym_567 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.fld_2379 P.l₂ (P.α k + k.a + 1) ⊕
  auxDef_3888 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × zmodDef P.l₂
abbrev aux_sym_2235 (ε : zmodDef P.T' × zmodDef (P.l + 1) ≃+ zmodDef P.T)
    (ψ : (zmodDef P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → zmodDef P.T × Fin (P.H + 1) × Fin P.π →
      zmodDef P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.aux_sym_4644))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.aux_sym_9152 × Bool ⊕ Fin P.aux_sym_4055 ↪ zmodDef P.T) : aux_sym_4874 :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.aux_sym_4644, P.aux_sym_9152, P.aux_sym_4055, P.k₀, ε, P.aux_sym_5425, P.auxDef_3278 k, P.auxDef_13422 k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def aux_sym_10537 := P.i₁ k + (P.H + 1) * P.k₁ k
def aux_sym_2504 : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.fld_2249 else if j < P.aux_sym_10537 k then P.fld_1787 else P.h,
  P.D, P.s, P.Δ, P.aux_sym_10774⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * aux_sym_6360 (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def auxDef_3583 := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * aux_sym_6360 (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def auxDef_13605 := 2 ^ (k.a * P.I₂) * P.n₂ k
def auxDef_4821 := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * aux_sym_6360 (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.fld_2379 + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def aux_sym_8227 (b : Bool) := cond b P.fld_2287 P.fld_2833
def aux_sym_5634 := 2 ^ (P.T₂ + P.l₂) * card (P.auxDef_4035 k)
def aux_decl_53 (b : Bool) := 2 * P.aux_sym_8227 b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.auxDef_13605 k +
  10 ^ 6 * (P.aux_sym_8227 b * card (P.auxDef_9171 k) + P.aux_sym_5634 k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def aux_sym_1169 := P.W₀ * P.fld_2833 + P.aux_sym_1473 * P.fld_2287
def aux_sym_8367 := card P.aux_sym_5425 * card (P.auxDef_13422 k) * 2 ^ (P.l + 1)
def p₁ : AuxNs6451 := ⟨0, 0, P.aux_sym_8367 k, 0, P.aux_sym_8367 k⟩
def p₂ : AuxNs6451 := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.aux_decl_53 k false + P.fld_2833 * card (P.auxDef_9171 k) + P.auxDef_13605 k + (k.e * P.I₂ + 1) * P.T) +
    P.aux_sym_1473 * (P.aux_decl_53 k true + P.fld_2287 * card (P.auxDef_9171 k) + P.auxDef_13605 k + P.aux_sym_5634 k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.auxDef_13605 k + P.fld_2833 * card (P.auxDef_9171 k) + 3 * P.T) +
    P.aux_sym_1473 * (P.auxDef_13605 k + P.aux_sym_5634 k + P.fld_2287 * card (P.auxDef_9171 k) + 3 * P.T)⟩
def p₃ : AuxNs6451 := ⟨1, P.aux_sym_1169 * P.aux_sym_2730, 10 * (P.aux_sym_1169 * P.aux_sym_2730 + 1), 0, P.aux_sym_1169 * P.aux_sym_2730 + 1⟩
def pre : AuxNs6451 := P.p₁ k + (P.p₂ k + P.p₃)
def AuxNs34 := Nat.log 2 P.T + 1
def aux_sym_7898 (u : ℕ) : AuxNs6451 := auxDef_11363 aux_sym_9236.C₂ aux_sym_9236.K P.AuxNs34 P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def aux_sym_2424 := P.auxDef_13605 k + P.aux_sym_5634 k
def aux_sym_3044 : AuxNs6451 := ⟨P.lam, P.z ^ 2 * P.lam * aux_sym_9236.K * P.v, P.z ^ 2 * P.lam * aux_sym_9236.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def aux_sym_3409 : AuxNs6451 := P.aux_sym_7898 aux_sym_9236 (2 ^ (P.l + 1)) + (P.aux_sym_7898 aux_sym_9236 (P.aux_sym_2424 k) + P.aux_sym_3044 aux_sym_9236)
def p : AuxNs6451 := P.aux_sym_3409 k aux_sym_9236 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.aux_sym_10537 k + 1 + (P.H + 1) * (P.p k aux_sym_9236).aux_sym_2
abbrev aux_sym_1603 (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.auxDef_10705 (P.aux_sym_10537 k + 1) ((P.H + 1) * (P.p k aux_sym_9236).aux_sym_2) φ).aux_sym_39 (Val.auxDef_10705 0 (P.aux_sym_10537 k + 1) (auxDef_945 P.d))
end aux_sym_25

structure aux_sym_5591 (k : aux_sym_584) (aux_sym_9236 : AuxStruct72) (P : aux_sym_25) : Prop where
  aux_sym_9003 : 1 ≤ P.I₁
  aux_sym_6212 : 0 + 3 ≤ 2 ^ P.I₁
  aux_sym_2337 : 1 ≤ P.Co
  aux_sym_4882 : k.K * P.Co ≤ P.aux_sym_8608
  aux_sym_2799 : k.n₀ * (P.Co + P.aux_sym_8608) ^ 3 ≤ P.no
  aux_sym_10425 : P.no ∣ 2 ^ (P.l + 1)
  aux_sym_6012 : k.K * P.no ≤ 2 ^ (P.l + 1)
  aux_sym_7354 : k.K * (P.Co + P.aux_sym_8608) * P.no ≤ P.D₁
  aux_sym_8881 : 1 ≤ P.γ₁
  aux_sym_4072 : P.γ₁ ≤ 2 ^ P.I₁
  aux_sym_10748 : 6561 + k.a * P.I₁ < 2 ^ P.fld_1238
  aux_sym_9421 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  aux_sym_10586 : 6561 + k.a * P.I₁ + P.fld_1238 ≤ P.q₁
  aux_sym_5087 : 0 + k.a + 1000 ≤ P.q₁
  aux_sym_1593 : P.l + 1 ≤ P.q₁
  aux_sym_10900 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.aux_sym_4055) ≤ P.y
  aux_sym_10851 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  aux_sym_8749 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  aux_sym_1550 : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * aux_sym_6360 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.fld_2249
  aux_sym_9321 : (auxDef_12428 k.K P.Co P.aux_sym_8608 (P.l + 1)).AuxNs1035 P.fld_2249 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  aux_sym_8369 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.aux_sym_4055) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.aux_sym_5425) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  aux_sym_2778 : 1 ≤ P.y
  aux_sym_1531 : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.fld_2249
  HH : P.fld_2249 ≤ P.fld_1787
  l1 : 0 < P.q
  aux_sym_1247 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  aux_sym_2187 : (P.H + 1) * P.π + P.aux_sym_9152 * 2 + P.aux_sym_4055 ≤ 2 ^ P.T
  aux_sym_3490 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.aux_sym_4644
  aux_sym_10256 : P.aux_sym_4644 ≤ (P.H + 1) * P.π
  aux_sym_6523 : P.H + 1 ≤ 2 ^ P.b
  aux_sym_2344 : P.b ≤ P.T
  aux_sym_8380 : 10 ^ 8 ≤ P.T
  aux_sym_8407 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  aux_sym_6691 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.aux_sym_9152 * 2 ^ P.T)
  aux_sym_5404 : card (P.auxDef_13422 k) ≤ 2 ^ P.T
  aux_sym_9087 : (P.k₀ + k.e * P.I₁ + P.aux_sym_9152 + P.aux_sym_4055 + (P.H + 1) * (P.π + card P.aux_sym_5425 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.auxDef_3278 k) + card (P.auxDef_13422 k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.fld_1238 +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.aux_sym_10735
  aux_sym_7089 : P.aux_sym_10735 ≤ 2 ^ P.T
  aux_sym_7635 : 1 ≤ P.I₂
  aux_sym_4725 : P.α k + 3 ≤ 2 ^ P.I₂
  aux_sym_5959 : 1 ≤ P.aux_sym_1212
  aux_sym_6145 : k.K * P.aux_sym_1212 ≤ P.fld_1923
  aux_sym_8537 : k.n₀ * (P.aux_sym_1212 + P.fld_1923) ^ 3 ≤ P.aux_sym_7974
  aux_sym_9517 : P.aux_sym_7974 ∣ 2 ^ P.l₂
  aux_sym_8646 : k.K * P.aux_sym_7974 ≤ 2 ^ P.l₂
  aux_sym_8364 : k.K * (P.aux_sym_1212 + P.fld_1923) * P.aux_sym_7974 ≤ P.D₁
  aux_sym_3762 : 1 ≤ P.γ₂
  aux_sym_9909 : P.γ₂ ≤ 2 ^ P.I₂
  aux_sym_2429 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.fld_2379
  aux_sym_8488 : 1 ≤ P.y₂ k
  aux_sym_5669 : card (P.auxDef_4035 k) ≤ P.y₂ k
  aux_sym_4275 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  aux_sym_908 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  aux_sym_10143 : P.c₂ + P.W₀ * 2 ^ P.T * P.auxDef_13605 k * (4 * (k.K * 2 ^ P.l₂ * aux_sym_6360 (2 ^ P.l₂)) + 3) + P.s ≤ P.fld_1787
  aux_sym_2175 : (auxDef_12428 k.K P.aux_sym_1212 P.fld_1923 P.l₂).AuxNs1035 P.fld_1787 (P.W₀ * 2 ^ P.T * P.auxDef_13605 k) P.σ₂
  aux_sym_679 : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.auxDef_4035 k) * 2 ^ P.T₂)) ≤ P.fld_2833 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  aux_sym_8011 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.fld_2287 * 2 ^ (k.a * P.I₂ + 1)
  aux_sym_8674 : ∀ b, 2 * (P.aux_sym_8227 b * (2 ^ (k.a * P.I₂ + 1) + card (P.auxDef_9171 k)) + P.aux_sym_5634 k + 1) ≤ 2 ^ P.Λ
  aux_sym_9829 : P.auxDef_13605 k < 2 ^ P.Λ
  aux_sym_3625 : P.q₂ k ≤ 2 ^ P.Λ
  aux_sym_4710 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.aux_sym_1473 * 2 ^ P.T)
  aux_sym_7571 : (P.W₀ + P.aux_sym_1473 + 1) * P.T ^ 5 ≤ P.x₂
  aux_sym_1151 : P.x₂ ≤ 2 ^ P.T
  aux_sym_10367 : P.W₀ * P.auxDef_13605 k ≤ 2 ^ P.T
  aux_sym_6715 : P.c + P.aux_sym_8367 k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.auxDef_4821 k + P.auxDef_4821 k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.auxDef_9171 k) + (P.aux_sym_10537 k + 1) * (P.d + 1) + 3 ≤ P.aux_sym_2730
  aux_sym_5663 : 2 * P.aux_sym_1169 ≤ P.W₃ * 2 ^ (2 * P.aux_sym_2730)
  aux_sym_6133 : P.c + (P.aux_sym_8367 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.aux_sym_1169 * P.aux_sym_2730 + 1) * 2 ^ P.T + P.s ≤ P.fld_1787
  x1 : 1 ≤ P.C₀
  aux_sym_9368 : 32 * (aux_sym_9236.x + 1 + 1) * (P.C₀ + aux_sym_9236.β) ≤ P.C₀'
  aux_sym_9616 : aux_sym_9236.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  aux_sym_647 : P.Δ ≤ P.v₀ * 2 ^ P.T
  aux_sym_3929 : 0 < P.n
  aux_sym_3541 : P.n ≤ P.T
  aux_sym_3114 : 256 * aux_sym_9236.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  aux_sym_8301 : 512 * aux_sym_9236.C ^ 2 ≤ P.C₀
  aux_sym_651 : 256 * aux_sym_9236.C ^ 2 * (aux_sym_9236.x + 2) * (P.C₀ + aux_sym_9236.β) ≤ P.C₀'
  aux_sym_6903 : (P.C₀ + P.C₀' + aux_sym_9236.β) * P.n ≤ P.D
  aux_sym_1278 : (P.T + P.T + P.T) ^ aux_sym_9236.C₂ ≤ 2 ^ (P.l + 1)
  aux_sym_6117 : (card P.aux_sym_5425 * card (P.auxDef_13422 k) + (P.π + (P.aux_sym_4644 + (P.aux_sym_9152 * 2 + P.aux_sym_4055)))) * 2 ^ (P.l + 1) ≤ P.v
  aux_sym_6508 : 2 ^ (3 * P.T / 4 + aux_sym_9236.C₂) * 2 ^ (P.l + 1) ≤ P.v
  aux_sym_3861 : aux_sym_9236.C₂ * P.v₀ ≤ P.v
  aux_sym_3822 : aux_sym_9236.C₂ * P.v ≤ 2 ^ P.T
  aux_sym_6916 : (P.T + P.T + P.T) ^ aux_sym_9236.C₂ ≤ P.aux_sym_2424 k
  aux_sym_7251 : (P.W₀ + P.aux_sym_1473) * P.aux_sym_2424 k ≤ P.v
  aux_sym_5706 : 2 ^ (3 * P.T / 4 + aux_sym_9236.C₂) * P.aux_sym_2424 k ≤ P.v
  aux_sym_9650 : P.aux_sym_2730 ≤ P.T
  aux_sym_2494 : P.aux_sym_2730 ^ 2 ≤ P.z ^ aux_sym_9236.e'
  aux_sym_4752 : aux_sym_9236.C₃ ≤ P.z
  aux_sym_7809 : (Nat.log 2 P.T + 2) ^ aux_sym_9236.C₃ ≤ P.lam
  aux_sym_5396 : aux_sym_9236.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  aux_sym_4412 : P.W₃ * 2 ^ (2 * P.aux_sym_2730) * (P.aux_sym_2730 + 1) ≤ P.v
  aux_sym_1153 : 2 ^ (P.T / 2 + 2 * P.aux_sym_2730 + P.kt) * P.T ^ aux_sym_9236.C₃ ≤ P.v
  aux_sym_3457 : aux_sym_9236.C₃ * P.v₀ ≤ P.v
  aux_sym_1140 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  aux_sym_10319 : 2 ≤ P.aux_sym_2730
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → AuxNs4720 (P.aux_sym_2235 k ε ψ cn) (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) (P.p k aux_sym_9236) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k aux_sym_9236) P.h P.h₀ P.aux_sym_10735 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.auxDef_3583 k) P.g P.m₁ P.m₃
    P.aux_sym_1749 P.w P.aux_sym_8567

end
end aux_sym_4249.AuxNs385
