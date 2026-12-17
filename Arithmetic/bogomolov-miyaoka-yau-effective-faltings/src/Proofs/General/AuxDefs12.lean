module

public import Proofs.Finset.LogFinsetCardDefs3
public import Proofs.General.Log2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open AuxNs376

structure AuxStruct282 where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ aux_sym_9191 w₃ s₁ s₂ : ℕ)

structure aux_sym_9993 (k : aux_sym_584) (aux_sym_9236 : AuxStruct72) (P : aux_sym_25) (g : AuxStruct282) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + aux_sym_9236.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.aux_sym_9191 + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.aux_sym_9191 + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  fld_1238 : P.fld_1238 = g.ζ
  fld_2379 : P.fld_2379 = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  aux_sym_1749 : P.aux_sym_1749 = P.kt

structure AuxNs4645 (k : aux_sym_584) (aux_sym_9236 : AuxStruct72) (P : aux_sym_25) (g : AuxStruct282) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.aux_sym_2730
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.aux_sym_2730
  aux_sym_3465 : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + aux_sym_9236.x + aux_sym_9236.C + aux_sym_9236.C₂ + aux_sym_9236.C₃ + aux_sym_9236.n₀ + aux_sym_9236.β + aux_sym_9236.K +
    aux_sym_9236.C₃ * (2 * g.τ) ≤ g.μ
  ζ : aux_sym_9236.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ aux_sym_9236.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.aux_sym_2730 = g.Ω + 4 * g.ζ

structure aux_sym_4191 (P : aux_sym_25) (g : AuxStruct282) : Prop where
  μ : aux_sym_10408 g.μ g.ν
  z : AuxNs2362 P.z g.ζ
  lam : AuxNs2362 P.lam g.ζ
  aux_sym_2730 : AuxNs2362 P.aux_sym_2730 g.τ
  H : AuxNs2362 (P.H + 1) P.b
  π : AuxNs2362 P.π g.p
  q : AuxNs2362 P.q (22 * g.ζ)
  aux_sym_4644 : AuxNs2362 P.aux_sym_4644 g.R
  aux_sym_9152 : AuxNs2362 P.aux_sym_9152 g.R
  aux_sym_4055 : AuxNs2362 P.aux_sym_4055 g.R
  aux_sym_10735 : AuxNs2362 P.aux_sym_10735 (g.p + 1032 * g.τ)
  y : AuxNs2362 P.y (g.Γ + g.Ω)
  γ₁ : AuxNs2362 P.γ₁ g.Γ
  k₀ : AuxNs2362 P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : AuxNs2362 P.σ₁ g.s₁
  Co : AuxNs2362 P.Co (2 * g.A₁ + 2 * g.ζ)
  aux_sym_8608 : AuxNs2362 P.aux_sym_8608 (4 * g.A₁ + 3 * g.ζ)
  no : AuxNs2362 P.no (12 * g.A₁ + 10 * g.ζ)
  fld_2249 : AuxNs2362 P.fld_2249 (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : AuxNs2362 P.γ₂ P.I₂
  W₀ : AuxNs2362 P.W₀ g.w₀
  aux_sym_1473 : AuxNs2362 P.aux_sym_1473 g.aux_sym_9191
  W₃ : AuxNs2362 P.W₃ g.w₃
  σ₂ : AuxNs2362 P.σ₂ g.s₂
  σ₃ : AuxNs2362 P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  aux_sym_1212 : AuxNs2362 P.aux_sym_1212 (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  fld_1923 : AuxNs2362 P.fld_1923 (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  aux_sym_7974 : AuxNs2362 P.aux_sym_7974 (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  fld_1787 : AuxNs2362 P.fld_1787 (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  fld_2833 : AuxNs2362 P.fld_2833 (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  fld_2287 : AuxNs2362 P.fld_2287 (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : AuxNs2362 P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : AuxNs2362 P.D₁ (25 * (g.A₂ + P.I₂))
  D : AuxNs2362 P.D P.d
  v₀ : AuxNs2362 P.v₀ g.Ω
  v : AuxNs2362 P.v (g.Ω + 5 * g.ζ)
  C₀ : AuxNs2362 P.C₀ (23 * g.ζ)
  C₀' : AuxNs2362 P.C₀' (24 * g.ζ)
  n : AuxNs2362 P.n (73 * g.ζ)
  kt : AuxNs2362 P.kt (74 * g.ζ)
  Δ : AuxNs2362 P.Δ (g.Ω + P.T)
  m₃ : AuxNs2362 P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : AuxNs2362 P.g (g.Ω + P.T + 11 * g.ζ)
  s : AuxNs2362 P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : AuxNs2362 P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : AuxNs2362 P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : AuxNs2362 P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : AuxNs2362 P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : AuxNs2362 P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  aux_sym_8567 : AuxNs2362 P.aux_sym_8567 (g.Ω + 167 * g.ζ)

structure Choice (k : aux_sym_584) (aux_sym_9236 : AuxStruct72) (P : aux_sym_25) (g : AuxStruct282) : Prop where
  lin : aux_sym_9993 k aux_sym_9236 P g
  sc : AuxNs4645 k aux_sym_9236 P g
  aux_sym_9569 : aux_sym_4191 P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : aux_sym_25) (g : AuxStruct282) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.aux_sym_9191 + g.A₂ + P.I₂
  p : g.p = g.aux_sym_9191 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.aux_sym_9191 + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.aux_sym_9191 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.aux_sym_9191 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.aux_sym_9191 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.aux_sym_9191 + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.aux_sym_9191 + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  fld_1238 : P.fld_1238 = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  aux_sym_1749 : P.aux_sym_1749 = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.aux_sym_2730 ∧
    g.aux_sym_9191 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.aux_sym_2730

theorem Choice.flat {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25} {g : AuxStruct282} (h : Choice k aux_sym_9236 P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.aux_sym_9191 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.aux_sym_9191 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799, aux_sym_10425⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.fld_1238, l.q₁, ?_, l.aux_sym_1749, aux_sym_9003, aux_sym_6212, I₁ ▸ aux_sym_2337, I₂, aux_sym_4882,
    ?_, l.l ▸ Nat.le_add_right .., aux_sym_2799, by omega, Ω ▸ aux_sym_10425⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [aux_sym_25.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, aux_sym_25.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "w194761 " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.fld_1238, fl.q₁, fl.d, fl.aux_sym_1749] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "w498814 " h:ident : tactic => `(tactic|
  ((with_reducible first | apply aux_sym_8340 | apply aux_sym_9393); (· h_step_34157); (· h_step_48732); (· clear * - $h; aux_lem_6949 $h)))
macro "w097356 " h:ident : tactic => `(tactic| (apply aux_sym_10408.mono; (· h_step_34157); (· clear * - $h; aux_lem_6949 $h)))
macro "w475664 " h:ident : tactic => `(tactic| (apply aux_sym_9554.mono; (· h_step_48732); (· clear * - $h; aux_lem_6949 $h)))

end aux_sym_4249.AuxNs385
