module

public import Proofs.Matrix.MatrixTendstoEventuallyLe8

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5271

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem aux_eq_lem_7332 (e : aux_sym_340 A) (a b : ℝ) : (e.aux_sym_226 a).aux_sym_226 b = e.aux_sym_226 (b * a) := by
  simp only [aux_sym_340.aux_sym_226, smul_smul, mul_assoc]

omit [Fintype A] in
theorem aux_lem_32589 (e : aux_sym_340 A) : e.up 0 = e := by
  simp only [aux_sym_340.up, add_zero]

omit [Fintype A] in
theorem aux_eq_lem_13420 (e : aux_sym_340 A) (c t : ℝ) : (e.up c).aux_sym_226 t = (e.aux_sym_226 t).up (t * c) := by
  simp only [aux_sym_340.up, aux_sym_340.aux_sym_226, mul_add]
  rfl

theorem aux_eq_lem_10924 (t : ℝ) : (aux_sym_340.aux_decl_189 A).aux_sym_226 t = aux_sym_340.aux_decl_189 A := by
  simp only [aux_sym_340.aux_decl_189, aux_sym_340.aux_sym_226, smul_zero, mul_zero]

theorem aux_eq_zero_lem_1255 : (aux_sym_340.aux_decl_189 A).aux_sym_6549 = 0 := by
  simp [aux_sym_340.aux_decl_189, aux_sym_340.aux_sym_6549]

theorem sum_eq_lem_340 {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, aux_sym_340 (B p)) (c : P → ℝ) :
    (aux_sym_340.aux_decl_151 fun p => (e p).up (c p)) = (aux_sym_340.aux_decl_151 e).up (∑ p, c p) := by
  simp only [aux_sym_340.aux_decl_151, aux_sym_340.up, sum_add_distrib]
  rfl

theorem aux_ne_zero_lem_1013 [Nonempty A] : ∃ ω, (aux_sym_340.aux_decl_189 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (aux_sym_340.aux_decl_189 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [aux_sym_340.aux_decl_189] at h1

theorem aux_ne_zero_lem_138 (s : ℝ) {u : aux_sym_340 A} (hu : ∃ ω, u.T ω ≠ 0) : (aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_decl_189, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem aux_eq_lem_9794 (s t : ℝ) (τ u : aux_sym_340 A) : aux_sym_352 (t * s) (τ.aux_sym_226 t) (u.aux_sym_226 t) = (aux_sym_352 s τ u).aux_sym_226 t := by
  simp only [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_10314.aux_sym_226, aux_sym_10314.aux_sym_5931, aux_sym_340.aux_sym_226]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem aux_eq_lem_7997 (hF : F.AuxNs5223) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : aux_sym_340 A) :
    (aux_sym_352 (t * s) (τ.aux_sym_226 t) (u.aux_sym_226 t)).aux_sym_9299 F = t * (aux_sym_352 s τ u).aux_sym_9299 F := by
  rw [aux_eq_lem_9794, aux_sym_10314.aux_eq_lem_9117 F hF _ ht]

theorem aux_eq_lem_15747 (s c : ℝ) (τ u : aux_sym_340 A) : (aux_sym_352 s (τ.up c) u).aux_sym_9299 F = (aux_sym_352 s τ u).aux_sym_9299 F + c := by
  rw [← aux_sym_10314.aux_eq_lem_4006]
  congr 1
  simp only [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_340.up]
  congr 1
  ring

theorem aux_eq_lem_4347 (hF : F.AuxNs5223) {t : ℝ} (ht : 0 ≤ t) (τ : aux_sym_340 A) : (τ.aux_sym_226 t).aux_sym_5421 F = t * τ.aux_sym_5421 F := by
  have h := aux_eq_lem_7997 F hF 0 ht τ (aux_sym_340.aux_decl_189 A)
  rwa [mul_zero, aux_eq_lem_10924] at h

theorem aux_eq_lem_13804 (c : ℝ) (τ : aux_sym_340 A) : (τ.up c).aux_sym_5421 F = τ.aux_sym_5421 F + c := aux_eq_lem_15747 F 0 c τ _

theorem aux_eq_lem_10596 {a : aux_sym_10314} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.aux_sym_9299 F / G) := by simp [aux_sym_10314.ex, h]

theorem aux_eq_zero_lem_290 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (aux_sym_352 s (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F = 0 := by
  have h := aux_eq_lem_7942 (A := A) F hs 1
  rwa [aux_eq_lem_10596 F (aux_ne_zero_lem_138 s aux_ne_zero_lem_1013), div_one, Real.exp_eq_one_iff] at h

theorem aux_le_lem_5487 (s : ℝ) {τ u : aux_sym_340 A} (h : (aux_sym_352 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (aux_sym_352 0 τ (aux_sym_340.aux_decl_189 A)).T ≠ 0) :
    (aux_sym_352 s τ u).aux_sym_9299 F ≤ (aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).aux_sym_9299 F + τ.aux_sym_5421 F := by
  have cut := aux_sym_10314.aux_sym_7606.aux_le_lem_319 F (aux_lem_16649 s τ u) h
  rwa [aux_sym_10314.aux_eq_lem_8492 F (aux_ne_zero_lem_138 s hu) (by exact hτ), aux_sym_10314.aux_eq_lem_397 F _ hτ] at cut

theorem aux_le_lem_9038 (a : aux_sym_10314) (h : a.T ≠ 0) (y y' : a.V → AuxNs119) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.aux_sym_5931 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).aux_sym_9299 F ≤
      (1 - θ) * (a.aux_sym_5931 y w c).aux_sym_9299 F + θ * (a.aux_sym_5931 y' w' c').aux_sym_9299 F := by
  have key := aux_sym_10314.aux_le_lem_3174 F a y y' w w' c c' hθ one_pos
  rw [aux_eq_lem_10596 F (by exact h), aux_eq_lem_10596 F (by exact h), aux_eq_lem_10596 F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem aux_le_lem_9230 {τ u : aux_sym_340 A} (h : (aux_sym_352 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (aux_sym_352 ((1 - θ) * s + θ * s') τ (u.aux_sym_226 ((1 - θ) * a + θ * a'))).aux_sym_9299 F ≤
      (1 - θ) * (aux_sym_352 s τ (u.aux_sym_226 a)).aux_sym_9299 F + θ * (aux_sym_352 s' τ (u.aux_sym_226 a')).aux_sym_9299 F := by
  refine le_of_eq_of_le ?_ (aux_le_lem_9038 F (aux_sym_352 0 τ u) h (aux_sym_352 s τ (u.aux_sym_226 a)).y (aux_sym_352 s' τ (u.aux_sym_226 a')).y
    (aux_sym_352 s τ (u.aux_sym_226 a)).wt (aux_sym_352 s' τ (u.aux_sym_226 a')).wt (aux_sym_352 s τ (u.aux_sym_226 a)).aux_sym_6643 (aux_sym_352 s' τ (u.aux_sym_226 a')).aux_sym_6643 hθ)
  congr 1
  simp only [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_10314.aux_sym_5931, aux_sym_340.aux_sym_226]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end aux_sym_4249.AuxNs65.AuxNs5271
