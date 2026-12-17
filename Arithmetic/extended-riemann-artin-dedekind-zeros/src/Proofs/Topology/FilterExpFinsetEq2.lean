module

public import Proofs.Matrix.MatrixTendstoEventually19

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
  simp only [aux_sym_340.aux_sym_226, aux_sym_340.up, mul_add]
  rfl

theorem aux_eq_lem_10924 (t : ℝ) : (aux_sym_340.aux_decl_189 A).aux_sym_226 t = aux_sym_340.aux_decl_189 A := by
  simp only [aux_sym_340.aux_decl_189, aux_sym_340.aux_sym_226, smul_zero, mul_zero]

theorem aux_eq_zero_lem_1255 : (aux_sym_340.aux_decl_189 A).aux_sym_6549 = 0 := by
  simp only [aux_sym_340.aux_sym_6549, aux_sym_340.aux_decl_189, norm_zero, ciSup_const]

theorem sum_eq_lem_340 {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, aux_sym_340 (B p)) (c : P → ℝ) :
    (aux_sym_340.aux_decl_151 fun p => (e p).up (c p)) = (aux_sym_340.aux_decl_151 e).up (∑ p, c p) := by
  simp only [aux_sym_340.aux_decl_151, aux_sym_340.up, sum_add_distrib]
  rfl

theorem aux_ne_zero_lem_1013 [Nonempty A] : ∃ ω, (aux_sym_340.aux_decl_189 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [aux_sym_340.aux_decl_189, ite_true] at this
    exact this⟩

theorem aux_ne_zero_lem_138 (s : ℝ) {u : aux_sym_340 A} (hu : ∃ ω, u.T ω ≠ 0) :
    (aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_decl_189] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem aux_eq_lem_9794 (s t : ℝ) (τ u : aux_sym_340 A) :
    aux_sym_352 (t * s) (τ.aux_sym_226 t) (u.aux_sym_226 t) = (aux_sym_352 s τ u).aux_sym_226 t := by
  unfold aux_sym_352 aux_sym_307 aux_sym_10314.up aux_sym_10314.aux_sym_226 aux_sym_10314.aux_sym_5931 aux_sym_340.aux_sym_226
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem aux_eq_lem_7997 (hF : F.AuxNs5223) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : aux_sym_340 A) :
    (aux_sym_352 (t * s) (τ.aux_sym_226 t) (u.aux_sym_226 t)).aux_sym_9299 F = t * (aux_sym_352 s τ u).aux_sym_9299 F := by
  rw [aux_eq_lem_9794, aux_sym_10314.aux_eq_lem_9117 F hF _ ht]

theorem aux_eq_lem_15747 (s c : ℝ) (τ u : aux_sym_340 A) :
    (aux_sym_352 s (τ.up c) u).aux_sym_9299 F = (aux_sym_352 s τ u).aux_sym_9299 F + c := by
  rw [← aux_sym_10314.aux_eq_lem_4006]
  congr 1
  unfold aux_sym_352 aux_sym_307 aux_sym_10314.up aux_sym_340.up
  congr 1
  dsimp only
  ring

theorem aux_eq_lem_4347 (hF : F.AuxNs5223) {t : ℝ} (ht : 0 ≤ t) (τ : aux_sym_340 A) :
    (τ.aux_sym_226 t).aux_sym_5421 F = t * τ.aux_sym_5421 F := by
  simpa only [aux_sym_340.aux_sym_5421, mul_zero, aux_eq_lem_10924] using aux_eq_lem_7997 F hF 0 ht τ (aux_sym_340.aux_decl_189 A)

theorem aux_eq_lem_13804 (c : ℝ) (τ : aux_sym_340 A) : (τ.up c).aux_sym_5421 F = τ.aux_sym_5421 F + c :=
  aux_eq_lem_15747 F 0 c τ (aux_sym_340.aux_decl_189 A)

theorem aux_eq_lem_10596 {a : aux_sym_10314} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.aux_sym_9299 F / G) :=
  aux_sym_10314.exp_eq_lem_79 F G h

theorem aux_eq_zero_lem_290 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (aux_sym_352 s (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F = 0 := by
  have h := aux_eq_lem_7942 (A := A) F hs 1
  rwa [aux_eq_lem_10596 F (aux_ne_zero_lem_138 s (aux_ne_zero_lem_1013 (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem aux_le_lem_5487 (s : ℝ) {τ u : aux_sym_340 A} (h : (aux_sym_352 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (aux_sym_352 0 τ (aux_sym_340.aux_decl_189 A)).T ≠ 0) :
    (aux_sym_352 s τ u).aux_sym_9299 F ≤ (aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).aux_sym_9299 F + τ.aux_sym_5421 F := by
  refine (aux_sym_10314.aux_sym_7606.aux_le_lem_319 F (aux_lem_16649 s τ u) h).trans_eq ?_
  rw [aux_sym_10314.aux_eq_lem_8492 F (b := (aux_sym_352 0 τ _).shift !₂[0, s]) (aux_ne_zero_lem_138 s hu) hτ,
    aux_sym_10314.aux_eq_lem_397 F _ hτ]
  rfl

private theorem aux_le_lem_2468 (a : aux_sym_10314) (h0 : a.T ≠ 0) (y y' : a.V → AuxNs119) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.aux_sym_5931 (s • y + t • y') (s • w + t • w') (s * c + t * c')).aux_sym_9299 F ≤
      s * (a.aux_sym_5931 y w c).aux_sym_9299 F + t * (a.aux_sym_5931 y' w' c').aux_sym_9299 F := by
  have := (convex_lem_8 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (auxDef_11793 F.toAuxStruct18 (s • y + t • y')).auxDef_2674 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T w + c) + t * ((auxDef_11793 F.toAuxStruct18 y').auxDef_2674 a.T w' + c')
  linarith

private theorem aux_lem_19846 (a : aux_sym_10314) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.aux_sym_5931 y w c = a.aux_sym_5931 y' w' c' := by
  subst hy hw hc
  rfl

theorem aux_le_lem_9230 {τ u : aux_sym_340 A} (h : (aux_sym_352 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (aux_sym_352 ((1 - θ) * s + θ * s') τ (u.aux_sym_226 ((1 - θ) * a + θ * a'))).aux_sym_9299 F ≤
      (1 - θ) * (aux_sym_352 s τ (u.aux_sym_226 a)).aux_sym_9299 F + θ * (aux_sym_352 s' τ (u.aux_sym_226 a')).aux_sym_9299 F := by
  refine (congrArg (aux_sym_10314.aux_sym_9299 F) ?_).trans_le <| aux_le_lem_2468 F (aux_sym_352 0 τ u) h
    (aux_sym_352 s τ (u.aux_sym_226 a)).y (aux_sym_352 s' τ (u.aux_sym_226 a')).y (aux_sym_352 s τ (u.aux_sym_226 a)).wt
    (aux_sym_352 s' τ (u.aux_sym_226 a')).wt (aux_sym_352 s τ (u.aux_sym_226 a)).aux_sym_6643 (aux_sym_352 s' τ (u.aux_sym_226 a')).aux_sym_6643
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine aux_lem_19846 (aux_sym_352 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_226]
    ring

end aux_sym_4249.AuxNs65.AuxNs5271
