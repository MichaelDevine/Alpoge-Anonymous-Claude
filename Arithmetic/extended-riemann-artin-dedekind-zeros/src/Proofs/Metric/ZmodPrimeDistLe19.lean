module

public import Proofs.Metric.ZmodPrimeDist30
public import Proofs.Metric.ZmodPrimeDistLe14

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5055

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem zmod_dist_le_of_nnreal_lem_6 (S : aux_sym_10109 D) {n r : ℕ} {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    (rk : ι → Fin (r + 1)) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, aux_sym_9833.AuxNs5949 n (A x)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ x, ∀ μ ∈ aux_decl_165 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → aux_sym_788) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, aux_sym_1797 → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, aux_sym_1797 → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (aux_sym_9505 W (G l)) (aux_sym_9505 W (G' l)) ≤ η₁ l)
    {V : aux_sym_1797 → Θ} {E : aux_sym_1797 → ι → ZMod (p ^ n)} (h_step_41553 : AuxNs2909 (aux_sym_352 E V))
    (aux_sym_8976 : ∀ l, auxDef_10189 (fun ω (x : {x : ι // rk x < l}) => E ω x) (G' l))
    (hU : ∀ l, AuxNs2909 (aux_sym_352 (fun ω (x : {x : ι // l ≤ rk x}) => E ω x) (G' l)))
    (u : ι → (ZMod (p ^ n))ˣ) (φ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → φ x t X = φ x t X')
    (hV : ∀ l x, rk x ≤ l → auxDef_10189 (fun ω => φ x (V ω) (E ω)) (G' l))
    (h_step_17361 : ∀ l, ∃ y₀ : W.M.F, (B l).aux_sym_7508 y₀ ∧
      dist (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : ι // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) y₀ ≤ η₂ l)
    (h_step_21099 : ∀ l, ∃ z₀ : W.M.F, (B l).aux_sym_10349 W z₀ ∧
      dist (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : ι // l ≤ rk x} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (nnrealListDef W B ϱ (aux_sym_9833.Cone.aux_decl_413 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)))
      (aux_sym_9833.Cone.aux_decl_413 S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  classical
  have h_step_13266 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (aux_sym_314 W (B l) ϱ a) (aux_sym_314 W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold aux_sym_314
    have h1 := dist_lem_19 (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).aux_sym_191 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).aux_sym_191 W)
    have h2 := dist_lem_19 a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set M : ℕ → aux_sym_1797 → ι → ZMod (p ^ n) := fun k ω x =>
    if (rk x : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) else E ω x with hM
  have h_step_19339 : ∀ k, AuxNs2909 (M k) := by
    intro k
    have h := AuxNs1263.aux_lem_19588 rk h_step_41553 (fun x => if (rk x : ℕ) < k then u x else 1)
      (fun x t X => if (rk x : ℕ) < k then φ x t X else 0) (fun x t X X' h => by
        split_ifs
        · exact hφ x t X X' h
        · rfl)
    convert h using 1
    funext ω x
    simp only [hM]
    split_ifs <;> simp
  have h_step_32482 : AuxNs2909 fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) :=
    AuxNs1263.aux_lem_19588 rk h_step_41553 u φ hφ
  set Z : ℕ → W.M.F := fun k => aux_sym_9833.Cone.aux_decl_413 S n A (M k) with aux_sym_5944
  have aux_sym_5024 : ∀ l : Fin (r + 1), dist (aux_sym_314 W (B l) ϱ (Z ((l : ℕ) + 1))) (Z l) ≤ 2 * ϱ * η₁ l + 4 * η₂ l := by
    intro l
    have hPQ : ∀ x, l ≤ rk x ↔ ¬ rk x < l := fun x => not_lt.symm
    have sp := fun k => AuxNs1263.eq_of_zmod_lem_363 S (fun x => rk x < l) (fun x => l ≤ rk x) hPQ hA (h_step_19339 k)
    have h_step_38046 : ∀ k, (l : ℕ) ≤ k → (fun ω (x : {x // rk x < l}) => M k ω x) =
        fun ω (x : {x // rk x < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
      intro k hk
      funext ω x
      have : ((rk x : Fin (r + 1)) : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 x.2) hk
      simp only [hM, if_pos this]
    have h_step_83 : (fun ω (x : {x // l ≤ rk x}) => M l ω x) = fun ω (x : {x // l ≤ rk x}) => E ω x := by
      funext ω x
      have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l := not_lt.2 (Fin.le_def.1 x.2)
      simp only [hM, if_neg this]
    let f : ι → Γ' l → ZMod (p ^ n) := fun x g =>
      if h : ∃ ω, G' l ω = g then φ x (V h.choose) (E h.choose) else 0
    have hf : ∀ x, rk x ≤ l → ∀ ω, f x (G' l ω) = φ x (V ω) (E ω) := by
      intro x hx ω
      have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
      simp only [f, dif_pos h]
      exact hV l x hx _ _ h.choose_spec
    have h_step_36694 : (fun ω (x : {x // l ≤ rk x}) => M ((l : ℕ) + 1) ω x) =
        fun ω (x : {x // l ≤ rk x}) => ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
          (if rk x = l then f x (G' l ω) else 0) := by
      funext ω x
      by_cases hx : rk x = l
      · have : ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by rw [hx]; exact Nat.lt_succ_self _
        simp only [hM, if_pos this, if_pos hx, hf x hx.le ω]
      · have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by
          intro h
          exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h) (Fin.le_def.1 x.2)))
        simp only [hM, if_neg this, if_neg hx, Units.val_one, one_mul, add_zero]
    have h_step_2463 : aux_sym_34 (G' l) (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) := by
      refine aux_sym_34.mono (aux_sym_9833.Cone.aux_lem_11205 S (fun x => hA x)
        (AuxNs1263.aux_lem_2270 (fun x => rk x < l) h_step_32482)) ?_
      intro ω ω' h
      funext x
      have h1 := congrFun (aux_sym_8976 l ω ω' h) x
      have h2 := hV l x (le_of_lt x.2) ω ω' h
      simp only at h1 h2 ⊢
      rw [h1, h2]
    have key := zmod_dist_le_of_nnreal_lem_13 S (σ := {x // l ≤ rk x}) (fun x => hA x) (fun x => h_step_2350 x) (hG l) (h₁ l)
      (F := fun ω x => E ω x) (hU l) (η₃ := 0) ⟨_, h_step_2463, by rw [dist_self]⟩ (h_step_17361 l) (h_step_21099 l)
      (fun x => if rk x = l then u x else 1) (fun x g => if rk x = l then f x g else 0)
    have e1 : Z ((l : ℕ) + 1) = aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x // l ≤ rk x} => A x) (fun ω x =>
          ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
            (if rk x = l then f x (G' l ω) else 0)) := by
      simp only [aux_sym_5944]
      rw [sp, h_step_38046 _ (Nat.le_succ _), h_step_36694]
    have e0 : Z l = aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x // l ≤ rk x} => A x) (fun ω x => E ω x) := by
      simp only [aux_sym_5944]
      rw [sp, h_step_38046 _ le_rfl, h_step_83]
    rw [e1, e0]
    refine key.trans (le_of_eq ?_)
    ring
  have key := AuxNs1263.dist_sum_le_lem_13 (r + 1) (fun l => aux_sym_314 W (B l) ϱ) h_step_13266 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l) aux_sym_5024 (Z (r + 1))
  have h_step_28710 : Z (r + 1) = aux_sym_9833.Cone.aux_decl_413 S n A fun ω x =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
    simp only [aux_sym_5944, hM]
    congr 1
    funext ω x
    rw [if_pos (rk x).isLt]
  have h_step_1054 : Z 0 = aux_sym_9833.Cone.aux_decl_413 S n A E := by
    simp only [aux_sym_5944, hM, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, h_step_28710, h_step_1054] at key
  exact key

end aux_sym_10207.AuxNs214.AuxNs5055
