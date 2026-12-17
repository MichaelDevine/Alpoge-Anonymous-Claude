module

public import Proofs.Metric.ZmodPrimeDistLe16
public import Proofs.Metric.ZmodPrimeDist27

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

def nnrealListDef {K : Type} [Field K] (W : AuxStruct53 K) {r : ℕ} (B : Fin (r + 1) → aux_sym_788) (ϱ : ℝ≥0)
    (y : W.M.F) : W.M.F :=
  (List.finRange (r + 1)).reverse.foldl (fun x l => aux_sym_314 W (B l) ϱ x) y

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem ZmodPrimeNs8.dist_sum_le_lem_13 {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, aux_sym_5024, a => by simp
  | m + 1, f, hf, Z, e, aux_sym_5024, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := ZmodPrimeNs8.dist_sum_le_lem_13 m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.coe_castSucc] using aux_sym_5024 (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := aux_sym_5024 (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem zmod_dist_le_of_nnreal_lem_2 (S : aux_sym_10109 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, aux_sym_9833.AuxNs5949 n (A x)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ x, ∀ μ ∈ aux_decl_165 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → aux_sym_788) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, aux_sym_1797 → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, aux_sym_1797 → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (aux_sym_9505 W (G l)) (aux_sym_9505 W (G' l)) ≤ η₁ l)
    {T : aux_sym_1797 → Θ} {E : aux_sym_1797 → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, auxDef_10189 T (G' l))
    (aux_sym_8976 : ∀ l, auxDef_10189 (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, AuxNs2909 (aux_sym_352 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (h_step_17361 : ∀ l, ∃ y₀ : W.M.F, (B l).aux_sym_7508 y₀ ∧
      dist (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (h_step_21099 : ∀ l, ∃ z₀ : W.M.F, (B l).aux_sym_10349 W z₀ ∧
      dist (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (nnrealListDef W B ϱ (aux_sym_9833.Cone.aux_decl_413 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)))
      (aux_sym_9833.Cone.aux_decl_413 S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  have h_step_13266 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (aux_sym_314 W (B l) ϱ a) (aux_sym_314 W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold aux_sym_314
    have h1 := dist_lem_19 (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).aux_sym_191 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).aux_sym_191 W)
    have h2 := dist_lem_19 a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set Z : ℕ → W.M.F := fun k => aux_sym_9833.Cone.aux_decl_413 S n A fun ω x =>
    if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x with aux_sym_5944
  have key := ZmodPrimeNs8.dist_sum_le_lem_13 (r + 1) (fun l => aux_sym_314 W (B l) ϱ) h_step_13266 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l)
    (fun l => ZmodPrimeNs10.dist_le_of_zmod_nnreal_lem_6 S hA h_step_2350 B G hG G' η₁ η₂ h₁ hT aux_sym_8976 hU u φ hφ h_step_17361 h_step_21099 l)
    (Z (r + 1))
  have h_step_28710 : Z (r + 1) = aux_sym_9833.Cone.aux_decl_413 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    simp only [aux_sym_5944]
    congr 1
    funext ω x
    rw [if_pos x.1.isLt]
  have h_step_1054 : Z 0 = aux_sym_9833.Cone.aux_decl_413 S n A E := by
    simp only [aux_sym_5944, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, h_step_28710, h_step_1054] at key
  exact key

end aux_sym_10207.AuxNs214
