module

public import Proofs.Polynomial.PolyFilterLog5
import Proofs.Topology.TendstoNhdsFilterLe21

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section auxDef_11793
variable (F : AuxStruct18 P) (y : V → P)

theorem log_card_of_finset_lem_4 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (aux_sym_2072 (aux_sym_6806 T (finset_aux (A := M) S)) y) =
      F.val (aux_sym_2072 T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (ne_zero_of_finset_lem_31 _), F.log_card_eq_of_finset_lem_3]

def auxDef_11793 : AuxNs2581 V where
  val T := F.val (aux_sym_2072 T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.aux_sym_342 _
  aux_sym_1786 _ := F.aux_lem_22657 (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.aux_sym_81 h0
  aux_sym_2826 hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.aux_lem_504 T y h h0
  aux_sym_10573 h _ := F.aux_sym_10573 h y
  unit := log_card_of_finset_lem_4 F y

@[simp] theorem aux_eq_lem_4486 (T : (∀ v, X v) → ℚ) : (auxDef_11793 F y).val T = F.val (aux_sym_2072 T y) := rfl
@[simp] theorem aux_eq_lem_11016 : (auxDef_11793 F y).G = F.g y := rfl
@[simp] theorem eq_of_finset_lem_135 (S : Finset V) : (auxDef_11793 F y).g S = F.g fun v : S => y v := rfl
end auxDef_11793

namespace AuxNs2581
variable (φ : AuxNs2581 V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem aux_le_lem_2868 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : aux_decl_365 c T n τ ≠ 0) :
    φ.val (aux_decl_365 c T n τ) + sumDef_80 β τ ≤ n * φ.auxDef_2674 T fun v a => β v (c v a) :=
  φ.le_of_sum_lem_5 (AuxNs5760.aux_decl_365 c β (AuxNs5760.aux_sym_169 _ _)) h

theorem aux_eq_lem_5975 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.auxDef_2674 T 0 = φ.val T := by
  refine le_antisymm (φ.aux_le_lem_2066 h0 fun n τ hp => by simpa [sumDef_80] using φ.aux_le_lem_10238 hp) ?_
  simpa using φ.le_of_sum_lem_20 (n := 1) (w := 0) (wt := 0) (fun v a _ => a) (fun _ _ => True)
    (fun x _ => by simp [aux_sym_9569]) (fun x h => absurd (fun _ => trivial) h) (fun _ _ => by simp) h0

theorem le_of_sum_lem_33 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt aux_sym_9956 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, aux_sym_9956 v (x v) + c) : φ.auxDef_2674 T wt ≤ φ.auxDef_2674 T aux_sym_9956 + c :=
        by
  refine φ.aux_le_lem_2066 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have ht := aux_eq_lem_15171 hz
  have hT : ∀ i, T (fun v => z v i) ≠ 0 := fun i =>
    prod_ne_zero_iff.1 (aux_ne_zero_lem_833 hz) i (mem_univ _)
  have e1 : sumDef_80 wt τ = ∑ v, ∑ i, wt v (z v i) := sum_eq_lem_371 wt ht
  have e2 : sumDef_80 aux_sym_9956 τ = ∑ v, ∑ i, aux_sym_9956 v (z v i) := sum_eq_lem_371 aux_sym_9956 ht
  have := φ.aux_le_lem_2868 (fun _ a => a) aux_sym_9956 T n τ hp
  have key : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ i, aux_sym_9956 v (z v i) + n * c :=
    calc _ = ∑ i, ∑ v, wt v (z v i) := sum_comm
      _ ≤ ∑ i : Fin n, (∑ v, aux_sym_9956 v (z v i) + c) := sum_le_sum fun i _ => h _ (hT i)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp
  rw [mul_add]; linarith

private theorem le_of_sum_lem_27 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : AuxNs5760 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.auxDef_2674 S ws ≤
        φ.auxDef_2674 T wt := by
  refine φ.aux_le_lem_2066 h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.aux_sym_9569 n
  have h' : AuxNs5760 (aux_sym_9569 n S) (fun z => ∑ v, ∑ i, ws v (z v i)) (aux_sym_9569 n T) fun z => ∑ v, ∑ i, wt v (z v i)
      :=
    ⟨A, e, hl, fun x z hz hA => (sum_comm.trans_le (hw x z hz hA)).trans_eq sum_comm⟩
  exact φ.le_of_sum_lem_5 (AuxNs5760.aux_decl_365 (fun _ a => a) ws h') hp

theorem le_of_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = aux_decl_727 (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_27 (AuxNs5760.aux_lem_27286 A h hw) h0

theorem le_of_poly_sum_lem {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : AuxNs6087 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_27 ⟨A, e, h, hw⟩ h0

theorem aux_le_lem_5154 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_27 ((AuxNs5760.aux_sym_169 T _).aux_sym_254 f (fun _ _ => True) (fun x _ => h x) (fun _ hx => absurd
      (fun _ => trivial) hx)
    fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

theorem aux_le_lem_1848 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.auxDef_2674 (aux_sym_6806 S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.auxDef_2674 S ws + φ.auxDef_2674 T
        wt := by
  refine φ.aux_le_lem_2066 (aux_ne_zero_lem_132 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := aux_eq_lem_15171 hz
  set τ := fun v => aux_sym_4293 Prod.fst (z v)
  set τ' := fun v => aux_sym_4293 Prod.snd (z v)
  have heq : ∀ x : ∀ v, Fin n → X v × Y v, (∀ v, aux_sym_4293 (fun a => a) (x v) = σ v) →
      aux_decl_365 (fun _ a => a) (aux_sym_6806 S T) n σ x =
        aux_decl_365 (fun _ a => a) S n τ (fun v i => (x v i).1) * aux_decl_365 (fun _ a => a) T n τ' (fun v i => (x
            v i).2) := by
    intro x hx
    have h1 : ∀ v, aux_sym_4293 (fun a => a) (fun i => (x v i).1) = τ v := fun v =>
      aux_eq_lem_12646 Prod.fst ((hx v).trans (hσ v).symm)
    have h2 : ∀ v, aux_sym_4293 (fun a => a) (fun i => (x v i).2) = τ' v := fun v =>
      aux_eq_lem_12646 Prod.snd ((hx v).trans (hσ v).symm)
    rw [aux_eq_lem_1556 _ _ hx, aux_eq_lem_1556 _ _ h1, aux_eq_lem_1556 _ _ h2]
    simp only [aux_sym_9569, aux_sym_6806, prod_mul_distrib]
  have hR : AuxNs2818 (aux_decl_365 (fun _ a => a) (aux_sym_6806 S T) n σ)
      (aux_sym_6806 (aux_decl_365 (fun _ a => a) S n τ) (aux_decl_365 (fun _ a => a) T n τ')) :=
    aux_lem_8329 (fun v a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => aux_sym_4293 (fun a => a) a =
        σ v)
      heq fun x hx => aux_eq_zero_lem_478 _ _ hx
  have hS' : aux_decl_365 (fun _ a => a) S n τ ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have hT' : aux_decl_365 (fun _ a => a) T n τ' ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have t1 : sumDef_80 ws τ = ∑ v, ∑ i, ws v (z v i).1 := sum_eq_lem_371 (c := fun _ a => a) (z := fun v i =>
      (z v i).1) ws
    fun v => rfl
  have t2 : sumDef_80 wt τ' = ∑ v, ∑ i, wt v (z v i).2 := sum_eq_lem_371 (c := fun _ a => a) (z := fun v i
      => (z v i).2) wt
    fun v => rfl
  have aux_sym_8248 : sumDef_80 (fun v a => ws v a.1 + wt v a.2) σ = sumDef_80 ws τ + sumDef_80 wt τ' := by
    rw [sum_eq_lem_371 _ hσ, t1, t2]; simp [sum_add_distrib]
  rw [aux_sym_8248, mul_add]
  linarith [φ.mono hR hp, φ.aux_sym_2826 hS' hT', φ.aux_le_lem_2868 (fun _ a => a) ws S n τ hS',
    φ.aux_le_lem_2868 (fun _ a => a) wt T n τ' hT']

private theorem sum_le_lem_26 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.auxDef_2674 (aux_decl_529 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.auxDef_2674 (T (u i)) wt := by
  induction n with
  | zero =>
    have e1 : (aux_decl_529 fun i : Fin 0 => T (u i)) = aux_sym_9569 0 (0 : (∀ v, X v) → ℚ) := by funext z; simp
        [aux_decl_529, aux_sym_9569]
    have e2 : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [e2, φ.aux_eq_lem_5975 (aux_ne_zero_lem_475 hu), e1, φ.aux_eq_zero_lem_148]; simp
  | succ n ih =>
    have h1 : φ.auxDef_2674 (aux_decl_529 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
        φ.auxDef_2674 (aux_sym_6806 (T (u 0)) (aux_decl_529 fun i : Fin n => T (u i.succ))) (fun v a => wt v a.1 + ∑ i, wt v
            (a.2 i)) :=
      φ.aux_le_lem_5154 (fun v a => (a 0, fun i => a i.succ)) (fun x => by simp only [aux_decl_529, aux_sym_6806,
          Fin.prod_univ_succ])
        (aux_ne_zero_lem_475 hu) fun v a => (Fin.sum_univ_succ _).le
    have h2 := φ.aux_le_lem_1848 (hu 0) (aux_ne_zero_lem_475 fun i : Fin n => hu i.succ) wt fun v a => ∑ i, wt v
        (a i)
    have h3 := ih (fun i : Fin n => u i.succ) fun i : Fin n => hu i.succ
    rw [Fin.sum_univ_succ]; linarith

theorem sum_eq_lem_345 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.auxDef_2674 (aux_sym_9569 n T) (fun v a => ∑ i, wt v (a i)) = n * φ.auxDef_2674 T wt := by
  refine le_antisymm ?_ ?_
  · rw [aux_eq_lem_10077]; exact (φ.sum_le_lem_26 (fun _ : Unit => T) wt (fun _ => ()) fun _ =>
      h0).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [this, φ.aux_eq_lem_5975 (aux_sym_9249 h0 0), φ.aux_eq_zero_lem_148]; simp
  rw [← le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine φ.aux_le_lem_2066 h0 fun m τ hp => ?_
  have := φ.le_of_sum_lem_20 (n := m) (T := aux_sym_9569 n T) (wt := fun v a => ∑ i, wt v (a i)) (w := n *
      sumDef_80 wt τ)
    (R := aux_sym_9569 n (aux_decl_365 (fun _ a => a) T m τ)) (fun v a j i => a i j) (fun v a => ∀ i, aux_sym_4293 (fun x => x)
        (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (aux_sym_9249 hp n)
  · rw [φ.pow n hp] at this
    rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hn)]; linarith
  · simp only [aux_sym_9569, aux_eq_lem_1556 _ _ (fun v => hx v _)]; exact prod_comm
  · push Not at hx; obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (aux_eq_zero_lem_478 _ _ fun h => hi (h v))
  · have e : ∀ i, sumDef_80 wt τ = ∑ v, ∑ j, wt v (x v i j) := fun i =>
      sum_eq_lem_371 (c := fun _ a => a) (z := fun v => x v i) wt fun v => hx v i
    refine le_of_eq ?_
    calc (n : ℝ) * sumDef_80 wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem aux_le_lem_955 (ψ : AuxNs2581 V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, aux_decl_365 (fun _ a => a) T n τ ≠ 0 →
      φ.val (aux_decl_365 (fun _ a => a) T n τ) ≤ ψ.val (aux_decl_365 (fun _ a => a) T n τ)) :
    φ.auxDef_2674 T wt ≤ ψ.auxDef_2674 T wt :=
  φ.aux_le_lem_2066 h0 fun n τ hp => by linarith [h n τ hp, ψ.aux_le_lem_2868 (fun _ a => a) wt T n τ hp]

private theorem sum_ne_zero_lem_12 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      aux_decl_365 (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + sumDef_80 wt τ ≤ ∑ i, φ.auxDef_2674 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, aux_sym_4293 (fun a => a) (z v) = τ v then aux_decl_529 (fun i => T (u i)) z else 0, ?_,
      fun u hu => ?_⟩
  · funext z
    by_cases hz : ∀ v, aux_sym_4293 (fun a => a) (z v) = τ v
    · simp [aux_eq_lem_1556 _ _ hz, Finset.sum_apply, hz, aux_sym_9569, aux_decl_529, Fintype.prod_sum]
    · simp only [aux_eq_zero_lem_478 _ _ hz, Finset.sum_apply, hz, ↓reduceIte, sum_const_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hz' : ∀ v, aux_sym_4293 (fun a => a) (z v) = τ v := by by_contra h; exact hz (by simp only [h,
      ↓reduceIte, Pi.zero_apply])
  have hT : ∀ i, T (u i) ≠ 0 := fun i h => hz (by
    simp only [hz', implies_true, ↓reduceIte, aux_decl_529]; exact prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.sum_le_lem_26 T wt u hT)⟩
  simpa using φ.le_of_sum_lem_20 (n := 1) (T := aux_decl_529 fun i => T (u i)) (wt := fun v a => ∑ i, wt v
      (a i))
    (fun v a _ => a) (fun v a => aux_sym_4293 (fun a => a) a = τ v) (fun x hx => by simp [aux_sym_9569, hx])
    (fun x hx => by simp only [hx, ↓reduceIte]) (fun x hx => by rw [sum_eq_lem_371 wt hx]; simp) hu

theorem log_card_le_lem_67 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.auxDef_2674 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.auxDef_2674 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.aux_le_lem_2066 hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.sum_ne_zero_lem_12 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - sumDef_80 wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have : ∑ i, φ.auxDef_2674 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ (hT i)
    simp at this; linarith) hp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  nlinarith

private theorem exp_log_le_lem_78 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U
    → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K)
        := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u /
      G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨⟨u₀, h_step_22970⟩, -, h_step_30850⟩ := exists_ne_zero_of_sum_ne_zero hk
  have aux_sym_7472 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w) (fun u hu => by
    have := h u hu; rw [hs u u₀ (u.2.trans h_step_22970.symm)] at this; linarith) hk
  have hc : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := Nat.one_le_cast.2 (Fintype.card_pos_iff.2
      ⟨⟨u₀, h_step_22970⟩⟩)
  have e1 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) :=
    calc _ = ∑ u ∈ univ.filter (cl · = k), Real.exp (s u / G) := by
          rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun u hu => by rw [hs u u₀ ((mem_filter.1 hu).2.trans h_step_22970.symm)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have e2 := Real.log_le_log (by positivity) e1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at e2
  have aux_sym_7858 := mul_le_mul_of_nonneg_left e2 h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at aux_sym_7858
  have aux_sym_755 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hc)
  linarith

private theorem exp_log_le_lem_2 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ)
    {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.auxDef_2674 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.auxDef_2674 (T m) wt / G)) := by
  classical
  refine AuxNs4525.aux_le_lem_2066 (C := G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hb⟩ := φ.sum_ne_zero_lem_12 T wt n τ
  rw [hW] at hp ⊢
  have := φ.exp_log_le_lem_78 W (fun u m => (⟨aux_sym_4293 (fun a => a) u m, aux_lt_lem_1087 _ _ _⟩ : Fin (n + 1))) hG h0
    (s := fun u => ∑ i, φ.auxDef_2674 (T (u i)) wt) (w := sumDef_80 wt τ) (fun u u' he => ?_) (fun u hu => (hb
        u hu).2) hp
  · have e : ∑ u : Fin n → M, Real.exp ((∑ i, φ.auxDef_2674 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.auxDef_2674 (T m) wt / G)) ^ n := by
      rw [Fintype.sum_pow]; simp [sum_div, Real.exp_sum]
    rw [e, Real.log_pow, Fintype.card_fun, Fintype.card_fin] at this
    push_cast at this
    rw [Real.log_pow] at this
    have := mul_le_mul_of_nonneg_right hG
      (mul_nonneg (Nat.cast_nonneg (Fintype.card M)) (Real.log_nonneg (le_add_of_nonneg_left
          n.cast_nonneg)))
    linarith
  · have hc : aux_sym_4293 (fun a => a) u = aux_sym_4293 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun
      he m)
    exact (sum_eq_lem_473 (fun a => a) u fun m => φ.auxDef_2674 (T m) wt).trans
      (by rw [hc]; exact (sum_eq_lem_473 (fun a => a) u' fun m => φ.auxDef_2674 (T m) wt).symm)

theorem exp_sum_ne_zero_lem {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.auxDef_2674 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.auxDef_2674 (T m) wt / G) := by
  classical
  have e : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m :=
    (sum_filter_ne_zero _).symm.trans (sum_subtype _ (p := fun m => T m ≠ 0) (fun _ => by simp) _)
  have := φ.exp_log_le_lem_2 (fun m : {m // T m ≠ 0} => T m) wt hG h0 (e ▸ hs)
  rw [← e] at this
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hpos : 0 < ∑ m : {m // T m ≠ 0}, Real.exp (φ.auxDef_2674 (T m) wt / G) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩
  calc _ ≤ ∑ m : {m // T m ≠ 0}, Real.exp (φ.auxDef_2674 (T m) wt / G) := by
        rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀' h0]; exact this
    _ = _ := by convert (sum_subtype (univ.filter fun m => T m ≠ 0) (p := fun m => T m ≠ 0) (fun _
        => by simp) _).symm; rfl

theorem aux_lem_187 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, aux_decl_365 c T n τ ≠ 0 ∧ n * (φ.auxDef_2674 T fun v a => β v (c v a)) ≤ φ.val (aux_decl_365 c T n τ) + sumDef_80 β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), aux_decl_365 c T n (fun v l => τ v l) ≠ 0 := by
    rw [sum_eq_lem_507]; exact aux_sym_9249 h0 n
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) =>
    aux_decl_365 c T n (fun v l => τ v l) ≠ 0) (fun τ => φ.val (aux_decl_365 c T n (fun v l => τ v l)) + sumDef_80 β
        (fun v l => τ v l))
    (by obtain ⟨τ, -, h⟩ := exists_ne_zero_of_sum_ne_zero hs; exact ⟨τ, by simpa⟩)
  refine ⟨fun v l => τ v l, (mem_filter.1 hτ).2, ?_⟩
  have hB := φ.log_card_le_lem_67 (s := φ.val (aux_decl_365 c T n fun v l => τ v l) + sumDef_80 β fun v l => τ v l) _
    (fun v a => ∑ i, β v (c v (a i))) (fun τ' hτ' => ?_) hs
  · rw [sum_eq_lem_507, log_card_lem_4, φ.sum_eq_lem_345 h0 (fun v a => β v (c v a))] at hB
    linarith
  refine (φ.le_of_sum_lem_33 hτ' (aux_sym_9956 := 0) (c := sumDef_80 β fun v l => τ' v l) fun x hx => ?_).trans
      ?_
  · simp [sum_eq_lem_371 β (aux_eq_lem_15171 hx)]
  · rw [φ.aux_eq_lem_5975 hτ']; exact hmax τ' (mem_filter.2 ⟨mem_univ _, hτ'⟩)

end AuxNs2581
end aux_sym_4249.AuxNs65
