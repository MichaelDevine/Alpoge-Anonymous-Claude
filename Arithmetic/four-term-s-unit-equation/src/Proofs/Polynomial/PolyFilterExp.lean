module

public import Proofs.Polynomial.PolyFilterLog2
import Proofs.Topology.TendstoNhdsFilterLe4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section auxDef_11793
variable (F : AuxStruct18 P) (y : V → P)

theorem log_card_of_finset_lem_4 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (aux_sym_2072 (aux_sym_6806 T (finset_aux (A := M) S)) y) =
      F.val (aux_sym_2072 T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (ne_zero_of_finset_lem_31 S), F.log_card_eq_of_finset_lem_3]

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

theorem aux_le_lem_2868 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : aux_decl_365 c T n τ ≠ 0) :
    φ.val (aux_decl_365 c T n τ) + sumDef_80 β τ ≤ n * φ.auxDef_2674 T fun v a => β v (c v a) :=
  φ.le_of_sum_lem_5 ((AuxNs5760.aux_sym_169 _ _).aux_decl_365 c β) h

theorem aux_eq_lem_5975 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.auxDef_2674 T 0 = φ.val T := by
  refine le_antisymm (φ.aux_le_lem_2066 h0 fun n τ h => by simpa [sumDef_80] using φ.aux_le_lem_10238 h) ?_
  simpa using φ.le_of_sum_lem_20 (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [aux_sym_9569]) (by simp) (by simp) h0

theorem le_of_sum_lem_33 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt aux_sym_9956 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, aux_sym_9956 v (x v) + c) : φ.auxDef_2674 T wt ≤ φ.auxDef_2674 T aux_sym_9956 + c := by
  refine φ.aux_le_lem_2066 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : sumDef_80 wt τ ≤ sumDef_80 aux_sym_9956 τ + n * c := by
    rw [sum_eq_lem_371 wt (aux_eq_lem_15171 hz), sum_eq_lem_371 aux_sym_9956 (aux_eq_lem_15171 hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => aux_sym_9956 v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (aux_ne_zero_lem_833 hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.aux_le_lem_2868 (fun _ a => a) aux_sym_9956 T n τ hp]

private theorem le_of_sum_lem_27 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : AuxNs5760 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt := by
  refine φ.aux_le_lem_2066 h0 fun n τ hp => φ.le_of_sum_lem_5 (AuxNs5760.aux_decl_365 (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.aux_sym_9569 n

theorem le_of_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = aux_decl_727 (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_27 (.aux_lem_27286 A h hw) h0

theorem le_of_poly_sum_lem {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : AuxNs6087 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_27 ⟨A, e, h, hw⟩ h0

theorem aux_le_lem_5154 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_27 ((AuxNs5760.aux_sym_169 _ _).aux_sym_254 f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem aux_le_lem_1848 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.auxDef_2674 (aux_sym_6806 S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.auxDef_2674 S ws + φ.auxDef_2674 T wt := by
  refine φ.aux_le_lem_2066 (aux_ne_zero_lem_132 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := aux_eq_lem_15171 hz
  set τ : ∀ v, X v → ℕ := fun v => aux_sym_4293 Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => aux_sym_4293 Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, aux_sym_4293 (fun a => a) (x v) = σ v) :
      aux_decl_365 (fun _ a => a) (aux_sym_6806 S T) n σ x =
        aux_decl_365 (fun _ a => a) S n τ (fun v i => (x v i).1) * aux_decl_365 (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [aux_eq_lem_1556 _ _ hx, aux_eq_lem_1556, aux_eq_lem_1556]
    · exact prod_mul_distrib
    · exact fun v => aux_eq_lem_12646 Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => aux_eq_lem_12646 Prod.fst ((hx v).trans (hσ v).symm)
  have aux_sym_8036 := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : aux_decl_365 (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, aux_sym_8036.1⟩
  have h2 : aux_decl_365 (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, aux_sym_8036.2⟩
  have hres : AuxNs2818 (aux_decl_365 (fun _ a => a) (aux_sym_6806 S T) n σ)
      (aux_sym_6806 (aux_decl_365 (fun _ a => a) S n τ) (aux_decl_365 (fun _ a => a) T n τ')) :=
    aux_lem_8329 (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => aux_sym_4293 (fun a => a) a = σ v) hsplit
      fun _ => aux_eq_zero_lem_478 _ _
  have aux_sym_6589 := (φ.mono hres hp).trans (φ.aux_sym_2826 h1 h2)
  have hw : sumDef_80 (fun v a => ws v a.1 + wt v a.2) σ = sumDef_80 ws τ + sumDef_80 wt τ' := by
    rw [sum_eq_lem_371 _ hσ, sum_eq_lem_371 ws (aux_eq_lem_15171 aux_sym_8036.1), sum_eq_lem_371 wt (aux_eq_lem_15171 aux_sym_8036.2)]
    simp only [sum_add_distrib]
  linarith [φ.aux_le_lem_2868 (fun _ a => a) ws S n τ h1, φ.aux_le_lem_2868 (fun _ a => a) wt T n τ' h2]

theorem sum_eq_lem_345 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.auxDef_2674 (aux_sym_9569 n T) (fun v a => ∑ i, wt v (a i)) = n * φ.auxDef_2674 T wt := by
  refine le_antisymm (φ.aux_le_lem_2066 (aux_sym_9249 h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.le_of_sum_lem_5 (AuxNs5760.aux_decl_365 (fun _ a => a) _ ?_) hp
    exact (AuxNs5760.aux_sym_169 _ _).aux_sym_254 (fun v => aux_decl_191 (X v) m n) (fun _ _ => True) (fun z _ => (aux_eq_lem_7598 T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (sum_eq_lem_4 (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.aux_eq_lem_5975 (aux_sym_9249 h0 0)
      rw [φ.aux_eq_zero_lem_148] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.aux_le_lem_2066 h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.le_of_sum_lem_20 (fun _ a j i => a i j) (fun v a => ∀ i, aux_sym_4293 (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (aux_sym_9249 hp n)
    · exact (prod_congr rfl fun i _ => aux_eq_lem_1556 _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (aux_eq_zero_lem_478 _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * sumDef_80 wt τ = ∑ _i : Fin n, sumDef_80 wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => sum_eq_lem_371 wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem aux_le_lem_955 (ψ : AuxNs2581 V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, aux_decl_365 (fun _ a => a) T n τ ≠ 0 →
      φ.val (aux_decl_365 (fun _ a => a) T n τ) ≤ ψ.val (aux_decl_365 (fun _ a => a) T n τ)) :
    φ.auxDef_2674 T wt ≤ ψ.auxDef_2674 T wt :=
  φ.aux_le_lem_2066 h0 fun n τ hp => by linarith [h n τ hp, ψ.aux_le_lem_2868 (fun _ a => a) wt T n τ hp]

private theorem sum_le_lem_26 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.auxDef_2674 (aux_decl_529 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.auxDef_2674 (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (aux_decl_529 fun i => T (u i)) ≠ 0 := aux_ne_zero_lem_475 hu
    have h1 : (aux_decl_529 fun i => T (u i)) = aux_sym_9569 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [aux_decl_529, aux_sym_9569]
    have h2 := φ.aux_eq_lem_5975 h0
    rw [h1, φ.aux_eq_zero_lem_148] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.aux_le_lem_1848 (hu 0) (aux_ne_zero_lem_475 ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.aux_le_lem_5154 (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (aux_ne_zero_lem_475 hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem sum_ne_zero_lem_12 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      aux_decl_365 (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + sumDef_80 wt τ ≤ ∑ i, φ.auxDef_2674 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, aux_sym_4293 (fun a => a) (z v) = τ v then aux_decl_529 (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [aux_eq_lem_1556 _ _ hz, aux_sym_9569, aux_decl_529, Finset.sum_apply, Fintype.prod_sum]
    · simp [aux_eq_zero_lem_478 _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [aux_decl_529, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.sum_le_lem_26 T wt u hT)⟩
    rw [← one_mul (φ.auxDef_2674 _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.le_of_sum_lem_20 (fun _ a _ => a) (fun v a => aux_sym_4293 (fun a => a) a = τ v)
      (fun x hx => by simp [aux_sym_9569, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [sum_eq_lem_371 wt hx]) hu

theorem log_card_le_lem_67 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.auxDef_2674 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.auxDef_2674 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.aux_le_lem_2066 hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.sum_ne_zero_lem_12 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - sumDef_80 wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.auxDef_2674 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem exp_log_le_lem_78 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem exp_log_le_lem_2 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.auxDef_2674 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.auxDef_2674 (T m) wt / G)) := by
  classical
  refine AuxNs4525.aux_le_lem_2066 (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.sum_ne_zero_lem_12 T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.exp_log_le_lem_78 W (K := M → Fin (n + 1)) (fun u m => ⟨aux_sym_4293 (fun a => a) u m, aux_lt_lem_1087 ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.auxDef_2674 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.auxDef_2674 (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : aux_sym_4293 (fun a => a) u = aux_sym_4293 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum_eq_lem_473 (fun a => a) u fun m => φ.auxDef_2674 (T m) wt,
      sum_eq_lem_473 (fun a => a) u' fun m => φ.auxDef_2674 (T m) wt, hc]

theorem exp_sum_ne_zero_lem {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.auxDef_2674 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.auxDef_2674 (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.exp_log_le_lem_2 (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.auxDef_2674 (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem aux_lem_187 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, aux_decl_365 c T n τ ≠ 0 ∧ n * (φ.auxDef_2674 T fun v a => β v (c v a)) ≤ φ.val (aux_decl_365 c T n τ) + sumDef_80 β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), aux_decl_365 c T n (fun v l => τ v l) ≠ 0 := sum_eq_lem_507 c T n ▸ aux_sym_9249 h0 n
  obtain ⟨τ₀, -, h_step_13602⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => aux_decl_365 c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (aux_decl_365 c T n fun v l => τ v l) + sumDef_80 β fun v l => τ v l) ⟨τ₀, by simpa using h_step_13602⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.sum_eq_lem_345 h0, ← log_card_lem_4, ← sum_eq_lem_507 c T n]
  refine φ.log_card_le_lem_67 _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.aux_eq_lem_5975 hσ]
  exact φ.le_of_sum_lem_33 hσ fun z hz => by simp [sum_eq_lem_371 β (aux_eq_lem_15171 hz)]

end AuxNs2581
end aux_sym_4249.AuxNs65
