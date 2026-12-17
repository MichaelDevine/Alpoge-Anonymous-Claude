module

public import Proofs.Finset.LogFinsetCard39
public import Proofs.Polynomial.PolyFinsetCoeff13

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem le_of_log_lem_67 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace AuxNs2581
variable (φ : AuxNs2581 V)

theorem aux_eq_zero_lem_148 (T : (∀ v, X v) → ℚ) : φ.val (aux_sym_9569 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : AuxNs2818 (aux_sym_9569 0 U) (aux_sym_9569 0 W) :=
    aux_lem_8329 (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [aux_sym_9569]) (by simp)
  have h0 : aux_sym_9569 0 (aux_sym_9569 0 T) ≠ 0 := fun h => by simpa [aux_sym_9569] using congrFun h fun _ i => i.elim0
  have h1 : aux_sym_9569 0 T ≠ 0 := fun h => by simpa [aux_sym_9569] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (aux_sym_9569 0 T)) h1) (this ▸ φ.mono (z (aux_sym_9569 0 T) T) h0)

theorem aux_le_lem_10238 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : aux_decl_365 c T n τ ≠ 0) : φ.val (aux_decl_365 c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (aux_lem_13580 c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aux_eq_zero_lem_148]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => aux_ne_zero_lem_833 hz ?_
  simp [hT, aux_sym_9569, hn.ne']

def AuxNs4525 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, aux_decl_365 (fun _ a => a) T n τ ≠ 0 →
    φ.val (aux_decl_365 (fun _ a => a) T n τ) + sumDef_80 wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem AuxNs4525.aux_sym_8096 (h : φ.AuxNs4525 T wt s C)
    (hR : AuxNs5760 R (fun _ => w) (aux_sym_9569 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ sumDef_80 wt fun v l => (τ v l : ℕ) then aux_decl_365 (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, aux_sym_4293 (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [aux_eq_zero_lem_478 _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then aux_sym_9569 n T z else 0 := by
    have ht : ∀ v, aux_sym_4293 (fun a => a) (z v) = fun l => (auxDef_153 (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [sum_eq_lem_533 _ hU, ← sum_eq_lem_371 wt ht]
    simp only [U]; split_ifs <;> simp [aux_eq_lem_1556 _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.aux_sym_23 (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.aux_sym_356 h0)
  rw [log_card_lem_4] at hb
  linarith [φ.aux_sym_10573 hA h0]

theorem AuxNs4525.le (h : φ.AuxNs4525 T wt s C)
    (hR : AuxNs5760 R (fun _ => w) (aux_sym_9569 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine le_of_log_lem_67 (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.aux_sym_9569 m).rename (fun v => (aux_decl_191 (X v) m n).symm) (U := aux_sym_9569 (m * n) T)
    (aux_sym_4892 := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← aux_eq_lem_7598]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (sum_eq_lem_4 (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.aux_sym_8096 hm (aux_sym_9249 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem aux_ne_zero_lem_953 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ aux_decl_365 (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (aux_decl_365 (fun _ a => a) T n τ) + sumDef_80 wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), sum_eq_lem_371 wt (aux_eq_lem_15171 hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.aux_le_lem_10238 hp]

theorem aux_lem_19539 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.AuxNs4525 T wt (φ.auxDef_2674 T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [sum_eq_lem_371 wt (aux_eq_lem_15171 hz)] using φ.aux_le_lem_10238 hp
  have : _ ≤ φ.auxDef_2674 T wt := le_csSup (φ.aux_ne_zero_lem_953 T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem le_of_sum_lem_5 (hR : AuxNs5760 R (fun _ => w) (aux_sym_9569 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.auxDef_2674 T wt :=
  (φ.aux_lem_19539 T wt).le hR h0

theorem le_of_sum_lem_20 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = aux_sym_9569 n T fun v => f v (x v))
    (h_step_12408 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_5 ((AuxNs5760.aux_sym_169 _ _).aux_sym_254 f p hR h_step_12408 hw) h0

theorem aux_le_lem_2066 (h0 : T ≠ 0) (h : ∀ n τ, aux_decl_365 (fun _ a => a) T n τ ≠ 0 →
    φ.val (aux_decl_365 (fun _ a => a) T n τ) + sumDef_80 wt τ ≤ n * s) : φ.auxDef_2674 T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => aux_sym_4293 (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [aux_eq_lem_1556 (τ := fun v => aux_sym_4293 (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, aux_sym_9569,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.aux_sym_4249.AuxNs65.AuxNs5760.aux_decl_365 {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {aux_sym_4892 : (∀ v, Y v) → ℝ}
    (h : AuxNs5760 (aux_sym_9569 n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U aux_sym_4892) :
    AuxNs5760 (aux_decl_365 c T n τ) (fun _ => sumDef_80 β τ) U aux_sym_4892 :=
  h.aux_sym_254 (fun _ a => a) (fun v a => aux_sym_4293 (c v) a = τ v) (fun _ hx => aux_eq_lem_1556 c T hx)
    (fun _ hx => aux_eq_zero_lem_478 c T hx) fun _ hx => (sum_eq_lem_371 β hx).le

theorem AuxNs4525.aux_le_lem_2066 {φ : AuxNs2581 V} (h : φ.AuxNs4525 T wt s C) (h0 : T ≠ 0) :
    φ.auxDef_2674 T wt ≤ s :=
  φ.aux_le_lem_2066 h0 fun n _ hp => h.le ((AuxNs5760.aux_sym_169 (aux_sym_9569 n T) _).aux_decl_365 (fun _ a => a) wt) hp

end AuxNs2581
end aux_sym_4249.AuxNs65
