module

public import Proofs.Finset.LogFinsetCard14
public import Proofs.Polynomial.PolyFinsetCoeff

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem le_of_log_lem_67 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace AuxNs2581
variable (φ : AuxNs2581 V)

theorem aux_eq_zero_lem_148 (T : (∀ v, X v) → ℚ) : φ.val (aux_sym_9569 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : aux_sym_9569 0 U ≠ 0 := fun h => by
    simpa [aux_sym_9569] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (aux_sym_9569 0 U) ≤ φ.val (aux_sym_9569 0 W) :=
    φ.mono (aux_lem_8329 (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [aux_sym_9569]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem aux_le_lem_10238 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : aux_decl_365 c T n τ ≠ 0) : φ.val (aux_decl_365 c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (aux_lem_13580 c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [aux_eq_zero_lem_148]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact aux_ne_zero_lem_833 hz (by simp [aux_sym_9569])

def AuxNs4525 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, aux_decl_365 (fun _ a => a) T n τ ≠ 0 →
    φ.val (aux_decl_365 (fun _ a => a) T n τ) + sumDef_80 wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem AuxNs4525.aux_sym_8096 (h : φ.AuxNs4525 T wt s C)
    (hR : AuxNs5760 R (fun _ => w) (aux_sym_9569 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ sumDef_80 wt fun v a => τ v a then aux_decl_365 (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then aux_sym_9569 n T z else 0 := by
    rw [sum_eq_lem_533 (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, aux_sym_4293 (fun a => a) (z v) = fun a => (auxDef_153 (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, sum_eq_lem_371 (c := fun _ a => a) wt hz, ite_apply, aux_eq_lem_1556 _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, aux_eq_zero_lem_478 _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.aux_sym_23 (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.aux_sym_356 h0)
  · rw [log_card_lem_4] at h1
    have h2 := φ.aux_sym_10573 hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem AuxNs4525.le (h : φ.AuxNs4525 T wt s C)
    (hR : AuxNs5760 R (fun _ => w) (aux_sym_9569 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine le_of_log_lem_67 (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : AuxNs5760 (aux_sym_9569 m R) (fun _ => m * w) (aux_sym_9569 (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : AuxNs5760 (aux_sym_9569 m R) (fun _ => m * w) (aux_sym_9569 m (aux_sym_9569 n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.aux_sym_9569 m
    refine hp.rename (fun v => (aux_decl_191 (X v) m n).symm) (fun z => by rw [← aux_eq_lem_7598]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← sum_eq_lem_4]; simp).le
  have := h.aux_sym_8096 hm (aux_sym_9249 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem aux_ne_zero_lem_953 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ aux_decl_365 (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (aux_decl_365 (fun _ a => a) T n τ) + sumDef_80 wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, sum_eq_lem_371 wt (aux_eq_lem_15171 hz), mul_sum]
  refine add_le_add (φ.aux_le_lem_10238 h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem aux_lem_19539 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.AuxNs4525 T wt (φ.auxDef_2674 T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [sum_eq_lem_371 wt (aux_eq_lem_15171 hz)] using φ.aux_le_lem_10238 h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.aux_ne_zero_lem_953 T wt) ⟨n, τ, hn, h, rfl⟩)

theorem le_of_sum_lem_5 (hR : AuxNs5760 R (fun _ => w) (aux_sym_9569 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.auxDef_2674 T wt := (φ.aux_lem_19539 T wt).le hR h0

theorem le_of_sum_lem_20 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = aux_sym_9569 n T fun v => f v (x v)) (h_step_12408 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.auxDef_2674 T wt :=
  φ.le_of_sum_lem_5 ((AuxNs5760.aux_sym_169 _ _).aux_sym_254 f p hR h_step_12408 hw) h0

theorem aux_le_lem_2066 (h0 : T ≠ 0) (h : ∀ n τ, aux_decl_365 (fun _ a => a) T n τ ≠ 0 →
    φ.val (aux_decl_365 (fun _ a => a) T n τ) + sumDef_80 wt τ ≤ n * s) : φ.auxDef_2674 T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (aux_sym_9249 h0 1)
    refine ⟨_, 1, fun v => aux_sym_4293 (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← aux_eq_lem_1556 (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.aux_sym_4249.AuxNs65.AuxNs5760.aux_decl_365 {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {aux_sym_4892 : (∀ v, Y v) → ℝ} (h : AuxNs5760 (aux_sym_9569 n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U aux_sym_4892) :
    AuxNs5760 (aux_decl_365 c T n τ) (fun _ => sumDef_80 β τ) U aux_sym_4892 :=
  h.aux_sym_254 (fun _ a => a) (fun v a => aux_sym_4293 (c v) a = τ v) (fun _ => aux_eq_lem_1556 c T)
    (fun _ => aux_eq_zero_lem_478 c T) fun _ hx => (sum_eq_lem_371 β hx).le

theorem AuxNs4525.aux_le_lem_2066 {φ : AuxNs2581 V} (h : φ.AuxNs4525 T wt s C) (h0 : T ≠ 0) : φ.auxDef_2674 T wt ≤ s :=
  φ.aux_le_lem_2066 h0 fun _ _ hp => h.le ((AuxNs5760.aux_sym_169 _ _).aux_decl_365 (fun _ a => a) wt) hp

end AuxNs2581
end aux_sym_4249.AuxNs65
