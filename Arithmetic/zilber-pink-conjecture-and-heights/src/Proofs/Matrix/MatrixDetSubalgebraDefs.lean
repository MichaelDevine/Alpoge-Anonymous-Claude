import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open Metric Matrix Filter Topology

structure AuxStruct23 (N : ℕ) where
  𝓗 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)
  U : Set (Fin N → ℂ)
  Z : Set (Fin N → ℂ)
  h : (Fin N → ℂ) → ℂ
  X : (Fin N → ℂ) → ℝ
  b : ℕ
  op : IsOpen U
  aux_sym_5420 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F U
  aux_sym_8177 : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
  hh : h ∈ 𝓗 ∧ ∀ v ∈ U, h v ≠ 0
  aux_sym_6691 : 2 ≤ b
  aux_sym_3452 : ∀ p ∈ Z, (b : ℝ) ≤ X p ∧ closedBall p (3 / X p) ⊆ U
variable {N : ℕ} (s : AuxStruct23 N)
def aux_sym_995 (m e : ℕ) (F : (Fin N → ℂ) → ℂ) : Prop := m ≤ 3 ∧ (∃ H ∈ s.𝓗, ∀ v ∈ s.U, F v * s.h v ^ 2 ^ e = H v) ∧
  ∀ p ∈ s.Z, ∀ v ∈ closedBall p (m / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e
def aux_sym_3590 (m e : ℕ) {ι κ : Type} (A : (Fin N → ℂ) → Matrix ι κ ℂ) : Prop := ∀ i j, aux_sym_995 s m e (A · i j)
variable {s} {m m' e e' : ℕ} {F F' : (Fin N → ℂ) → ℂ} {p : Fin N → ℂ} {ι κ μ : Type}
theorem aux_sym_5471 (h : p ∈ s.Z) : 2 ≤ s.X p := le_trans (by exact_mod_cast s.aux_sym_6691) (s.aux_sym_3452 p h).1
theorem aux_sym_60 (h : p ∈ s.Z) (l : m ≤ m') : closedBall p (m / s.X p) ⊆ closedBall p (m' / s.X p) :=
  closedBall_subset_closedBall (div_le_div_of_nonneg_right (Nat.cast_le.2 l) (by linarith [aux_sym_5471 h]))
theorem dist_subset_lem_3 (h : p ∈ s.Z) (l : m ≤ 3) : closedBall p (m / s.X p) ⊆ s.U := (aux_sym_60 h l).trans (s.aux_sym_3452 p h).2
theorem aux_sym_2354 (h : p ∈ s.Z) (l : e ≤ e') : s.X p ^ 2 ^ e ≤ s.X p ^ 2 ^ e' :=
  pow_le_pow_right₀ (by linarith [aux_sym_5471 h]) (Nat.pow_le_pow_right two_pos l)
namespace aux_sym_995
theorem aux_sym_5420 (a : aux_sym_995 s m e F) : AnalyticOnNhd ℂ F s.U := fun v aux_sym_6589 => by
  obtain ⟨H, h, k⟩ := a.2.1
  refine ((s.aux_sym_5420 H h v aux_sym_6589).fun_div ((s.aux_sym_5420 _ s.hh.1 v aux_sym_6589).fun_pow (2 ^ e)) (pow_ne_zero _ (s.hh.2 v aux_sym_6589))).congr ?_
  filter_upwards [s.op.mem_nhds aux_sym_6589] with w hw
  rw [← k w hw, mul_div_cancel_right₀ _ (pow_ne_zero _ (s.hh.2 w hw))]
theorem mono (a : aux_sym_995 s m e F) (l : m' ≤ m) (l' : e ≤ e') : aux_sym_995 s m' e' F := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right two_pos l')
  exact ⟨l.trans a1, ⟨H * s.h ^ d, mul_mem h (pow_mem s.hh.1 _), fun v aux_sym_6589 => by
    rw [hd, pow_add, ← mul_assoc, k v aux_sym_6589]; rfl⟩, fun p z v aux_sym_6589 => (a3 p z v (aux_sym_60 z l aux_sym_6589)).trans (aux_sym_2354 z l')⟩
theorem congr (a : aux_sym_995 s m e F) (h : ∀ v ∈ s.U, F' v = F v) : aux_sym_995 s m e F' :=
  ⟨a.1, let ⟨H, k, l⟩ := a.2.1; ⟨H, k, fun v aux_sym_6589 => h v aux_sym_6589 ▸ l v aux_sym_6589⟩, fun p z v aux_sym_6589 => h v (dist_subset_lem_3 z a.1 aux_sym_6589) ▸ a.2.2 p z v aux_sym_6589⟩
theorem aux_decl_157 (h : F ∈ s.𝓗) (k : ∀ p ∈ s.Z, ∀ v ∈ closedBall p (3 / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e) : aux_sym_995 s 3 e F :=
  ⟨le_rfl, ⟨F * s.h ^ 2 ^ e, mul_mem h (pow_mem s.hh.1 _), fun _ _ => rfl⟩, k⟩
theorem const {a : ℂ} (l : m ≤ 3) (h : ‖a‖ ≤ s.b ^ 2 ^ e) : aux_sym_995 s m e fun _ => a :=
  (aux_decl_157 (s.𝓗.algebraMap_mem a) fun p z _ _ => h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.aux_sym_3452 p z).1 _)).mono l le_rfl
theorem aux_lem_2609 (a : aux_sym_995 s m e F) (a' : aux_sym_995 s m e F') : aux_sym_995 s m (e + 1) fun v => F v * F' v := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨-, ⟨H', h', k'⟩, h_step_34020⟩ := a'
  refine ⟨a1, ⟨H * H', mul_mem h h', fun v aux_sym_6589 => by rw [Pi.mul_apply, ← k v aux_sym_6589, ← k' v aux_sym_6589]; ring⟩, fun p z v aux_sym_6589 => ?_⟩
  rw [norm_mul, pow_succ, pow_mul, sq]
  exact mul_le_mul (a3 p z v aux_sym_6589) (h_step_34020 p z v aux_sym_6589) (norm_nonneg _) ((norm_nonneg _).trans (a3 p z v aux_sym_6589))
theorem mul (a : aux_sym_995 s m e F) (a' : aux_sym_995 s m e' F') : aux_sym_995 s m (e + e' + 1) fun v => F v * F' v :=
  (a.mono le_rfl (Nat.le_add_right _ _)).aux_lem_2609 (a'.mono le_rfl (Nat.le_add_left _ _))
theorem aux_sym_39 {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (c : t.card ≤ s.b ^ 2 ^ e) (a : ∀ i, aux_sym_995 s m e (F i)) :
    aux_sym_995 s m (e + 1) fun v => ∑ i ∈ t, F i v := by
  choose H h k using fun i => ((a i).mono le_rfl e.le_succ).2.1
  refine ⟨l, ⟨∑ i ∈ t, H i, sum_mem fun i _ => h i, fun v aux_sym_6589 => by
    rw [Finset.sum_mul, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => k i v aux_sym_6589⟩, fun p z v aux_sym_6589 => ?_⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (a i).2.2 p z v aux_sym_6589)).trans ?_
  rw [nsmul_eq_mul, pow_succ, pow_mul, sq]
  refine mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast c) (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.aux_sym_3452 p z).1 _)) ?_
  have := aux_sym_5471 z; positivity
theorem aux_sym_386 (e : ℕ) : s.b ≤ s.b ^ 2 ^ e := Nat.le_self_pow (by positivity) _
theorem add (a : aux_sym_995 s m e F) (a' : aux_sym_995 s m e' F') : aux_sym_995 s m (e + e' + 1) fun v => F v + F' v :=
  (aux_sym_39 (F := ![F, F']) Finset.univ a.1 (s.aux_sym_6691.trans (aux_sym_386 _)) (Fin.forall_fin_two.2
    ⟨a.mono le_rfl (Nat.le_add_right _ _), a'.mono le_rfl (Nat.le_add_left _ _)⟩)).congr fun v _ => by simp
theorem aux_sym_10448 (a : aux_sym_995 s m e F) {c : ℂ} (h : ‖c‖ ≤ 2) : aux_sym_995 s m (e + 1) fun v => c * F v :=
  (const a.1 (h.trans (by exact_mod_cast s.aux_sym_6691.trans (aux_sym_386 e)))).aux_lem_2609 a
theorem aux_decl_100 {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (a : ∀ i, aux_sym_995 s m e (F i)) :
    aux_sym_995 s m (e + t.card) fun v => ∏ i ∈ t, F i v := by
  classical
  induction t using Finset.induction_on with
  | empty => exact const (a := 1) l (by rw [norm_one]; exact_mod_cast one_le_two.trans (s.aux_sym_6691.trans (aux_sym_386 _)))
  | insert i t n ih =>
    rw [Finset.card_insert_of_notMem n]
    exact (((a i).mono le_rfl (Nat.le_add_right _ _)).aux_lem_2609 ih).congr fun v _ => Finset.prod_insert n
theorem aux_sym_1508 (a : aux_sym_995 s (m + 1) e F) (j : Fin N) : aux_sym_995 s m (e + 1) fun v => fderiv ℂ F v (Pi.single j 1) := by
  have aux_sym_5420 := a.aux_sym_5420
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ e = q + 1 := ⟨2 ^ e - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  refine ⟨by omega, ⟨_, sub_mem (mul_mem (s.aux_sym_8177 H h (Pi.single j 1)) (pow_mem s.hh.1 (q + 1))) (mul_mem (mul_mem (mul_mem
    (natCast_mem s.𝓗 (q + 1)) h) (pow_mem s.hh.1 q)) (s.aux_sym_8177 _ s.hh.1 (Pi.single j 1))), fun v aux_sym_6589 => ?_⟩, fun p z v aux_sym_6589 => ?_⟩
  · have e1 : H =ᶠ[𝓝 v] fun w => F w * s.h w ^ (q + 1) := by
      filter_upwards [s.op.mem_nhds aux_sym_6589] with w hw
      rw [← k w hw, hq]
    have d := ((aux_sym_5420 v aux_sym_6589).differentiableAt.hasFDerivAt.fun_mul
      ((s.aux_sym_5420 _ s.hh.1 v aux_sym_6589).differentiableAt.hasFDerivAt.pow (q + 1))).fderiv
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
    rw [e1.fderiv_eq, d, ← k v aux_sym_6589, pow_succ 2, hq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  · have x := aux_sym_5471 z
    have n : ∀ u : ℂ, ‖u‖ ≤ 1 / s.X p → v + u • Pi.single j 1 ∈ closedBall p ((m + 1 : ℕ) / s.X p) := fun u hu => by
      rw [mem_closedBall, Nat.cast_succ, add_div, add_comm _ (1 / _)]
      refine (dist_triangle _ v _).trans (add_le_add ?_ aux_sym_6589)
      rwa [dist_self_add_left, norm_smul, Pi.norm_single, norm_one, mul_one]
    have l : ∀ u : ℂ, HasDerivAt (fun u : ℂ => v + u • (Pi.single j 1 : Fin N → ℂ)) (Pi.single j 1) u := fun u => by
      simpa using ((hasDerivAt_id u).smul_const (Pi.single j 1 : Fin N → ℂ)).const_add v
    have d := fun u hu => (aux_sym_5420 _ (dist_subset_lem_3 z a1 (n u hu))).differentiableAt.hasFDerivAt.comp_hasDerivAt u (l u)
    have r : 0 < 1 / s.X p := by positivity
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) r (DifferentiableOn.diffContOnCl fun u hu =>
      (d u (by simpa using closure_ball_subset_closedBall hu)).differentiableAt.differentiableWithinAt)
      fun u hu => a3 p z _ (n u (mem_sphere_zero_iff_norm.1 hu).le)
    rw [(d 0 (by simpa using r.le)).deriv, zero_smul, add_zero, div_div_eq_mul_div, div_one, ← pow_succ] at this
    exact this.trans (pow_le_pow_right₀ (by linarith) (by rw [pow_succ]; omega))
theorem low (a : aux_sym_995 s 1 e F) (z : p ∈ s.Z) (h : 1 ≤ s.X p ^ 2 ^ e * ‖F p‖) {v : Fin N → ℂ}
    (aux_sym_6589 : v ∈ closedBall p (3 / s.X p ^ 2 ^ (e + 3))) : 1 ≤ s.X p ^ 2 ^ (e + 3) * ‖F v‖ := by
  have x := aux_sym_5471 z
  obtain ⟨Y, hY⟩ : ∃ Y, Y = s.X p ^ 2 ^ e := ⟨_, rfl⟩
  have y : s.X p ≤ Y := hY ▸ le_self_pow₀ (by linarith) (by positivity)
  have h_step_15348 : s.X p ^ 2 ^ (e + 3) = Y ^ 8 := by rw [hY, ← pow_mul, pow_add]; rfl
  have b : ball p (1 / s.X p) ⊆ closedBall p ((1 : ℕ) / s.X p) := by rw [Nat.cast_one]; exact ball_subset_closedBall
  have h_step_20990 : (32 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le (x.trans y) 5)
  have aux_sym_3129 : 0 < Y := by linarith
  have aux_sym_2778 : 1 ≤ Y ^ 2 := one_le_pow₀ (by linarith)
  rw [h_step_15348] at aux_sym_6589 ⊢
  rw [← hY] at h
  have d : dist v p * (Y ^ 3 * 10) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (mem_closedBall.1 aux_sym_6589)
    have : dist v p * (Y ^ 3 * 32) ≤ dist v p * (Y ^ 3 * Y ^ 5) := by gcongr
    nlinarith [mul_nonneg (dist_nonneg (x := v) (y := p)) (pow_pos aux_sym_3129 3).le]
  have d0 : 0 ≤ dist v p := dist_nonneg
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * Y) (z := v)
    ((a.aux_sym_5420.mono (b.trans (dist_subset_lem_3 z a.1))).differentiableOn) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm, two_mul, hY]
      exact (norm_sub_le _ _).trans (add_le_add (a.2.2 p z w (b hw)) (a.2.2 p z p (mem_closedBall_self (by positivity)))))
    (by rw [mem_ball, lt_div_iff₀ (by linarith)]; nlinarith [mul_nonneg d0 aux_sym_3129.le, mul_le_mul_of_nonneg_left y d0])
  rw [div_div_eq_mul_div, div_one, dist_eq_norm] at this
  have t : ‖F p‖ ≤ ‖F v‖ + ‖F v - F p‖ := by simpa using norm_sub_le (F v) (F v - F p)
  have t2 : Y * ‖F v - F p‖ ≤ Y * (2 * Y * Y * dist v p) := by gcongr; exact this.trans (by gcongr)
  have aux_sym_9222 : 1 / 2 ≤ Y * ‖F v‖ := by nlinarith [mul_le_mul_of_nonneg_left t aux_sym_3129.le]
  calc (1 : ℝ) ≤ 32 * 1 * (1 / 2) := by norm_num
    _ ≤ Y ^ 5 * Y ^ 2 * (Y * ‖F v‖) := by gcongr
    _ = _ := by ring
end aux_sym_995
section
variable (hF : F ∈ s.𝓗) (a : aux_sym_995 s 1 e F) (lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ e * ‖F p‖)
theorem aux_sym_5283 (z : p ∈ s.Z) : closedBall p (3 / s.X p ^ 2 ^ (e + 3)) ⊆ closedBall p ((1 : ℕ) / s.X p) := by
  have x := aux_sym_5471 z
  have : s.X p ^ 3 ≤ s.X p ^ 2 ^ (e + 3) := pow_le_pow_right₀ (by linarith) (by have := Nat.lt_two_pow_self (n := e + 3); omega)
  refine closedBall_subset_closedBall ((div_le_div_iff₀ (by positivity) (by linarith)).2 ?_)
  rw [Nat.cast_one]; nlinarith [mul_le_mul x x two_pos.le (by linarith)]
def aux_decl_367 : AuxStruct23 N := { s with
  U := {v ∈ s.U | F v ≠ 0}
  h := F
  X := fun p => s.X p ^ 2 ^ (e + 3)
  op := a.aux_sym_5420.continuousOn.isOpen_inter_preimage s.op isOpen_ne
  aux_sym_5420 := fun G h => (s.aux_sym_5420 G h).mono fun _ => And.left
  hh := ⟨hF, fun _ => And.right⟩
  aux_sym_3452 := fun p z => ⟨(s.aux_sym_3452 p z).1.trans (le_self_pow₀ (by linarith [aux_sym_5471 z]) (by positivity)), fun v aux_sym_6589 =>
    ⟨dist_subset_lem_3 z a.1 (aux_sym_5283 z aux_sym_6589), fun n => by have := a.low z (lo p z) aux_sym_6589; rw [n] at this; norm_num at this⟩⟩ }
theorem aux_lem_25991 (h : F' ∈ s.𝓗) (a' : aux_sym_995 s 1 e F') : aux_sym_995 (aux_decl_367 hF a lo) 3 0 F' := aux_sym_995.aux_decl_157 (s := aux_decl_367 hF a lo) h fun p z v aux_sym_6589 => by
  rw [pow_zero, pow_one]
  exact (a'.2.2 p z v (aux_sym_5283 (s := s) z aux_sym_6589)).trans (aux_sym_2354 (s := s) z (Nat.le_add_right e 3))
theorem aux_lem_27802 : aux_sym_995 (aux_decl_367 hF a lo) 3 0 fun v => (F v)⁻¹ := ⟨le_rfl, ⟨1, one_mem _, fun v aux_sym_6589 => by
  rw [pow_zero, pow_one]; exact inv_mul_cancel₀ aux_sym_6589.2⟩, fun p z v aux_sym_6589 => by
    rw [norm_inv, pow_zero, pow_one, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (((aux_decl_367 hF a lo).aux_sym_3452 p z).2 aux_sym_6589).2)]
    exact a.low z (lo p z) aux_sym_6589⟩
end
namespace aux_sym_3590
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ}
theorem mono (a : aux_sym_3590 s m e A) (l : m' ≤ m) (l' : e ≤ e') : aux_sym_3590 s m' e' A := fun i j => (a i j).mono l l'
theorem congr (a : aux_sym_3590 s m e A) (h : ∀ v ∈ s.U, A' v = A v) : aux_sym_3590 s m e A' := fun i j => (a i j).congr fun v aux_sym_6589 => by rw [h v aux_sym_6589]
theorem const {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b ^ 2 ^ e) : aux_sym_3590 s m e fun _ => M := fun i j => .const l (h i j)
theorem aux_sym_79 (a : aux_sym_3590 s m e A) : aux_sym_3590 s m e fun v => (A v)ᵀ := fun i j => a j i
theorem add (a : aux_sym_3590 s m e A) (a' : aux_sym_3590 s m e' A') : aux_sym_3590 s m (e + e' + 1) fun v => A v + A' v := fun i j => (a i j).add (a' i j)
theorem aux_sym_10448 (a : aux_sym_3590 s m e A) {c : ℂ} (h : ‖c‖ ≤ 2) : aux_sym_3590 s m (e + 1) fun v => c • A v := fun i j => (a i j).aux_sym_10448 h
theorem mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : aux_sym_3590 s m e A) (a' : aux_sym_3590 s m e' B) (l : m ≤ 3)
    (c : Fintype.card κ ≤ s.b) : aux_sym_3590 s m (e + e' + 2) fun v => A v * B v := fun i j =>
  .aux_sym_39 _ l (c.trans (aux_sym_995.aux_sym_386 _)) fun k => (a i k).mul (a' k j)
theorem aux_sym_62 [DecidableEq ι] (l : m ≤ 3) : aux_sym_3590 s m 0 fun _ => (1 : Matrix ι ι ℂ) := const l fun i j => by
  have := s.aux_sym_6691
  rw [one_apply]; split_ifs <;> simp; omega
theorem det [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : aux_sym_3590 s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    aux_sym_995 s m (e + s.b + 2) fun v => (A v).det := by
  refine (aux_sym_995.aux_sym_39 Finset.univ l ?_ fun σ : Equiv.Perm ι => ((aux_sym_995.aux_decl_100 Finset.univ l fun i => a (σ i) i).mono le_rfl
    (Nat.add_le_add_left c e)).aux_sym_10448 (c := ((Equiv.Perm.sign σ : ℤ) : ℂ)) ?_).congr fun v _ => det_apply' _
  · rw [Finset.card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (Nat.factorial_le_pow _)).trans (Nat.pow_le_pow_right (by have := s.aux_sym_6691; omega)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))))
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
theorem aux_decl_76 [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : aux_sym_3590 s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    aux_sym_3590 s m (e + s.b + 2) fun v => (A v).adjugate := fun i j =>
  (det (A := fun v => (A v).updateRow j (Pi.single i 1)) (fun r k => by
    by_cases h : r = j
    · exact ((aux_sym_62 l i k).mono le_rfl e.zero_le).congr fun v _ => by simp [h, Pi.single_apply, one_apply, eq_comm]
    · exact (a r k).congr fun v _ => by simp [updateRow_ne h]) l c).congr fun v _ => adjugate_apply _ _ _
theorem aux_sym_3327 {B : (Fin N → ℂ) → Matrix ι μ ℂ} (a : aux_sym_3590 s m e A) (a' : aux_sym_3590 s m e B) : aux_sym_3590 s m e fun v => fromCols (A v) (B v) :=
  fun i j => j.rec (a i) (a' i)
end aux_sym_3590

def aux_sym_3334 (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v : Fin N → ℂ) : Prop := ∀ i j, DifferentiableAt ℂ (A · i j) v
def aux_sym_1133 (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v d : Fin N → ℂ) : Matrix ι κ ℂ := .of fun i j => fderiv ℂ (A · i j) v d
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ} {v d : Fin N → ℂ}
theorem aux_sym_3590.aux_sym_3558 (a : aux_sym_3590 s m e A) (h : v ∈ s.U) : aux_sym_3334 A v := fun i j => ((a i j).aux_sym_5420 v h).differentiableAt
theorem aux_sym_3334.const (M : Matrix ι κ ℂ) : aux_sym_3334 (fun _ => M) v := fun _ _ => differentiableAt_const _
theorem eq_zero_of_matrix_lem_41 (M : Matrix ι κ ℂ) : aux_sym_1133 (fun _ => M) v d = 0 := by ext i j; simp [aux_sym_1133]
theorem eq_of_nhds_lem_7 (h : ∀ᶠ w in 𝓝 v, A w = A' w) : aux_sym_1133 A v d = aux_sym_1133 A' v d := by
  ext i j; exact congrArg (· d) (EventuallyEq.fderiv_eq (𝕜 := ℂ) (h.mono fun w k => congrFun (congrFun k i) j))
theorem aux_sym_3334.mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : aux_sym_3334 A v) (b : aux_sym_3334 B v) :
    aux_sym_3334 (fun w => A w * B w) v ∧ aux_sym_1133 (fun w => A w * B w) v d = aux_sym_1133 A v d * B v + A v * aux_sym_1133 B v d := by
  have h := fun i j => HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (a i k).hasFDerivAt.fun_mul (b k j).hasFDerivAt
  refine ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => (congrArg (· d) (h i j).fderiv).trans ?_⟩
  simp [aux_sym_1133, Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem deriv_eq_lem_19 {f : (Fin N → ℂ) → Fin N → ℂ} (a : aux_sym_3334 A (f v)) (h : DifferentiableAt ℂ f v) :
    aux_sym_1133 (fun w => A (f w)) v d = aux_sym_1133 A (f v) (fderiv ℂ f v d) :=
  Matrix.ext fun i j => congrArg (· d) (fderiv_fun_comp v (a i j) h)
theorem sum_eq_of_complex_lem_59 (F : (Fin N → ℂ) → ℂ) : fderiv ℂ F v d = ∑ p, d p * fderiv ℂ F v (Pi.single p 1) := by
  conv_lhs => rw [pi_eq_sum_univ' d, map_sum]
  simp
theorem aux_sym_3590.aux_sym_1508 {J : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (a : aux_sym_3590 s (m + 1) e A) (b : aux_sym_3590 s m e' J) (l : m ≤ 3) (c : N ≤ s.b)
    (r : Fin N) : aux_sym_3590 s m (e' + e + 3) fun v => aux_sym_1133 A v ((J v)ᵀ r) := fun i j =>
  (aux_sym_995.aux_sym_39 Finset.univ l (by simpa using c.trans (aux_sym_995.aux_sym_386 _)) fun p => (b p r).mul ((a i j).aux_sym_1508 p)).congr fun v _ => sum_eq_of_complex_lem_59 _

end aux_sym_4729.AuxNs475.AuxStruct153
