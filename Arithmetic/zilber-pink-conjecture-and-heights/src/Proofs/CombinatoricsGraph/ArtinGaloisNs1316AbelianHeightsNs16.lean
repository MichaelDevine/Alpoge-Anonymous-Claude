import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open Metric Matrix Filter Topology

structure AbelianHeightsNs16 (N : ℕ) where
  𝓗 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)
  U : Set (Fin N → ℂ)
  Z : Set (Fin N → ℂ)
  h : (Fin N → ℂ) → ℂ
  X : (Fin N → ℂ) → ℝ
  b : ℕ
  op : IsOpen U
  matrix_linear_eq_lem_6810 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F U
  IsConvexMeasureLePred102 : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
  hh : h ∈ 𝓗 ∧ ∀ v ∈ U, h v ≠ 0
  polynomial_rings_eq_lem_4406 : 2 ≤ b
  matrixLinearDef_486 : ∀ p ∈ Z, (b : ℝ) ≤ X p ∧ closedBall p (3 / X p) ⊆ U
variable {N : ℕ} (s : AbelianHeightsNs16 N)
def ConvexMeasureGenNs (m e : ℕ) (F : (Fin N → ℂ) → ℂ) : Prop := m ≤ 3 ∧ (∃ H ∈ s.𝓗, ∀ v ∈ s.U, F v * s.h v ^ 2 ^ e = H v) ∧
  ∀ p ∈ s.Z, ∀ v ∈ closedBall p (m / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e
def CombinatoricsGraphNs366 (m e : ℕ) {ι κ : Type} (A : (Fin N → ℂ) → Matrix ι κ ℂ) : Prop := ∀ i j, ConvexMeasureGenNs s m e (A · i j)
variable {s} {m m' e e' : ℕ} {F F' : (Fin N → ℂ) → ℂ} {p : Fin N → ℂ} {ι κ μ : Type}
theorem PolynomialRingsNs1210 (h : p ∈ s.Z) : 2 ≤ s.X p := le_trans (by exact_mod_cast s.polynomial_rings_eq_lem_4406) (s.matrixLinearDef_486 p h).1
theorem core_arithmetic_prop_lem_12 (h : p ∈ s.Z) (l : m ≤ m') : closedBall p (m / s.X p) ⊆ closedBall p (m' / s.X p) :=
  closedBall_subset_closedBall (div_le_div_of_nonneg_right (Nat.cast_le.2 l) (by linarith [PolynomialRingsNs1210 h]))
theorem combinatorics_graph_le_lem_2896 (h : p ∈ s.Z) (l : m ≤ 3) : closedBall p (m / s.X p) ⊆ s.U := (core_arithmetic_prop_lem_12 h l).trans (s.matrixLinearDef_486 p h).2
theorem polynomial_rings_le_lem_388 (h : p ∈ s.Z) (l : e ≤ e') : s.X p ^ 2 ^ e ≤ s.X p ^ 2 ^ e' :=
  pow_le_pow_right₀ (by linarith [PolynomialRingsNs1210 h]) (Nat.pow_le_pow_right two_pos l)
namespace ConvexMeasureGenNs
theorem matrix_linear_eq_lem_6810 (a : ConvexMeasureGenNs s m e F) : AnalyticOnNhd ℂ F s.U := fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨H, h, k⟩ := a.2.1
  refine ((s.matrix_linear_eq_lem_6810 H h v core_arithmetic_eq_lem_15176).fun_div ((s.matrix_linear_eq_lem_6810 _ s.hh.1 v core_arithmetic_eq_lem_15176).fun_pow (2 ^ e)) (pow_ne_zero _ (s.hh.2 v core_arithmetic_eq_lem_15176))).congr ?_
  filter_upwards [s.op.mem_nhds core_arithmetic_eq_lem_15176] with w hw
  rw [← k w hw, mul_div_cancel_right₀ _ (pow_ne_zero _ (s.hh.2 w hw))]
theorem mono (a : ConvexMeasureGenNs s m e F) (l : m' ≤ m) (l' : e ≤ e') : ConvexMeasureGenNs s m' e' F := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right two_pos l')
  exact ⟨l.trans a1, ⟨H * s.h ^ d, mul_mem h (pow_mem s.hh.1 _), fun v core_arithmetic_eq_lem_15176 => by
    rw [hd, pow_add, ← mul_assoc, k v core_arithmetic_eq_lem_15176]; rfl⟩, fun p z v core_arithmetic_eq_lem_15176 => (a3 p z v (core_arithmetic_prop_lem_12 z l core_arithmetic_eq_lem_15176)).trans (polynomial_rings_le_lem_388 z l')⟩
theorem congr (a : ConvexMeasureGenNs s m e F) (h : ∀ v ∈ s.U, F' v = F v) : ConvexMeasureGenNs s m e F' :=
  ⟨a.1, let ⟨H, k, l⟩ := a.2.1; ⟨H, k, fun v core_arithmetic_eq_lem_15176 => h v core_arithmetic_eq_lem_15176 ▸ l v core_arithmetic_eq_lem_15176⟩, fun p z v core_arithmetic_eq_lem_15176 => h v (combinatorics_graph_le_lem_2896 z a.1 core_arithmetic_eq_lem_15176) ▸ a.2.2 p z v core_arithmetic_eq_lem_15176⟩
theorem convexMeasureDef_16 (h : F ∈ s.𝓗) (k : ∀ p ∈ s.Z, ∀ v ∈ closedBall p (3 / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e) : ConvexMeasureGenNs s 3 e F :=
  ⟨le_rfl, ⟨F * s.h ^ 2 ^ e, mul_mem h (pow_mem s.hh.1 _), fun _ _ => rfl⟩, k⟩
theorem const {a : ℂ} (l : m ≤ 3) (h : ‖a‖ ≤ s.b ^ 2 ^ e) : ConvexMeasureGenNs s m e fun _ => a :=
  (convexMeasureDef_16 (s.𝓗.algebraMap_mem a) fun p z _ _ => h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.matrixLinearDef_486 p z).1 _)).mono l le_rfl
theorem artin_galois_eq_lem_766 (a : ConvexMeasureGenNs s m e F) (a' : ConvexMeasureGenNs s m e F') : ConvexMeasureGenNs s m (e + 1) fun v => F v * F' v := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨-, ⟨H', h', k'⟩, h_le_hyp_9558⟩ := a'
  refine ⟨a1, ⟨H * H', mul_mem h h', fun v core_arithmetic_eq_lem_15176 => by rw [Pi.mul_apply, ← k v core_arithmetic_eq_lem_15176, ← k' v core_arithmetic_eq_lem_15176]; ring⟩, fun p z v core_arithmetic_eq_lem_15176 => ?_⟩
  rw [norm_mul, pow_succ, pow_mul, sq]
  exact mul_le_mul (a3 p z v core_arithmetic_eq_lem_15176) (h_le_hyp_9558 p z v core_arithmetic_eq_lem_15176) (norm_nonneg _) ((norm_nonneg _).trans (a3 p z v core_arithmetic_eq_lem_15176))
theorem mul (a : ConvexMeasureGenNs s m e F) (a' : ConvexMeasureGenNs s m e' F') : ConvexMeasureGenNs s m (e + e' + 1) fun v => F v * F' v :=
  (a.mono le_rfl (Nat.le_add_right _ _)).artin_galois_eq_lem_766 (a'.mono le_rfl (Nat.le_add_left _ _))
theorem core_arithmetic_prop_lem_8 {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (c : t.card ≤ s.b ^ 2 ^ e) (a : ∀ i, ConvexMeasureGenNs s m e (F i)) :
    ConvexMeasureGenNs s m (e + 1) fun v => ∑ i ∈ t, F i v := by
  choose H h k using fun i => ((a i).mono le_rfl e.le_succ).2.1
  refine ⟨l, ⟨∑ i ∈ t, H i, sum_mem fun i _ => h i, fun v core_arithmetic_eq_lem_15176 => by
    rw [Finset.sum_mul, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => k i v core_arithmetic_eq_lem_15176⟩, fun p z v core_arithmetic_eq_lem_15176 => ?_⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (a i).2.2 p z v core_arithmetic_eq_lem_15176)).trans ?_
  rw [nsmul_eq_mul, pow_succ, pow_mul, sq]
  refine mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast c) (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.matrixLinearDef_486 p z).1 _)) ?_
  have := PolynomialRingsNs1210 z; positivity
theorem coreArithmeticDef_106 (e : ℕ) : s.b ≤ s.b ^ 2 ^ e := Nat.le_self_pow (by positivity) _
theorem add (a : ConvexMeasureGenNs s m e F) (a' : ConvexMeasureGenNs s m e' F') : ConvexMeasureGenNs s m (e + e' + 1) fun v => F v + F' v :=
  (core_arithmetic_prop_lem_8 (F := ![F, F']) Finset.univ a.1 (s.polynomial_rings_eq_lem_4406.trans (coreArithmeticDef_106 _)) (Fin.forall_fin_two.2
    ⟨a.mono le_rfl (Nat.le_add_right _ _), a'.mono le_rfl (Nat.le_add_left _ _)⟩)).congr fun v _ => by simp
theorem matrix_linear_le_lem_2338 (a : ConvexMeasureGenNs s m e F) {c : ℂ} (h : ‖c‖ ≤ 2) : ConvexMeasureGenNs s m (e + 1) fun v => c * F v :=
  (const a.1 (h.trans (by exact_mod_cast s.polynomial_rings_eq_lem_4406.trans (coreArithmeticDef_106 e)))).artin_galois_eq_lem_766 a
theorem sum_prod_mem_of_mvpoly_poly_lem {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (a : ∀ i, ConvexMeasureGenNs s m e (F i)) :
    ConvexMeasureGenNs s m (e + t.card) fun v => ∏ i ∈ t, F i v := by
  classical
  induction t using Finset.induction_on with
  | empty => exact const (a := 1) l (by rw [norm_one]; exact_mod_cast one_le_two.trans (s.polynomial_rings_eq_lem_4406.trans (coreArithmeticDef_106 _)))
  | insert i t n ih =>
    rw [Finset.card_insert_of_notMem n]
    exact (((a i).mono le_rfl (Nat.le_add_right _ _)).artin_galois_eq_lem_766 ih).congr fun v _ => Finset.prod_insert n
theorem deriv_sum_eq_of_coeff_lem (a : ConvexMeasureGenNs s (m + 1) e F) (j : Fin N) : ConvexMeasureGenNs s m (e + 1) fun v => fderiv ℂ F v (Pi.single j 1) := by
  have matrix_linear_eq_lem_6810 := a.matrix_linear_eq_lem_6810
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ e = q + 1 := ⟨2 ^ e - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  refine ⟨by omega, ⟨_, sub_mem (mul_mem (s.IsConvexMeasureLePred102 H h (Pi.single j 1)) (pow_mem s.hh.1 (q + 1))) (mul_mem (mul_mem (mul_mem
    (natCast_mem s.𝓗 (q + 1)) h) (pow_mem s.hh.1 q)) (s.IsConvexMeasureLePred102 _ s.hh.1 (Pi.single j 1))), fun v core_arithmetic_eq_lem_15176 => ?_⟩, fun p z v core_arithmetic_eq_lem_15176 => ?_⟩
  · have e1 : H =ᶠ[𝓝 v] fun w => F w * s.h w ^ (q + 1) := by
      filter_upwards [s.op.mem_nhds core_arithmetic_eq_lem_15176] with w hw
      rw [← k w hw, hq]
    have d := ((matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt.fun_mul
      ((s.matrix_linear_eq_lem_6810 _ s.hh.1 v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt.pow (q + 1))).fderiv
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
    rw [e1.fderiv_eq, d, ← k v core_arithmetic_eq_lem_15176, pow_succ 2, hq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  · have x := PolynomialRingsNs1210 z
    have n : ∀ u : ℂ, ‖u‖ ≤ 1 / s.X p → v + u • Pi.single j 1 ∈ closedBall p ((m + 1 : ℕ) / s.X p) := fun u hu => by
      rw [mem_closedBall, Nat.cast_succ, add_div, add_comm _ (1 / _)]
      refine (dist_triangle _ v _).trans (add_le_add ?_ core_arithmetic_eq_lem_15176)
      rwa [dist_self_add_left, norm_smul, Pi.norm_single, norm_one, mul_one]
    have l : ∀ u : ℂ, HasDerivAt (fun u : ℂ => v + u • (Pi.single j 1 : Fin N → ℂ)) (Pi.single j 1) u := fun u => by
      simpa using ((hasDerivAt_id u).smul_const (Pi.single j 1 : Fin N → ℂ)).const_add v
    have d := fun u hu => (matrix_linear_eq_lem_6810 _ (combinatorics_graph_le_lem_2896 z a1 (n u hu))).differentiableAt.hasFDerivAt.comp_hasDerivAt u (l u)
    have r : 0 < 1 / s.X p := by positivity
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) r (DifferentiableOn.diffContOnCl fun u hu =>
      (d u (by simpa using closure_ball_subset_closedBall hu)).differentiableAt.differentiableWithinAt)
      fun u hu => a3 p z _ (n u (mem_sphere_zero_iff_norm.1 hu).le)
    rw [(d 0 (by simpa using r.le)).deriv, zero_smul, add_zero, div_div_eq_mul_div, div_one, ← pow_succ] at this
    exact this.trans (pow_le_pow_right₀ (by linarith) (by rw [pow_succ]; omega))
theorem low (a : ConvexMeasureGenNs s 1 e F) (z : p ∈ s.Z) (h : 1 ≤ s.X p ^ 2 ^ e * ‖F p‖) {v : Fin N → ℂ}
    (core_arithmetic_eq_lem_15176 : v ∈ closedBall p (3 / s.X p ^ 2 ^ (e + 3))) : 1 ≤ s.X p ^ 2 ^ (e + 3) * ‖F v‖ := by
  have x := PolynomialRingsNs1210 z
  obtain ⟨Y, hY⟩ : ∃ Y, Y = s.X p ^ 2 ^ e := ⟨_, rfl⟩
  have y : s.X p ≤ Y := hY ▸ le_self_pow₀ (by linarith) (by positivity)
  have h_le_hyp_4206 : s.X p ^ 2 ^ (e + 3) = Y ^ 8 := by rw [hY, ← pow_mul, pow_add]; rfl
  have b : ball p (1 / s.X p) ⊆ closedBall p ((1 : ℕ) / s.X p) := by rw [Nat.cast_one]; exact ball_subset_closedBall
  have h_eventually_hyp_96 : (32 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le (x.trans y) 5)
  have sumDef_200 : 0 < Y := by linarith
  have core_arithmetic_le_lem_1694 : 1 ≤ Y ^ 2 := one_le_pow₀ (by linarith)
  rw [h_le_hyp_4206] at core_arithmetic_eq_lem_15176 ⊢
  rw [← hY] at h
  have d : dist v p * (Y ^ 3 * 10) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (mem_closedBall.1 core_arithmetic_eq_lem_15176)
    have : dist v p * (Y ^ 3 * 32) ≤ dist v p * (Y ^ 3 * Y ^ 5) := by gcongr
    nlinarith [mul_nonneg (dist_nonneg (x := v) (y := p)) (pow_pos sumDef_200 3).le]
  have d0 : 0 ≤ dist v p := dist_nonneg
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * Y) (z := v)
    ((a.matrix_linear_eq_lem_6810.mono (b.trans (combinatorics_graph_le_lem_2896 z a.1))).differentiableOn) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm, two_mul, hY]
      exact (norm_sub_le _ _).trans (add_le_add (a.2.2 p z w (b hw)) (a.2.2 p z p (mem_closedBall_self (by positivity)))))
    (by rw [mem_ball, lt_div_iff₀ (by linarith)]; nlinarith [mul_nonneg d0 sumDef_200.le, mul_le_mul_of_nonneg_left y d0])
  rw [div_div_eq_mul_div, div_one, dist_eq_norm] at this
  have t : ‖F p‖ ≤ ‖F v‖ + ‖F v - F p‖ := by simpa using norm_sub_le (F v) (F v - F p)
  have t2 : Y * ‖F v - F p‖ ≤ Y * (2 * Y * Y * dist v p) := by gcongr; exact this.trans (by gcongr)
  have matrix_linear_le_lem_2088 : 1 / 2 ≤ Y * ‖F v‖ := by nlinarith [mul_le_mul_of_nonneg_left t sumDef_200.le]
  calc (1 : ℝ) ≤ 32 * 1 * (1 / 2) := by norm_num
    _ ≤ Y ^ 5 * Y ^ 2 * (Y * ‖F v‖) := by gcongr
    _ = _ := by ring
end ConvexMeasureGenNs
section
variable (hF : F ∈ s.𝓗) (a : ConvexMeasureGenNs s 1 e F) (lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ e * ‖F p‖)
theorem finrank_det_le_of_submodule_matrix_lem (z : p ∈ s.Z) : closedBall p (3 / s.X p ^ 2 ^ (e + 3)) ⊆ closedBall p ((1 : ℕ) / s.X p) := by
  have x := PolynomialRingsNs1210 z
  have : s.X p ^ 3 ≤ s.X p ^ 2 ^ (e + 3) := pow_le_pow_right₀ (by linarith) (by have := Nat.lt_two_pow_self (n := e + 3); omega)
  refine closedBall_subset_closedBall ((div_le_div_iff₀ (by positivity) (by linarith)).2 ?_)
  rw [Nat.cast_one]; nlinarith [mul_le_mul x x two_pos.le (by linarith)]
def core_arithmetic_eq_lem_236 : AbelianHeightsNs16 N := { s with
  U := {v ∈ s.U | F v ≠ 0}
  h := F
  X := fun p => s.X p ^ 2 ^ (e + 3)
  op := a.matrix_linear_eq_lem_6810.continuousOn.isOpen_inter_preimage s.op isOpen_ne
  matrix_linear_eq_lem_6810 := fun G h => (s.matrix_linear_eq_lem_6810 G h).mono fun _ => And.left
  hh := ⟨hF, fun _ => And.right⟩
  matrixLinearDef_486 := fun p z => ⟨(s.matrixLinearDef_486 p z).1.trans (le_self_pow₀ (by linarith [PolynomialRingsNs1210 z]) (by positivity)), fun v core_arithmetic_eq_lem_15176 =>
    ⟨combinatorics_graph_le_lem_2896 z a.1 (finrank_det_le_of_submodule_matrix_lem z core_arithmetic_eq_lem_15176), fun n => by have := a.low z (lo p z) core_arithmetic_eq_lem_15176; rw [n] at this; norm_num at this⟩⟩ }
theorem core_arithmetic_prop_lem_3048 (h : F' ∈ s.𝓗) (a' : ConvexMeasureGenNs s 1 e F') : ConvexMeasureGenNs (core_arithmetic_eq_lem_236 hF a lo) 3 0 F' := ConvexMeasureGenNs.convexMeasureDef_16 (s := core_arithmetic_eq_lem_236 hF a lo) h fun p z v core_arithmetic_eq_lem_15176 => by
  rw [pow_zero, pow_one]
  exact (a'.2.2 p z v (finrank_det_le_of_submodule_matrix_lem (s := s) z core_arithmetic_eq_lem_15176)).trans (polynomial_rings_le_lem_388 (s := s) z (Nat.le_add_right e 3))
theorem core_arithmetic_iff_lem_874 : ConvexMeasureGenNs (core_arithmetic_eq_lem_236 hF a lo) 3 0 fun v => (F v)⁻¹ := ⟨le_rfl, ⟨1, one_mem _, fun v core_arithmetic_eq_lem_15176 => by
  rw [pow_zero, pow_one]; exact inv_mul_cancel₀ core_arithmetic_eq_lem_15176.2⟩, fun p z v core_arithmetic_eq_lem_15176 => by
    rw [norm_inv, pow_zero, pow_one, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (((core_arithmetic_eq_lem_236 hF a lo).matrixLinearDef_486 p z).2 core_arithmetic_eq_lem_15176).2)]
    exact a.low z (lo p z) core_arithmetic_eq_lem_15176⟩
end
namespace CombinatoricsGraphNs366
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ}
theorem mono (a : CombinatoricsGraphNs366 s m e A) (l : m' ≤ m) (l' : e ≤ e') : CombinatoricsGraphNs366 s m' e' A := fun i j => (a i j).mono l l'
theorem congr (a : CombinatoricsGraphNs366 s m e A) (h : ∀ v ∈ s.U, A' v = A v) : CombinatoricsGraphNs366 s m e A' := fun i j => (a i j).congr fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176]
theorem const {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b ^ 2 ^ e) : CombinatoricsGraphNs366 s m e fun _ => M := fun i j => .const l (h i j)
theorem mvpoly_poly_eq_lem_4 (a : CombinatoricsGraphNs366 s m e A) : CombinatoricsGraphNs366 s m e fun v => (A v)ᵀ := fun i j => a j i
theorem add (a : CombinatoricsGraphNs366 s m e A) (a' : CombinatoricsGraphNs366 s m e' A') : CombinatoricsGraphNs366 s m (e + e' + 1) fun v => A v + A' v := fun i j => (a i j).add (a' i j)
theorem matrix_linear_le_lem_2338 (a : CombinatoricsGraphNs366 s m e A) {c : ℂ} (h : ‖c‖ ≤ 2) : CombinatoricsGraphNs366 s m (e + 1) fun v => c • A v := fun i j => (a i j).matrix_linear_le_lem_2338 h
theorem mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : CombinatoricsGraphNs366 s m e A) (a' : CombinatoricsGraphNs366 s m e' B) (l : m ≤ 3)
    (c : Fintype.card κ ≤ s.b) : CombinatoricsGraphNs366 s m (e + e' + 2) fun v => A v * B v := fun i j =>
  .core_arithmetic_prop_lem_8 _ l (c.trans (ConvexMeasureGenNs.coreArithmeticDef_106 _)) fun k => (a i k).mul (a' k j)
theorem mvpoly_poly_eq_lem [DecidableEq ι] (l : m ≤ 3) : CombinatoricsGraphNs366 s m 0 fun _ => (1 : Matrix ι ι ℂ) := const l fun i j => by
  have := s.polynomial_rings_eq_lem_4406
  rw [one_apply]; split_ifs <;> simp; omega
theorem det [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : CombinatoricsGraphNs366 s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    ConvexMeasureGenNs s m (e + s.b + 2) fun v => (A v).det := by
  refine (ConvexMeasureGenNs.core_arithmetic_prop_lem_8 Finset.univ l ?_ fun σ : Equiv.Perm ι => ((ConvexMeasureGenNs.sum_prod_mem_of_mvpoly_poly_lem Finset.univ l fun i => a (σ i) i).mono le_rfl
    (Nat.add_le_add_left c e)).matrix_linear_le_lem_2338 (c := ((Equiv.Perm.sign σ : ℤ) : ℂ)) ?_).congr fun v _ => det_apply' _
  · rw [Finset.card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (Nat.factorial_le_pow _)).trans (Nat.pow_le_pow_right (by have := s.polynomial_rings_eq_lem_4406; omega)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))))
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
theorem matrix_linear_eventually_lem_2 [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : CombinatoricsGraphNs366 s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    CombinatoricsGraphNs366 s m (e + s.b + 2) fun v => (A v).adjugate := fun i j =>
  (det (A := fun v => (A v).updateRow j (Pi.single i 1)) (fun r k => by
    by_cases h : r = j
    · exact ((mvpoly_poly_eq_lem l i k).mono le_rfl e.zero_le).congr fun v _ => by simp [h, Pi.single_apply, one_apply, eq_comm]
    · exact (a r k).congr fun v _ => by simp [updateRow_ne h]) l c).congr fun v _ => adjugate_apply _ _ _
theorem det_ne_zero_of_lin_indep_lem {B : (Fin N → ℂ) → Matrix ι μ ℂ} (a : CombinatoricsGraphNs366 s m e A) (a' : CombinatoricsGraphNs366 s m e B) : CombinatoricsGraphNs366 s m e fun v => fromCols (A v) (B v) :=
  fun i j => j.rec (a i) (a' i)
end CombinatoricsGraphNs366

def CombinatoricsGraphNs324 (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v : Fin N → ℂ) : Prop := ∀ i j, DifferentiableAt ℂ (A · i j) v
def convexMeasureDef_96 (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v d : Fin N → ℂ) : Matrix ι κ ℂ := .of fun i j => fderiv ℂ (A · i j) v d
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ} {v d : Fin N → ℂ}
theorem CombinatoricsGraphNs366.matrixLinearDef_510 (a : CombinatoricsGraphNs366 s m e A) (h : v ∈ s.U) : CombinatoricsGraphNs324 A v := fun i j => ((a i j).matrix_linear_eq_lem_6810 v h).differentiableAt
theorem CombinatoricsGraphNs324.const (M : Matrix ι κ ℂ) : CombinatoricsGraphNs324 (fun _ => M) v := fun _ _ => differentiableAt_const _
theorem matrix_eq_zero_lem_218 (M : Matrix ι κ ℂ) : convexMeasureDef_96 (fun _ => M) v d = 0 := by ext i j; simp [convexMeasureDef_96]
theorem complex_analytic_eq_of_matrix_lem_34 (h : ∀ᶠ w in 𝓝 v, A w = A' w) : convexMeasureDef_96 A v d = convexMeasureDef_96 A' v d := by
  ext i j; exact congrArg (· d) (EventuallyEq.fderiv_eq (𝕜 := ℂ) (h.mono fun w k => congrFun (congrFun k i) j))
theorem CombinatoricsGraphNs324.mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : CombinatoricsGraphNs324 A v) (b : CombinatoricsGraphNs324 B v) :
    CombinatoricsGraphNs324 (fun w => A w * B w) v ∧ convexMeasureDef_96 (fun w => A w * B w) v d = convexMeasureDef_96 A v d * B v + A v * convexMeasureDef_96 B v d := by
  have h := fun i j => HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (a i k).hasFDerivAt.fun_mul (b k j).hasFDerivAt
  refine ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => (congrArg (· d) (h i j).fderiv).trans ?_⟩
  simp [convexMeasureDef_96, Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem deriv_eq_of_diff_matrix_lem_4 {f : (Fin N → ℂ) → Fin N → ℂ} (a : CombinatoricsGraphNs324 A (f v)) (h : DifferentiableAt ℂ f v) :
    convexMeasureDef_96 (fun w => A (f w)) v d = convexMeasureDef_96 A (f v) (fderiv ℂ f v d) :=
  Matrix.ext fun i j => congrArg (· d) (fderiv_fun_comp v (a i j) h)
theorem matrix_deriv_sum_le_lem (F : (Fin N → ℂ) → ℂ) : fderiv ℂ F v d = ∑ p, d p * fderiv ℂ F v (Pi.single p 1) := by
  conv_lhs => rw [pi_eq_sum_univ' d, map_sum]
  simp
theorem CombinatoricsGraphNs366.deriv_sum_eq_of_coeff_lem {J : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (a : CombinatoricsGraphNs366 s (m + 1) e A) (b : CombinatoricsGraphNs366 s m e' J) (l : m ≤ 3) (c : N ≤ s.b)
    (r : Fin N) : CombinatoricsGraphNs366 s m (e' + e + 3) fun v => convexMeasureDef_96 A v ((J v)ᵀ r) := fun i j =>
  (ConvexMeasureGenNs.core_arithmetic_prop_lem_8 Finset.univ l (by simpa using c.trans (ConvexMeasureGenNs.coreArithmeticDef_106 _)) fun p => (b p r).mul ((a i j).deriv_sum_eq_of_coeff_lem p)).congr fun v _ => matrix_deriv_sum_le_lem _

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
