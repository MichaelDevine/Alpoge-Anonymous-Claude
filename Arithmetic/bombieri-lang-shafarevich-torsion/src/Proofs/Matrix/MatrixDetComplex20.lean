import Proofs.Convex.ConvexMvpolyMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.E
open aux_sym_9078 Matrix Complex Filter Topology aux_sym_3620.P
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g : ℕ} {v : complexDef_360 g} {w w' : ℝ} {f f' : complexDef_360 g → ℂ}

def aux_sym_4952 (v : complexDef_360 g) (w : ℝ) (f : complexDef_360 g → ℂ) : Prop := AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w * aux_sym_9502 v Δ

theorem aux_le_lem_1545 (v Δ : complexDef_360 g) : 0 ≤ aux_sym_9502 v Δ := Finset.sum_nonneg fun _ _ => by positivity

theorem aux_le_lem_3671 (g : ℕ) : 65536 ≤ aux_sym_6 g ∧ 4 ^ g ≤ aux_sym_6 g ∧ 2 * g ≤ aux_sym_6 g ∧ aux_sym_6 g ^ 16 ≤ aux_sym_8248 2 (g + 8) := by
  have a : 4 ^ g ≤ aux_sym_6 g := (pow_mul 2 2 g).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  refine ⟨Nat.pow_le_pow_right (n := 2) (i := 4 ^ 2) two_pos (Nat.pow_le_pow_left (Nat.le_add_left 4 g) 2), a,
    (Nat.lt_two_pow_self.le.trans (pow_mul 2 2 g).le).trans a, (pow_mul 2 _ 16).ge.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  show _ ≤ 2 ^ (g + 8)
  clear a
  induction g with
  | zero => norm_num
  | succ g ih => rw [show g + 1 + 8 = g + 8 + 1 by ring, pow_succ 2]; nlinarith [g.zero_le, sq_nonneg g]

theorem aux_le_lem_5009 (g : ℕ) : (65536 : ℝ) ≤ aux_sym_6 g ∧ (2 * g : ℝ) ≤ aux_sym_6 g :=
  ⟨by exact_mod_cast (aux_le_lem_3671 g).1, by exact_mod_cast (aux_le_lem_3671 g).2.2.1⟩

theorem aux_lt_lem_600 (aux_sym_6589 : v ∈ aux_sym_6687 g) (i : Fin g) : 0 < aux_sym_6666 v i i :=
  pos_of_mul_pos_left ((one_pos.trans (aux_sym_6589.1 i)).trans_eq (mul_comm _ _)) (Nat.cast_nonneg _)

theorem aux_eq_lem_14974 (i j : Fin g) : ∃ p : aux_sym_6959 g, (∀ u : complexDef_360 g, sym u i j = u p ∧ sym u j i = u p) ∧
    ∀ y : Fin g → ℝ, min (y p.1.1) (y p.1.2) = min (y i) (y j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨⟨(i, j), h.le⟩, fun u => ⟨dif_pos h.le, dif_neg h.not_ge⟩, fun _ => rfl⟩
  · exact ⟨⟨(i, i), le_rfl⟩, fun u => ⟨dif_pos le_rfl, dif_pos le_rfl⟩, fun _ => rfl⟩
  · exact ⟨⟨(j, i), h.le⟩, fun u => ⟨dif_neg h.not_ge, dif_pos h.le⟩, fun _ => min_comm _ _⟩

theorem aux_eq_lem_7464 (u : complexDef_360 g) (i j : Fin g) : sym u i j = sym u j i :=
  (aux_eq_lem_14974 i j).elim fun _ h => (h.1 u).1.trans (h.1 u).2.symm

theorem aux_lem_19690 (aux_sym_6589 : v ∈ aux_sym_6687 g) (Δ : complexDef_360 g) (i j : Fin g) : ‖sym Δ i j‖ ≤ min (aux_sym_6666 v i i) (aux_sym_6666 v j j) ^ 2 * aux_sym_9502 v Δ := by
  obtain ⟨p, h, h'⟩ := aux_eq_lem_14974 i j
  rw [(h Δ).1, ← h' fun i => aux_sym_6666 v i i, ← div_le_iff₀' (pow_pos (lt_min (aux_lt_lem_600 aux_sym_6589 _) (aux_lt_lem_600 aux_sym_6589 _)) 2)]
  exact Finset.single_le_sum (f := fun p : aux_sym_6959 g => ‖Δ p‖ / min (aux_sym_6666 v p.1.1 p.1.1) (aux_sym_6666 v p.1.2 p.1.2) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ p)

namespace aux_sym_4952
theorem aux_sym_189 (h : aux_sym_4952 v w f) : 0 ≤ w := (norm_nonneg _).trans h.2.1
theorem const (z : ℂ) : aux_sym_4952 v ‖z‖ fun _ => z :=
  ⟨analyticAt_const, le_rfl, fun Δ => by simpa using mul_nonneg (norm_nonneg z) (aux_le_lem_1545 v Δ)⟩
theorem mono (h : aux_sym_4952 v w f) (e : w ≤ w') : aux_sym_4952 v w' f :=
  ⟨h.1, h.2.1.trans e, fun Δ => (h.2.2 Δ).trans (mul_le_mul_of_nonneg_right e (aux_le_lem_1545 v Δ))⟩
theorem congr (h : aux_sym_4952 v w f) (e : f =ᶠ[𝓝 v] f') : aux_sym_4952 v w f' :=
  ⟨h.1.congr e, e.eq_of_nhds ▸ h.2.1, e.fderiv_eq (𝕜 := ℂ) ▸ h.2.2⟩
theorem add (h : aux_sym_4952 v w f) (h' : aux_sym_4952 v w' f') : aux_sym_4952 v (w + w') fun u => f u + f' u :=
  ⟨h.1.add h'.1, norm_add_le_of_le h.2.1 h'.2.1, fun Δ => by
    rw [fderiv_fun_add h.1.differentiableAt h'.1.differentiableAt, add_mul]
    exact norm_add_le_of_le (h.2.2 Δ) (h'.2.2 Δ)⟩
theorem mul (h : aux_sym_4952 v w f) (h' : aux_sym_4952 v w' f') : aux_sym_4952 v (2 * (w * w')) fun u => f u * f' u :=
  ⟨h.1.mul h'.1, (norm_mul_le_of_le h.2.1 h'.2.1).trans (by linarith [mul_nonneg h.aux_sym_189 h'.aux_sym_189]), fun Δ => by
    rw [fderiv_fun_mul h.1.differentiableAt h'.1.differentiableAt]
    exact (norm_add_le_of_le (norm_mul_le_of_le h.2.1 (h'.2.2 Δ)) (norm_mul_le_of_le h'.2.1 (h.2.2 Δ))).trans_eq (by ring)⟩
theorem comp (h : aux_sym_4952 v w f) {φ : ℂ → ℂ} {d : ℂ} (a : AnalyticAt ℂ φ (f v)) (hd : HasDerivAt φ d (f v)) (b : ‖φ (f v)‖ ≤ w')
    (c : ‖d‖ * w ≤ w') : aux_sym_4952 v w' fun u => φ (f u) :=
  ⟨a.comp h.1, b, fun Δ => by
    rw [HasFDerivAt.fderiv (f := fun u => φ (f u)) (hd.comp_hasFDerivAt v h.1.differentiableAt.hasFDerivAt)]
    exact (norm_mul_le_of_le le_rfl (h.2.2 Δ)).trans ((mul_assoc _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right c (aux_le_lem_1545 v Δ)))⟩
theorem aux_sym_828 (h : aux_sym_4952 v w f) (z : ℂ) : aux_sym_4952 v (‖z‖ * w) fun u => z * f u :=
  h.comp (φ := fun t => z * t) (by fun_prop) (hasDerivAt_const_mul z) (norm_mul_le_of_le le_rfl h.2.1) le_rfl
theorem aux_sym_60 (h : aux_sym_4952 v w f) (h' : aux_sym_4952 v w' f') : aux_sym_4952 v (w + w') fun u => f u - f' u := by
  simpa [sub_eq_add_neg] using h.add (h'.aux_sym_828 (-1))
theorem aux_sym_39 {ι : Type} (s : Finset ι) {F : ι → complexDef_360 g → ℂ} (h : ∀ i, aux_sym_4952 v w (F i)) :
    aux_sym_4952 v (s.card * w) fun u => ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (v := v) 0
  | insert a s ha ih => simpa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, add_comm] using (h a).add ih
theorem aux_sym_8482 (h : aux_sym_4952 v w f) (e : w ≤ 1 / 2) : 1 + f v ≠ 0 ∧ ‖(1 + f v)⁻¹‖ ≤ 2 := by
  have : 1 / 2 ≤ ‖1 + f v‖ := by
    have := norm_sub_le (1 + f v) (f v)
    rw [add_sub_cancel_right, norm_one] at this
    linarith [h.2.1]
  exact ⟨norm_pos_iff.1 (by linarith), by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (by linarith)⟩
theorem aux_decl_130 (h : aux_sym_4952 v w f) (e : w ≤ 1 / 2) : aux_sym_4952 v 2 fun u => (1 + f u)⁻¹ :=
  h.comp (φ := fun t => (1 + t)⁻¹) ((analyticAt_const.add analyticAt_id).inv (h.aux_sym_8482 e).1)
    ((hasDerivAt_inv (h.aux_sym_8482 e).1).comp_const_add 1 _) (h.aux_sym_8482 e).2 (by
      rw [norm_neg, ← inv_pow, norm_pow]
      nlinarith [(h.aux_sym_8482 e).2, pow_le_pow_left₀ (norm_nonneg _) (h.aux_sym_8482 e).2 2, h.aux_sym_189])
theorem aux_decl_95 (h : aux_sym_4952 v w f) (e : w ≤ 1 / 2) : aux_sym_4952 v (2 * w) fun u => log (1 + f u) :=
  have s := mem_slitPlane_of_norm_lt_one (z := f v) (by linarith [h.2.1])
  h.comp (φ := fun t => Complex.log (1 + t)) ((analyticAt_const.add analyticAt_id).clog s)
    ((hasDerivAt_log s).comp_const_add 1 _) ((norm_log_one_add_half_le_self (h.2.1.trans e)).trans
      (by linarith [h.2.1, h.aux_sym_189])) (mul_le_mul_of_nonneg_right (h.aux_sym_8482 e).2 h.aux_sym_189)
end aux_sym_4952

theorem aux_lem_31922 (aux_sym_6589 : v ∈ aux_sym_6687 g) (i j : Fin g) : aux_sym_4952 v (3 * aux_sym_6 g ^ 2 * aux_sym_6666 v j j ^ 2) fun u => sym u i j := by
  obtain ⟨p, h, -⟩ := aux_eq_lem_14974 i j
  have e : (fun u : complexDef_360 g => sym u i j) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p := funext fun u => (h u).1
  have a := aux_sym_6589.1 j
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ v, (norm_le_abs_re_add_abs_im _).trans ?_, fun Δ => ?_⟩
  · have b := aux_sym_6589.2.1 j i
    have c := aux_sym_6589.2.2.2 p
    rw [aux_sym_6666, aux_eq_lem_7464] at b
    rw [← (h v).1] at c
    nlinarith
  · rw [e, ContinuousLinearMap.fderiv]
    refine ((congrArg norm (h Δ).1).ge.trans (aux_lem_19690 aux_sym_6589 Δ i j)).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀
      (lt_min (aux_lt_lem_600 aux_sym_6589 _) (aux_lt_lem_600 aux_sym_6589 _)).le (min_le_right _ _) 2).trans ?_) (aux_le_lem_1545 v Δ))
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [(aux_le_lem_5009 g).1])

theorem aux_le_lem_4464 {D : aux_sym_3628 g} (hD : ∀ i j, ‖D i j‖ ≤ 1 / aux_sym_6 g) {x e : Fin g → ℂ} {t : ℝ} (h : ∀ j, x j = e j - ∑ k, x k * D k j)
    (he : ∀ j, ‖e j‖ ≤ t) (j : Fin g) : ‖x j‖ ≤ 2 * t := by
  have : Nonempty (Fin g) := ⟨j⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => ‖x j‖
  have a := (congrArg norm (h m)).le.trans (norm_sub_le_of_le (he m)
    (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (hm k) (hD k m)))
  have b : g * (1 / aux_sym_6 g : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith [(aux_le_lem_5009 g).1])]; linarith [(aux_le_lem_5009 g).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  nlinarith [hm j, norm_nonneg (x m)]

theorem det_lem_62 {A : complexDef_360 g → aux_sym_3628 g} (h : ∀ i j, AnalyticAt ℂ (fun u => A u i j) v) : AnalyticAt ℂ (fun u => (A u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem det_ne_zero_lem_18 {D : complexDef_360 g → aux_sym_3628 g} (h : ∀ i j, aux_sym_4952 v (1 / aux_sym_6 g) fun u => D u i j) :
    (1 + D v).det ≠ 0 ∧ ∀ i j, aux_sym_4952 v 2 fun u => (1 + D u)⁻¹ i j := by
  have hD := fun i j => (h i j).2.1
  have d0 : (1 + D v).det ≠ 0 := fun e => by
    obtain ⟨x, x0, hx⟩ := exists_vecMul_eq_zero_iff.2 e
    rw [vecMul_add, vecMul_one] at hx
    exact x0 (funext fun j => norm_le_zero_iff.1 ((aux_le_lem_4464 hD (e := 0) (t := 0)
      (fun j => eq_sub_of_add_eq (congrFun hx j)) (by simp) j).trans_eq (mul_zero 2)))
  have a1 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u) i j) v := fun i j => analyticAt_const.add (h i j).1
  have a2 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u)⁻¹ i j) v := fun i j => by
    have e : ∀ A : aux_sym_3628 g, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
    refine (((det_lem_62 a1).inv d0).mul (det_lem_62 (A := fun u => (1 + D u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
      (Eventually.of_forall fun u => e _)
    by_cases h : a = j
    · exact (analyticAt_const (v := (Pi.single i 1 : Fin g → ℂ) b)).congr
        (Eventually.of_forall fun u => (updateRow_apply.trans (if_pos h)).symm)
    · exact (a1 a b).congr (Eventually.of_forall fun u => (updateRow_apply.trans (if_neg h)).symm)
  have e : ∀ i j, (fun u => (1 + D u)⁻¹ i j) =ᶠ[𝓝 v] fun u => (1 : aux_sym_3628 g) i j - ∑ k, (1 + D u)⁻¹ i k * D u k j := fun i j =>
    ((det_lem_62 a1).continuousAt.eventually_ne d0).mono fun u hu => by
      have := nonsing_inv_mul _ hu.isUnit
      rw [Matrix.mul_add, Matrix.mul_one] at this
      exact eq_sub_of_add_eq (congrFun (congrFun this i) j)
  have b : ∀ i j, ‖(1 + D v)⁻¹ i j‖ ≤ 2 := fun i j => (aux_le_lem_4464 hD (t := 1) (fun j => (e i j).eq_of_nhds)
    (fun j => by rw [one_apply]; split_ifs <;> simp) j).trans_eq (mul_one 2)
  refine ⟨d0, fun i j => ⟨a2 i j, b i j, fun Δ => aux_le_lem_4464 hD (x := fun j => fderiv ℂ (fun u => (1 + D u)⁻¹ i j) v Δ)
    (e := fun j => -∑ k, (1 + D v)⁻¹ i k * fderiv ℂ (fun u => D u k j) v Δ) (fun j => ?_) (fun j => ?_) j⟩⟩
  · rw [(((HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (a2 i k).differentiableAt.hasFDerivAt.fun_mul
      (h k j).1.differentiableAt.hasFDerivAt).const_sub _).congr_of_eventuallyEq (e i j)).fderiv]
    simp [Finset.sum_add_distrib, mul_comm, sub_eq_add_neg, add_comm]
  · rw [norm_neg]
    refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (b i k) ((h k j).2.2 Δ)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left (aux_le_lem_1545 v Δ) (div_le_one_of_le₀ (by linarith [(aux_le_lem_5009 g).2]) (Nat.cast_nonneg _))

theorem aux_lem_32443 (aux_sym_7527 : convexComplexExpDef) : TM := fun g _ _ _ _ => ⟨fun z _ _ => aux_sym_4952.const z, fun i j _ aux_sym_6589 => aux_lem_31922 aux_sym_6589 i j,
  fun h => ⟨fun e v aux_sym_6589 => aux_sym_4952.mono (h v aux_sym_6589) (e v aux_sym_6589), fun e v aux_sym_6589 => aux_sym_4952.congr (h v aux_sym_6589)
    (e.eventuallyEq_of_mem ((aux_sym_7527 g).2.2.2.2.1.mem_nhds aux_sym_6589)), fun h' => ⟨fun v aux_sym_6589 => aux_sym_4952.add (h v aux_sym_6589) (h' v aux_sym_6589),
      fun v aux_sym_6589 => aux_sym_4952.mul (h v aux_sym_6589) (h' v aux_sym_6589)⟩, fun e => ⟨fun v aux_sym_6589 => aux_sym_4952.aux_decl_130 (h v aux_sym_6589) (e v aux_sym_6589),
        fun v aux_sym_6589 => aux_sym_4952.aux_decl_95 (h v aux_sym_6589) (e v aux_sym_6589)⟩⟩,
  fun _ h => ⟨fun v aux_sym_6589 => (det_ne_zero_lem_18 fun i j => h i j v aux_sym_6589).1, fun i j v aux_sym_6589 => (det_ne_zero_lem_18 fun i j => h i j v aux_sym_6589).2 i j⟩⟩

end aux_sym_3620.E
