import Proofs.Polynomial.PolyMatrixDet91
import Proofs.Matrix.MatrixLinearMapSubgroupMem
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.H
open Matrix Complex Filter Topology
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364 auxDef_10560 aux_sym_4497 aux_sym_5701 aux_sym_9538)
open N (AuxNs120 complexDef_122)
open N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4)
open aux_sym_10665.Y (aux_sym_489 aux_lem_340 aux_sym_8472 aux_lem_30529 aux_lem_12298 of_complex_lem_42 norm_eq_of_complex_lem_15 aux_eq_lem_1009 mem_of_subalgebra_complex_lem_2 aux_eq_lem_5899 complex_analytic_of_eventually_lem_3 aux_sym_9676)
open aux_sym_10665.P (aux_sym_8275 aux_eq_lem_10405 aux_sym_4150)
open U
open scoped N.aux_sym_10325

theorem aux_lem_14866 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

variable {D : AuxStruct54} {x h : aux_sym_3583 D.n ℝ} {f : aux_sym_3583 D.n ℝ → ℂ} {k M : ℕ} {P : aux_sym_5527 D.n} {T : ℝ}
theorem norm_le_lem_103 (T : ℝ) (M0 : 0 < M) : ∃ R, ∀ x P, aux_sym_7659 D x P T → ∃ γ ∈ D.aux_sym_5807 M, ‖aux_sym_47 γ x‖ ≤ R := by
  by_cases t : 2 ≤ T
  swap
  · exact ⟨0, fun x P s => absurd s.2.1 t⟩
  have aux_sym_1090 : (0 : ℤ) < M := by exact_mod_cast M0
  obtain ⟨S, -, h⟩ := aux_sym_205 le_rfl t (A := {p : aux_sym_3583 D.n ℝ × aux_sym_5527 D.n // aux_sym_7659 D p.1 p.2 T}) (·.1.1) (·.1.2) (·.2)
    (fun a (i : Fin D.n × Fin D.n) => ((a.1.2.1 i.1 i.2 % M : ℤ) : ℝ)) (N := fun _ => M) (fun _ => M.cast_nonneg) fun a i => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ aux_sym_1090.ne')).trans_le (Int.emod_lt_of_pos _ aux_sym_1090).le
  refine ⟨∑ a ∈ S, ∑ i, T ^ (D.n + aux_sym_2758 D.n) * ‖aux_sym_490 a.1.2 i‖, fun x P s => ?_⟩
  obtain ⟨a, m, g, e⟩ := h ⟨(x, P), s⟩
  refine ⟨_, Subgroup.subset_closure ⟨aux_lem_7335 g, fun p q => ?_⟩, le_trans ?_ (Finset.single_le_sum
    (f := fun a : {p : aux_sym_3583 D.n ℝ × aux_sym_5527 D.n // aux_sym_7659 D p.1 p.2 T} => ∑ i, T ^ (D.n + aux_sym_2758 D.n) * ‖aux_sym_490 a.1.2 i‖) (fun _ _ => by positivity) m)⟩
  · rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (Int.cast_injective (aux_eq_lem_14693 ⟨_, rfl⟩ ⟨_, rfl⟩ (e (p, k)))).symm) _
  rw [← (aux_sym_490 a.1.2).sum_repr (aux_sym_47 _ x)]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (congrArg abs (aux_eq_lem_15972 x i)).trans_le (aux_sym_1303 t (s.aux_sym_1184 le_rfl ((aux_le_lem_5906 (L.aux_sym_10142 s.1)).trans (aux_le_lem_5953 le_rfl t)) i) le_rfl)
theorem aux_eq_lem_8667 (h : D.AuxStruct153 M k f) {γ} (i : γ ∈ D.aux_sym_5807 M) (m : x ∈ D.X) : aux_sym_2804 D k f (aux_sym_47 γ x) = aux_sym_2804 D k f x :=
  aux_eq_lem_3502 (aux_lem_7335 i) m (by rw [h.2 γ i x m, norm_mul, norm_pow]; rfl)
theorem aux_le_lem_8815 (T : ℝ) (M0 : 0 < M) (h : D.AuxStruct153 M k f) : ∃ C, ∀ x P, aux_sym_7659 D x P T → aux_sym_2804 D k f x ≤ C := by
  obtain ⟨R, r⟩ := norm_le_lem_103 (D := D) T M0
  obtain ⟨A, e, b⟩ := h.1.2
  refine ⟨|A| * (1 + R) ^ e, fun x P s => ?_⟩
  obtain ⟨γ, i, l⟩ := r x P s
  have m := aux_sym_10665.P.aux_sym_9938 (aux_lem_7335 i) s.1
  exact (aux_eq_lem_8667 h i s.1).ge.trans ((aux_sym_9458 m).trans ((b _ m).trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg A))))
theorem aux_decl_657 (s : aux_sym_7659 D x P T) {Z : aux_sym_3583 D.n ℝ} {ρ : ℝ} (z : 𝐐[D, x] Z Z ≤ ρ) (m : aux_sym_3392 Z *ᵥ x ∈ D.X) :
    aux_sym_7659 D (aux_sym_3392 Z *ᵥ x) P ((1 + 8 * (D.n * (1 + ρ) ^ 2)) * T) := by
  have C := aux_sym_1771 s.1
  have aux_sym_9724 := (C.aux_sym_4426 Z).trans z
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have t := s.2.1
  have aux_sym_5270 := aux_le_lem_5906 (L.aux_sym_10142 s.1)
  have aux_sym_5336 := (C.aux_decl_381 Z x).trans (mul_le_mul z aux_sym_5270 (C.aux_sym_4426 x) aux_sym_9724)
  have aux_sym_5555 := (C.aux_decl_381 Z _).trans (mul_le_mul z aux_sym_5336 (C.aux_sym_4426 _) aux_sym_9724)
  have aux_sym_3657 := C.aux_lem_21772 (x + ⁅Z, x⁆) ((2⁻¹ : ℝ) • ⁅Z, ⁅Z, x⁆⁆)
  rw [← aux_eq_lem_4001, N.A.aux_eq_lem_14344] at aux_sym_3657
  refine ⟨m, by nlinarith [mul_nonneg n0 (sq_nonneg (1 + ρ))], fun i => (aux_sym_158 C _ _).trans (mul_le_mul ?_ (s.2.2 i) (C.aux_sym_4426 _)
    (by positivity))⟩
  linarith [C.aux_lem_21772 x ⁅Z, x⁆, mul_nonneg aux_sym_9724 n0, mul_nonneg aux_sym_9724 (mul_nonneg aux_sym_9724 n0)]
theorem norm_le_lem_128 (T ρ : ℝ) (M0 : 0 < M) (h : D.AuxStruct153 M k f) : ∃ C, ∀ x P (a : D.AuxNs3719) c (s : ℝ), aux_sym_7659 D x P T →
    (∀ j, 𝐐[D, x] (aux_sym_3459 (a.N j)) (aux_sym_3459 (a.N j)) ≤ ρ) → ‖aux_sym_1963 a c k f x s‖ ^ 2 * aux_decl_156 D x ^ k ≤ C := by
  obtain ⟨C, b⟩ := aux_le_lem_8815 ((1 + 8 * (D.n * (1 + D.n ^ 2 * ((2 * M) ^ 2 * |ρ|)) ^ 2)) * T) M0 h
  refine ⟨C ^ 2, fun x P a c s S q => ?_⟩
  have aux_sym_1090 : (0 : ℝ) < 2 * M := by positivity
  obtain ⟨γ, g1, g2, aux_sym_8244⟩ := aux_sym_9676 aux_sym_1524 a M fun j => ⌊s * c j / (2 * M)⌋
  have t := aux_lem_1224 a (fun j => s * c j - ⌊s * c j / (2 * M)⌋ * (2 * M)) S.1 1
  have t' := (aux_lem_12298 aux_sym_1524 S.1 (aux_lem_22736 _ _ _) t (aux_eq_lem_10405 g2).1).1 ((aux_eq_lem_10405 g2).2.2 _ t.1)
  rw [show aux_sym_364 D γ * G a _ _ = G a c s by
    rw [aux_sym_8244, G, G, ← (aux_sym_1524 D).2.1]
    exact congrArg (fun z => D.e2 (a.aux_sym_4347 z)) (funext fun j => by simp only [aux_sym_135, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  have e := norm_eq_lem_86 (f := f) (k := k) S.1 t'
  rw [ofReal_im, mul_zero, ofReal_zero, mul_zero, norm_eq_lem_141, aux_eq_lem_8667 h g1 t.1] at e
  refine e.trans_le (pow_le_pow_left₀ aux_le_lem_9931 (b _ P (aux_decl_657 S ?_ t.1)) 2)
  have m : (a.m : ℝ) ≤ D.n := by exact_mod_cast (by simpa using a.ind.fintype_card_le_finrank : a.m ≤ D.n)
  rw [one_smul]
  refine ((aux_sym_1771 S.1).card_sum_le_of_finset_lem_15 (A := (2 * M) ^ 2 * |ρ|) fun j _ => ?_).trans (by rw [Finset.card_fin]; gcongr)
  rw [N.A.aux_eq_lem_14344]
  exact mul_le_mul (pow_le_pow_left₀ (Int.sub_floor_div_mul_nonneg _ aux_sym_1090) (Int.sub_floor_div_mul_lt _ aux_sym_1090).le 2)
    ((q j).trans (le_abs_self ρ)) ((aux_sym_1771 S.1).aux_sym_4426 _) (sq_nonneg _)
variable (hx : x ∈ D.X)
include hx
theorem complex_norm_le_lem_33 {a : D.AuxNs3719} {c : aux_sym_3583 a.m ℝ} (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, complexDef_122 D (G a c ζ) x y) (hf : f ∈ D.aux_sym_4913) :
    ∃ (A : ℝ) (e : ℕ), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖aux_sym_1963 a c k f x ζ‖ ≤ A * (1 + ‖ζ‖) ^ e := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, _, c1, -⟩ := (aux_decl_458 D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c1 _ aux_sym_4150).2.2.2.2
  obtain ⟨B, b, aux_sym_9577, hB⟩ := aux_sym_10665.Y.norm_le_lem_110 a aux_decl_458
  have aux_sym_6713 := aux_lt_lem_1105 hx
  refine ⟨|A| * (1 + C * (B * (1 + ‖aux_sym_135 c‖) ^ b) ^ 2 / aux_decl_156 D x) ^ e / aux_decl_156 D x ^ k, b * 2 * e, fun ζ z => ?_⟩
  obtain ⟨y, t⟩ := T ζ z
  have aux_sym_5336 := aux_le_lem_3152 hx T le_rfl (mul_nonneg zero_le_two z)
  rw [ofReal_zero, mul_zero, norm_eq_lem_141] at aux_sym_5336
  have aux_sym_5555 : ‖aux_sym_1963 a c k f x ζ‖ * aux_decl_156 D x ^ k ≤ ‖f y‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, ← norm_eq_lem_86 hx t]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (pow_le_one₀ aux_sym_6713.le (aux_sym_5029 hx)) two_ne_zero).trans
      (pow_le_pow_left₀ aux_sym_6713.le aux_sym_5336 k)) (sq_nonneg _)) aux_le_lem_9931).2.trans (aux_sym_9458 t.1)
  have aux_sym_3657 := (hB (ζ • aux_sym_135 c) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖ζ • aux_sym_135 c‖ ≤ (1 + ‖aux_sym_135 c‖) * (1 + ‖ζ‖) by rw [norm_smul]; linarith [norm_nonneg ζ, norm_nonneg (aux_sym_135 c)]) b) aux_sym_9577)
  have aux_sym_9236 : ‖y‖ ≤ C * (B * (1 + ‖aux_sym_135 c‖) ^ b) ^ 2 / aux_decl_156 D x * (1 + ‖ζ‖) ^ (b * 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_6713, pow_mul, mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left aux_sym_5336 (norm_nonneg y)).trans ?_
    rw [← aux_sym_10146 hx t, ← mul_assoc]
    exact mul_le_mul (c1 y t.1).2.2.1 (pow_le_pow_left₀ (norm_nonneg _) aux_sym_3657 2) (sq_nonneg _) C0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_mul _ _ e, ← mul_pow]
  exact aux_sym_5555.trans ((hA y t.1).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ζ) : (1 : ℝ) ≤ 1 + ‖ζ‖) (n := b * 2)]) e) (by positivity) (abs_nonneg A)))
open L Finset in
theorem aux_sym_807 (m : h ∈ D.pp x) : ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → aux_sym_3583 D.n ℝ) (Y : aux_sym_3583 D.n ℝ), Lie.AuxStruct153 D.L x h τ κ ∧
    ad D.L ℝ (∑ j, κ j) *ᵥ Y = Y ∧ D.aux_sym_1065 (I • aux_sym_135 Y) x (NormedSpace.exp (ad D.L ℝ h) *ᵥ x) ∧
      ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.aux_sym_1065 (I • aux_sym_135 (σ • Y)) x y := by
  obtain ⟨s, e, l, -, aux_sym_9222, o', t2⟩ := aux_lem_7866 D x hx h m
  have p := aux_sym_10142 hx
  have o : aux_sym_9333 D.L x e := ⟨o'.aux_sym_1126, o'.aux_sym_5108, o'.sl2⟩
  obtain rfl : h = aux_sym_4240 D.L x e l := t2.trans (sum_congr rfl fun i _ => by rw [aux_decl_24, smul_smul, mul_comm]; rfl)
  refine ⟨s, l, fun a => aux_decl_24 D.L x (e a), ∑ i, (-2 * (Real.exp (l i) - 1)) • e i, ⟨rfl, fun a => ⟨(aux_sym_9222 a).1, fun z => (aux_sym_9222 a).2 ?_,
    aux_iff_lem_1629.2 (aux_lem_27353 p _), ?_⟩, fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ?_, ?_, fun σ z => ?_⟩
  · rw [← o.aux_sym_173 a, z, aux_eq_zero_lem_1359, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.aux_eq_lem_11369 p, mulVec_sub, o.aux_sym_173, o.aux_eq_lem_9998 p, mulVec_sub, mulVec_neg, o.aux_sym_173,
      o.aux_eq_lem_9998 p, neg_neg]
  · have := o.aux_sym_260 p (Pi.single a 1) (Pi.single a' 1)
    rwa [aux_eq_lem_10755, aux_eq_lem_10755] at this
  · rw [Lie.aux_sym_1028, Lie.aux_sym_1028, o.aux_eq_lem_11369 p, mulVec_sub, o.aux_decl_363 d, o.aux_eq_zero_lem_1891 p d, sub_self]
  · have := o.aux_eq_zero_lem_651 p (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [aux_sym_4240, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := o.aux_lem_311 fun _ => 1
    simp only [aux_sym_4240, one_smul] at this
    simp only [mulVec_sum, mulVec_smul, this]
  · obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 p) ((aux_lem_14953 (e := e) p l).sym p)
    have a := o.aux_sym_387 p _ c Real.exp
    simp only [← (aux_eq_lem_10596 c).1, Real.exp_neg, Real.exp_zero, one_smul] at a
    convert aux_lem_24183 D _ e (fun i => Real.exp (l i)) x hx o' fun i => Real.exp_pos _ using 1
    rw [a, aux_sym_3129, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.aux_sym_5344 D x = aux_sym_2332 D.L x from rfl]; module)
  · rw [show σ • ∑ i, (-2 * (Real.exp (l i) - 1)) • e i = ∑ i, (-2 * (1 + σ * (Real.exp (l i) - 1) - 1)) • e i from
      smul_sum.trans (sum_congr rfl fun i _ => by module)]
    exact ⟨_, aux_lem_24183 D _ e (fun i => 1 + σ * (Real.exp (l i) - 1)) x hx o' fun i => by
      linarith [mul_nonneg z (sub_nonneg.2 (Real.one_le_exp (aux_sym_9222 i).1.le))]⟩
omit hx

theorem aux_sym_2263 (aux_sym_783 : submoduleLogISupDef) : auxDef_13533 := fun D T M k f M0 hf => by
  obtain ⟨c₀, -, aux_sym_783⟩ := aux_sym_783 D.n
  obtain ⟨C, b⟩ := norm_le_lem_128 T (T ^ c₀) M0 hf
  refine ⟨√(C * ((2 ^ (D.n * 2)) ^ 2) ^ k), fun y x h S => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := log_eq_lem_75 S
  have hx := K.1
  obtain ⟨s, τ, κ, Y, F, e, t, u⟩ := aux_sym_807 hx S.pt.2.2.1
  obtain ⟨a, a1, a2⟩ := (aux_sym_783 D le_rfl T 1 y x h s τ κ one_pos S F).2.2.1
  obtain ⟨c, rfl⟩ : ∃ c, aux_sym_3093 a c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((a1.top Y).1 e)
  replace t : complexDef_122 D (G a c I) x y := by rw [G, eq_of_complex_lem_381, S.pt.2.2.2]; exact t
  replace u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, complexDef_122 D (G a c ζ) x y := fun ζ z => aux_sym_456 hx (by
    rw [G, eq_of_complex_lem_381, show (I * ζ.im) • aux_sym_135 (aux_sym_3093 a c) = I • aux_sym_135 (ζ.im • aux_sym_3093 a c) from funext fun i => by simp [aux_sym_135, mul_assoc]]
    exact u _ z)
  obtain ⟨A, e, g⟩ := complex_norm_le_lem_33 (k := k) hx u hf.1
  have aux_sym_6713 := aux_lt_lem_1105 hx
  have aux_sym_5270 := fun s => b x P a c s K fun j => aux_eq_lem_9594 x _ ▸ a2 j
  have aux_sym_5336 := pow_le_pow_left₀ (norm_nonneg _) (aux_lem_14866 (M := √(C / aux_decl_156 D x ^ k))
    (fun ζ z => (u ζ z).elim fun _ t => (complex_analytic_lem_136 hx t hf.1.1).differentiableAt) g fun s =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (aux_sym_5270 s))) 2
  have C0 : 0 ≤ C := le_trans (by positivity) (aux_sym_5270 0)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at aux_sym_5336
  have aux_sym_5555 := norm_le_of_complex_lem_155 hx (S := {ζ | 0 ≤ ζ.im}) u (u := I * (2 * I.im : ℝ)) (v := I) (t := 2⁻¹) (by norm_num) (by norm_num) fun r m => by
    have m : r.im < 0 := not_le.1 m
    have k := norm_add_le (I - r) I
    have k' := (le_abs_self _).trans (abs_im_le_norm (I - r))
    rw [sub_im, I_im] at k'
    rw [norm_I] at k
    rw [show I * (2 * I.im : ℝ) - r = I - r + I by rw [I_im]; push_cast; ring]
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at aux_sym_5555
  have aux_sym_3657 := aux_eq_lem_4576 hx t
  have aux_sym_6612 : 0 ≤ aux_sym_7793 D y x := div_nonneg (mul_pos (aux_lt_lem_1105 t.1) aux_sym_6713).le (sq_nonneg _)
  have aux_sym_9236 : ‖aux_sym_5771 a c x (I * (2 * I.im : ℝ))‖ * aux_sym_7793 D y x ≤ aux_decl_156 D x * (2 ^ (D.n * 2)) ^ 2 :=
    le_of_mul_le_mul_right (by
      rw [mul_assoc, aux_sym_3657, mul_left_comm, mul_assoc, ← mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) aux_sym_5555 2) aux_sym_6713.le) (pow_pos (norm_pos_iff.2 (aux_ne_zero_lem_104 hx t)) 2)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← norm_eq_lem_86 hx t, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) aux_sym_9236 k) (sq_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right aux_sym_5336 (by positivity)

end aux_sym_6671.aux_sym_10278.H
