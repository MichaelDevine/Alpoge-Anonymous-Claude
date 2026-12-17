import Mathlib
import Proofs.Measure.MeasureFinrankDeriv
import Proofs.Finrank.FinrankComplexDerivMem

set_option autoImplicit false

namespace aux_sym_3620.aux_sym_10360

open AuxNs1566.K AuxNs1566.K.AuxNs2291 AuxNs1566.K.MatrixDetNs42 AuxNs1566.K.AuxNs5645 Set Module Function
open AuxNs6402 (aux_sym_6047 W pull aux_sym_10453)

noncomputable def aux_sym_283 (t : Bool) : ℂ →L[ℝ] ℝ := cond t Complex.imCLM Complex.reCLM

theorem aux_sym_3047 (t : Bool) (z : ℂ) : ‖aux_sym_283 t z‖ ≤ ‖z‖ := by
  cases t; exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

variable {n : ℕ} {r : Type}

noncomputable def θ : (Fin n → Matrix r r ℂ) ≃ₗ[ℝ] (Fin n × r × r × Bool → ℝ) where
  toFun A q := aux_sym_283 q.2.2.2 (A q.1 q.2.1 q.2.2.1)
  map_add' A B := funext fun q => map_add (aux_sym_283 q.2.2.2) _ _
  map_smul' c A := funext fun q => map_smul (aux_sym_283 q.2.2.2) c _
  invFun v i := Matrix.of fun a a' => ⟨v (i, a, a', false), v (i, a, a', true)⟩
  left_inv _ := rfl
  right_inv v := funext fun ⟨_, _, _, t⟩ => by cases t <;> rfl

variable [Fintype r]

theorem aux_sym_1580 {A : Fin n → Matrix r r ℂ} {t : ℝ} (h0 : 0 ≤ t) (h : ∀ i a a', ‖A i a a'‖ ≤ t) : ‖θ A‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg h0).2 fun _ => (aux_sym_3047 _ _).trans (h _ _ _)

theorem aux_lem_32909 {y : ℝ} (hy : 4 * Fintype.card r ≤ y) :
    ∃ m : (Fin n × r × r × Bool → ℝ) →L[ℝ] (Fin n × r × r × Bool → ℝ) →L[ℝ] Fin n × r × r × Bool → ℝ,
      (∀ A B, m (θ A) (θ B) = θ (A * B)) ∧ ∀ u v, ‖m u v‖ ≤ y * ‖u‖ * ‖v‖ := by
  have s : ∀ (u : Fin n × r × r × Bool → ℝ) i a a', ‖θ.symm u i a a'‖ ≤ 2 * ‖u‖ := fun u i a a' =>
    (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (norm_le_pi_norm u _) (norm_le_pi_norm u _)).trans (two_mul _).ge)
  have b : ∀ u v : Fin n × r × r × Bool → ℝ, ‖θ (θ.symm u * θ.symm v)‖ ≤ y * ‖u‖ * ‖v‖ := fun u v =>
    le_trans (aux_sym_1580 (t := 4 * Fintype.card r * ‖u‖ * ‖v‖) (by positivity) fun i a a' => by
      rw [Pi.mul_apply, Matrix.mul_apply]
      refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (s u i a k) (s v i k a')).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring) (by gcongr)
  exact ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => θ (θ.symm u * θ.symm v))
    (fun _ _ _ => by rw [map_add, add_mul, map_add]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [map_add, mul_add, map_add]) fun _ _ _ => by rw [map_smul, mul_smul_comm, map_smul]) y b,
    fun _ _ => rfl, b⟩

theorem aux_lem_12314 : aux_sym_556 := by
  intro I _ _ L L' c b r μ _ _ _ G G' Ω ψ hb hc h hL hr hμ aux_sym_6872 h_step_28977 aux_sym_3888 bG h_step_49657 aux_sym_2926 hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := aux_sym_2364 (hb.trans h1)
  have aux_sym_7269 : AuxNs1566.aux_sym_6058 (2 ^ S) := Nat.pow_le_pow_right (n := 2) two_pos (hb.trans h1)
  have e1 : AuxNs1566.aux_sym_8248 (c + 4) S = AuxNs1566.aux_sym_8248 (c + 2 + 1) (2 ^ S) := (AuxNs1566.aux_eq_lem_8616 (c + 3) 1 S).symm
  generalize 2 ^ S = y at a aux_sym_7269 e1
  have s : S * (S * (S * 2)) + S * S + 4 * S ≤ y := by
    nlinarith [show S ^ 4 = S * (S * (S * S)) by ring, Nat.mul_le_mul_right (S * (S * S)) (hb.trans h1),
      Nat.mul_le_mul_right (S * S) (hb.trans h1), Nat.mul_le_mul_right S (hb.trans h1)]
  have h_step_41716 : (b : ℝ) ≤ y := Nat.cast_le.2 (by omega)
  have aux_sym_829 := fun f hf => (hL f hf).1
  obtain ⟨m, m1, aux_sym_1112⟩ := aux_lem_32909 (n := n) (r := r) (y := y) (by exact_mod_cast (by omega))
  obtain ⟨F, f1, -, aux_sym_2616⟩ := eq_zero_of_complex_finset_lem_5 hE aux_sym_829 (fun p => aux_sym_6872 p.1 p.2) e (fun x => θ fun i => G (x ∘ fun j => e (i, j)))
    (fun i p => ⟨Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.proj (i, p.1, p.2, false)).prod
      (.proj (i, p.1, p.2, true))), fun _ => rfl⟩) hH hP
  have cG : ∀ i a a', ContDiff ℝ 1 fun x : κ → ℝ => G (x ∘ fun j => e (i, j)) a a' := fun i a a' =>
    (aux_sym_6872 a a' 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  have cc : ContDiff ℝ 1 fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j)) :=
    contDiff_pi.2 fun q => (aux_sym_283 q.2.2.2).contDiff.comp (cG _ _ _)
  have aux_sym_7769 : ∀ x ζ : κ → ℝ, fderiv ℝ (fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j))) x ζ = θ fun i => Matrix.of
      fun a a' => fderiv ℝ (fun y => G y a a') (x ∘ fun j => e (i, j)) (ζ ∘ fun j => e (i, j)) := fun x ζ => funext fun q => by
    rw [deriv_eq_lem_7 (cc.differentiable one_ne_zero x), HasFDerivAt.fderiv
      (f := fun x : κ → ℝ => θ (fun i => G (x ∘ fun j => e (i, j))) q) ((aux_sym_283 q.2.2.2).hasFDerivAt.comp x
        ((cG q.1 q.2.1 q.2.2.1).differentiable one_ne_zero x).hasFDerivAt)]
    exact congrArg (aux_sym_283 q.2.2.2) (deriv_lem_6 (aux_sym_6872 _ _ 1) _ x ζ)
  have u1 : ∀ u, ∃ A, u = θ (n := n) (r := r) A := fun u => ⟨_, (θ.apply_symm_apply u).symm⟩
  refine (aux_sym_3240 (y := y) (b := fun M => AuxNs6402.aux_sym_8248 c (max M S)) (fun _ _ u => aux_le_lem_3308 le_rfl (max_le_max_right S u))
    ((aux_lem_20809.1 _ _ b _).1 y (by omega) (aux_lem_20196 (aux_lem_14436 e hL) (by omega))) (aux_lem_7467 h aux_sym_829 e h1 h3) (by omega) (by simp)
    (by omega) ?_ ?_ m (θ 1) (fun u v w => ?_) (fun u => ?_) (fun u => ?_) (aux_sym_1580 zero_le_one fun i a a' => ?_) aux_sym_1112 _
    (fun x => θ fun i => G' (x ∘ fun j => e (i, j)))
    (fun x ζ => θ fun i => ∑ j, ζ (e (i, j)) • Ω j (x ∘ fun j => e (i, j)))
    (fun (o : Option (Fin n × μ)) x => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) cc.contDiffOn
    (fun ζ => aux_lem_10107 fun q => ?_) ?_ (fun x _ => ⟨?_, ?_, aux_sym_1580 y.cast_nonneg fun i a a' => ((bG _).2 a a').1.trans h_step_41716,
      aux_sym_1580 y.cast_nonneg fun i a a' => ((bG _).2 a a').2.trans h_step_41716, ?_, fun ζ => ?_, fun ζ => ?_⟩) F
    (of_norm_lem_11 f1 (by omega)) ⟨P, le_rfl, aux_sym_2616⟩).trans ?_
  · have := Nat.mul_le_mul h3 (Nat.mul_le_mul (hr.trans h1) (Nat.mul_le_mul_right 2 (hr.trans h1)))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · have := Nat.mul_le_mul h3 (hμ.trans h1)
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    omega
  · obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, C, rfl⟩ := And.intro (u1 u) (And.intro (u1 v) (u1 w))
    rw [m1, m1, m1, m1, mul_assoc]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, mul_one]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, one_mul]
  · rw [Pi.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · refine .congr (fun x _ => ?_) (sum_lem_34 Finset.univ fun j => aux_lem_31517
      ((aux_lem_31108 e q.1 (h_step_28977 j q.2.1 q.2.2.1) (aux_sym_283 q.2.2.2)).mono (by omega)) (ζ (e (q.1, j))))
    exact ((congrArg (aux_sym_283 q.2.2.2) (Matrix.sum_apply _ _ _ _)).trans (map_sum _ _ _)).trans
      (Finset.sum_congr rfl fun j _ => map_smul (aux_sym_283 q.2.2.2) _ _)
  · rintro (_ | w)
    exacts [.mono y.zero_le (.const 0), (aux_lem_22960 e w.1 (h_step_49657 w.2).1).mono (by omega)]
  · exact (m1 _ _).trans (congrArg θ (funext fun i => (bG _).1))
  · exact (m1 _ _).trans (congrArg θ (funext fun i => mul_eq_one_comm.1 (bG _).1))
  · rintro (_ | w)
    exacts [abs_zero.le.trans y.cast_nonneg, ((h_step_49657 w.2).2 _).trans h_step_41716]
  · rw [m1]
    refine (aux_sym_7769 x ζ).trans (congrArg θ (funext fun i => Matrix.ext fun a a' => ?_))
    rw [Pi.mul_apply, Finset.mul_sum, Matrix.sum_apply]
    refine (sum_eq_of_norm_lem _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_smul_comm, Matrix.smul_apply, ← aux_sym_3888]
    rfl
  · obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option (Fin n × μ) =>
      |fderiv ℝ (fun x : κ → ℝ => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) x ζ|
    refine ⟨o, (aux_sym_7769 x ζ).symm ▸ aux_sym_1580 (by positivity) fun i a a' => (aux_sym_2926 _ _ a a').trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ => (congrArg abs (deriv_lem_6
      ((((AuxNs6402.A.aux_lem_12351.1 I L b b).2.2.2.2.2.2.2 hL).1 _ (h_step_49657 l).1).1 1) _ x ζ)).ge.trans (ho (some (i, l))))
      b.cast_nonneg).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul h1 (hμ.trans h1)).trans (by omega))) (abs_nonneg _)
  have aux_sym_3129 : 65536 ≤ y := aux_sym_7269
  have t1 : (y ^ 12) ^ y ≤ AuxNs1566.aux_sym_8248 2 y := AuxNs1566.aux_lem_23716 (k := 0) (c := 1) aux_sym_7269 (by norm_num)
    (AuxNs1566.up aux_sym_7269 (by norm_num) le_rfl) (pow_one _).ge
  have t2 : (y ^ 2) ^ (2 * y + 1) ≤ AuxNs1566.aux_sym_8248 2 y := AuxNs1566.aux_lem_23716 (k := 0) (c := 2) aux_sym_7269 (by norm_num)
    (AuxNs1566.up aux_sym_7269 (by norm_num) le_rfl) (show _ ≤ y ^ 2 by nlinarith)
  rw [aux_eq_lem_5002, aux_eq_lem_5002, e1]
  refine AuxNs1566.up (c := 2) aux_sym_7269 (by norm_num) ((Nat.mul_le_mul (t1.trans (AuxNs1566.aux_le_lem_2757 (by omega) y))
    ((AuxNs1566.aux_lem_19385 c (max_le t2 (le_trans (by omega) (AuxNs1566.aux_le_lem_8309 2 y)))).trans_eq (AuxNs1566.aux_eq_lem_8616 c 2 y))).trans (sq _).ge)

end aux_sym_3620.aux_sym_10360
