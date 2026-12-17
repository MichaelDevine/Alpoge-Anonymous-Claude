import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq2
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open MvPolynomial AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 aux_sym_9917 AuxNs6689
open scoped Matrix
variable {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ}

theorem AuxNs6689.aux_lem_260 (s : aux_sym_4990 W) (c : aux_sym_6119 (Fin h) 4 → ℂ) (z : ∀ v, ∑ b, c b * aux_sym_317 4 W v b = 0) (b : aux_sym_6119 (Fin h) 4) : c b = 0 := by
  have z' : ∀ w, ∑ b, c b * AuxNs2092.K.aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 W) w = 0 := fun w => by
    have := z ((((4 : ℕ) : ℝ))⁻¹ • w)
    simp only [aux_sym_317, smul_inv_smul₀ (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)] at this
    exact this
  let χ : aux_sym_6119 (Fin h) 4 → Multiplicative ((Fin h → ℤ) × (Fin h → ℤ)) →* ℂ := fun b =>
    { toFun := fun l => ex ((2 * sym (aux_sym_283 b) (aux_sym_5846 l.toAdd) : ℝ) : ℂ)
      map_one' := by
        have : sym (aux_sym_283 b) (0 : V (Fin h)) = 0 := by simp [sym]
        rw [toAdd_one, aux_eq_zero_lem_1117, this, mul_zero, Complex.ofReal_zero, aux_eq_lem_5043]
      map_mul' := fun l l' => by rw [toAdd_mul, aux_lem_8507, aux_eq_lem_11325, mul_add, Complex.ofReal_add, aux_lem_32162] }
  have inj : Function.Injective χ := fun b b' q => by
    have k : ∀ l, ∃ m : ℤ, sym (aux_sym_283 b) (aux_sym_5846 l) - sym (aux_sym_283 b') (aux_sym_5846 l) = m := fun l => eq_of_complex_lem_481 (mul_right_cancel₀ (aux_ne_zero_lem_866 ((2 * sym (aux_sym_283 b') (aux_sym_5846 l) : ℝ) : ℂ)) (by
      rw [one_mul, ← aux_lem_32162, ← Complex.ofReal_add, ← mul_add, sub_add_cancel]
      exact DFunLike.congr_fun q (Multiplicative.ofAdd l)))
    have f : ∀ (u u' : Fin 4) (m : ℤ), ((u : ℕ) : ℝ) / (4 : ℕ) - ((u' : ℕ) : ℝ) / (4 : ℕ) = m → u = u' := fun u u' m a => by
      have : ((u : ℕ) : ℝ) - (u' : ℕ) = 4 * m := by push_cast at a; linarith
      have : ((u : ℕ) : ℤ) - (u' : ℕ) = 4 * m := by exact_mod_cast this
      omega
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨m, a⟩ := k (0, Pi.single i 1)
      rw [aux_eq_lem_9316] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, sub_zero] at a
      exact f _ _ m a
    · obtain ⟨m, a⟩ := k (Pi.single i 1, 0)
      rw [aux_eq_lem_1092] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, zero_sub, neg_sub_neg] at a
      exact (f _ _ m a).symm
  obtain ⟨w, hw⟩ := (aux_ne_zero_lem_485 s (aux_sym_283 b)).nonempty
  have a := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) (fun b => c b * AuxNs2092.K.aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 W) w) (funext fun l => by
    have q := z' (w + aux_sym_5846 l.toAdd)
    simp only [complex_eq_lem_250 s] at q
    refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (l.toAdd.1 ⬝ᵥ l.toAdd.2) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) (aux_ne_zero_lem_866 (-(sym (aux_sym_5846 l.toAdd) w : ℝ)))) ?_
    rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero, ← q]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * (c b * AuxNs2092.K.aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 W) w * ex ((2 * sym (aux_sym_283 b) (aux_sym_5846 l.toAdd) : ℝ) : ℂ)) = _
    ring) b
  exact (mul_eq_zero.1 a).resolve_right (mul_ne_zero (aux_ne_zero_lem_866 _) (add_comm (aux_sym_283 b) w ▸ hw))

theorem aux_sym_8771 (aux_sym_9317 : aux_sym_3085.auxDef_9049) : aux_sym_3085.auxDef_5954 := by
  intro h e W c₀ ε θ aux_sym_5355 T _ x τ ρ aux_sym_8060
  have s := aux_sym_5355.sg
  obtain ⟨π, hπ⟩ := s.aux_lem_29120
  have aux_sym_6786 : ∀ z, ∃ v, aux_sym_5201 W v = z := fun z => hπ ▸ π.surjective z
  have aux_sym_4521 : AnalyticOnNhd ℂ (aux_sym_7047 4 W) Set.univ :=
    complex_of_matrix_deriv_lem_6 (Ω := fun _ => W) (z := fun u => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => s) 4
  have aux_sym_10462 : ∀ a (v : V (Fin h)), ρ a = v → ∃ t : ℂ, t ≠ 0 ∧ aux_sym_317 4 W v = t • (e ∘ x a) := fun a v q => (aux_sym_8060.val a v q).imp fun t k =>
    ⟨fun z => s.aux_ne_zero_lem_1108 (m := 4) (by decide) (by decide) v (by rw [k, z, zero_smul]), k⟩
  have up : ∀ a (q : Q), ∃ (t : ℂ) (v : V (Fin h)), e ∘ (q • x a) = t • aux_sym_317 4 W v := fun a q => by
    obtain ⟨v, aux_sym_6589⟩ := QuotientAddGroup.mk_surjective (ρ a)
    obtain ⟨t, t0, k⟩ := aux_sym_10462 a v aux_sym_6589.symm
    refine ⟨e q * t⁻¹, v, ?_⟩
    rw [k, mul_smul, inv_smul_smul₀ t0]
    exact funext fun i => map_mul e q (x a i)
  have aux_sym_8177 : DenseRange (aux_sym_152 : aux_sym_9092 (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
  have aux_sym_7754 : ∀ P, AuxNs6466 x P ↔ ∀ (t : ℂ) z, eval₂ e (t • aux_sym_7047 4 W z) P = 0 := fun P => ⟨fun q t z => by
    obtain ⟨v, rfl⟩ := aux_sym_6786 z
    have aux_sym_1771 : Continuous fun v => eval₂ e (t • aux_sym_7047 4 W (aux_sym_5201 W v)) P :=
      (aux_sym_5420 e (Y := fun z => t • aux_sym_7047 4 W z) (fun p _ => (aux_sym_4521 p trivial).const_smul (c := t)) P).continuous.comp (hπ ▸ π.continuous : Continuous (aux_sym_5201 W))
    refine aux_sym_8177.induction_on v (isClosed_eq aux_sym_1771 continuous_const) fun a => ?_
    obtain ⟨u, -, k⟩ := aux_sym_10462 _ _ (aux_sym_8060.tor a)
    rw [s.aux_eq_lem_3278] at k
    rw [(eq_inv_smul_iff₀ (aux_ne_zero_lem_866 _)).2 k, smul_smul, smul_smul]
    exact all e _ P (q _) _, fun q a u => e.injective (by
    obtain ⟨t, v, k⟩ := up a u
    rw [ev, k, s.aux_eq_lem_3278, smul_smul, q, map_zero])⟩
  refine ⟨fun P P' q => (aux_sym_4779 e aux_sym_4521 P P' ((aux_sym_7754 _).1 q)).imp (aux_sym_7754 _).2 (aux_sym_7754 _).2, fun P q p => ?_, fun P P' n c nz hc q => ?_⟩
  · obtain ⟨c, rfl⟩ := AuxNs6689.aux_sym_62 p
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(map_eq_zero e).1 (aux_lem_260 s (fun b => e (c b)) (fun v => ?_) b), map_zero, zero_mul]
    have := (aux_sym_7754 _).1 q (ex ((4 : ℕ) ^ 2 * (aux_sym_822 v.1 ⬝ᵥ aux_sym_5201 W v))) (aux_sym_5201 W v)
    rw [← s.aux_eq_lem_3278, eval₂_sum] at this
    simpa only [eval₂_mul, eval₂_C, eval₂_X] using this
  obtain ⟨d, r, r1, r2⟩ := aux_sym_110 e (aux_sym_9317 h) aux_sym_4521 P P' n c (fun a => nz ((aux_sym_7754 _).2 a)) hc ((aux_sym_7754 _).1 q)
  obtain ⟨R, hR⟩ : ∃ R : V (Fin h) → ℂ, R = fun v => ex ((4 : ℕ) ^ 2 * (aux_sym_822 v.1 ⬝ᵥ aux_sym_5201 W v)) * r (aux_sym_5201 W v) := ⟨_, rfl⟩
  have aux_sym_6736 : ∀ (t : ℂ) v, eval₂ e (t • aux_sym_317 4 W v) P = R v * (t * eval₂ e (t • aux_sym_317 4 W v) P') := fun t v => by
    rw [s.aux_eq_lem_3278, smul_smul, r2, hR]; ring
  have aux_sym_491 : Continuous R := aux_sym_8435.continuous_lem_6 (Ω := W) (k := 16) ⟨r, r1, fun v => by rw [hR]; beta_reduce; congr 3; norm_num⟩
  have aux_sym_7689 : ∀ l v, R (v + aux_sym_5846 l) = ex ((4 : ℕ) ^ 2 * sym v (aux_sym_5846 l)) * R v := fun l => by
    have c1 : Continuous fun v : V (Fin h) => ex ((4 : ℕ) ^ 2 * sym v (aux_sym_5846 l)) := by unfold ex sym dotProduct; fun_prop
    refine congrFun (Continuous.ext_on (d.preimage π.toHomeomorph.isOpenMap) (show Continuous fun v => R (v + aux_sym_5846 l) by fun_prop) (c1.mul aux_sym_491) fun v m => ?_)
    obtain ⟨t, m⟩ := m
    have m : t * eval₂ e (t • aux_sym_7047 4 W (aux_sym_5201 W v)) P' ≠ 0 := by rw [← hπ]; exact m
    rw [(eq_inv_smul_iff₀ (aux_ne_zero_lem_866 _)).2 (s.aux_eq_lem_3278 4 v).symm, smul_smul] at m
    have aux_sym_5270 := aux_ne_zero_lem_866 ((4 : ℕ) ^ 2 * sym v (aux_sym_5846 l))
    have t0 := mul_ne_zero (left_ne_zero_of_mul m) (inv_ne_zero (aux_ne_zero_lem_866 ((4 : ℕ) ^ 2 * (aux_sym_822 v.1 ⬝ᵥ aux_sym_5201 W v))))
    have m' := right_ne_zero_of_mul m
    generalize t * (ex ((4 : ℕ) ^ 2 * (aux_sym_822 v.1 ⬝ᵥ aux_sym_5201 W v)))⁻¹ = u at t0 m'
    have a := aux_sym_6736 (u * (ex ((4 : ℕ) ^ 2 * sym v (aux_sym_5846 l)))⁻¹) (v + aux_sym_5846 l)
    rw [s.aux_eq_lem_8871 (by decide), mul_smul, inv_smul_smul₀ aux_sym_5270, aux_sym_6736, ← mul_assoc, ← mul_assoc, mul_left_inj' m', mul_comm u, ← mul_assoc, mul_left_inj' t0] at a
    show R (v + aux_sym_5846 l) = _ * R v
    rw [a, mul_comm, inv_mul_cancel_right₀ aux_sym_5270]
  have aux_sym_9620 : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.aux_decl_369 (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : aux_sym_5201 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • aux_sym_5201 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : aux_sym_822 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • aux_sym_822 a.1 := funext fun i => by simp [aux_sym_822]
      rw [hR]
      beta_reduce
      rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ aux_sym_9620, aux_sym_7689, ← mul_assoc, ← aux_lem_32162, aux_eq_lem_6377, aux_eq_lem_6377, aux_eq_lem_2536 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, aux_eq_lem_5043, one_mul]) _ _ ?_
      push_cast
      ring
  have aux_sym_4211 : ∀ v, R v = ∑ b, γ b * aux_sym_317 4 W v b := fun v => by
    have := congrFun hγ (((4 : ℕ) : ℝ) • v)
    rw [inv_smul_smul₀ aux_sym_9620, Finset.sum_apply] at this
    exact this
  obtain ⟨p, hp⟩ := aux_sym_2932 e
  refine ⟨∑ b, C (p (γ b)) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ _, fun a u => ?_⟩
  obtain ⟨t, v, k⟩ := up a u
  have g : e (eval (u • x a) P) = ∑ b, γ b * e ((u • x a) b * eval (u • x a) P') := by
    rw [ev, k, aux_sym_6736, ← k, ← ev, aux_sym_4211, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, show e ((u • x a) b) = t * aux_sym_317 4 W v b from congrFun k b]
    ring
  rw [map_sub, map_mul, map_sum, ← (hp (eval _ P)).1, g, map_sum, Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [(hp _).2, map_mul, eval_C, eval_X, mul_assoc]

end aux_sym_3085.P
