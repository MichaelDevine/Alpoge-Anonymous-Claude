import Proofs.MvPolynomial.MvpolyMatrixComplex55
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs
import Proofs.MvPolynomial.MvpolyMatrixLinIndep3
import Proofs.MvPolynomial.MvpolyMatrixDet71

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6580

open Complex Matrix AuxNs2092.K AuxNs4304 MvPolynomial

variable {g : ℕ}

def complexDef_651 (M : ℕ) (c : aux_sym_10374 g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def complexDef_46 (M : ℕ) (c : aux_sym_10374 g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem eq_of_matrix_complex_lem_70 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : aux_sym_10374 g M) :
    aux_sym_3667 M τ w c = ex (complexDef_651 M c ⬝ᵥ τ *ᵥ complexDef_651 M c +
      2 * (complexDef_651 M c ⬝ᵥ (w + complexDef_46 M c))) *
      aux_sym_153 τ (w + τ *ᵥ complexDef_651 M c + complexDef_46 M c) := by
  unfold aux_sym_3667 aux_sym_153
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← eq_of_complex_lem_376]
  unfold ex
  set a := complexDef_651 M c with ha
  set b := complexDef_46 M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [eq_of_complex_lem_972 hτ a (fun i => (n i : ℂ))]
  ring_nf

end aux_sym_5167.aux_sym_6953.AuxNs6580


noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6580

open Complex Matrix AuxNs2092.K AuxNs4304 MvPolynomial

variable {g : ℕ}

theorem aux_eq_lem_7998 {M : ℕ} (c : aux_sym_10374 g M) : aux_sym_822 (aux_sym_283 (n := Fin g) c).1 = complexDef_651 M c := by
  funext j; simp [aux_sym_822, aux_sym_283, complexDef_651]

theorem aux_eq_lem_9559 {M : ℕ} (c : aux_sym_10374 g M) : aux_sym_822 (aux_sym_283 (n := Fin g) c).2 = complexDef_46 M c := by
  funext j; simp [aux_sym_822, aux_sym_283, complexDef_46]

theorem eq_of_matrix_complex_lem_128 {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) :
    aux_sym_5201 Ω (aux_sym_283 c) = Ω *ᵥ complexDef_651 M c + complexDef_46 M c := by
  rw [aux_sym_5201, aux_eq_lem_7998, aux_eq_lem_9559]

theorem complex_lem_375 {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : Ω.IsSymm) (z : Fin g → ℂ)
    (c : aux_sym_10374 g m) :
    aux_sym_7047 m Ω z c = ex (-(complexDef_651 m c ⬝ᵥ complexDef_46 m c)) *
      aux_sym_3667 m Ω ((m : ℂ) • z) c := by
  rw [eq_of_matrix_complex_lem_70 h_step_54887, ← mul_assoc, ← eq_of_complex_lem_376, aux_sym_7047, aux_eq_lem_7998, eq_of_matrix_complex_lem_128]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem aux_lem_22775 {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (a : V (Fin g)) (c : aux_sym_10374 g N) :
    aux_sym_296 N Ω a c = ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a - complexDef_651 N c ⬝ᵥ complexDef_46 N c) *
      aux_sym_3667 N Ω (aux_sym_5201 Ω a) c := by
  rw [aux_eq_lem_13289 h, eq_of_matrix_complex_lem_70 h.1, ← mul_assoc, ← eq_of_complex_lem_376, aux_sym_79, aux_sym_4578, ← mul_assoc, ← eq_of_complex_lem_376]
  have hper : aux_sym_5201 Ω (a + aux_sym_283 c) = aux_sym_5201 Ω a + Ω *ᵥ complexDef_651 N c + complexDef_46 N c := by
    simp only [aux_sym_5201, Prod.fst_add, Prod.snd_add, aux_eq_lem_15126, mulVec_add, aux_eq_lem_7998, aux_eq_lem_9559]; abel
  have hs : ((sym (aux_sym_283 c) a : ℝ) : ℂ) = aux_sym_822 (aux_sym_283 (n := Fin g) c).1 ⬝ᵥ aux_sym_822 a.2 - aux_sym_822 (aux_sym_283 (n := Fin g) c).2 ⬝ᵥ aux_sym_822 a.1 := by
    simp [sym, aux_sym_822, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, aux_eq_lem_15126, aux_eq_lem_7998, aux_eq_lem_9559]
  set x := complexDef_651 N c
  set y := complexDef_46 N c
  simp only [aux_sym_5201, add_dotProduct, dotProduct_add]
  rw [eq_of_complex_lem_972 h.1 (aux_sym_822 a.1) x, dotProduct_comm (aux_sym_822 a.1) y]
  ring_nf

end aux_sym_5167.aux_sym_6953.AuxNs6580


noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6580

open Complex Matrix AuxNs2092.K AuxNs4304 MvPolynomial

variable {g : ℕ}

theorem eq_of_complex_lem_956 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), aux_sym_5201 Ω a = z := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem aux_lem_19046 : matrixComplexDef_55 := by
  intro g N τ z hN hN2 hτ
  have h : aux_sym_4990 τ := hτ
  obtain ⟨a, rfl⟩ := eq_of_complex_lem_956 h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [matrixComplexDef_77, Pi.zero_apply] at e'
  rw [aux_lem_22775 h, e', mul_zero, Pi.zero_apply]

theorem aux_lem_8488 : matrixComplexDef_103 := by
  intro g τ hτ z
  exact Function.ne_iff.1 (aux_lem_19046 g 2 τ z two_pos dvd_rfl hτ)

def auxDef_6798 {N : ℕ} (hN : 0 < N) (c : aux_sym_10374 g 2) : aux_sym_10374 g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem eq_of_matrix_complex_lem_210 {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : aux_sym_10374 g 2) : aux_sym_3667 N τ w (auxDef_6798 hN c) = aux_sym_3667 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [aux_sym_3667, auxDef_6798, key]
  norm_num

end aux_sym_5167.aux_sym_6953.AuxNs6580


noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6580

open Complex Matrix AuxNs2092.K AuxNs4304 MvPolynomial

variable {g : ℕ}

theorem aux_lem_19622 : matrixLinIndepComplexDef := by
  intro g N τ z hN hN2 hτ
  have h : aux_sym_4990 τ := hτ
  have aux_sym_3308 : Differentiable ℂ (aux_sym_7047 2 τ) := differentiableOn_univ.1
    (complex_of_matrix_deriv_lem_6 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : aux_sym_10374 g 2) (w : Fin g → ℂ), aux_sym_3667 2 τ w c =
      ex (complexDef_651 2 c ⬝ᵥ complexDef_46 2 c) * aux_sym_7047 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [complex_lem_375 h.1, ← mul_assoc, ← eq_of_complex_lem_376, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (aux_sym_7047 2 τ) ((2 : ℂ)⁻¹ • z) with h_step_7547
  have hd : ∀ (c : aux_sym_10374 g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => aux_sym_3667 N τ w (auxDef_6798 hN c)) z v =
        ex (complexDef_651 2 c ⬝ᵥ complexDef_46 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => aux_sym_3667 N τ w (auxDef_6798 hN c)) = fun w =>
        ex (complexDef_651 2 c ⬝ᵥ complexDef_46 2 c) * aux_sym_7047 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [eq_of_matrix_complex_lem_210 hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => aux_sym_7047 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (aux_sym_3308 _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (complexDef_651 2 c ⬝ᵥ complexDef_46 2 c) *
        aux_sym_7047 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (complexDef_651 2 c ⬝ᵥ complexDef_46 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have h_step_21322 : ∀ c : aux_sym_10374 g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : aux_sym_10374 g 2, l none * aux_sym_7047 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (auxDef_6798 hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      matrixComplexDef_77, Pi.zero_apply] at e
    rw [eq_of_matrix_complex_lem_210 hN hN2, e2] at e
    simp only [hd] at e
    rw [h_step_21322]
    have aux_sym_8036 := ne_zero_of_complex_lem_37 (complexDef_651 2 c ⬝ᵥ complexDef_46 2 c)
    apply mul_left_cancel₀ aux_sym_8036
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have h_step_47960 : D t = (-l none) • aux_sym_7047 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.eq_zero_of_complex_deriv_lem_17 h_step_47960
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (aux_lem_19046 g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end aux_sym_5167.aux_sym_6953.AuxNs6580


noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6580

open Complex Matrix AuxNs2092.K AuxNs4304 MvPolynomial

variable {g : ℕ}

theorem eval_eq_lem_43 {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem eq_of_matrix_complex_lem_297 (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_5201 Ω (aux_decl_185 M l) = aux_sym_728 Ω M l.1 l.2 := by
  funext i
  simp [aux_sym_5201, aux_decl_185, aux_sym_5846, aux_sym_822, aux_sym_728, aux_sym_8733, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem aux_lem_32645 : mvpolyMatrixComplexDef_50 := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG h_step_17180 z => ?_⟩
  have h : aux_sym_4990 τ := hτ
  by_contra hz
  set G' : MvPolynomial (aux_sym_10374 g N) ℂ :=
    bind₁ (fun c => C (ex (complexDef_651 N c ⬝ᵥ complexDef_46 N c)) * X c) G with h_step_23421
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (complexDef_651 N c ⬝ᵥ complexDef_46 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (aux_sym_296 N τ a) G' =
      ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 τ a) ^ k * eval (matrixComplexDef_77 N τ (aux_sym_5201 τ a)) G := by
    intro a
    rw [← eval_eq_lem_43 hG, h_step_23421]
    change eval₂Hom (RingHom.id ℂ) (aux_sym_296 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (aux_sym_296 N τ a)
      (C (ex (complexDef_651 N c ⬝ᵥ complexDef_46 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, matrixComplexDef_77, aux_lem_22775 h,
      ← mul_assoc, ← eq_of_complex_lem_376]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := eq_of_complex_lem_956 h z
  set H : MvPolynomial (Fin 1 × aux_sym_6119 (Fin g) N) ℂ := rename (fun c : aux_sym_10374 g N => ((0 : Fin 1), c)) G'
    with h_step_41540
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × aux_sym_6119 (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := aux_lem_4284 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' h_step_47210
      rw [Finset.mem_singleton] at h_step_47210
      subst h_step_47210
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_step_41540, eval_rename]
      change eval (aux_sym_296 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_complex_lem_37 _)) hz)
  have h_step_17229 := hl H (Finset.mem_singleton_self _)
  rw [h_step_41540, eval_rename] at h_step_17229
  change eval (aux_sym_296 N τ (aux_decl_185 (N * k.factorial) (l 0))) G' ≠ 0 at h_step_17229
  rw [ev, eq_of_matrix_complex_lem_297, h_step_17180, mul_zero] at h_step_17229
  exact h_step_17229 rfl

end aux_sym_5167.aux_sym_6953.AuxNs6580

