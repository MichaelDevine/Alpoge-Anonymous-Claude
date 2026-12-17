import Proofs.Matrix.MatrixLinearMapRingHom20
import Proofs.MvPolynomial.MvpolyMatrixDet216
import Proofs.MvPolynomial.MvpolyMatrixDet240

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix Complex aux_sym_2281.B aux_sym_6671.AuxStruct23 Filter Topology Metric
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR toC aux_sym_1179 den matrixComplexDerivDef_4)
open aux_sym_6671.aux_sym_10665 (aux_sym_364)
variable {g : ℕ}

theorem det_eq_of_complex_lem_5 {m q : ℕ} (f : aux_sym_3628 (m + 1) →* ℂ) (h : ∀ c : ℂ, f (c • 1) = c ^ q) (a : aux_sym_3628 (m + 1)) (d : a.det ≠ 0) :
    f a ^ (m + 1) = a.det ^ q := by
  have z : ∀ u : aux_sym_3628 (m + 1), u.det ≠ 0 → f u ≠ 0 := fun u p => (((isUnit_iff_isUnit_det u).2 p.isUnit).map f).ne_zero
  have aux_sym_4629 : ∀ u a a' : aux_sym_3628 (m + 1), u.det ≠ 0 → u * a = a' * u → f a = f a' := fun u a a' p e =>
    mul_left_cancel₀ (z u p) (by rw [← map_mul, e, map_mul, mul_comm])
  refine diagonal_transvection_induction_of_det_ne_zero (fun a => f a ^ (m + 1) = a.det ^ q) a d (fun D _ => ?_)
    (fun ⟨i, j, aux_sym_9412, c⟩ => ?_) fun A B _ _ p p' => by rw [map_mul, det_mul, mul_pow, mul_pow, p, p']
  · have k : ∀ c, f (diagonal D) = f (diagonal fun p => D (p + c)) := fun c =>
      aux_sym_4629 ((1 : aux_sym_3628 (m + 1)).submatrix (Equiv.addRight c) id) _ _ (by
        rw [det_permute, det_one, mul_one]; exact Int.cast_ne_zero.2 (Units.ne_zero _)) (Matrix.ext fun p r => by
          rw [mul_diagonal, diagonal_mul]
          by_cases e : p + c = r <;> simp [one_apply, e])
    have := map_prod (f.comp (diagonalRingHom (Fin (m + 1)) ℂ : (Fin (m + 1) → ℂ) →* _)) (fun c p => D (p + c)) Finset.univ
    rw [show (∏ c, fun p => D (p + c)) = fun _ => ∏ p, D p from funext fun p =>
      (Finset.prod_apply _ _ _).trans (Equiv.prod_comp (Equiv.addLeft p) D)] at this
    rw [det_diagonal, ← h, smul_one_eq_diagonal]
    refine Eq.trans ?_ this.symm
    rw [← Fin.prod_const]
    exact Finset.prod_congr rfl fun c _ => k c
  · change f (transvection i j c) ^ _ = (transvection i j c).det ^ q
    have d1 := det_transvection_of_ne i j aux_sym_9412 c
    have := aux_sym_4629 (diagonal fun p => if i = p then 2 else 1) (transvection i j c) (transvection i j (c + c)) (by
      rw [det_diagonal]; simp) (Matrix.ext fun p r => by
        rw [mul_diagonal, diagonal_mul]
        simp only [transvection, Matrix.add_apply, one_apply, single_apply]
        split_ifs <;> first | ring1 | (exfalso; grind))
    rw [← transvection_mul_transvection_same i j aux_sym_9412, map_mul] at this
    rw [d1, one_pow, mul_left_cancel₀ (z _ (d1 ▸ one_ne_zero)) (this.symm.trans (mul_one _).symm), one_pow]

def aux_sym_7538 (τ : aux_sym_3628 g) : aux_sym_3628 g →ₗ[ℂ] AuxNs196 g ℂ := ⟨⟨fun s => aux_sym_1179 τ * s * ((aux_sym_1179 τ)ᵀ * J (Fin g) ℂ), fun _ _ => by
  rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => (congrArg (· * _) (Matrix.mul_smul _ _ _)).trans (Matrix.smul_mul _ _ _)⟩
theorem complex_eq_lem_642 (τ s : aux_sym_3628 g) : aux_sym_7538 τ s = aux_sym_1179 τ * s * ((aux_sym_1179 τ)ᵀ * J (Fin g) ℂ) := rfl
theorem aux_lem_26454 (τ : aux_sym_3628 g) {s : aux_sym_3628 g} (h : s.IsSymm) : aux_sym_2941 (aux_sym_7538 τ s) := by
  simp only [aux_sym_2941, complex_eq_lem_642, transpose_mul, transpose_transpose, J_transpose, h.eq, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
theorem aux_lem_11062 (τ s : aux_sym_3628 g) (h : aux_sym_7538 τ s = 0) : s = 0 := by
  have e : fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) * aux_sym_1179 τ = 1 := by simp [aux_sym_1179, fromCols_mul_fromRows]
  have := congrArg (fun M => fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) * (M * J (Fin g) ℂ) * (fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g))ᵀ) h
  simp only [complex_eq_lem_642, Matrix.mul_assoc _ _ (J (Fin g) ℂ), J_squared, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_eq_zero] at this
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← transpose_mul, e, transpose_one, one_mul, mul_one] at this
theorem complex_eq_lem_365 {τ : aux_sym_3628 g} (t : τ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) : toC (aux_sym_822 τ) * aux_sym_7538 τ s - aux_sym_7538 τ s * toC (aux_sym_822 τ) = (2 : ℂ) • I • aux_sym_7538 τ s := by
  obtain ⟨a, -, -, b⟩ := AuxNs383.aux_sym_4958.aux_eq_lem_1074 t
  rw [complex_eq_lem_642, Matrix.mul_assoc _ _ (toC _), Matrix.mul_assoc _ _ (toC _), ← b, ← transpose_mul, Matrix.mul_assoc (J _ _), a,
    ← Matrix.mul_assoc (toC _), ← Matrix.mul_assoc (toC _), a, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_neg, smul_neg, sub_neg_eq_add, two_smul]
theorem complex_lem_360 (β : aux_sym_5458 g) {τ : aux_sym_3628 g} (t : τ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) : β.1.map (Int.castRingHom ℂ) * aux_sym_7538 τ s =
    aux_sym_7538 (aux_sym_9078.aux_sym_47 β.1 τ) (den β.1 τ * s * (den β.1 τ)ᵀ) * β.1.map (Int.castRingHom ℂ) := by
  have a : β.1.map (Int.castRingHom ℂ) * aux_sym_1179 τ = aux_sym_1179 (aux_sym_9078.aux_sym_47 β.1 τ) * den β.1 τ := by
    rw [← fromBlocks_toBlocks (β.1.map _), aux_sym_1179, aux_sym_1179, fromBlocks_mul_fromRows, fromRows_mul, aux_sym_9078.aux_sym_47,
      nonsing_inv_mul_cancel_right _ _ (((aux_sym_9078.aux_lem_15994 g).2.1 β).2 τ t).1.isUnit, mul_one, mul_one, one_mul]
    rfl
  have b := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 β.2)
  rw [map_mul, map_mul, show (Int.castRingHom ℂ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℂ by
    ext (i | i) (j | j) <;> simp [J, one_apply]] at b
  replace b : (β.1.map (Int.castRingHom ℂ))ᵀ * (J (Fin g) ℂ * β.1.map (Int.castRingHom ℂ)) = J (Fin g) ℂ :=
    (mul_assoc _ _ _).symm.trans b
  simp only [complex_eq_lem_642, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (den β.1 τ)ᵀ, ← transpose_mul, ← Matrix.mul_assoc _ (den β.1 τ), ← a, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, b]
theorem mem_of_linear_map_subring_lem_3 {A : Type} {R : Subring (A → ℂ)} (c : ∀ z, (fun _ => z) ∈ R) {t : A → aux_sym_3628 g} (h : ∀ i j, (fun a => t a i j) ∈ R)
    (φ : AuxNs196 g ℂ →ₗ[ℂ] ℂ) (s : aux_sym_3628 g) : (fun a => φ (aux_sym_7538 (t a) s)) ∈ R := by
  have e : ∀ M, φ M = ∑ p, ∑ q, M p q * φ (single p q 1) := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have o : ∀ p q, (fun a => aux_sym_1179 (t a) p q) ∈ R := Sum.rec h fun p q => c ((1 : aux_sym_3628 g) p q)
  rw [funext fun a => e (aux_sym_7538 (t a) s)]
  simp only [complex_eq_lem_642, Matrix.mul_apply, transpose_apply]
  exact aux_sym_5526 fun p _ => aux_sym_5526 fun q _ => mul_mem (aux_sym_5526 fun _ _ => mul_mem (aux_sym_5526 fun _ _ => mul_mem (o _ _) (c _))
    (aux_sym_5526 fun _ _ => mul_mem (o _ _) (c _))) (c _)
def aux_sym_3635 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Subring (E → ℂ) where
  carrier := {f | Differentiable ℂ f}
  one_mem' := differentiable_const _
  zero_mem' := differentiable_const _
  neg_mem' := Differentiable.neg
  mul_mem' := Differentiable.mul
  add_mem' := Differentiable.add

variable {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π : aux_sym_3628 g → aux_sym_3583 D.n ℝ} (h : aux_sym_6412 D b π)
include h
theorem aux_sym_6412.aux_sym_5928 : ∃ c : aux_sym_2281.aux_sym_280 D.L D.y₀ g 0, (∀ τ ∈ aux_sym_5808 g, c.aux_sym_9773 τ (π τ)) ∧ ∀ Y, aux_sym_2941 Y → Y ∈ aux_sym_9078.aux_sym_4713 c.aux_sym_260 := by
  obtain ⟨τ₀, t₀, e⟩ := h.bij.2.2 (aux_sym_363 D)
  let c : aux_sym_2281.aux_sym_280 D.L D.y₀ g 0 := ⟨fun i => aux_sym_345 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.aux_sym_9417 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => aux_lem_22712 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀,
    (((aux_sym_9078.aux_lem_18853 g).1 _ t₀).2.2.2.2 _).2 (by rw [Fin.sum_univ_zero, add_zero, h.aux_sym_822 _ t₀, aux_eq_lem_14167, e]; simp only [aux_eq_lem_16323])⟩
  have r : ∀ x, aux_sym_3178 ℝ c x = aux_sym_74 ℝ b x := fun x => by rw [aux_eq_lem_11820, aux_eq_lem_14167]; simp only [c, aux_eq_lem_16323]
  refine ⟨c, fun τ t => aux_lem_25057 c aux_sym_9078.aux_lem_18853 t ?_, fun Y y => ?_⟩
  · rw [aux_eq_lem_5116, sum_eq_lem_212, Fin.sum_univ_zero, add_zero, r, h.aux_sym_822 τ t]
  · obtain ⟨x, rfl⟩ := h.aux_eq_lem_4432 y
    exact (aux_lem_33201 c _).2 ⟨x, 0, by rw [map_zero, add_zero, r]⟩
theorem aux_sym_6412.sym : ∃ S : Submodule ℂ (aux_sym_3628 g), (∀ s, s ∈ S ↔ s.IsSymm) ∧ Module.finrank ℂ S = aux_sym_3558 D.L D.y₀ := by
  obtain ⟨c, -, y⟩ := h.aux_sym_5928
  obtain ⟨a1, -, -, a2⟩ := aux_sym_9078.aux_lem_2932 g _ c.mem
  obtain ⟨s1, -, s2, -⟩ := a2 _ ((aux_sym_9078.aux_lem_25793 g _).2.1 _ (aux_decl_282 aux_sym_9078.aux_lem_29848 (aux_lem_16505 c aux_sym_9078.aux_lem_18853))).1
  exact ⟨_, fun s => (s1 s).trans ⟨And.left, fun u => ⟨u, y _ (a1 s u).1⟩⟩,
    s2.trans (aux_decl_33 aux_sym_9078.aux_lem_18853 aux_sym_9078.aux_lem_29848 g _ 0 _ _ c D.mem).2.2.1.symm⟩
theorem aux_sym_6412.aux_sym_7649 : ∃ (F : aux_sym_3628 g → aux_sym_2504 D.L D.y₀) (p q : ℕ), 0 < p ∧ 0 < q ∧ (∀ i j, ∃ (φ : AuxNs196 g ℂ →ₗ[ℂ] ℂ) (s : aux_sym_3628 g), ∀ τ,
    F τ i j = φ (aux_sym_7538 τ s)) ∧ ∀ τ ∈ aux_sym_5808 g, AuxNs564 D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : aux_sym_5458 g) (γ : aux_sym_5527 D.n), aux_sym_6157 b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, aux_sym_364 D γ * of (F τ) = of (F (aux_sym_9078.aux_sym_47 β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, aux_sym_8429⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S aux_sym_8429
  obtain ⟨l, hl⟩ := (aux_sym_74 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
  let cg : aux_sym_3628 g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, aux_sym_9366⟩ : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ a : aux_sym_3628 g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, mul_pos two_pos Module.finrank_pos,
        det_eq_of_complex_lem_5 (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, aux_sym_74 ℂ b ((of fun i j => l (aux_sym_7538 τ (B j)) i) *ᵥ x) = aux_sym_7538 τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.aux_eq_lem_4432 (aux_lem_26454 τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (aux_sym_74 ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have aux_sym_4537 : ∀ {A A' : Matrix (Fin D.n) (Fin (aux_sym_3558 D.L D.y₀)) ℂ}, (∀ x, aux_sym_74 ℂ b (A *ᵥ x) = aux_sym_74 ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.aux_sym_9417 (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (aux_sym_7538 τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, aux_sym_4537 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), aux_sym_4537 fun x => aux_decl_336 (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, aux_sym_9078.aux_sym_918.aux_eq_lem_14113]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, aux_sym_9366 _ (((aux_sym_9078.aux_lem_15994 g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (aux_sym_9078.aux_sym_822 τ) = (2 : ℂ) • aux_sym_74 ℂ b fun i => π τ i := by
      rw [h.aux_sym_822 τ t, ← map_smul, ← map_smul]
      exact (eq_of_ring_hom_lem_126 ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, aux_sym_2281.AuxNs2912.complex_eq_lem_93, h.aux_sym_1028, smul_mulVec, map_smul, k, ← complex_eq_lem_365 t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (aux_lem_11062 τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => aux_sym_74 ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, complex_lem_360 β t]
    rfl

variable {t : aux_sym_3583 D.n ℝ → aux_sym_3628 g} (ht : ∀ τ ∈ aux_sym_5808 g, t (π τ) = τ)
include ht
theorem aux_sym_6412.aux_sym_5355 (fr : auxDef_9268) (aux_sym_4243 : aux_sym_2281.auxDef_12162) {f : aux_sym_3628 g → ℂ} (a : matrixComplexDerivDef_4 f) (p : AuxNs383.AuxNs1725.aux_sym_8368 fun τ => ‖f τ‖) : (fun y => f (t y)) ∈ AuxStruct23.aux_sym_5355 D := by
  obtain ⟨c, o, -⟩ := h.aux_sym_5928
  obtain ⟨_, T, _, -, aux_sym_5420, -, k⟩ := aux_sym_4243 g _ 0 _ _ c D.mem
  obtain ⟨B, _, _, _, -, -, -, k'⟩ := fr D
  have e : ∀ τ ∈ aux_sym_5808 g, of (T fun i j => ∑ l, D.e2 (D.co D.y₀ (π τ)) i l * B l j) = τ := fun τ m =>
    ((k τ _ (o τ m)).2.2 _ (k' _ (h.bij.1 m)).1).1
  refine ⟨⟨fun ξ => f (of (T fun i j => ∑ l, D.e2 ξ i l * B l j)), a.comp (aux_sym_5420.differentiableOn.comp
    (Differentiable.differentiableOn (differentiable_pi.2 fun i => differentiable_pi.2 fun j => aux_sym_5526 (R := aux_sym_3635 _) fun l _ =>
      mul_mem (fun ξ => (of_complex_lem_518 ξ i l).differentiableAt) (differentiable_const _))) ?_) ?_, fun y m₀ => ?_⟩, ?_⟩
  · rintro _ ⟨y, m, rfl⟩
    exact ⟨y, (k' y m).1⟩
  · rintro _ ⟨y, m₀, rfl⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact (congrArg (· ∈ aux_sym_5808 g) (e τ m)).mpr m
  · obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact congrArg f ((ht τ m).trans (e τ m).symm)
  · obtain ⟨C, n, c0, p⟩ := p
    have r : AuxNs2769 D.X fun y => (2 : ℝ) • aux_sym_74 ℝ b y := fun i j => by
      simp only [aux_eq_lem_14167, Matrix.smul_apply, Matrix.sum_apply]
      exact mul_mem (aux_mem_lem_1514 _) (aux_sym_5526 fun l _ => mul_mem ⟨1, 1, fun y _ => (norm_le_pi_norm y l).trans (by simp)⟩ (aux_mem_lem_1514 _))
    obtain ⟨C', n', p'⟩ := mul_mem (aux_mem_lem_1514 C) (pow_mem (add_mem (aux_mem_lem_1514 1) (aux_sym_5526 (s := Finset.univ) fun i _ =>
      AuxNs2769.mul (A := fun y => ((2 : ℝ) • aux_sym_74 ℝ b y)ᵀ) (fun i j => r j i) r i i)) n)
    refine ⟨C', n', fun y m₀ => le_trans ?_ ((le_abs_self _).trans (p' y m₀))⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    have := (le_abs_self _).trans (p τ m)
    rw [AuxNs383.AuxNs1725.aux_decl_268, h.aux_sym_822 τ m] at this
    beta_reduce
    rw [ht τ m]
    exact this
theorem aux_sym_6412.aux_sym_6188 (fr : auxDef_9268) (aux_sym_4243 : aux_sym_2281.auxDef_12162) (i j : Fin g) : (fun y => t y i j) ∈ AuxStruct23.aux_sym_5355 D :=
  h.aux_sym_5355 ht fr aux_sym_4243 (f := fun τ => τ i j) (Differentiable.differentiableOn (by simp only [of_apply]; fun_prop))
    ⟨g + 1, 2, by positivity, fun τ m => by
      have a := (AuxNs383.AuxNs1725.aux_decl_53 m).1 i j
      have := AuxNs383.AuxNs1725.aux_le_lem_540 τ
      rw [abs_norm]
      exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add a.2 a.1).trans (by nlinarith))⟩
theorem aux_sym_6412.wt (fr : auxDef_9268) (aux_sym_4243 : aux_sym_2281.auxDef_12162) : (∀ y, D.AuxNs4853 y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ AuxStruct23.aux_sym_5355 D, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ τ ∈ aux_sym_5808 g, H (π τ) ≠ 0 ∧
      ∀ (β : aux_sym_5458 g) (γ : aux_sym_5527 D.n), aux_sym_6157 b β.1 γ.1 →
        H (π (aux_sym_9078.aux_sym_47 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.aux_sym_9256 (aux_sym_364 D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.aux_sym_7649
  obtain ⟨B, T, d, _, -, aux_sym_5420, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ aux_sym_5808 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ aux_sym_5808 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have aux_sym_5884 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact mem_of_linear_map_subring_lem_3 (R := aux_sym_3635 _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have aux_sym_3391 : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((aux_sym_5420 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (aux_sym_5884 _)
    have d2 := aux_sym_3391.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact aux_sym_5526 fun _ _ => mul_mem (mem_of_complex_lem_118 _) (prod_lem_85 fun _ _ => aux_sym_5526 fun _ _ => mul_mem (mem_of_complex_lem_118 _) (mem_of_linear_map_subring_lem_3 mem_of_complex_lem_118 (h.aux_sym_6188 ht fr aux_sym_4243) _ _))
  · obtain ⟨u, u1, aux_sym_8753⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, aux_sym_3055, aux_sym_2416⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_9078.aux_lem_15994 β m), ← aux_sym_8753, ← mul_pow, ← mul_pow, aux_sym_2416, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (aux_sym_364 D γ * aux_sym_304 D B (π τ) :) = (E * (aux_sym_364 D γ * aux_sym_304 D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [aux_sym_3055]; exact (Matrix.mul_assoc _ _ _).symm : _ = aux_sym_364 D γ * aux_sym_304 D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))

end aux_sym_6671.aux_sym_2902.AuxNs2056
