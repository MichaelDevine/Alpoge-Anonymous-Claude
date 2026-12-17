import Proofs.Matrix.MatrixTraceLinearMapLt
import Proofs.Matrix.MatrixDetLinearMap24

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs31
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S Set
open aux_sym_9078 (AuxNs196 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382 aux_sym_3628)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_175 aux_sym_8626 aux_sym_267 aux_sym_10858 aux_sym_358 aux_sym_4028 aux_sym_9323 auxDef_11792 auxDef_12460 auxDef_13014 auxDef_11251 aux_sym_8656 AuxNs4330)
open NormedSpace (exp)
variable {n g r : ℕ} {𝔲 : aux_sym_2832.Sub r} {D : aux_sym_2482 n} {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} {τ τ₀ : aux_sym_3628 g} {x y y₀ v t : aux_sym_3583 n ℝ} {s μ μ₀ : aux_sym_3583 n ℂ}
  {T T₀ : aux_sym_3628 (g + r)} {γ γ' : AuxNs196 g ℝ} {p p' : AuxNs196 (g + r) ℝ} {a a' : aux_sym_5046 n ℝ} {b : aux_sym_8656 g r ℝ} {c : AuxNs4330 r ℝ}

theorem aux_eq_lem_376 (l : AuxNs382) (h : τ ∈ aux_sym_5808 g) (m : γ ∈ symplecticGroup (Fin g) ℝ) (e : γ * γ' = 1) : ∃ τ' ∈ aux_sym_5808 g, aux_sym_822 τ' = γ * aux_sym_822 τ * γ' := by
  obtain ⟨aux_sym_9368, -, aux_sym_6377, -⟩ := (l g).1 τ h
  have e' := mul_eq_one_comm.1 e
  have q := SymplecticGroup.mem_iff'.1 m
  have aux_sym_4369 := congrArg transpose e
  rw [transpose_mul, transpose_one] at aux_sym_4369
  refine aux_eq_lem_10035 (by linear_combination (norm := noncomm_ring) γ * aux_sym_822 τ * e' * aux_sym_822 τ * γ' + γ * aux_sym_9368 * γ' - e) ?_
  convert aux_sym_6377.conjTranspose_mul_mul_same (B := γ') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e')) using 1
  rw [conjTranspose_eq_transpose_of_trivial, aux_sym_9078.aux_sym_9137]
  linear_combination (norm := noncomm_ring) aux_sym_4369 * J (Fin g) ℝ * γ * aux_sym_822 τ * γ' - γ'ᵀ * q * aux_sym_822 τ * γ'
open scoped Matrix.Norms.Operator in
theorem exp_eq_of_linear_map_lem {L : MatrixSumStruct n} (π : aux_sym_3583 n ℝ →ₗ[ℝ] AuxNs196 g ℝ) (h : ∀ x y, π (ad L ℝ x *ᵥ y) = π x * π y - π y * π x) {Y : aux_sym_3583 n ℝ}
    (s : aux_sym_2941 (π Y)) (y : aux_sym_3583 n ℝ) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ π (exp (ad L ℝ Y) *ᵥ y) = γ * π y * γ' := by
  have i : exp (-π Y) * exp (π Y) = 1 := aux_lem_1707 ℝ (π Y)
  have i' := mul_eq_one_comm.1 i
  have : exp (-π Y) * π (exp ((1 : ℝ) • ad L ℝ Y) *ᵥ y) * exp (π Y) = π (exp ((0 : ℝ) • ad L ℝ Y) *ᵥ y) :=
    aux_sym_1089 (𝕂 := ℝ) (π Y) (φ := fun t => π (exp (t • ad L ℝ Y) *ᵥ y)) fun t =>
    ((LinearMap.toContinuousLinearMap (π ∘ₗ (mulVecBilin ℝ ℝ).flip y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (ad L ℝ Y) t)).congr_deriv ((congrArg π (mulVec_mulVec y (ad L ℝ Y) (exp (t • ad L ℝ Y))).symm).trans (h Y _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  refine ⟨exp (π Y), SymplecticGroup.mem_iff'.2 ?_, _, i', by rw [← this, ← mul_assoc, ← mul_assoc, i', one_mul, mul_assoc, i', mul_one]⟩
  have c : SemiconjBy (J (Fin g) ℝ) (-π Y) (π Y)ᵀ := (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left s).symm
  have c' : J (Fin g) ℝ * exp (-π Y) = (exp (π Y))ᵀ * J (Fin g) ℝ := c.exp_right.eq.trans (congrArg (· * _) (Matrix.exp_transpose _))
  rw [← c', mul_assoc, i, mul_one]
theorem aux_lem_20206 : IsPreconnected (aux_sym_5808 g) := Convex.isPreconnected (convex_iff_forall_pos.2 fun A a B b s t hs ht _ =>
  ⟨(a.1.smul s).add (b.1.smul t), by convert (a.2.smul hs).add (b.2.smul ht) using 1; ext; simp⟩)
variable (ρ) in
def aux_decl_151 : aux_sym_3583 n ℝ →ₗ[ℝ] AuxNs196 g ℝ where
  toFun x := aux_sym_8626 (aux_sym_332 ρ ℝ x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem complex_eq_lem_56 (x : aux_sym_3583 n ℝ) : aux_sym_332 ρ ℂ (aux_sym_135 x) = (aux_sym_332 ρ ℝ x).map ofRealHom := (aux_eq_lem_9246 ofRealHom x).symm
theorem complex_eq_lem_626 (x : aux_sym_3583 n ℂ) : aux_sym_332 ρ ℝ (imLm ∘ x) = (aux_sym_332 ρ ℂ x).map im := by ext; simp [aux_eq_lem_9286, aux_sym_3042, Matrix.sum_apply]
theorem aux_sym_7833.mul (h : aux_sym_7833 ρ ℝ p a) (h' : aux_sym_7833 ρ ℝ p' a') : aux_sym_7833 ρ ℝ (p * p') (a * a') :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2.1, h.2.1], fun x => by
    rw [← mulVec_mulVec, ← mul_assoc, h.2.2, mul_assoc, h'.2.2, mul_assoc]⟩
theorem aux_sym_7833.aux_sym_303 (h : aux_sym_7833 ρ ℝ p a) : IsUnit p := (isUnit_iff_isUnit_det p).2 (SymplecticGroup.symplectic_det h.1)
def AuxNs165 (D : aux_sym_2482 n) (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ) (T : aux_sym_3628 (g + r)) (μ : aux_sym_3583 n ℂ) : Prop := ∃ y v s, aux_sym_9424 ρ (aux_sym_358 T) y ∧
  aux_sym_332 ρ ℝ v = aux_sym_241 0 0 (aux_sym_4028 T) 0 ∧ aux_sym_332 ρ ℂ s = aux_sym_241 0 0 0 (aux_sym_9323 T) ∧ μ = aux_sym_6220 D y v s
namespace aux_sym_5800
variable (P : aux_sym_5800 𝔲 D ρ) (M : auxDef_11792) (l : AuxNs382)
include P
theorem aux_lem_361 (h : aux_sym_7833 ρ ℝ p a) (h' : aux_sym_7833 ρ ℝ p a') : a = a' :=
  aux_eq_lem_4159 fun x => P.aux_injective_lem_224 (h.aux_sym_303.mul_left_injective ((h.2.2 x).trans (h'.2.2 x).symm))
theorem aux_sym_41 (h : aux_sym_7833 ρ ℝ p a) : aux_sym_10576 D.L a := fun x => aux_eq_lem_4159 fun y => P.aux_injective_lem_224 (h.aux_sym_303.mul_left_injective (by
  simp only [← mulVec_mulVec, P.aux_eq_lem_12519, sub_mul, mul_assoc, h.2.2, mul_sub]
  simp only [← mul_assoc, h.2.2]))
include M
theorem aux_eq_lem_15155 (x y : aux_sym_3583 n ℝ) : aux_decl_151 ρ (ad D.L ℝ x *ᵥ y) = aux_decl_151 ρ x * aux_decl_151 ρ y - aux_decl_151 ρ y * aux_decl_151 ρ x := by
  obtain ⟨_, _, _, _, -, -, e⟩ := P.ex M x
  obtain ⟨_, _, _, _, -, -, e'⟩ := P.ex M y
  simp only [aux_decl_151, LinearMap.coe_mk, AddHom.coe_mk, P.aux_lem_8877 M e e', e, e', aux_eq_lem_12803 M]
theorem aux_sym_6810 (h : AuxNs94 D y) (q : τ ∈ aux_sym_5808 g) (e : aux_decl_151 ρ y = (2 : ℝ)⁻¹ • aux_sym_822 τ) : aux_sym_9424 ρ τ y := by
  obtain ⟨c, a, u⟩ := (P.aux_sym_6713 M).1 h.1
  obtain ⟨z, w⟩ := P.aux_sym_1139 M (0 : ℝ) aux_sym_8210 0 isSymm_one
  have := P.aux_lem_8877 M u w
  rw [h.2.2.2 z ((P.aux_decl_48 M).2 ⟨_, w⟩), map_zero, ← aux_eq_zero_lem_727 M, aux_lem_4175 M] at this
  exact ⟨q, u.trans ((aux_lem_4175 M).2 ⟨or_iff_not_imp_left.2 fun aux_sym_6612 => by
    simpa [aux_sym_6869] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero aux_sym_6612⟩) ⟨0, Nat.pos_of_ne_zero aux_sym_6612⟩,
      (aux_eq_lem_12803 M).symm.trans ((congrArg aux_sym_8626 u).symm.trans e), rfl, rfl⟩)⟩
theorem aux_eq_lem_5209 {S : aux_sym_3628 r} (e : aux_sym_332 ρ ℂ s = aux_sym_241 0 0 0 S) : aux_sym_332 ρ ℝ (imLm ∘ s) = aux_sym_241 0 0 0 (S.map im) := by
  obtain ⟨S', q⟩ := (P.aux_decl_48 M).1 (mem_of_linear_map_complex_lem_5 imLm ((P.aux_decl_48 M).2 ⟨_, e⟩))
  rw [q, show S' = S.map im from Matrix.ext fun i j => by rw [← aux_eq_lem_3653 (c := 0) (a := (0 : AuxNs196 g ℝ)) (v := 0) (S := S'), ← q, complex_eq_lem_626, e, map_apply, aux_eq_lem_3653, map_apply]]
include l
theorem aux_exists_lem_7 (h : τ ∈ aux_sym_5808 g) : ∃ y, aux_sym_9424 ρ τ y := (P.aux_sym_1139 M 0 (by
  rw [aux_sym_2941, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ((l g).1 τ h).2.1, smul_zero]) 0 isSymm_zero).imp fun _ e => ⟨h, e⟩
theorem conj (h₀ : aux_sym_9424 ρ τ₀ y₀) (m : y ∈ aux_sym_7783 D y₀) :
    ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ aux_decl_151 ρ y = (2 : ℝ)⁻¹ • (γ * aux_sym_822 τ₀ * γ') := by
  obtain ⟨Y, -, -, rfl⟩ := exp_eq_zero_lem_9 (P.aux_lem_276 M l h₀) m
  obtain ⟨_, _, _, _, s, -, e⟩ := P.ex M Y
  obtain ⟨γ, u, γ', v, w⟩ := exp_eq_of_linear_map_lem (aux_decl_151 ρ) (P.aux_eq_lem_15155 M) (Y := Y) (((congrArg aux_sym_8626 e).trans (aux_eq_lem_12803 M)).symm ▸ s :) y₀
  exact ⟨γ, u, γ', v, by rw [w, show aux_decl_151 ρ y₀ = _ from (congrArg aux_sym_8626 h₀.2).trans (aux_eq_lem_12803 M), mul_smul_comm, smul_mul_assoc]⟩
theorem aux_decl_406 (h₀ : aux_sym_9424 ρ τ₀ y₀) : y ∈ aux_sym_7783 D y₀ ↔ ∃ τ, aux_sym_9424 ρ τ y := by
  refine ⟨fun m => ?_, fun ⟨τ, h⟩ => ?_⟩
  · obtain ⟨γ, u, γ', v, w⟩ := P.conj M l h₀ m
    obtain ⟨τ, q, e⟩ := aux_eq_lem_376 l h₀.1 u v
    exact ⟨τ, P.aux_sym_6810 M (aux_sym_7783.aux_lem_276 m) q (e ▸ w)⟩
  obtain ⟨Λ, k⟩ := (aux_sym_332 ρ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.aux_injective_lem_224)
  let E : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 (g + r) ℝ := ⟨⟨fun a => aux_sym_241 0 a 0 0, fun _ _ => by simp [aux_sym_7463 M]⟩, fun _ _ => by simp [aux_sym_7385 M]⟩
  have f : ∀ {τ y}, aux_sym_9424 ρ τ y → (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • aux_sym_822 τ) = y := fun h => (congrArg Λ h.2.symm).trans (LinearMap.congr_fun k _)
  refine (aux_lem_20206.image (fun τ => (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • aux_sym_822 τ)) ((Λ ∘ₗ E).continuous_of_finiteDimensional.comp_continuousOn
    ((l g).2.2.1.const_smul (2 : ℝ)⁻¹))).subset_connectedComponentIn ⟨τ₀, h₀.1, f h₀⟩ ?_ ⟨τ, h.1, f h⟩
  rintro _ ⟨τ, q, rfl⟩
  obtain ⟨y, h⟩ := P.aux_exists_lem_7 M l q
  exact (congrArg (AuxNs94 D) (f h)).mpr (P.aux_lem_276 M l h)
variable (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251)
include aux_sym_9823
theorem aux_sym_110 (q : T ∈ aux_sym_10858 g r) (h : AuxNs165 D ρ T μ) : aux_sym_6738 ρ T μ := by
  obtain ⟨y, v, s, h, ev, aux_sym_4847, rfl⟩ := h
  have aux_sym_7117 : aux_sym_332 ρ ℂ (aux_sym_135 y) = aux_sym_241 0 ((2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_822 (aux_sym_358 T))) 0 0 := by
    rw [complex_eq_lem_56, h.2, aux_eq_lem_12282, aux_lem_4175 M]; exact ⟨by simp, by ext; simp [aux_sym_267], by simp, by simp⟩
  have aux_sym_538 : aux_sym_332 ρ ℂ (aux_sym_135 v) = aux_sym_241 0 0 (aux_sym_267 (aux_sym_4028 T)) 0 := by rw [complex_eq_lem_56, ev, aux_eq_lem_12282, aux_lem_4175 M]; exact ⟨by simp, by simp, rfl, by simp⟩
  have aux_sym_8407 := P.aux_lem_8877 M aux_sym_7117 aux_sym_538
  refine ⟨q, ?_⟩
  rw [(aux_sym_9823 g r T q).2.2.1, complex_eq_lem_722 (P.aux_lem_276 M l h) ((P.aux_decl_137 M).2 ⟨_, ev⟩) ((P.aux_decl_48 M).2 ⟨_, aux_sym_4847⟩), m₀, sub_eq_add_neg (_ • aux_sym_135 y),
    show aux_sym_267 (aux_sym_6869 _ _) = aux_sym_6869 (aux_sym_267 _) (aux_sym_267 _) from aux_eq_lem_7659 ofRealHom _ _, aux_lem_7235]
  simp only [map_add, map_neg, map_smul, P.aux_lem_8877 M aux_sym_538 aux_sym_8407, aux_sym_8407, aux_sym_7117, aux_sym_538, aux_sym_4847, P.aux_sym_7274 M, aux_sym_7385 M, aux_eq_lem_14900 M, aux_sym_7463 M, aux_lem_4175 M]
  simp only [aux_sym_6869, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, smul_zero,
    zero_smul, sub_zero, add_zero, zero_add, neg_zero, mul_zero, sub_self]
  refine ⟨.inr (by ring), ?_, ?_, ?_⟩ <;> match_scalars <;> ring_nf <;> norm_num [I_sq]
include aux_sym_7414
theorem co (h : aux_sym_6738 ρ T μ) : AuxNs165 D ρ T μ := by
  obtain ⟨y, a⟩ := P.aux_exists_lem_7 M l h.1.2
  obtain ⟨v, b⟩ := P.aux_sym_1139 M (0 : ℝ) aux_sym_8210 (aux_sym_4028 T) isSymm_zero
  obtain ⟨s, c⟩ := P.aux_sym_1139 M (0 : ℂ) aux_sym_8210 0 ((aux_sym_7414 g r).1 T h.1).2.1
  exact ⟨y, v, s, a, b, c, P.aux_injective_lem_224 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (h.2.symm.trans (P.aux_sym_110 M l aux_sym_9823 h.1 ⟨y, v, s, a, b, c, rfl⟩).2))⟩
theorem aux_sym_8060 (h₀ : aux_sym_6738 ρ T₀ μ₀) : μ₀ ∈ aux_sym_8060 D ∧ ∀ μ, μ ∈ aux_sym_94 D μ₀ ↔ ∃ T, aux_sym_6738 ρ T μ := by
  obtain ⟨y₀, v₀, s₀, h, aux_sym_6589, hs, rfl⟩ := P.co M l aux_sym_7414 aux_sym_9823 h₀
  have u := (P.aux_decl_137 M).2 ⟨_, aux_sym_6589⟩
  have w := (P.aux_decl_48 M).2 ⟨_, hs⟩
  refine ⟨⟨_, _, _, P.aux_lem_276 M l h, u, w, rfl⟩, fun μ => (complex_iff_lem_17 (P.aux_lem_276 M l h) u w).trans ⟨?_, fun ⟨T, q⟩ => ?_⟩⟩
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    obtain ⟨τ, a⟩ := (P.aux_decl_406 M l h).1 a
    obtain ⟨V, b⟩ := (P.aux_decl_137 M).1 b
    obtain ⟨S, c⟩ := (P.aux_decl_48 M).1 c
    obtain ⟨q, e1, e2, aux_sym_7858, -⟩ := (aux_sym_7414 g r).2.1 τ a.1 V S (P.aux_sym_251 M c).2
    exact ⟨_, P.aux_sym_110 M l aux_sym_9823 q ⟨y, v, s, by rwa [e1], by rwa [e2], by rwa [aux_sym_7858], rfl⟩⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := P.co M l aux_sym_7414 aux_sym_9823 q
    exact ⟨y, (P.aux_decl_406 M l h).2 ⟨_, a⟩, v, (P.aux_decl_137 M).2 ⟨_, b⟩, s, (P.aux_decl_48 M).2 ⟨_, c⟩, rfl⟩
end aux_sym_5800
theorem aux_sym_8060 (A : AuxStruct182) : auxDef_2992 := fun _ _ _ _ _ _ _ _ P h => P.aux_sym_8060 A.l.aux_sym_1008 A.G.f.fld_267 A.l.fld_558 A.l.aux_sym_8447 h
end AuxNs1671.AuxNs31
