import Proofs.IntermediateField.IntermediateFieldPolyMatrix26
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEqZero2
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMapEq4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
open aux_sym_6671.aux_sym_5183 (aux_sym_3135 aux_sym_9930 matrixDef_318 aux_sym_92 aux_decl_188 aux_sym_5955 AuxStruct23 aux_sym_1951 aux_sym_10453 auxDef_3992)
open aux_sym_6671.W (aux_sym_816 aux_sym_1372 auxDef_2239)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {σ τ : aux_sym_5908} {x y : aux_sym_3583 D.n ℂ} {X Y : aux_sym_9930 ι}

section
variable {n m : ℕ} (t : Matrix (Fin m) (Fin n) ℚ)
theorem aux_eq_lem_8500 (v : aux_sym_3583 n ℚ) : aux_decl_38 (t *ᵥ v) = aux_sym_9701 t *ᵥ aux_decl_38 v := funext fun i => by simp [aux_decl_38, aux_sym_9701, mulVec, dotProduct]
theorem aux_eq_lem_7715 (v : aux_sym_3583 n ℝ) : aux_sym_135 (aux_sym_816 t v) = aux_sym_9701 t *ᵥ aux_sym_135 v := funext fun i => by simp [aux_sym_135, aux_sym_816, aux_sym_9701, mulVec, dotProduct]
theorem eq_of_complex_lem_255 (σ : aux_sym_5908) (v : aux_sym_3583 n ℂ) : S σ (aux_sym_9701 t *ᵥ v) = aux_sym_9701 t *ᵥ S σ v :=
  (eq_of_matrix_complex_lem_243 σ v _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _))
theorem aux_lem_20939 (v : aux_sym_3583 n ℚ) : AuxStruct101 E (aux_decl_38 v) := fun _ => SubfieldClass.ratCast_mem E _
theorem eq_of_linear_map_complex_lem_8 {V : Type} [AddCommGroup V] [Module ℂ V] {f g : aux_sym_3583 n ℂ →ₗ[ℂ] V} (a : ∀ v, f (aux_decl_38 v) = g (aux_decl_38 v)) (v : aux_sym_3583 n ℂ) :
    f v = g v := LinearMap.congr_fun ((Pi.basisFun ℂ _).ext fun j => by rw [Pi.basisFun_apply, ← aux_eq_lem_8533, a]) v
theorem eq_of_complex_lem_11 {ω : aux_sym_5046 D.n ℚ} (a : ω ∈ auxDef_2239 D) (x y : aux_sym_3583 D.n ℂ) : aux_sym_9701 ω *ᵥ B D.L x y = B D.L x (aux_sym_9701 ω *ᵥ y) :=
  eq_of_linear_map_complex_lem_8 (f := (aux_sym_9701 ω).mulVecLin ∘ₗ (B D.L).flip y) (g := (B D.L).flip (aux_sym_9701 ω *ᵥ y)) (fun u =>
    eq_of_linear_map_complex_lem_8 (f := (aux_sym_9701 ω).mulVecLin ∘ₗ B D.L (aux_decl_38 u)) (g := B D.L (aux_decl_38 u) ∘ₗ (aux_sym_9701 ω).mulVecLin) (fun v => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← aux_eq_lem_8500, ← aux_eq_lem_12169, mulVec_mulVec, a u]) y) x
theorem aux_sym_6963 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (cm : aux_sym_3590 E) {c : ℂ} (a : ∀ σ : aux_sym_5908, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E :=
  have := cm.1
  aux_sym_9078.aux_sym_10572.aux_decl_66 a2 (K := E.toSubfield) (Module.finBasis ℚ E).equivFun.injective.countable a
end
theorem aux_lem_4078 (s : aux_sym_10453 𝔪) (a : X ∈ 𝔪) (c : aux_sym_1951 𝔪 X) : X = 0 := by
  refine Submodule.span_singleton_eq_bot.1 ((s.min (ℂ ∙ X) ((Submodule.span_singleton_le_iff_mem _ _).2 a) fun Y b Z d => ?_).resolve_right
    fun e => s.ne.elim fun Y b => b.2 fun Z d => ?_)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 d
    rw [mul_smul_comm, smul_mul_assoc, c Y b, sub_self]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (e.ge b.1)
    rw [mul_smul_comm, smul_mul_assoc, c Z d]
variable (E ρ) in
def aux_sym_10258 : Submodule ℂ (aux_sym_3583 D.n ℂ) := ⨅ (σ : aux_sym_5908) (_ : ¬ aux_sym_360 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (S σ)
theorem complex_iff_lem_20 : x ∈ aux_sym_10258 E ρ ↔ ∀ σ, aux_sym_360 E σ (.refl ℂ) ∨ ρ (S σ x) = 0 := by
  simp only [aux_sym_10258, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]
theorem mem_of_complex_lem_77 (p : aux_sym_360 E τ (.refl ℂ)) (a : x ∈ aux_sym_10258 E ρ) : S τ x ∈ aux_sym_10258 E ρ := complex_iff_lem_20.2 fun σ =>
  (complex_iff_lem_20.1 a (τ.trans σ)).imp_left fun q u v w => (congrArg σ (p u v w)).symm.trans (q u v w)
theorem complex_lem_226 : aux_sym_360 E aux_sym_4629 (.refl ℂ) := fun _ _ => id

variable (R : aux_sym_3135 D J E h ν 𝔪 ρ)
include R
theorem eq_of_complex_lem_1024 (x y : aux_sym_3583 D.n ℂ) : ρ (B D.L x y) = ρ x * ρ y - ρ y * ρ x := R.lie x y
theorem aux_eq_lem_12306 (a : ∀ σ, ρ (S σ x) = ρ (S σ y)) : x = y :=
  sub_eq_zero.1 (R.inj _ fun σ => show ρ (S σ (x - y)) = 0 by rw [map_sub, map_sub, a, sub_self])
theorem aux_lem_25425 (x : aux_sym_3583 D.n ℂ) : (ρ x)ᴴ * diagonal h + diagonal h * ρ (S aux_sym_4629 x) = 0 := R.aux_sym_3752 x
theorem aux_eq_lem_403 (a : diagonal h * X = diagonal h * Y) : X = Y := Matrix.ext fun p q =>
  mul_left_cancel₀ (R.mem.2.2.2 p).2.2 (by rw [← diagonal_mul, a, diagonal_mul])
theorem aux_eq_lem_3602 (a : (ρ x)ᴴ * diagonal h + diagonal h * Y = 0) : ρ (S aux_sym_4629 x) = Y :=
  aux_eq_lem_403 R (add_left_cancel ((aux_lem_25425 R x).trans a.symm))
theorem of_complex_lem_863 (σ : aux_sym_5908) (x : aux_sym_3583 D.n ℂ) : ρ (S σ.symm (B D.L (aux_sym_135 J) x)) =
    σ.symm I • (ρ (S σ.symm x) * aux_sym_92 (ν σ) - aux_sym_92 (ν σ) * ρ (S σ.symm x)) := by rw [aux_eq_lem_8101]; exact R.aux_sym_4448 σ _
omit R in
theorem sum_eq_of_complex_lem_87 (x : aux_sym_3583 D.n ℂ) (p q : ι) : ρ x p q = ∑ k, x k * ρ (Pi.single k 1) p q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
theorem aux_lem_13452 (a : AuxStruct101 E x) : matrixDef_318 E (ρ x) := fun p q => by
  rw [sum_eq_of_complex_lem_87]; exact sum_mem fun k _ => mul_mem (a k) (R.aux_sym_6188 k p q)
theorem eq_of_complex_lem_520 (a : ∀ y ∈ E, σ y = y) (x : aux_sym_3583 D.n ℂ) : ρ (S σ x) = (ρ x).map σ := Matrix.ext fun p q => by
  rw [map_apply, sum_eq_of_complex_lem_87, sum_eq_of_complex_lem_87 x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, a _ (R.aux_sym_6188 k p q)]; rfl
theorem eq_zero_of_complex_lem_21 (p : aux_sym_360 E σ (.refl ℂ)) (a : ρ x = 0) : ρ (S σ x) = 0 := by
  rcases p.symm.aux_sym_105 R.mem.2.1 with k | k
  · rw [eq_of_complex_lem_520 R k, a, Matrix.map_zero _ (map_zero σ)]
  · rw [← aux_eq_lem_9623 (S σ x)]
    refine aux_eq_lem_3602 R ?_
    rw [aux_eq_lem_10052, eq_of_complex_lem_520 R (σ := σ.trans aux_sym_4629) fun y b => (congrArg star (k y b)).trans (star_star y), a, Matrix.map_zero _ (map_zero _)]
    simp
theorem aux_eq_lem_1414 (a : x ∈ aux_sym_10258 E ρ) (b : y ∈ aux_sym_10258 E ρ) (e : ρ x = ρ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ =>
  (complex_iff_lem_20.1 (sub_mem a b) σ).elim (fun p => eq_zero_of_complex_lem_21 R p (by rw [map_sub, e, sub_self])) id)
theorem mem_of_complex_lem_112 (x : aux_sym_3583 D.n ℂ) (a : y ∈ aux_sym_10258 E ρ) : B D.L x y ∈ aux_sym_10258 E ρ := complex_iff_lem_20.2 fun σ => (complex_iff_lem_20.1 a σ).imp_right fun z => by
  rw [aux_eq_lem_8101, eq_of_complex_lem_1024 R, z]; simp
theorem aux_eq_lem_16310 (a : X ∈ 𝔪) : ∃ x ∈ aux_sym_10258 E ρ, ρ x = X := (R.lift X a).imp fun _ b => ⟨complex_iff_lem_20.2 b.2, b.1⟩
theorem aux_sym_3787 : ∃ v, ρ (aux_decl_38 v) ≠ 0 := not_forall.1 fun z => R.mem.2.2.1.ne.elim fun X a => a.2 fun Y _ => by
  obtain ⟨x, -, rfl⟩ := aux_eq_lem_16310 R a.1
  rw [eq_of_linear_map_complex_lem_8 (g := 0) z]; simp
theorem complex_finset_eq_lem_2 : ∃ T : Finset aux_sym_5908, ∀ τ, ∃ σ ∈ T, aux_sym_360 E (σ.trans τ) (.refl ℂ) ∧ ∀ u : aux_sym_5908 → aux_sym_3583 D.n ℂ, (∀ σ, u σ ∈ aux_sym_10258 E ρ) →
    ρ (S τ (∑ σ ∈ T, S σ (u σ))) = ρ (S (σ.trans τ) (u σ)) := by
  obtain ⟨θ, h_step_28617, -, h_step_41897, h_step_18029, T, T1, aux_sym_1183⟩ := aux_sym_734 R.mem.2.1
  refine ⟨T, fun τ => (T1 τ.symm).imp fun σ a => ⟨a.1, h_step_18029 _ _ (τ.eq_symm_apply.1 a.2), fun u b => ?_⟩⟩
  simp only [map_sum, aux_eq_lem_10052]
  exact Finset.sum_eq_single_of_mem σ a.1 fun σ' c d => (complex_iff_lem_20.1 (b σ') (σ'.trans τ)).resolve_left fun p =>
    d (aux_sym_1183 σ' c σ a.1 ((τ.eq_symm_apply.2 (p θ h_step_28617 h_step_41897)).trans a.2.symm))
theorem aux_eq_lem_13633 {ω : aux_sym_5046 D.n ℚ} (a : ω ∈ auxDef_2239 D) : ∃ f ∈ E, star f = f ∧ ∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x := by
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_3787 R
  obtain ⟨f, y, aux_sym_2778, y2⟩ : ∃ (f : ℂ) (y : _), ρ y ≠ 0 ∧ ρ (aux_sym_9701 ω *ᵥ y - f • y) = 0 := by
    by_contra! c
    refine aux_sym_6589 (((Module.End.iSup_maxGenEigenspace_eq_top (aux_sym_9701 ω).mulVecLin).ge.trans (iSup_le (a := LinearMap.ker ρ) fun f y b => ?_))
      (Submodule.mem_top (x := aux_decl_38 v)))
    replace b := (Module.End.mem_maxGenEigenspace _ _ _).1 b
    obtain ⟨k, b⟩ := b
    induction k generalizing y with
    | zero => rw [show y = 0 from b]; exact zero_mem _
    | succ k ih => exact by_contra fun z => c f y z (ih (aux_sym_9701 ω *ᵥ y - f • y) (by rw [pow_succ] at b; exact b))
  let g := ρ ∘ₗ ((aux_sym_9701 ω).mulVecLin - f • .id)
  have hg : ∀ x, g x = ρ (aux_sym_9701 ω *ᵥ x - f • x) := fun _ => rfl
  have aux_sym_9892 : ∀ x y, g (B D.L x y) = ρ x * g y - g y * ρ x := fun x y => by rw [hg, hg, eq_of_complex_lem_11 a, ← map_smul, ← map_sub, eq_of_complex_lem_1024 R]
  have e := (R.mem.2.2.1.min ((LinearMap.ker g).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X b => by
    obtain ⟨x, -, rfl⟩ := aux_eq_lem_16310 R b
    rintro _ ⟨y, c, rfl⟩
    exact ⟨_, (aux_sym_9892 x y).trans (by rw [show g y = 0 from c]; simp), eq_of_complex_lem_1024 R x y⟩).resolve_left fun z => aux_sym_2778 (z.le ⟨y, y2, rfl⟩)
  have k : ∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x := fun x => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← hg]
    refine aux_lem_4078 R.mem.2.2.1 (R.ran _) fun Y b => ?_
    obtain ⟨y, c, rfl⟩ := e.ge b
    rw [eq_comm, ← sub_eq_zero, ← aux_sym_9892, aux_sym_144, map_neg, aux_sym_9892, show g y = 0 from c]; simp
  obtain ⟨p, q, d⟩ : ∃ p q, ρ (aux_decl_38 v) p q ≠ 0 := by_contra fun z => aux_sym_6589 (Matrix.ext fun p q => by_contra fun d => z ⟨p, q, d⟩)
  refine ⟨f, ?_, smul_left_injective ℂ aux_sym_6589 ?_, k⟩
  · rw [(eq_div_iff d).2 (congrFun (congrFun (k (aux_decl_38 v)) p) q).symm, ← aux_eq_lem_8500]
    exact div_mem (aux_lem_13452 R (aux_lem_20939 _) p q) (aux_lem_13452 R (aux_lem_20939 _) p q)
  · have := eq_zero_of_complex_lem_21 R complex_lem_226 (x := aux_sym_9701 ω *ᵥ aux_decl_38 v - f • aux_decl_38 v) (by rw [map_sub, map_smul, k, sub_self])
    rw [map_sub, eq_of_complex_lem_255, eq_of_complex_lem_864, aux_sym_1555, map_sub, map_smul, k, sub_eq_zero] at this
    exact this.symm
variable (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3)
include a2
theorem aux_lem_11485 (a : x ∈ aux_sym_10258 E ρ) (b : matrixDef_318 E (ρ x)) : AuxStruct101 E x := fun k => aux_sym_6963 a2 R.mem.2.1 fun σ c => congrFun
  (aux_eq_lem_1414 R (mem_of_complex_lem_77 (fun u v _ => c u v) a) a ((eq_of_complex_lem_520 R c x).trans (Matrix.ext fun p q => c _ (b p q)))) k
theorem aux_eq_lem_14589 (a : X ∈ 𝔪) (b : matrixDef_318 E X) (c : Xᴴ * diagonal h + diagonal h * X = 0) : ∃ v, ρ (aux_decl_38 v) = X := by
  obtain ⟨x, x1, rfl⟩ := aux_eq_lem_16310 R a
  obtain ⟨T, hT⟩ := complex_finset_eq_lem_2 R
  have k : ∀ τ, ρ (S τ (∑ σ ∈ T, S σ x)) = ρ x := fun τ => by
    obtain ⟨σ, -, p, e⟩ := hT τ
    rw [e _ fun _ => x1]
    rcases p.symm.aux_sym_105 R.mem.2.1 with k | k
    exacts [congrArg ρ ((aux_lem_11485 R a2 x1 b).congr k), (congrArg ρ ((aux_lem_11485 R a2 x1 b).conj k)).trans (aux_eq_lem_3602 R c)]
  choose q hq using fun i => eq_of_complex_lem_251 a2 (c := (∑ σ ∈ T, S σ x) i) fun τ => congrFun
    (aux_eq_lem_12306 R (x := S τ _) fun σ => (k (τ.trans σ)).trans (k σ).symm) i
  exact ⟨q, (congrArg ρ (funext hq)).trans (k (.refl ℂ))⟩
theorem eq_of_linear_map_complex_lem_19 (Φ : aux_sym_9930 ι →ₗ[ℂ] aux_sym_9930 ι) (a : ∀ v, Φ (ρ (aux_decl_38 v)) ∈ 𝔪 ∧ matrixDef_318 E (Φ (ρ (aux_decl_38 v))) ∧
    (Φ (ρ (aux_decl_38 v)))ᴴ * diagonal h + diagonal h * Φ (ρ (aux_decl_38 v)) = 0) : ∃ t : aux_sym_5046 D.n ℚ, ∀ x, ρ (aux_sym_9701 t *ᵥ x) = Φ (ρ x) := by
  choose w hw using fun j => aux_eq_lem_14589 R a2 (a (Pi.single j 1)).1 (a _).2.1 (a _).2.2
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := ρ ∘ₗ (aux_sym_9701 _).mulVecLin) (g := Φ ∘ₗ ρ) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one, ← aux_eq_lem_8533, ← hw]; rfl
theorem aux_lem_9395 {f : ℂ} (a : f ∈ E) (b : star f = f) : ∃ ω ∈ auxDef_2239 D, ∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x := by
  obtain ⟨ω, e⟩ := eq_of_linear_map_complex_lem_19 R a2 (f • .id) fun v => by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    refine ⟨𝔪.smul_mem _ (R.ran _), fun p q => mul_mem a (aux_lem_13452 R (aux_lem_20939 v) p q), ?_⟩
    have := aux_lem_25425 R (aux_decl_38 v)
    rw [aux_sym_1555] at this
    rw [conjTranspose_smul, b, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_zero]
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  exact ⟨ω, fun z => ext_iff_mulVec.2 fun v => aux_lem_29068 (aux_eq_lem_12306 R fun σ => by
    simp only [← mulVec_mulVec, aux_eq_lem_12169, aux_eq_lem_8500 ω, eq_of_complex_lem_255, aux_eq_lem_8101, e, eq_of_complex_lem_1024 R, smul_sub, mul_smul_comm, smul_mul_assoc]), e⟩
omit R
theorem aux_sym_5619 : auxDef_3992 := fun _ _ _ _ _ _ _ _ _ _ R => ⟨fun _ a b => ⟨let ⟨x, c, d⟩ := aux_eq_lem_16310 R a; ⟨x, d, aux_lem_11485 R a2 c (by rwa [d]),
  complex_iff_lem_20.1 c⟩, aux_eq_lem_14589 R a2 a b⟩, fun _ => aux_eq_lem_13633 R, fun _ => aux_lem_9395 R a2⟩

end aux_sym_6671.LT.A
