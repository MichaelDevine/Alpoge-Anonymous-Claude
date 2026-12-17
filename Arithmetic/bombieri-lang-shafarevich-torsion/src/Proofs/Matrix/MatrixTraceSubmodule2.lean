import Proofs.Matrix.MatrixLinearMapAlgHom3
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_10572
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 mvpolyMatrixDef_2 aux_sym_1133)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_lem_32783 : auxDef_11639 := by
  intro _ aux_sym_725 g p _ _ R
  have e : ∀ J, mvpolyMatrixDef_2 (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = mvpolyMatrixDef_2 R.Hp J ⊗ₖ mvpolyMatrixDef_2 R.Hp J := fun J => by
    ext a b; simp [mvpolyMatrixDef_2]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.aux_sym_9310 a ⊗ₖ 1 + 1 ⊗ₖ R.aux_sym_9310 a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : aux_sym_8611 g × aux_sym_8611 g => (aux_sym_725 g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.aux_sym_1508 v h w]
    ext a b
    simp only [aux_sym_1133, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem aux_lem_20155 {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem aux_sym_4640 {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem aux_lem_7704 : auxDef_10156 := by
  intro aux_sym_5150 ht aux_sym_9236 g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := aux_sym_5150 g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (aux_sym_8611 g) (aux_sym_8611 g)
  replace r1 : ∀ γ, R.ρ γ = auxDef_6169 γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (aux_sym_4640 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.aux_sym_9310 a = aux_decl_677 a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := aux_sym_4640 (.refl _) a 1 (of (Function.curry x))
    have v := aux_sym_4640 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((aux_sym_8611 g × aux_sym_8611 g) × aux_sym_8611 g × aux_sym_8611 g → ℝ) →ₗ[ℝ] aux_decl_822 g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => aux_lem_20155 _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := aux_sym_9236 g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : aux_decl_822 g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => aux_lem_20155 (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (aux_sym_4640 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [auxDef_6169, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := aux_lem_20155 (p := submoduleDef_133 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ submoduleDef_133 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize aux_sym_10930 p.2.1 - aux_sym_10930 q.2.1 = a at k ⊢
  have u := aux_sym_4640 s (aux_decl_677 a) 1 (aux_sym_7674 y)
  have v := aux_sym_4640 s 1 (-aux_decl_677 a) (aux_sym_7674 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-aux_decl_677 a)ᵀ.submatrix s s = aux_decl_677 a by ext x z; simp [aux_decl_677, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (aux_decl_677 a * aux_sym_7674 y) (aux_sym_7674 y * aux_decl_677 a)).symm.subst (motive := (· ∈ submoduleDef_133 Λ)) k

section
variable (R : Type) [CommRing R]
theorem aux_eq_lem_3513 (γ δ : aux_sym_5458 g) : aux_sym_2041 R (γ * δ) = aux_sym_2041 R γ * aux_sym_2041 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem aux_eq_lem_1694 : aux_sym_2041 R (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_2959 (γ : aux_sym_5458 g) : aux_sym_2041 R γ⁻¹ * aux_sym_2041 R γ = 1 := by rw [← aux_eq_lem_3513, inv_mul_cancel, aux_eq_lem_1694]
def linearMapAlgHomDef_4 (γ : aux_sym_5458 g) : AuxNs196 g R →ₐ[R] AuxNs196 g R :=
  .ofLinearMap (LinearMap.mulRight R (aux_sym_2041 R γ⁻¹) ∘ₗ LinearMap.mulLeft R (aux_sym_2041 R γ)) (by simpa using aux_eq_lem_2959 R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (aux_sym_2041 R γ⁻¹), aux_eq_lem_2959]
theorem aux_eq_lem_5777 (γ : aux_sym_5458 g) (a : AuxNs196 g R) : linearMapAlgHomDef_4 R γ⁻¹ (linearMapAlgHomDef_4 R γ a) = a := by
  simp [linearMapAlgHomDef_4, mul_assoc, ← mul_assoc (aux_sym_2041 R γ⁻¹), aux_eq_lem_2959]
end
theorem aux_mem_lem_1787 (γ : aux_sym_5458 g) {U U' : Set (AuxNs196 g ℚ)} (h : ∀ a ∈ U, linearMapAlgHomDef_4 ℚ γ a ∈ U') {Y : AuxNs196 g ℝ} (hY : Y ∈ submoduleDef_92 U) :
    linearMapAlgHomDef_4 ℝ γ Y ∈ submoduleDef_92 U' := aux_lem_20155 (linearMapAlgHomDef_4 ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [linearMapAlgHomDef_4, aux_sym_2041, Matrix.mul_apply]⟩)

theorem trace_eq_lem_2 (γ : aux_sym_5458 g) (a b : AuxNs196 g ℝ) : (linearMapAlgHomDef_4 ℝ γ a * b).trace = (a * linearMapAlgHomDef_4 ℝ γ⁻¹ b).trace := by
  change (aux_sym_2041 ℝ γ * a * aux_sym_2041 ℝ γ⁻¹ * b).trace = (a * (aux_sym_2041 ℝ γ⁻¹ * b * aux_sym_2041 ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem aux_sym_113 {Γ : Subgroup (aux_sym_5458 g)} {U : Set (AuxNs196 g ℚ)} (h : ∀ a ∈ U, aux_sym_5475.subgroupFinsetSumDef_2 ℝ Γ a) {Y : AuxNs196 g ℝ} (hY : Y ∈ submoduleDef_92 U) :
    aux_sym_5475.subgroupFinsetSumDef Γ Y := by
  let Ψ : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ → AuxNs196 g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, aux_sym_1247⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (aux_lem_20155 (p := .span ℝ (auxDef_13176 ℝ '' (Γ : Set (aux_sym_5458 g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (auxDef_13176 ℝ γ - auxDef_13176 ℝ 1) := funext fun b =>
        (v b).trans (by simp [auxDef_13176, aux_eq_lem_1694, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun aux_sym_1247 b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem aux_lem_30040 : auxDef_10137 := by
  intro aux_sym_725 mon aux_sym_4147 aux_sym_10256 g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := aux_sym_10256 g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => aux_sym_9071 p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show aux_sym_822 (sym p.2.1) = aux_sym_10930 p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at aux_sym_9878
  replace aux_sym_6544 : ∀ q ∈ S, ∀ q' ∈ S, aux_sym_10930 q.2.1 - aux_sym_10930 q'.2.1 ∈ aux_sym_4713 𝔫 := fun q a q' b => aux_sym_6544 q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, aux_sym_10930 (aux_sym_5466 γ q.2).1 = linearMapAlgHomDef_4 ℝ γ (aux_sym_10930 q.2.1) := fun γ q a => ((aux_sym_725 g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ aux_sym_4713 𝔫, linearMapAlgHomDef_4 ℝ γ Y ∈ aux_sym_4713 𝔫 := fun γ a Y => aux_mem_lem_1787 γ fun x hx => by
    refine aux_sym_1186 (𝔫.comap (linearMapAlgHomDef_4 ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := aux_mem_lem_1787 γ⁻¹ (U' := {x | linearMapAlgHomDef_4 ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := aux_eq_lem_5777 ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (aux_sym_6544 _ (hc.aux_sym_940 γ a q b) _ (hc.aux_sym_940 γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, aux_eq_lem_5777] at this
    exact this
  refine ⟨aux_sym_10930 p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (linearMapAlgHomDef_4 ℝ γ (aux_sym_10930 p.2.1 - A) - (aux_sym_10930 p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => aux_sym_113 (fun a ha => ((aux_sym_4147 g Γ).2 a (aux_sym_9878 a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (aux_sym_6544 _ (hc.aux_sym_940 γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, trace_eq_lem_2, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (aux_sym_6544 q hq p hp) a1

def aux_sym_8534 {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem aux_sym_8534.aux_sym_73 [Fintype m] [Fintype n] (h : aux_sym_8534 f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem aux_sym_8534.r [Fintype m] [Fintype n] (h : aux_sym_8534 f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem aux_sym_8534.T (h : aux_sym_8534 f A a) : aux_sym_8534 f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem aux_sym_8534.aux_sym_60 (h : aux_sym_8534 f A a) (h' : aux_sym_8534 f B b) : aux_sym_8534 f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem aux_sym_8534.aux_sym_6806 (h : aux_sym_8534 f A a) (h' : aux_sym_8534 f B b) : aux_sym_8534 (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem aux_lem_12074 (c : Bool → AuxNs196 g R) (j : Bool) : aux_sym_8534 (aux_sym_180 j) (auxDef_4856 c) (c j) :=
  ⟨by ext; simp [aux_eq_lem_4567], fun p r x => by
    obtain ⟨i, q, rfl⟩ := aux_eq_lem_4733 r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [aux_eq_lem_4567, this, this.symm]⟩
end

theorem aux_eq_lem_5690 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (γ : aux_sym_5458 g) {v : complexDef_360 g} (h : v ∈ aux_sym_7103 g) : aux_sym_47 γ.1 (sym v) = sym (auxDef_2809 γ v) := by
  obtain ⟨a, -, b, -⟩ := (aux_sym_4350 g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (aux_sym_2041 ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem aux_lem_11171 : auxDef_1000 := by
  intro aux_sym_4350 _ aux_sym_3338 aux_sym_5336 aux_sym_9828 g d e _ _ h S Γ ρ hc hH cn aux_sym_3452 aux_sym_9157
  obtain ⟨aux_sym_8407, -, aux_sym_6691, b⟩ := aux_sym_3338 g
  choose π hπ using aux_sym_8407
  have aux_sym_9412 : ∀ j, Function.Injective (aux_sym_180 j : aux_sym_8611 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (aux_lem_20930.1 e).2, fun _ _ e => (aux_lem_20930.1 e).2⟩
  have aux_sym_2167 : ∀ p ∈ S, p.2.1 = auxDef_4909 fun j => auxDef_10143 j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := aux_sym_3452.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => aux_sym_6691 j (hH p a)
  have aux_sym_6023 : ∀ p ∈ S, ∀ j, aux_sym_8534 (aux_sym_180 j) (aux_sym_10930 p.2.1) (aux_sym_822 (sym (auxDef_10143 j p.2.1))) := fun p a j =>
    ((congrArg aux_sym_10930 (aux_sym_2167 p a)).trans (B p a).2.1).symm ▸ aux_lem_12074 (fun j => aux_sym_10930 (auxDef_10143 j p.2.1)) j
  have h_step_55896 : ∀ (γ : Γ) j, aux_sym_8534 (aux_sym_180 j) γ.1.1 (ρ j γ).1 := fun γ j => (aux_sym_3452.2 γ).symm ▸ aux_lem_12074 _ j
  have bi : ∀ (γ : Γ) j, aux_sym_8534 (aux_sym_180 j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ h_step_55896 γ⁻¹ j
  have h_step_33566 : ∀ (γ : Γ) j, aux_sym_8534 (aux_sym_180 j) (aux_sym_2041 ℝ γ.1) (aux_sym_2041 ℝ (ρ j γ)) := fun γ j => by
    rw [aux_sym_2041, aux_sym_3452.2 γ, aux_eq_lem_5206 Int.cast Int.cast_zero]; exact aux_lem_12074 _ j
  have aux_sym_5053 : ∀ (γ : Γ) j Z, (auxDef_13176 ℝ γ.1 Z).submatrix (aux_sym_180 j) (aux_sym_180 j) = auxDef_13176 ℝ (ρ j γ) (Z.submatrix (aux_sym_180 j) (aux_sym_180 j)) := fun γ j Z => by
    rw [auxDef_13176, auxDef_13176, ← map_inv, ← (h_step_33566 γ j).aux_sym_73 (aux_sym_9412 j), ← (h_step_33566 γ⁻¹ j).r (aux_sym_9412 j)]; rfl
  have aux_sym_8407 : ∀ j, aux_sym_8534 (aux_sym_180 j) (1 : AuxNs196 (g + g) ℝ) 1 := fun j => (matrixAlgHomDef_2 g ℝ).map_one ▸ aux_lem_12074 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact aux_sym_6691 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.aux_sym_940 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (aux_eq_lem_5690 aux_sym_4350 _ (aux_sym_6691 j (hH p a))).symm⟩
    exact (congrArg (auxDef_10143 j) ((congrArg _ (aux_sym_2167 p a)).trans ((B p a).2.2.1 _ _ (aux_sym_3452.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (linearMapDef_78 g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (h_step_55896 γ j).1, Matrix.one_apply, (aux_sym_9412 j).eq_iff] using aux_sym_9157 γ γ.2 (aux_sym_180 j p) (aux_sym_180 j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have aux_sym_4725 := fun j => (aux_sym_9412 j).prodMap (aux_sym_9412 j)
    have aux_sym_10261 := fun j => ((((aux_sym_6023 p hp j).aux_sym_60 (aux_sym_6023 q hq j)).aux_sym_6806 (aux_sym_8407 j)).aux_sym_60 ((aux_sym_8407 j).aux_sym_6806 ((aux_sym_6023 p hp j).aux_sym_60 (aux_sym_6023 q hq j)).T))
    let Ψ : aux_decl_822 (g + g) ℝ →ₗ[ℝ] aux_decl_822 g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => aux_lem_20155 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : aux_decl_822 (g + g) ℤ, y'.submatrix (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((aux_sym_4725 j).prodMap (aux_sym_4725 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (submoduleDef_133 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (aux_sym_5336 _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, auxDef_6169, auxDef_6169, ← ((h_step_55896 _ j).aux_sym_6806 (bi _ j).T).aux_sym_73 (aux_sym_4725 j), ← ((h_step_55896 _ i).aux_sym_6806 (bi _ i).T).r (aux_sym_4725 i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((aux_sym_10261 j).aux_sym_73 (aux_sym_4725 j) _ _) ((aux_sym_10261 i).r (aux_sym_4725 i) _ _)).subst (motive := (· ∈ submoduleDef_133 Λ)) k
  · obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_sym_9828 _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (aux_sym_180 j) (aux_sym_180 j), fun γ => by rw [← aux_sym_5053, aux_sym_7014 _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := aux_sym_619 p hp
    let Ψ : AuxNs196 (g + g) ℝ →ₗ[ℝ] AuxNs196 g ℝ := ⟨⟨fun t => t.submatrix (aux_sym_180 j) (aux_sym_180 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := aux_lem_12074 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (auxDef_4856 fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((aux_sym_5053 ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (aux_sym_6023 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (aux_sym_9412 j) _ _) (t.aux_sym_73 (aux_sym_9412 j) _ _)).subst (motive := (· ∈ U)) k

end aux_sym_9078.aux_sym_10572
