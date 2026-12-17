import Proofs.Matrix.MatrixFinrankSubmodule50
import Proofs.Matrix.MatrixLinearMapAlgHomEq2
import Proofs.Polynomial.PolyMatrixDetEq45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_3199 Polynomial
open Lie (aux_sym_1028)
open scoped ComplexOrder
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {m : ℕ} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_5046 m ℚ}

open scoped MatrixOrder in
theorem of_matrix_lem_20 {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (p : H.PosDef) : (aux_sym_5816 H).PosDef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u := p.det_pos.ne'
  rw [det_mul] at u
  rw [map_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← eq_of_matrix_lem_864]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit
    (((isUnit_iff_isUnit_det B).2 (right_ne_zero_of_mul u).isUnit).map aux_sym_5816))
theorem aux_mem_lem_2605 (h : y ∈ D.X) : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_eq_lem_1590 (x : aux_sym_3583 D.n ℝ) : aux_sym_2332 D.L y *ᵥ x = x + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x := by
  rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
theorem aux_mem_lem_908 (h : D.aux_sym_5787 U y) : ∀ x ∈ aux_sym_4713 U, aux_sym_2332 D.L y *ᵥ x ∈ aux_sym_4713 U := fun x a => by
  rw [aux_eq_lem_1590]; exact add_mem a (Submodule.smul_mem _ _ (aux_sym_10238 h.2.2 _ (aux_sym_10238 h.2.2 x a)))
theorem aux_lt_lem_951 (h : y ∈ D.X) {x : aux_sym_3583 D.n ℝ} (n : x ≠ 0) : x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L y *ᵥ x < 0 := by
  have := (aux_mem_lem_2605 h).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, neg_pos] at this
theorem aux_sym_10098 (d : D.aux_sym_1508 U = U) {K M : Type} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module ℝ M] [Module K M]
    [IsScalarTower ℝ K M] (f : aux_sym_3583 D.n ℝ →ₗ[ℝ] M) {W : Submodule K M}
    (h : ∀ x ∈ aux_sym_4713 U, ∀ z ∈ aux_sym_4713 U, f (ad D.L ℝ x *ᵥ z) ∈ W) : ∀ x ∈ aux_sym_4713 U, f x ∈ W := by
  refine (aux_lem_31391 (W := (W.restrictScalars ℝ).comap f)).2 fun x a => ?_
  rw [← d] at a
  refine Submodule.span_le (p := (((W.restrictScalars ℝ).comap f).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℝ).compLeft _)).2 ?_ a
  rintro _ ⟨x, a, z, b, rfl⟩
  have := h _ (aux_sym_7515 a) _ (aux_sym_7515 b)
  rwa [aux_eq_lem_7051] at this
theorem aux_sym_3853 (h : D.aux_sym_5787 U y) (d : D.aux_sym_1508 U = U) {z : aux_sym_3583 D.n ℝ} (a : z ∈ aux_sym_4713 U)
    (o : ∀ x ∈ aux_sym_4713 U, ∀ x' ∈ aux_sym_4713 U, (ad D.L ℝ x *ᵥ x') ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = 0) : z = 0 := by_contra fun n => (aux_lt_lem_951 h.1 n).ne (by
  rw [aux_eq_lem_3627]
  exact aux_sym_10098 d ((dotProductBilin ℝ ℝ).flip (aux_sym_9261 D.L ℝ *ᵥ z)) (W := (⊥ : Submodule ℝ ℝ)) o _ (aux_mem_lem_908 h z a))
theorem aux_sym_869 (x : aux_sym_3583 D.n ℝ) : aux_sym_6249 ρ ℂ (aux_sym_135 x) = aux_sym_5816 (aux_sym_6249 ρ ℝ x) := complex_eq_lem_393 ρ x
theorem aux_eq_lem_8464 (s : aux_sym_1043 y U (aux_sym_6249 ρ ℂ)) {x z : aux_sym_3583 D.n ℝ} (a : x ∈ aux_sym_4713 U) (b : z ∈ aux_sym_4713 U) :
    aux_sym_6249 ρ ℝ (ad D.L ℝ x *ᵥ z) = aux_sym_6249 ρ ℝ x * aux_sym_6249 ρ ℝ z - aux_sym_6249 ρ ℝ z * aux_sym_6249 ρ ℝ x := aux_injective_lem_311 (by
  rw [← aux_sym_869, complex_eq_lem_619, (s _ (aux_sym_3800.2 a)).1 _ (aux_sym_3800.2 b), map_sub, map_mul, map_mul, aux_sym_869, aux_sym_869])
variable (t : D.aux_sym_5787 U y) (d : D.aux_sym_1508 U = U) (s : aux_sym_1043 y U (aux_sym_6249 ρ ℂ)) (i : Set.InjOn (aux_sym_6249 ρ ℂ) (aux_sym_13 U))
include t d s i
theorem aux_sym_198 (w : auxDef_375) {v₀ : Fin m → ℂ}
    (c : Set.BijOn (fun A : aux_sym_5046 m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (aux_sym_6249 ρ ℂ '' aux_sym_13 U)) Set.univ) :
    ∃ H : aux_sym_5046 m ℝ, H.PosDef ∧ ∀ x ∈ aux_sym_4713 U, (aux_sym_6249 ρ ℝ x)ᵀ * H = -(H * aux_sym_6249 ρ ℝ (aux_sym_2332 D.L y *ᵥ x)) := by
  have h_step_28263 := (aux_mem_lem_2605 t.1).1
  have e : Algebra.adjoin ℂ (aux_sym_6249 ρ ℂ '' aux_sym_13 U) = Algebra.adjoin ℂ (Set.range fun x : aux_sym_4713 U => aux_sym_5816 (aux_sym_6249 ρ ℝ x)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨x, a, rfl⟩
      refine aux_lem_4604 (W := (Algebra.adjoin ℂ (Set.range fun x : aux_sym_4713 U => aux_sym_5816 (aux_sym_6249 ρ ℝ x))).toSubmodule.comap (aux_sym_6249 ρ ℂ))
        (fun x a => Algebra.subset_adjoin ?_) a
      exact ⟨⟨_, aux_sym_7515 a⟩, (aux_sym_869 _).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨_, aux_sym_3800.2 x.2, aux_sym_869 _⟩
  rw [e] at c
  obtain ⟨β, hβ⟩ : ∃ β : aux_sym_4713 U →ₗ[ℝ] aux_sym_4713 U →ₗ[ℝ] aux_sym_4713 U, ∀ x z, (β x z).1 = ad D.L ℝ x *ᵥ z :=
    ⟨LinearMap.mk₂ ℝ (fun x z => ⟨_, aux_lem_13239 t.2.1 x x.2 z z.2⟩)
      (fun x x' z => Subtype.ext (by simp only [aux_sym_1028, Submodule.coe_add, aux_sym_5935, add_mulVec]))
      (fun c x z => Subtype.ext (by simp only [aux_sym_1028, Submodule.coe_smul, aux_sym_8511, smul_mulVec]))
      (fun _ _ _ => Subtype.ext (by simp only [aux_sym_1028, Submodule.coe_add, mulVec_add]))
      fun _ _ _ => Subtype.ext (by simp only [aux_sym_1028, Submodule.coe_smul, mulVec_smul]), fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : aux_sym_4713 U →ₗ[ℝ] aux_sym_4713 U, ∀ x, (θ x).1 = aux_sym_2332 D.L y *ᵥ x :=
    ⟨(aux_sym_2332 D.L y).mulVecLin.restrict (aux_mem_lem_908 t), fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℝ (aux_sym_4713 U), ∀ x z, κ x z = x.1 ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z :=
    ⟨(Matrix.toBilin' (aux_sym_9261 D.L ℝ)).restrict _, fun x z => Matrix.toBilin'_apply' _ x.1 z.1⟩
  obtain ⟨H, p, h⟩ := aux_lem_26704 w β θ κ (aux_sym_6249 ρ ℝ ∘ₗ (aux_sym_4713 U).subtype) (v₀ := v₀)
    (fun x z => Subtype.ext (by rw [Submodule.coe_neg, hβ, hβ, aux_eq_lem_10312]))
    (fun x => Subtype.ext (by rw [hθ, hθ, mulVec_mulVec, aux_eq_lem_5418 h_step_28263, one_mulVec]))
    (fun x z => Subtype.ext (by rw [hθ, hβ, hβ, hθ, hθ, (aux_lem_19859 h_step_28263).aux_sym_1028])) (fun x z => by rw [hκ, hκ, aux_eq_lem_3627])
    (fun x z u => by rw [hκ, hκ, hβ, hβ, aux_eq_lem_8861, aux_eq_lem_10312 u.1, neg_dotProduct, aux_eq_lem_3627])
    (fun x z => by
      simp only [hκ, hθ, aux_eq_lem_1590, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        aux_eq_lem_8861, neg_neg])
    (fun x n => by rw [hκ, hθ]; exact aux_lt_lem_951 t.1 fun o => n (Subtype.ext o))
    (fun z o => Subtype.ext (aux_sym_3853 t d z.2 fun x a x' b => by rw [← o ⟨x, a⟩ ⟨x', b⟩, hκ, hβ]))
    (fun x z o => Subtype.ext (funext fun k => ofReal_injective (congrFun (i (aux_sym_3800.2 x.2) (aux_sym_3800.2 z.2) (by
      rw [aux_sym_869, aux_sym_869]; exact congrArg aux_sym_5816 o)) k)))
    (fun x z => (congrArg _ (hβ x z)).trans (aux_eq_lem_8464 s x.2 z.2)) (fun v => c.2.2 trivial)
    fun a m o => c.2.1 m (zero_mem _) (o.trans (zero_mulVec _).symm)
  exact ⟨H, p, fun x a => (h ⟨x, a⟩).trans (by rw [← hθ ⟨x, a⟩]; rfl)⟩
theorem aux_sym_194 {H : aux_sym_5046 m ℝ} (p : H.PosDef) (h : ∀ x ∈ aux_sym_4713 U, (aux_sym_6249 ρ ℝ x)ᵀ * H = -(H * aux_sym_6249 ρ ℝ (aux_sym_2332 D.L y *ᵥ x)))
    {a : aux_sym_3583 D.n ℝ} (a1 : a ∈ aux_sym_4713 U) (a2 : ∀ x ∈ aux_sym_4713 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) :
    ∃ r : ℝ[X], ∀ J, J = aux_sym_6249 ρ ℝ a * aeval (aux_sym_6249 ρ ℝ a * aux_sym_6249 ρ ℝ a) r → J * J * J = -J ∧
      ∀ x ∈ aux_sym_4713 U ⊓ D.pp y, J * aux_sym_6249 ρ ℝ x = aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x) ∧ aux_sym_6249 ρ ℝ x * J = -aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  have aux_sym_741 := aux_sym_3800.2 a1
  have a3 : ∀ z ∈ aux_sym_13 U, aux_sym_1028 D.L ℂ (aux_sym_135 a) z = D.aux_sym_905 y *ᵥ z := aux_lem_4604 (W := LinearMap.eqLocus (ad D.L ℂ (aux_sym_135 a)).mulVecLin
    (D.aux_sym_905 y).mulVecLin) fun x b => (complex_eq_lem_619 _ _).symm.trans ((congrArg aux_sym_135 (a2 _ (aux_sym_7515 b))).trans (complex_eq_lem_619 _ _))
  have m : ∀ z ∈ aux_sym_13 U, -I • D.aux_sym_905 y *ᵥ z ∈ aux_sym_13 U := fun z b => Submodule.smul_mem _ _ (a3 z b ▸ aux_sym_2353 t.2.1 _ aux_sym_741 z b)
  have k : ∀ z ∈ aux_sym_13 U, -I • aux_sym_6249 ρ ℂ (aux_sym_135 a) * aux_sym_6249 ρ ℂ z - aux_sym_6249 ρ ℂ z * -I • aux_sym_6249 ρ ℂ (aux_sym_135 a) = aux_sym_6249 ρ ℂ (-I • D.aux_sym_905 y *ᵥ z) :=
    fun z b => by rw [map_smul, ← a3 z b, (s _ aux_sym_741).1 z b, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h' : ∀ x ∈ aux_sym_4713 U, (aux_sym_6249 ρ ℂ (aux_sym_135 x))ᴴ * aux_sym_5816 H = aux_sym_5816 H * aux_sym_6249 ρ ℂ (-aux_sym_135 (aux_sym_2332 D.L y *ᵥ x)) := fun x b => by
    rw [map_neg, aux_sym_869, aux_sym_869, eq_of_matrix_lem_864, ← map_mul, h x b, map_neg, map_mul, mul_neg]
  obtain ⟨r, hr⟩ := aux_sym_6061 (μ := -I • aux_sym_6249 ρ ℂ (aux_sym_135 a)) (𝔘 := (aux_sym_13 U).map (aux_sym_6249 ρ ℂ)) (H := aux_sym_5816 H) (by
      rintro _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩; exact ⟨_, aux_sym_2353 t.2.1 x b z c, (s x b).1 z c⟩)
    (Submodule.smul_mem _ _ (by
      rw [aux_sym_869]
      refine aux_sym_10098 d (aux_sym_5816.toLinearMap ∘ₗ aux_sym_6249 ρ ℝ) (fun x b z c => Submodule.subset_span ?_) a a1
      exact ⟨_, ⟨_, aux_sym_3800.2 b, rfl⟩, _, ⟨_, aux_sym_3800.2 c, rfl⟩, by
        rw [← (s _ (aux_sym_3800.2 b)).1 _ (aux_sym_3800.2 c), ← complex_eq_lem_619]; exact aux_sym_869 _⟩))
    (by
      rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
      rw [k x b, k _ (m x b), k _ (m _ (m x b))]
      have : D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ x = -(D.aux_sym_905 y *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', AuxStruct54.aux_sym_905, complex_eq_lem_155 (aux_mem_lem_2605 t.1), neg_mulVec]
      simp only [mulVec_smul, this]
      congr 1; match_scalars; linear_combination I * I_mul_I)
    (by
      rintro _ ⟨x, b, rfl⟩ c c1 e
      rw [k x b, ← map_smul] at e
      rw [← pow_two]
      refine (s x b).2 (eq_of_complex_lem_959 c1 ?_) (.refl ℂ)
      rw [mul_smul, ← i (m x b) (Submodule.smul_mem _ _ b) e, smul_smul]; simp)
    (of_matrix_lem_20 p)
    (by
      rw [conjTranspose_smul, smul_mul_assoc, h' a a1, aux_eq_lem_1590, ← a2 a a1, aux_sym_6513, mulVec_zero, smul_zero, add_zero]
      simp)
    (by
      rintro _ ⟨x, b, rfl⟩
      induction b using Submodule.span_induction with
      | mem _ b =>
        obtain ⟨x, b, rfl⟩ := b
        exact ⟨_, ⟨_, neg_mem (aux_sym_3800.2 (aux_mem_lem_908 t _ (aux_sym_7515 b))), rfl⟩, h' _ (aux_sym_7515 b)⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨Y, p, p'⟩ := p
        obtain ⟨Z, q, q'⟩ := q
        exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, add_mul, p', q', mul_add]⟩
      | smul c _ _ p =>
        obtain ⟨Y, p, p'⟩ := p
        exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, smul_mul_assoc, p', mul_smul_comm]⟩)
  refine ⟨r, fun J aux_sym_5952 => ?_⟩
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := hr (aux_sym_5816 J) (by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, aux_sym_869, aux_sym_5952, map_mul, ← aeval_algHom_apply, map_mul])
  refine ⟨aux_injective_lem_311 (by simpa only [map_mul, map_neg] using aux_sym_7167), fun x b => ?_⟩
  have aux_sym_725 := fun (c : ℝ) (c1 : c = 1 ∨ c = -1) => by
    have o := sub_mem (aux_sym_3800.2 b.1) (Submodule.smul_mem _ (I * c) (aux_sym_3800.2 (aux_sym_10238 t.2.2 x b.1)))
    exact aux_sym_4350 _ ⟨_, o, rfl⟩ c c1 (by
      rw [k _ o, ← map_smul, AuxStruct54.aux_sym_905, mulVec_sub, mulVec_smul, complex_eq_lem_106, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, aux_eq_lem_12914 t.1 b.2,
        show aux_sym_135 (-x) = -aux_sym_135 x from funext fun _ => ofReal_neg _]
      congr 1
      rcases c1 with rfl | rfl <;> match_scalars <;> simp)
  obtain ⟨p1, p2⟩ := aux_sym_725 1 (.inl rfl)
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_725 (-1) (.inr rfl)
  simp only [map_sub, map_smul, aux_sym_869, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ofReal_one, ofReal_neg, mul_one,
    mul_neg, smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg] at p1 p2 aux_sym_1323 aux_sym_1492
  constructor <;> apply aux_injective_lem_311 <;> simp only [map_mul, map_neg]
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p1 + (2 : ℂ)⁻¹ • aux_sym_1323
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p2 + (2 : ℂ)⁻¹ • aux_sym_1492

end aux_sym_6671.aux_sym_4958
