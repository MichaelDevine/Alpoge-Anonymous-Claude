import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.MvPolynomial.MvpolyPolyMatrix54
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475 aux_sym_6671.L

namespace aux_sym_6948
variable {n : ℕ} {L : MatrixSumStruct n}

theorem aux_lem_33201 {U : aux_sym_5898 n} {x : aux_sym_3583 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f (x i)) ∈ U) : x ∈ aux_sym_4713 U := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : x = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (x i)).support, b j • aux_sym_8218 fun i => b.coord j (x i) :=
    funext fun i => by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

def aux_sym_7848 (K : Type) [Field K] [CharZero K] : aux_sym_5046 n ℚ →+* aux_sym_5046 n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem aux_eq_lem_12082 (A : aux_sym_5046 n ℤ) : aux_sym_7848 K (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_2002 (t : ℚ) (A : aux_sym_5046 n ℚ) : aux_sym_7848 K (t • A) = (t : K) • aux_sym_7848 K A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem aux_eq_lem_627 (x : aux_sym_3583 n ℚ) : aux_sym_7848 K (ad L ℚ x) = ad L K fun i => (x i : K) := by
  simp only [ad, map_sum, aux_eq_lem_2002, aux_eq_lem_12082]
end
theorem aux_sym_2407 (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ℚ) : f (a * t) = a * f t := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem eq_of_linear_map_lem_38 (f : ℝ →ₗ[ℚ] ℚ) (A : aux_sym_5046 n ℚ) (y : aux_sym_3583 n ℝ) : (fun i => f ((aux_sym_7848 ℝ A *ᵥ y) i)) = A *ᵥ fun i => f (y i) :=
  funext fun i => (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => aux_sym_2407 f (y j) (A i j))
theorem eq_of_linear_map_lem_74 (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (A : aux_sym_5046 n ℚ) : f.mapMatrix (t • aux_sym_7848 ℝ A) = f t • A :=
  Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((aux_sym_2407 f t _).trans (mul_comm _ _))

theorem exists_of_finset_sum_lem (aux_sym_5655 : F.AuxNs5713) (D : AuxStruct54) {B : Set (aux_sym_3583 D.n ℝ)} {Γ : Set (aux_sym_5527 D.n)} {ι : Type} (π : ι → aux_sym_5527 D.n)
    (h0 : B.Nonempty) (h1 : B ⊆ D.X) (h2 : ∀ γ ∈ Γ, auxDef_4889 D.L D.y₀ γ ∧ (∀ δ ∈ Γ, γ * δ ∈ Γ) ∧ ∀ y ∈ B, aux_sym_47 γ y ∈ B)
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, π i ∈ Γ) ∧ ∀ b,
      ad D.L ℝ (y - y') * b - b * ad D.L ℝ (y - y') = ∑ i ∈ s, c i • (aux_sym_3459 (π i).1 * b * aux_sym_3459 (π i)⁻¹.1 - b)) :
    ∃ U, aux_sym_87 D B Γ U := by
  let aux_sym_4629 : aux_sym_5527 D.n → Module.End ℚ (aux_sym_5046 D.n ℚ) := fun γ => LinearMap.mulLeftRight ℚ (aux_sym_7426 ℚ γ, aux_sym_7426 ℚ γ⁻¹)
  let T : aux_sym_3583 D.n ℚ →ₗ[ℚ] Module.End ℚ (aux_sym_5046 D.n ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ aux_sym_5248 D.L ℚ
  have hT : ∀ x b, T x b = ad D.L ℚ x * b - b * ad D.L ℚ x := fun _ _ => rfl
  have hc : ∀ γ b, (aux_sym_4629 γ - 1) b = aux_sym_7426 ℚ γ * b * aux_sym_7426 ℚ γ⁻¹ - b := fun _ _ => rfl
  have c1 : ∀ γ δ, aux_sym_4629 (γ * δ) = aux_sym_4629 γ * aux_sym_4629 δ := fun γ δ => LinearMap.ext fun b => by
    show aux_sym_7426 ℚ (γ * δ) * b * aux_sym_7426 ℚ (γ * δ)⁻¹ = aux_sym_7426 ℚ γ * (aux_sym_7426 ℚ δ * b * aux_sym_7426 ℚ δ⁻¹) * aux_sym_7426 ℚ γ⁻¹
    simp only [_root_.mul_inv_rev, aux_eq_lem_4990, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => aux_sym_4629 γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, aux_sym_4629 γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ ((h2 γ hγ).2.1 δ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show aux_sym_4629 γ * aux_sym_4629 δ - 1 - (aux_sym_4629 γ - 1) - (aux_sym_4629 δ - 1) = (aux_sym_4629 γ - 1) * (aux_sym_4629 δ - 1) by noncomm_ring] at this
    exact this
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f ((y - y') i)) ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, aux_sym_8407, aux_sym_6691⟩ := h3 y hy y' hy'
    have : T (fun i => f ((y - y') i)) = ∑ i ∈ s, f (c i) • (aux_sym_4629 (π i) - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (aux_sym_6691 (aux_sym_7848 ℝ b))
      simp only [ad, aux_sym_3459, ← aux_eq_lem_12082 (K := ℝ), Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
        smul_sub, map_sub f.mapMatrix, map_sum, eq_of_linear_map_lem_74] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
      simp only [smul_sub]
      exact e
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (aux_sym_8407 i hi))
  obtain ⟨y, hy⟩ := h0
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := (aux_sym_5655 D (𝒜.comap T) y).1 ⟨h1 hy, fun x hx x' hx' => by
    rw [Submodule.mem_comap, show T (ad D.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, aux_eq_lem_5927]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx)), fun x hx => by
    rw [aux_eq_lem_10312]
    refine neg_mem (aux_lem_33201 fun f => ?_)
    rw [show ad D.L ℝ (aux_sym_8218 x) = _ from (aux_eq_lem_627 x).symm, eq_of_linear_map_lem_38]
    obtain ⟨w, aux_sym_8407, aux_sym_6691⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨_, v1 _ ((h2 γ hγ).2.2 y hy) y hy f, ?_⟩
      have e := eq_of_linear_map_lem_38 f (aux_sym_7426 ℚ γ) y
      rw [show aux_sym_7848 ℝ (aux_sym_7426 ℚ γ) *ᵥ y = aux_sym_47 γ y from congrArg (· *ᵥ y) (aux_eq_lem_12082 _)] at e
      show ad D.L ℚ _ = aux_sym_7426 ℚ γ * _ * aux_sym_7426 ℚ γ⁻¹ - ad D.L ℚ _
      rw [← aux_eq_lem_8366 (h2 γ hγ).1, ← aux_sym_6328, ← e]
      exact congrArg _ (funext fun i => map_sub f _ _))) : 𝒜 ≤ ((𝒜.comap T).map (aux_sym_5248 D.L ℚ)).comap
        (LinearMap.applyₗ (ad D.L ℚ fun i => f (y i)))) hx
    exact aux_injective_lem_139 D.mem (aux_sym_6691.trans ((hT x _).trans (aux_eq_lem_5927 x _).symm)) ▸ aux_sym_8407⟩
  have aux_sym_3055 : B ⊆ D.aux_sym_179 U y := fun x hx => aux_sym_10939.ge ⟨h1 hx, aux_lem_33201 (v1 x hx y hy)⟩
  refine ⟨U, fun x hx => ⟨((aux_sym_5655 D U y).2 aux_sym_8753).1 x (aux_sym_3055 hx), fun x' hx' =>
    ⟨h1 hx', sub_sub_sub_cancel_right x' x y ▸ sub_mem (aux_sym_3055 hx').2 (aux_sym_3055 hx).2⟩⟩, fun x hx => ?_⟩
  obtain ⟨m, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le (u1 hx))
  choose γ g1 g2 using fun i => (t i).2
  refine ⟨m, c, γ, g1, fun b => ?_⟩
  rw [← hT, ← ht, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl

theorem aux_sym_1508 {R : Type} [CommRing R] (y u w : aux_sym_3583 n R) :
    ad L R y *ᵥ ad L R u *ᵥ w = ad L R (ad L R y *ᵥ u) *ᵥ w + ad L R u *ᵥ ad L R y *ᵥ w := by
  rw [aux_eq_lem_5927, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]

theorem aux_iff_lem_359 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (h : y ∈ aux_sym_8060 D.L) (u : aux_sym_3583 D.n ℂ) : D.aux_sym_68 y *ᵥ u = u ↔ D.aux_sym_905 y *ᵥ u = I • u := by
  have h3 : D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := complex_eq_lem_155 h
  rw [AuxStruct54.aux_sym_68]
  generalize D.aux_sym_905 y = A at h3
  constructor
  · intro e
    have : A * -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) = I • -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) := by
      rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
        smul_smul I, I_mul_I, neg_one_smul, add_comm]
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · intro e
    rw [neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul I, I_mul_I]
    module

theorem aux_lem_25856 (D : AuxStruct54) {y z : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ} {T' : aux_sym_5046 D.n ℂ} (h1 : aux_sym_10576 D.L (D.e2 ξ)) (h2 : D.aux_sym_1065 ξ D.y₀ y)
    (h3 : T' * D.e2 ξ = 1) (hz : z ∈ D.pp y)
    (h : (1 - D.aux_sym_68 D.y₀) * T' * ad D.L ℂ (aux_sym_135 z) * D.e2 ξ * D.aux_sym_68 D.y₀ = 0) : z = 0 := by
  have hy : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h2.1
  have aux_sym_3055 := (aux_iff_lem_359 D hy _).1 h2.2
  have aux_sym_10146 : D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := complex_eq_lem_155 hy
  generalize D.e2 ξ = T at *
  have h4 := mul_eq_one_comm.1 h3
  obtain ⟨w, hw⟩ : ∃ w, w = aux_sym_135 y - T *ᵥ aux_sym_135 D.y₀ := ⟨_, rfl⟩
  have t1 : T * D.aux_sym_905 D.y₀ * T' = D.aux_sym_905 y - ad D.L ℂ w := by
    rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, ← aux_sym_6328, hw, sub_sub_cancel, h1.aux_eq_lem_13733 h4]
  rw [← hw] at aux_sym_3055
  have aux_sym_7014 : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ z = -z := by
    obtain ⟨x, rfl⟩ := hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', hy.1, neg_mulVec]
  have aux_sym_10311 : ∀ a b, ad D.L ℂ (aux_sym_135 a) *ᵥ aux_sym_135 b = aux_sym_135 (ad D.L ℝ a *ᵥ b) := fun a b => by rw [complex_eq_lem_106, eq_of_matrix_lem_759]
  obtain ⟨u, hu⟩ : ∃ u, u = aux_sym_135 z - I • aux_sym_135 (ad D.L ℝ y *ᵥ z) := ⟨_, rfl⟩
  have u1 : D.aux_sym_905 y *ᵥ u = I • u := by
    rw [hu, mulVec_sub, mulVec_smul, AuxStruct54.aux_sym_905, aux_sym_10311, aux_sym_10311, aux_sym_7014, show aux_sym_135 (-z) = -aux_sym_135 z from funext fun _ => ofReal_neg _,
      smul_sub, smul_smul, I_mul_I]
    module
  have aux_sym_8753 : ad D.L ℂ w *ᵥ u = 0 := by
    have e : D.aux_sym_905 y *ᵥ ad D.L ℂ w *ᵥ u = (2 * I) • ad D.L ℂ w *ᵥ u := by
      refine (aux_sym_1508 _ _ _).trans ?_
      rw [show ad D.L ℂ (aux_sym_135 y) = D.aux_sym_905 y from rfl, aux_sym_3055, u1, aux_sym_8511, smul_mulVec, mulVec_smul]
      module
    generalize ad D.L ℂ w *ᵥ u = s at e
    have e2 := congrArg (· *ᵥ s) aux_sym_10146
    simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul] at e2
    rw [← neg_smul, ← sub_eq_zero, ← sub_smul,
      show 2 * I * (2 * I) * (2 * I) - -(2 * I) = -6 * I by linear_combination 8 * I * I_mul_I] at e2
    exact (smul_eq_zero.1 e2).resolve_left (by simp)
  have aux_sym_10939 : D.aux_sym_68 D.y₀ *ᵥ T' *ᵥ u = T' *ᵥ u := (aux_iff_lem_359 D D.mem _).2 (by
    rw [← mulVec_smul, ← u1, ← sub_zero (D.aux_sym_905 y *ᵥ u), ← aux_sym_8753, ← sub_mulVec, ← t1, mulVec_mulVec, mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, h3, one_mul])
  have u4 := congrArg (· *ᵥ T' *ᵥ u) h
  simp only [← mulVec_mulVec, aux_sym_10939, zero_mulVec] at u4
  rw [mulVec_mulVec u T, h4, one_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at u4
  have h_step_45198 := congrArg (T *ᵥ ·) ((aux_iff_lem_359 D D.mem _).1 u4.symm)
  have aux_sym_5336 : ad D.L ℂ (aux_sym_135 z) *ᵥ u = -I • aux_sym_135 (ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z) := by
    rw [hu, mulVec_sub, aux_sym_6513, mulVec_smul, aux_sym_10311, zero_sub, neg_smul]
  have aux_sym_5555 : D.aux_sym_905 y *ᵥ ad D.L ℂ (aux_sym_135 z) *ᵥ u = 0 := by
    rw [aux_sym_5336, mulVec_smul, AuxStruct54.aux_sym_905, aux_sym_10311, aux_sym_1508, aux_sym_6513, aux_sym_7014, mulVec_neg, aux_sym_6513, neg_zero, add_zero]
    exact smul_eq_zero_of_right _ (funext fun _ => ofReal_zero)
  generalize ad D.L ℂ (aux_sym_135 z) *ᵥ u = k at h_step_45198 aux_sym_5336 aux_sym_5555
  simp only [mulVec_smul, mulVec_mulVec, h4, ← mul_assoc, t1, one_mulVec, sub_mulVec, aux_sym_5555, zero_sub] at h_step_45198
  have aux_sym_3657 := aux_sym_1508 (L := D.L) (aux_sym_135 y) w k
  rw [show ad D.L ℂ (aux_sym_135 y) = D.aux_sym_905 y from rfl, aux_sym_3055, aux_sym_5555, aux_sym_8511, smul_mulVec, mulVec_zero, add_zero,
    neg_eq_iff_eq_neg.1 h_step_45198, mulVec_neg, mulVec_smul, aux_sym_5555, smul_zero, neg_zero, smul_neg, smul_smul, I_mul_I, neg_one_smul,
    neg_neg, aux_sym_5336] at aux_sym_3657
  have aux_sym_9236 : ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z = 0 := funext fun i =>
    ofReal_eq_zero.1 (congrFun ((smul_eq_zero.1 aux_sym_3657.symm).resolve_left (by simp)) i)
  have aux_sym_4183 : ad D.L ℝ y *ᵥ z = 0 := by
    by_contra h0
    have := hy.2.dotProduct_mulVec_pos h0
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, aux_sym_7014,
      mulVec_neg, show ∀ a : aux_sym_3583 D.n ℝ, a + (2 : ℝ) • -a = -a from fun a => by module, mulVec_neg, neg_neg] at this
    nth_rewrite 1 [aux_eq_lem_10312] at this
    rw [neg_dotProduct, aux_eq_lem_8861, aux_sym_9236] at this
    simp at this
  rw [aux_sym_4183, mulVec_zero] at aux_sym_7014
  exact neg_eq_zero.1 aux_sym_7014.symm

theorem aux_sym_7747 (aux_sym_5655 : F.AuxNs5713) (D : AuxStruct54) {B : Set (aux_sym_3583 D.n ℝ)} {Γ : Set (aux_sym_5527 D.n)} {U : aux_sym_5898 D.n} (h : aux_sym_87 D B Γ U) {y : aux_sym_3583 D.n ℝ}
    (hy : y ∈ B) {𝔥 : Submodule ℂ (aux_sym_5046 D.n ℂ)} (h1 : matrixSubmoduleComplexDef_5 𝔥)
    (h2 : ∀ γ ∈ Γ, complexDef_221 𝔥 fun b => γ.1.map Int.cast * b * γ⁻¹.1.map Int.cast) {z : aux_sym_3583 D.n ℝ} (hz : z ∈ aux_sym_4713 U) :
    ad D.L ℂ (aux_sym_135 z) ∈ 𝔥 := by
  have a1 : ∀ x ∈ U, ∀ b, (∀ a ∈ 𝔥, a * b - b * a ∈ 𝔥) → aux_sym_7848 ℂ (ad D.L ℚ x) * b - b * aux_sym_7848 ℂ (ad D.L ℚ x) ∈ 𝔥 := by
    intro x hx b hb
    obtain ⟨m, c, γ, g1, g2⟩ := h.span x hx
    have : aux_sym_7848 ℂ (ad D.L ℚ x) * b - b * aux_sym_7848 ℂ (ad D.L ℚ x) =
        ∑ i, (c i : ℂ) • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b) := by
      clear hb
      induction b using Matrix.induction_on' with
      | h_zero => simp
      | h_add a b ha hb =>
        simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib, ha, hb]
      | h_std_basis i j t =>
        have e := congrArg (fun M => t • aux_sym_7848 ℂ M) (g2 (single i j 1))
        have e1 : t • aux_sym_7848 ℂ (single i j 1) = single i j t := Matrix.ext fun k l => by
          simp [aux_sym_7848, single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        simp only [map_sub, map_mul, map_sum, aux_eq_lem_2002, aux_eq_lem_12082] at e
        simp only [← e1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ t, ← Finset.smul_sum]
        exact e
    rw [this]
    exact sum_mem fun i _ => 𝔥.smul_mem _ (h2 _ (g1 i) 𝔥 b h1 hb)
  have a2 : ∀ x ∈ D.aux_sym_1508 U, aux_sym_7848 ℂ (ad D.L ℚ x) ∈ 𝔥 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [aux_eq_lem_5927, map_sub, map_mul, map_mul]
      exact a1 a ha _ fun s hs => neg_sub (aux_sym_7848 ℂ (ad D.L ℚ b) * s) _ ▸ neg_mem (a1 b hb s fun t ht => h1 t ht s hs)
    | zero => rw [aux_eq_zero_lem_1359, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [aux_sym_5935, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [aux_sym_8511, aux_eq_lem_2002]; exact 𝔥.smul_mem _ ha
  rw [((aux_sym_5655 D U y).2 (h.aux_sym_10867 y hy).1).2.1] at a2
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [show aux_sym_135 (aux_sym_8218 x) = fun i => (x i : ℂ) from funext fun _ => ofReal_ratCast _, ← aux_eq_lem_627]
    exact a2 x hx
  | zero => rw [show aux_sym_135 (0 : aux_sym_3583 D.n ℝ) = 0 from funext fun _ => ofReal_zero, aux_eq_zero_lem_1359]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show aux_sym_135 (a + b) = aux_sym_135 a + aux_sym_135 b from funext fun _ => ofReal_add _ _, aux_sym_5935]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show aux_sym_135 (t • a) = (t : ℂ) • aux_sym_135 a from funext fun _ => ofReal_mul _ _, aux_sym_8511]; exact 𝔥.smul_mem _ ha

theorem aux_le_lem_9829 (D : AuxStruct54) (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) (P Q : aux_sym_5046 D.n ℂ) (E : Submodule ℂ (aux_sym_5046 D.n ℂ))
    (h1 : ∀ z ∈ aux_sym_4713 U, P * ad D.L ℂ (aux_sym_135 z) * Q ∈ E) (h2 : ∀ z ∈ D.pp y, P * ad D.L ℂ (aux_sym_135 z) * Q = 0 → z = 0) :
    D.aux_sym_5355 U y ≤ Module.finrank ℂ E := by
  let φ : ↥(aux_sym_4713 U ⊓ D.pp y) →ₗ[ℝ] E := ⟨⟨fun z => ⟨_, h1 z z.2.1⟩, fun a b => Subtype.ext (by
    show P * ad D.L ℂ (aux_sym_135 (a.1 + b.1)) * Q = _ + _
    rw [show aux_sym_135 (a.1 + b.1) = aux_sym_135 a.1 + aux_sym_135 b.1 from funext fun _ => ofReal_add _ _, aux_sym_5935, mul_add, add_mul])⟩,
    fun t a => Subtype.ext (by
      show P * ad D.L ℂ (aux_sym_135 (t • a.1)) * Q = t • (P * ad D.L ℂ (aux_sym_135 a.1) * Q)
      rw [show aux_sym_135 (t • a.1) = (t : ℂ) • aux_sym_135 a.1 from funext fun _ => ofReal_mul _ _, aux_sym_8511, mul_smul_comm,
        smul_mul_assoc, Complex.coe_smul])⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) ((injective_iff_map_eq_zero φ).2 fun z hz =>
    Subtype.ext (h2 z z.2.2 (congrArg Subtype.val hz)))
  rw [finrank_real_of_complex] at this
  exact Nat.div_le_of_le_mul this
end aux_sym_6948

open aux_sym_6948 in
theorem aux_sym_176 (lv : F.aux_sym_3085) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1932 : mvpolyComplexFinsetDef_11) (aux_sym_1338 : auxDef_6274) : auxDef_11167 := by
  intro D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ hg d e _ _ h S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := aux_sym_1338 D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ hg
  have hX : ∀ x ∈ S, c.pt x.2.1 ∈ D.X := fun x hx => (c.bij.1 _ ((hcov.mem x hx).2 1 (one_mem _))).1
  refine exists_of_finset_sum_lem aux_sym_5655 D (fun γ : D.aux_sym_5807 M => γ.1) (hconn.1.image _) (Set.image_subset_iff.2 hX) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := (((lv D M).1 _).1 γ.2).1
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.aux_sym_940 γ hγ x hx, (congrArg c.pt ((if_pos ((hcov.mem x hx).2 1 (one_mem _))).trans
        (hg.1 γ x.2.1).1)).trans (c.bij.2 _ (h1.2.le ⟨_, hX x hx, rfl⟩)).2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, aux_sym_8407, aux_sym_6691⟩ := aux_sym_1932 _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, aux_sym_8407 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (aux_sym_6691 b)
    simp only [r1, r2, ← smul_sub, ← aux_sym_6328, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (two_ne_zero' ℝ),
      Finset.smul_sum] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

open aux_sym_6948 in
theorem top (aux_sym_5655 : F.AuxNs5713) (hc : Lie.aux_sym_8163) (coe : Lie.AuxNs2224) : auxDef_6280 := by
  intro D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ hg B Γ U 𝔥 E v aux_sym_6589 hB hm h1 h2 h3 _
  obtain ⟨aux_sym_2778, y2⟩ := c.bij.1 v aux_sym_6589
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hc _ D.L _ D.mem
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := a1.surjOn aux_sym_2778
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := (coe D _ (mem_connectedComponentIn D.mem)).2.2 b aux_sym_8407
  have aux_sym_7089 := (c.bij.2 _ aux_sym_2778).2.2
  rw [aux_sym_6691] at aux_sym_5404 aux_sym_9087
  rw [y2, aux_sym_5404] at aux_sym_7089
  have e1 := (hg.2 v).1
  have e2 : aux_sym_2464.map (MvPolynomial.eval v) * aux_sym_4952.map (MvPolynomial.eval v) = 1 :=
    Matrix.map_mul.symm.trans (by rw [h₂.1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [aux_sym_7089] at e1
  refine aux_le_lem_9829 D U _ ((1 - D.aux_sym_68 D.y₀) * aux_sym_2464.map (MvPolynomial.eval v)) (aux_sym_4952.map (MvPolynomial.eval v) * D.aux_sym_68 D.y₀) E
    (fun z hz => ?_) fun z hz h0 => ?_
  · rw [← mul_assoc]
    refine h3 _ (aux_sym_7747 aux_sym_5655 D hm hB h1 ?_ hz)
    rintro _ ⟨γ, hγ, rfl⟩
    have := h2 γ hγ
    have aux_sym_7858 : ρ γ = γ.1.1 := (hg.1 γ v).2
    have aux_sym_755 : ρ γ⁻¹ = γ.1⁻¹.1 := (hg.1 γ⁻¹ v).2
    show complexDef_221 𝔥 fun b => γ.1.1.map Int.cast * b * γ.1⁻¹.1.map Int.cast
    rw [← aux_sym_7858, ← aux_sym_755]
    exact this
  · rw [← mul_assoc, e1] at h0
    exact aux_lem_25856 D (a2 b aux_sym_8407).1.2 aux_sym_9087 (e1 ▸ e2) hz h0

end aux_sym_6671.aux_sym_298
