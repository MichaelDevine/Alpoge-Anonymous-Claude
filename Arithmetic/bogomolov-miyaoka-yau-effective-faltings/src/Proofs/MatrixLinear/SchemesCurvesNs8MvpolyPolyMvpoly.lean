import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8

section
variable {F L : Type} [Field F] [Field L] [Algebra F L]

private def mvpolyPolyMvpolyDef_44 : F⸨X⸩ →+* L⸨X⸩ where
  toFun x := x.map (algebraMap F L)
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (algebraMap F L).toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem coeff_eq_lem_182 {K : Type} [Field K] {B : Subalgebra K K⸨X⸩} (c : K) (a : B)
    (n : ℤ) : ((c • a : B) : K⸨X⸩).coeff n = c * (a : K⸨X⸩).coeff n := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private theorem submodule_mem_lem_100 {R S : Type} [CommRing R] [CommRing S] [Algebra L S] (j : R →+* S)
    {x y : S} (hx : x ∈ Submodule.span L (Set.range j)) (hy : y ∈ Submodule.span L (Set.range j)) :
    x * y ∈ Submodule.span L (Set.range j) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    induction hy using Submodule.span_induction with
    | mem w hw => obtain ⟨c, rfl⟩ := hw; rw [← map_mul]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [mul_add]; exact add_mem hu core_arithmetic_eq_lem_15176
    | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_mul]; exact add_mem hu core_arithmetic_eq_lem_15176
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

variable {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} {j : A →+* A'}

private theorem MatrixLinearNs2546.core_arithmetic_eq_lem_104 (hj : MatrixLinearNs2546 j) (c : F) (a : A) :
    j (c • a) = algebraMap F L c • j a := by
  apply Subtype.ext
  ext n
  rw [coeff_eq_lem_182, hj.1, hj.1, HahnSeries.map_coeff, HahnSeries.map_coeff,
    coeff_eq_lem_182, map_mul]

private theorem MatrixLinearNs2546.nat_deg_eq_of_lin_indep_deriv_lem (hj : MatrixLinearNs2546 j) {ι : Type} {b : ι → A}
    (hb : LinearIndependent F b) : LinearIndependent L (j ∘ b) := by
  rw [linearIndependent_iff'] at hb ⊢
  intro s g hg i hi
  have key : ∀ φ : Module.Dual F L, φ (g i) = 0 := by
    intro φ
    refine hb s (fun k => φ (g k)) ?_ i hi
    apply Subtype.ext
    ext n
    have h := congrArg (fun x : A' => φ ((x : L⸨X⸩).coeff n)) hg
    simp only [AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum, coeff_eq_lem_182,
      Function.comp_apply, hj.1, HahnSeries.map_coeff, map_sum, ZeroMemClass.coe_zero,
      HahnSeries.coeff_zero, map_zero] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (g k), ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  exact (Module.forall_dual_apply_eq_zero_iff F (g i)).1 key

private theorem MatrixLinearNs2546.submodule_mem_lem_4 (hj : MatrixLinearNs2546 j) {ι : Type} (b : Module.Basis ι F A) (a : A) :
    j a ∈ Submodule.span L (Set.range (j ∘ b)) := by
  have ha : a ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hj.core_arithmetic_eq_lem_104]; exact Submodule.smul_mem _ _ hx

private def MatrixLinearNs2546.MatrixLinearStruct10 (hj : MatrixLinearNs2546 j) {ι : Type} (b : Module.Basis ι F A) : Module.Basis ι L A' :=
  Module.Basis.mk (hj.nat_deg_eq_of_lin_indep_deriv_lem b.linearIndependent) (by
    rw [← hj.2]
    exact Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hj.submodule_mem_lem_4 b a))

private theorem MatrixLinearNs2546.core_arithmetic_eq_lem_250 (hj : MatrixLinearNs2546 j) {ι : Type} (b : Module.Basis ι F A) (i : ι) :
    hj.MatrixLinearStruct10 b i = j (b i) := by
  simp [MatrixLinearNs2546.MatrixLinearStruct10]

private theorem MatrixLinearNs2546.convex_measure_prop_lem_20 (hj : MatrixLinearNs2546 j) {T : Type} [CommRing T] [Algebra L T]
    (φ : A →+* T) (hφ : ∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) :
    ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f := by
  let b := Module.Basis.ofVectorSpace F A
  let B := hj.MatrixLinearStruct10 b
  let ψ : A' →ₗ[L] T := B.constr ℕ (fun i => φ (b i))
  have hψ : ∀ a, ψ (j a) = φ a := by
    intro a
    have ha : a ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← hj.core_arithmetic_eq_lem_250 b i, B.constr_basis]
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul c x _ hx =>
      rw [hj.core_arithmetic_eq_lem_104, LinearMap.map_smul, hx, Algebra.smul_def, ← hφ, Algebra.smul_def, map_mul]
  refine ⟨AlgHom.ofLinearMap ψ (by rw [← map_one j, hψ, map_one]) ?_, fun f => hψ f⟩
  intro x y
  have hB : ∀ x y, ψ (x * y) = ψ x * ψ y := by
    intro x y
    have := B.ext (f₁ := (LinearMap.mul L A').compr₂ ψ) (f₂ := (LinearMap.mul L T).compl₁₂ ψ ψ)
      (fun i => B.ext fun k => by
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply]
        rw [hj.core_arithmetic_eq_lem_250, hj.core_arithmetic_eq_lem_250, ← map_mul, hψ, hψ, hψ, map_mul])
    exact congrArg (fun f => f x y) this
  exact hB x y

private def schemesCurvesDef_38 (A : Subalgebra F F⸨X⸩) : Subalgebra L L⸨X⸩ :=
  Algebra.adjoin L (mvpolyPolyMvpolyDef_44 '' (A : Set F⸨X⸩))

private def matrixLinearDef_1000 (A : Subalgebra F F⸨X⸩) : A →+* schemesCurvesDef_38 (L := L) A :=
  (mvpolyPolyMvpolyDef_44.comp A.val.toRingHom).codRestrict _ fun a => Algebra.subset_adjoin ⟨a, a.2, rfl⟩

private theorem matrix_linear_prop_lem_66 (A : Subalgebra F F⸨X⸩) :
    MatrixLinearNs2546 (matrixLinearDef_1000 (L := L) A) := by
  refine ⟨fun f => rfl, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
  | algebraMap r =>
    have h1 : (⟨algebraMap L L⸨X⸩ r, Subalgebra.algebraMap_mem _ r⟩ : schemesCurvesDef_38 (L := L) A) =
        r • matrixLinearDef_1000 (L := L) A 1 := by
      rw [map_one]; apply Subtype.ext; simp [Algebra.algebraMap_eq_smul_one]
    rw [h1]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, rfl⟩)
  | add z w _ _ hz hw => exact add_mem hz hw
  | mul z w _ _ hz hw =>
    have h := submodule_mem_lem_100 (L := L) (matrixLinearDef_1000 (L := L) A) hz hw
    exact h

end

theorem matrix_linear_eq_lem_2416 : ArtinGaloisDefsNs := by
  intro F L _ _ _ A
  refine ⟨⟨_, matrixLinearDef_1000 A, matrix_linear_prop_lem_66 A⟩, fun A' j hj => ?_⟩
  exact ⟨fun ι b hb => hj.nat_deg_eq_of_lin_indep_deriv_lem hb, fun T _ _ φ hφ => hj.convex_measure_prop_lem_20 φ hφ⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
