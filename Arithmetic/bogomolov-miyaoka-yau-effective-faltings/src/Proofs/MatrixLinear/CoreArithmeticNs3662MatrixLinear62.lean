import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def matrixLinearDef_62 (x : F) : (Place k F → F) →ₗ[k] (Place k F → F) where
  toFun α := fun P => x * α P
  map_add' α β := by funext P; simp [mul_add]
  map_smul' c α := by funext P; simp

private theorem matrix_linear_eq_lem_160 (x : F) (α : Place k F → F) :
    matrixLinearDef_62 x α = fun P => x * α P := rfl

private theorem matrix_linear_mem_lem_1924 [MatrixLinearNs232 k F] (hM : ArtinGaloisStruct316) (IsConvexMeasureExistsPred82 : AbsStruct76) (x : F)
    {α : Place k F → F} (hα : α ∈ submoduleDef_68 k F) : matrixLinearDef_62 x α ∈ submoduleDef_68 k F := by
  by_cases hx : x = 0
  · have h0 : matrixLinearDef_62 x α = 0 := by funext P; simp [matrix_linear_eq_lem_160, hx]
    rw [h0]
    exact Submodule.zero_mem _
  have hle : submoduleDef_68 k F ≤ (submoduleDef_68 k F).comap (matrixLinearDef_62 x) := by
    unfold submoduleDef_68
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    show {P : Place k F | ¬ P.suppSumProdDef 0 (x * β P)}.Finite
    have hβ' : {P : Place k F | ¬ P.suppSumProdDef 0 (β P)}.Finite := hβ
    refine ((IsConvexMeasureExistsPred82 k F x hx).union hβ').subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hP
    have hx0 : P.suppSumProdDef 0 x := Or.inr (by omega)
    simpa using P.matrix_linear_le_lem_176 hM hx0 h.2
  exact hle hα

private theorem matrix_linear_mem_lem_88 [MatrixLinearNs232 k F] (hM : ArtinGaloisStruct316) {x : F} {D E : SchemesCurvesNs8 k F}
    (hx : ∀ P : Place k F, P.suppSumProdDef (-(D P)) x) {α : Place k F → F} (hα : α ∈ submoduleDef_54 E) :
    matrixLinearDef_62 x α ∈ submoduleDef_54 (D + E) := by
  have hle : submoduleDef_54 E ≤ (submoduleDef_54 (D + E)).comap (matrixLinearDef_62 x) := by
    unfold submoduleDef_54
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    intro P
    have hβ' : P.suppSumProdDef (-(E P)) (β P) := hβ P
    refine P.sum_mem_lem_1812 ?_ (P.matrix_linear_le_lem_176 hM (hx P) hβ')
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact hle hα

private theorem matrix_linear_mem_lem_584 (x : F) {α : Place k F → F} (hα : α ∈ prod_eq_lem_8 k F) :
    matrixLinearDef_62 x α ∈ prod_eq_lem_8 k F := by
  simp only [prod_eq_lem_8, LinearMap.mem_range] at hα ⊢
  obtain ⟨f, rfl⟩ := hα
  exact ⟨x * f, by funext P; simp [matrix_linear_eq_lem_160]⟩

private theorem matrix_linear_mem_lem_2144 [MatrixLinearNs232 k F] (hM : ArtinGaloisStruct316) {x : F} {D E : SchemesCurvesNs8 k F}
    (hx : ∀ P : Place k F, P.suppSumProdDef (-(D P)) x) {α : Place k F → F} (hα : α ∈ submoduleDef_54 E ⊔ prod_eq_lem_8 k F) :
    matrixLinearDef_62 x α ∈ submoduleDef_54 (D + E) ⊔ prod_eq_lem_8 k F := by
  have hle : submoduleDef_54 E ⊔ prod_eq_lem_8 k F ≤ (submoduleDef_54 (D + E) ⊔ prod_eq_lem_8 k F).comap (matrixLinearDef_62 x) :=
    sup_le (fun β hβ => Submodule.mem_sup_left (matrix_linear_mem_lem_88 hM hx hβ))
      (fun β hβ => Submodule.mem_sup_right (matrix_linear_mem_lem_584 x hβ))
  exact hle hα

private noncomputable def derivDef_2 [MatrixLinearNs232 k F] (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316)
    (lam : (Place k F → F) →ₗ[k] k) (E B : SchemesCurvesNs8 k F)
    (val_fld_4140 : ∀ α ∈ submoduleDef_54 E ⊔ prod_eq_lem_8 k F, lam α = 0) :
    matrixDef_200 k (E + B) →ₗ[k] Module.Dual k (mvpolyPolyDef_588 k (-B)) where
  toFun x := Submodule.liftQ _ (lam ∘ₗ matrixLinearDef_62 (x : F) ∘ₗ (submoduleDef_68 k F).subtype) (by
    intro β hβ
    rw [LinearMap.mem_ker]
    have h := matrix_linear_mem_lem_2144 hM ((hI k F (E + B) x).mp x.2) (Submodule.mem_comap.mp hβ)
    rw [add_neg_cancel_right] at h
    exact val_fld_4140 _ h)
  map_add' x y := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.coe_add, matrix_linear_eq_lem_160]
    rw [← map_add]
    congr 1
    funext P
    simp [add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, SetLike.val_smul, matrix_linear_eq_lem_160, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext P
    simp

private theorem submodule_eq_lem_272 [MatrixLinearNs232 k F] (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316)
    (lam : (Place k F → F) →ₗ[k] k) (E B : SchemesCurvesNs8 k F)
    (val_fld_4140 : ∀ α ∈ submoduleDef_54 E ⊔ prod_eq_lem_8 k F, lam α = 0) (x : matrixDef_200 k (E + B)) (β : submoduleDef_68 k F) :
    derivDef_2 hI hM lam E B val_fld_4140 x (Submodule.Quotient.mk β) = lam (matrixLinearDef_62 (x : F) β) := rfl

private theorem inj_prop_lem_206 [MatrixLinearNs232 k F] (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (IsConvexMeasureExistsPred82 : AbsStruct76)
    (lam : (Place k F → F) →ₗ[k] k) (E B : SchemesCurvesNs8 k F)
    (val_fld_4140 : ∀ α ∈ submoduleDef_54 E ⊔ prod_eq_lem_8 k F, lam α = 0) (coeff_ne_zero_of_val_lem : ∃ α ∈ submoduleDef_68 k F, lam α ≠ 0) :
    Function.Injective (derivDef_2 hI hM lam E B val_fld_4140) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  have hx0 : (x : F) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨α, hα, h_step_hyp_20068⟩ := coeff_ne_zero_of_val_lem
  apply h_step_hyp_20068
  have hβ : matrixLinearDef_62 (x : F)⁻¹ α ∈ submoduleDef_68 k F := matrix_linear_mem_lem_1924 hM IsConvexMeasureExistsPred82 _ hα
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [submodule_eq_lem_272, LinearMap.zero_apply] at h
  simpa [matrix_linear_eq_lem_160, mul_inv_cancel_left₀ hx0] using h

private theorem matrix_linear_eq_lem_2456 [MatrixLinearNs232 k F] (hI : ArtinGaloisStruct230) (IsConvexMeasureExistsPred82 : AbsStruct76) (hD : ArtinGaloisStruct318)
    {B : SchemesCurvesNs8 k F} (hB : 0 < B.deg_ne_lem) : matrixDef_200 k (-B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  rw [hI k F] at hf
  have hle : ∀ P : Place k F, B P ≤ core_arithmetic_eq_lem_300 k f P := by
    intro P
    rw [supp_eq_lem IsConvexMeasureExistsPred82 h0]
    have h := (P.matrix_linear_iff_lem_570 h0).mp (hf P)
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    exact h
  have hnn : 0 ≤ (core_arithmetic_eq_lem_300 k f - B).deg_ne_lem := by
    unfold SchemesCurvesNs8.deg_ne_lem
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      linarith [hle P]
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, hD k F f h0] at hnn
  omega

theorem matrix_linear_eq_zero_lem_550 : IsArtinGaloisEqPred1526 := by
  intro h_eq_hyp_1778 _ _ hI hD IsConvexMeasureExistsPred82 hM _ _ _ k F _ _ _ _ lam mu E E' val_fld_4140 h_eq_hyp_9392 coeff_ne_zero_of_val_lem
  by_cases h_le_hyp_5730 : ∀ α ∈ submoduleDef_68 k F, mu α = 0
  · refine ⟨0, fun α hα => ?_⟩
    have h0 : (fun P : Place k F => (0 : F) * α P) = 0 := by funext P; simp
    rw [h_le_hyp_5730 α hα, h0, map_zero]
  push Not at h_le_hyp_5730
  have hP : Nonempty (Place k F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨α, _, hα0⟩ := coeff_ne_zero_of_val_lem
    apply hα0
    have h0 : α = 0 := funext fun P => (IsEmpty.false P).elim
    rw [h0, map_zero]
  obtain ⟨γ, hγ⟩ := h_eq_hyp_1778 k F
  set n : ℕ := (3 * γ - E.deg_ne_lem - E'.deg_ne_lem).toNat + 1 with hn
  have hn' : 3 * γ - E.deg_ne_lem - E'.deg_ne_lem ≤ ((3 * γ - E.deg_ne_lem - E'.deg_ne_lem).toNat : ℤ) := Int.self_le_toNat _
  set B : SchemesCurvesNs8 k F := Finsupp.single (Classical.arbitrary (Place k F)) (n : ℤ) with h_step_hyp_21066
  have h_step_hyp_20692 : B.deg_ne_lem = n := by
    unfold SchemesCurvesNs8.deg_ne_lem
    rw [h_step_hyp_21066, Finsupp.sum_single_index rfl]
  have h_step_hyp_12984 : matrixDef_200 k (-B) = ⊥ := matrix_linear_eq_lem_2456 hI IsConvexMeasureExistsPred82 hD (by rw [h_step_hyp_20692]; omega)
  have : FiniteDimensional k (mvpolyPolyDef_588 k (-B)) := (hγ (-B)).1
  have hd : (Module.finrank k (Module.Dual k (mvpolyPolyDef_588 k (-B))) : ℤ) = n + γ - 1 := by
    rw [Subspace.dual_finrank_eq]
    have h := (hγ (-B)).2
    rw [h_step_hyp_12984, finrank_bot, SchemesCurvesNs8.matrix_linear_eq_lem_5160, h_step_hyp_20692] at h
    unfold finrankDef_8 at h
    push_cast at h
    omega
  have h1 : E.deg_ne_lem + n + 1 - γ ≤ (Module.finrank k (matrixDef_200 k (E + B)) : ℤ) := by
    have h := (hγ (E + B)).2
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, h_step_hyp_20692] at h
    have : (0 : ℤ) ≤ finrankDef_8 k (E + B) := Int.natCast_nonneg _
    omega
  have h2 : E'.deg_ne_lem + n + 1 - γ ≤ (Module.finrank k (matrixDef_200 k (E' + B)) : ℤ) := by
    have h := (hγ (E' + B)).2
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, h_step_hyp_20692] at h
    have : (0 : ℤ) ≤ finrankDef_8 k (E' + B) := Int.natCast_nonneg _
    omega
  have hi1 := inj_prop_lem_206 hI hM IsConvexMeasureExistsPred82 lam E B val_fld_4140 coeff_ne_zero_of_val_lem
  have norm_le_lem_352 := inj_prop_lem_206 hI hM IsConvexMeasureExistsPred82 mu E' B h_eq_hyp_9392 h_le_hyp_5730
  set s := LinearMap.range (derivDef_2 hI hM lam E B val_fld_4140)
  set t := LinearMap.range (derivDef_2 hI hM mu E' B h_eq_hyp_9392)
  have hs : Module.finrank k s = Module.finrank k (matrixDef_200 k (E + B)) :=
    LinearMap.finrank_range_of_inj hi1
  have ht : Module.finrank k t = Module.finrank k (matrixDef_200 k (E' + B)) :=
    LinearMap.finrank_range_of_inj norm_le_lem_352
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hsup : Module.finrank k ↥(s ⊔ t) ≤ Module.finrank k (Module.Dual k (mvpolyPolyDef_588 k (-B))) :=
    Submodule.finrank_le _
  have hinf : s ⊓ t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    have hsum' : (Module.finrank k ↥(s ⊔ t) : ℤ) =
        Module.finrank k (matrixDef_200 k (E + B)) + Module.finrank k (matrixDef_200 k (E' + B)) := by
      rw [← hs, ← ht]
      exact_mod_cast hsum
    have h_ideal_hyp_58 : (Module.finrank k ↥(s ⊔ t) : ℤ) ≤ Module.finrank k (Module.Dual k (mvpolyPolyDef_588 k (-B))) :=
      by exact_mod_cast hsup
    omega
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := Submodule.mem_inf.mp core_arithmetic_eq_lem_15176
  have h_eq_hyp_5516 : (x₂ : F) ≠ 0 := by
    intro h
    have : x₂ = 0 := Subtype.ext h
    rw [this, map_zero] at hx₂
    exact abs_sum_le_lem_246 hx₂.symm
  refine ⟨x₁ / x₂, fun α hα => ?_⟩
  have hβ : matrixLinearDef_62 (x₂ : F)⁻¹ α ∈ submoduleDef_68 k F := matrix_linear_mem_lem_1924 hM IsConvexMeasureExistsPred82 _ hα
  have h := LinearMap.congr_fun (hx₁.trans hx₂.symm) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [submodule_eq_lem_272, submodule_eq_lem_272] at h
  have e1 : matrixLinearDef_62 (x₂ : F) (matrixLinearDef_62 (x₂ : F)⁻¹ α) = α := by
    funext P
    simp [matrix_linear_eq_lem_160, mul_inv_cancel_left₀ h_eq_hyp_5516]
  have e2 : matrixLinearDef_62 (x₁ : F) (matrixLinearDef_62 (x₂ : F)⁻¹ α) = fun P => (x₁ : F) / x₂ * α P := by
    funext P
    simp only [matrix_linear_eq_lem_160]
    rw [div_eq_mul_inv, mul_assoc]
  rw [e1, e2] at h
  exact h.symm

end Arithmetic2.CoreArithmeticNs3662
