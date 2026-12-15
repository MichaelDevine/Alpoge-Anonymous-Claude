module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGen
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.core_arithmetic_le_lem_2282 (f : M.matrixLinearDef_1282) {A B : M.Sub ι} (h : A ≤ B) : A.matrixLinearDef_58 f ≤ B.matrixLinearDef_58 f :=
  Submodule.map_mono h

def Sub.CoreArithmeticNs50 (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_794 (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction M.W t (fun i => f (x i)) = fun k => f (arithmeticAction M.W t x k) := by
  funext k
  simp [matrix_sum_iff_lem_12]

theorem ConvexMeasureNs104.schemes_curves_eq_lem_248 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.CoreArithmeticNs50 f) {S : M.Sub ι}
    (hS : ConvexMeasureNs104 𝒰 ι S) : S.CoreArithmeticNs50 f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.submodule_iff_lem_2.1 hx, Sub.submodule_iff_lem_2]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.submodule_matrix_iff_lem.1 hx
    exact Sub.submodule_matrix_iff_lem.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, matrix_linear_eq_of_matrix_lem_794 f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_of_matrix_lem_794]
    exact a _ hx

theorem Sub.matrix_linear_iff_lem_584 {e : M.matrixLinearDef_1282} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.matrixLinearDef_58 e ⊤) ⊔ (S ⊓ Sub.matrixLinearDef_58 (1 - e) ⊤) ↔ S.CoreArithmeticNs50 e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.submodule_matrix_iff_lem.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.submodule_matrix_iff_lem.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end CoreArithmeticNs170

namespace ConvexMeasureNs826
open CoreArithmeticNs3666 CoreArithmeticNs170
variable {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]

theorem matrix_linear_eq_of_inj_lem_12 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    matrixLinearDef_900 (S.matrixLinearDef_58 f : M.Sub Unit) = matrixLinearDef_900 S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.matrix_linear_iff_lem_450
  have left : G.map (IsCoreArithmeticExistsPred526 R Sum.inl) = S := Sub.ext fun y => Sub.matrix_linear_iff_lem_948.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (IsCoreArithmeticExistsPred526 R Sum.inr) = S.matrixLinearDef_58 f := Sub.ext fun y => Sub.matrix_linear_iff_lem_948.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have h_step_hyp_10348 : G ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.submodule_iff_lem_2.1 (Sub.matrix_linear_iff_lem_450.1 hx.2)) ())
  have h_step_hyp_38954 : G ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.submodule_iff_lem_2.1 (Sub.matrix_linear_iff_lem_450.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R Sum.inl) G
  have h₂ := convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R Sum.inr) G
  rw [left, h_step_hyp_10348] at h₁
  rw [right, h_step_hyp_38954] at h₂
  linarith

theorem matrix_linear_iff_of_bij_lem {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).CoreArithmeticNs50 f.1 := by
  have top : Sub.matrixLinearDef_58 f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.matrixLinearDef_58 f (A ⊓ B) = A.matrixLinearDef_58 f ⊓ B.matrixLinearDef_58 f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.matrixLinearDef_58 f, fun _ _ => Sub.core_arithmetic_le_lem_2282 f⟩
  refine ⟨FilteredRingGrading.convex_measure_prop_lem_10 F (matrix_linear_eq_of_inj_lem_12 hf.1) top, Isometry.of_dist_eq (FilteredRingGrading.convex_measure_eq_lem_2182 F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine FilteredRingGrading.ext (funext fun a => core_arithmetic_le_lem_3452 ?_ (matrix_linear_eq_of_inj_lem_12 hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section ConvexMeasureGenNs
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem matrix_linear_exists_lem_1358 {S : M.Sub ι} (h : ConvexMeasureNs104 𝒰 ι S) : S ∈ M.ConvexMeasureGenNs 𝒰 ι := fun ε hε => ⟨S, h, by rwa [ConvexMeasureNs2062.convex_measure_eq_zero_lem_548]⟩

theorem matrix_linear_mem_lem_34 {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.ConvexMeasureGenNs 𝒰 ι, ConvexMeasureNs2062.convexMeasureDef_34 S T < ε) : S ∈ M.ConvexMeasureGenNs 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 S T B]⟩

theorem matrix_linear_subset_lem_88 (h : 𝒰 ⊆ 𝒰') : M.ConvexMeasureGenNs 𝒰 ι ⊆ M.ConvexMeasureGenNs 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ∀ S : M.Sub ι, matrixLinearDef_900 (M := N) (φ.app ι S) = matrixLinearDef_900 S)
include hφ

theorem matrix_linear_le_lem_160 (S T : M.Sub ι) : ConvexMeasureNs2062.convexMeasureDef_34 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ ConvexMeasureNs2062.convexMeasureDef_34 S T :=
  ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem matrix_linear_mem_lem_574 (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.ConvexMeasureGenNs 𝒰 ι) : φ.app ι S ∈ N.ConvexMeasureGenNs 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.abs_sum_exists_of_deg_lem (fun U hU => .gen (h U hU)) hB.1, (matrix_linear_le_lem_160 hφ S B).trans_lt hB.2⟩
end ConvexMeasureGenNs

theorem matrix_linear_eq_lem_9376 {𝒰 : Set (M.Sub Unit)} {φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hφ : ∀ S : M.Sub ι, matrixLinearDef_900 (φ.app ι S) = matrixLinearDef_900 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.ConvexMeasureGenNs 𝒰 ι) : φ.app ι S = S := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.matrix_linear_eq_lem_8108 (ψ := Hom.polynomial_rings_eq_lem_6 _) h hB
  have h₁ := matrix_linear_le_lem_160 hφ S B
  have h₂ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826 B S] at h₂
  linarith

section WittSubspacePointsNs4
variable {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (hm : x.integrable_integral_eq_of_tendsto_lem = 0)
include h hm

theorem convex_measure_iff_lem_320 : ∃ E : Set M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, FilteredRingGrading.ConvexMeasureShiftNs2 x x' S ↔ ∀ e ∈ E, S.CoreArithmeticNs50 e.1 := by
  choose e he h₁ h₂ using convex_measure_eq_lem_58 h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [polynomial_rings_iff_lem_330 h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.matrix_linear_iff_lem_584 (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.matrix_linear_iff_lem_584 (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem matrix_linear_prop_lem_266 {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, FilteredRingGrading.ConvexMeasureShiftNs2 x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.ConvexMeasureGenNs 𝒰 Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 x x' S := by
  obtain ⟨E, -, hE⟩ := convex_measure_iff_lem_320 h hm
  refine (closed_abs_eq_zero_lem_2 x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨FilteredRingGrading.propIndicator B, (hE B).2 fun e he => hB.schemes_curves_eq_lem_248 fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← FilteredRingGrading.tendsto_lt_lem_4] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end WittSubspacePointsNs4

theorem abs_prop_lem_36 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hn : n.integrable_integral_eq_of_tendsto_lem = 0) (hm : FilteredRingGrading.ConvexMeasureShiftNs m m') (km : FilteredRingGrading.WittSubspacePointsNs4 n n' m) (h_step_hyp_56108 : FilteredRingGrading.WittSubspacePointsNs4 n n' m')
    (matrix_linear_eventually_of_submodule_lem_4 : FilteredRingGrading.WittSubspacePointsNs4 n n' y) : FilteredRingGrading.WittSubspacePointsNs4 n n' (CoreArithmeticNs176.proj {z | ConvexMeasureNs1122 m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := convex_measure_iff_lem_320 h hn
  refine fun a => (hE _).2 fun e he => ?_
  have complexAnalyticDef_42 : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.toCoreArithmeticNs170.matrixLinearDef_1282 := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, complexAnalyticDef_42] <;> match_scalars <;> field_simp <;> ring
  have schemes_curves_eq_lem_248 : ∀ S : M.Sub Unit, S.CoreArithmeticNs50 f.1 ↔ S.CoreArithmeticNs50 e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := matrix_linear_iff_of_bij_lem bij
  have abs_le_lem_984 : ∀ z, FilteredRingGrading.WittSubspacePointsNs4 n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (schemes_curves_eq_lem_248 _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := abs_le_lem_984 0 ((h.polynomial_rings_iff_lem_330 0).2 (convex_measure_eq_zero_lem_1000 n n'))
  have cc := abs_eq_zero_lem_22 hm
  have hp : ConvexMeasureNs1122 m m' (CoreArithmeticNs176.proj {z | ConvexMeasureNs1122 m m' z} y) := CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 cc y
  refine (schemes_curves_eq_lem_248 _).1 ((fix _).1 (CoreArithmeticNs176.convex_measure_eq_lem_334 cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, ConvexMeasureNs1122, ← abs_le_lem_984 m km, ← abs_le_lem_984 m' h_step_hyp_56108, convex_measure_eq_lem_5552 iso zero, convex_measure_eq_lem_5552 iso zero, abs_le_lem_984 m km,
      abs_le_lem_984 m' h_step_hyp_56108]
  · nth_rw 1 [← abs_le_lem_984 y matrix_linear_eventually_of_submodule_lem_4]
    exact (iso.dist_eq _ _).le
end ConvexMeasureNs826

end PlacedTensorLiouville
