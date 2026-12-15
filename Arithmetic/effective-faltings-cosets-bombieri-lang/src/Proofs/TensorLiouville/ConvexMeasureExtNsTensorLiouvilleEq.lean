module

public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExtNs
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem tensor_liouville_eq_lem_860 {N : I → ConvexMeasureNs826.{0} K} {Ω : ConvexMeasureNs826.{0} K} (U : TensorLiouvilleNs96 𝒰 N Ω) (h : ∀ i, (N i).mass_2 = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← cls, ← cls]
  exact V.core_arithmetic_eq_lem_25524 e

structure TensorLiouvilleNs106 (𝒰 : Ultrafilter I) (O : I → ConvexMeasureNs4 K G) (P : ConvexMeasureNs4 K G) extends TensorLiouvilleNs96 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem tensor_liouville_exists_lem_102 (𝒰 : Ultrafilter I) (O : I → ConvexMeasureNs4 K G) : ∃ P, Nonempty (TensorLiouvilleNs106 𝒰 O P) := by
  have one : ∀ i, (O i).M.mass_2 = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := tensor_liouville_exists_lem_40 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.convex_measure_eq_lem_5202 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.mass_2 one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem convex_measure_nonempty_lem {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace TensorLiouvilleNs106
variable {O : I → ConvexMeasureNs4 K G} {P : ConvexMeasureNs4 K G} (U : TensorLiouvilleNs106 𝒰 O P)

theorem core_arithmetic_eq_lem_25524 {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := tensor_liouville_eq_lem_860 U.toTensorLiouvilleNs96 (fun i => (O i).one) e

theorem tensor_liouville_eq_lem_114 {Q : ConvexMeasureNs4 K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := convex_measure_nonempty_lem (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem tensor_liouville_mem_lem_14 {Q : ConvexMeasureNs4 K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, ConvexMeasureNs552 Q.a (O i).a) :
    ∃ D : ConvexMeasureNs552 Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).convexMeasureDef_370 x) →
      CoreArithmeticNs236 𝒰 y ∧ D.convexMeasureDef_370 x = U.lim y := by
  obtain ⟨D, matrixLinearDef_1292, convexMeasureDef_370⟩ := U.toTensorLiouvilleNs96.tendsto_eq_lem_138 (fun i => (O i).one) s hs fun i hi => (d i hi).toConvexMeasureNs2184
  exact ⟨⟨D, fun g ι _ => U.tensor_liouville_eq_lem_114 (fun i hi => (d i hi).matrixLinearDef_1292 ι) (D.matrixLinearDef_1292 ι) (matrixLinearDef_1292 ι) g
    fun i hi => (d i hi).zmod_eq_lem_226 g ι⟩, convexMeasureDef_370⟩
end TensorLiouvilleNs106

theorem tensor_liouville_prop_lem_16 {M Ω : ConvexMeasureNs826.{0} K} {N : I → ConvexMeasureNs826.{0} K} (U : TensorLiouvilleNs96 𝒰 N Ω) (h : ∀ i, (N i).mass_2 = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toCoreArithmeticNs170.Hom (N i).toCoreArithmeticNs170)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N i) ((φ i hi).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) :
    ∃ (Φ : M.toCoreArithmeticNs170.Hom Ω.toCoreArithmeticNs170) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := Ω) (Φ.app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ i hi) (hφ i hi Unit) x) →
        CoreArithmeticNs236 𝒰 y ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.artin_galois_eq_lem_14 h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have matrix_linear_eq_zero_lem_1696 : CoreArithmeticNs236 𝒰 y := FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (μ := x.schemes_curves_eq_lem_2) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, ConvexMeasureNs826.convex_measure_eq_lem_1608])
  refine ⟨matrix_linear_eq_zero_lem_1696, FilteredRingGrading.ext (funext fun t => ?_)⟩
  rw [U.tensor_liouville_mem_lem_18 y matrix_linear_eq_zero_lem_1696, FilteredRingGrading.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem TensorLiouvilleNs106.tensor_liouville_mem_lem_6 {O : I → ConvexMeasureNs4 K G} {P Q : ConvexMeasureNs4 K G} (U : TensorLiouvilleNs106 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, ConvexMeasureNs142 Q.a (O i).a) : ∃ J : ConvexMeasureNs142 Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).convexMeasureDef_370 x) →
        CoreArithmeticNs236 𝒰 y ∧ J.convexMeasureDef_370 x = U.lim y := by
  obtain ⟨Φ, matrixLinearDef_900, app, convexMeasureDef_370⟩ := tensor_liouville_prop_lem_16 U.toTensorLiouvilleNs96 (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).matrixLinearDef_900
  exact ⟨⟨Φ, matrixLinearDef_900, fun g ι _ => U.tensor_liouville_eq_lem_114 (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).zmod_eq_lem_226 g ι⟩, app, convexMeasureDef_370⟩

theorem tensor_liouville_prop_lem_14 {O P : ConvexMeasureNs4 K G} (U : TensorLiouvilleNs106 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : ConvexMeasureNs142 O.a (P.a.comp ρ), ∀ x, CoreArithmeticNs236 𝒰 (N := fun _ => O.M) (fun n => O.a.convexMeasureDef_370 (c n) x) ∧
      j.convexMeasureDef_370 x = U.lim fun n => O.a.convexMeasureDef_370 (c n) x := by
  obtain ⟨Φ, matrixLinearDef_900, app, convexMeasureDef_370⟩ := tensor_liouville_prop_lem_16 U.toTensorLiouvilleNs96 (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.matrixLinearDef_900 (c n)
  refine ⟨⟨Φ, matrixLinearDef_900, fun g ι _ A => ?_⟩, fun x => convexMeasureDef_370 x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.core_arithmetic_eq_lem_25524 ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExtNs
