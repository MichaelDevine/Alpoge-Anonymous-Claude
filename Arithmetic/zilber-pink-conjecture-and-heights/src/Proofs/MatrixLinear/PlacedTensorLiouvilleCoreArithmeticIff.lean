module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub

theorem core_arithmetic_iff_lem_532 {f : M.matrixLinearDef_1282} {A B : M.Sub ι} :
    A.matrixLinearDef_58 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 := by
  rw [Sub.convex_measure_iff_lem]
  refine ⟨fun h x hx => h (Sub.matrix_linear_iff_lem_84.2 ⟨x, hx, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Sub.matrix_linear_iff_lem_84.1 hy
  exact h x hx

theorem core_arithmetic_eq_lem_20124 (f : M.matrixLinearDef_1282) (A B : M.Sub ι) : (A ⊔ B).matrixLinearDef_58 f = A.matrixLinearDef_58 f ⊔ B.matrixLinearDef_58 f :=
  (Sub.submodule_eq_lem_330 f).l_sup

theorem core_arithmetic_le_lem_1906 (f : M.matrixLinearDef_1282) : (⊥ : M.Sub ι).matrixLinearDef_58 f = ⊥ :=
  (Sub.submodule_eq_lem_330 f).l_bot

theorem core_arithmetic_le_lem_1816 (c : R) (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (c • f) ≤ A.matrixLinearDef_58 f :=
  core_arithmetic_iff_lem_532.2 fun x hx => (A.matrixLinearDef_58 f).1.smul_mem c (Sub.matrix_linear_iff_lem_84.2 ⟨x, hx, rfl⟩)

theorem core_arithmetic_le_lem_4740 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (-f) = A.matrixLinearDef_58 f := by
  refine le_antisymm ?_ (by simpa using core_arithmetic_le_lem_1816 (-1) (-f) A)
  simpa using core_arithmetic_le_lem_1816 (-1) f A

theorem matrix_linear_le_lem_1798 (f g : M.matrixLinearDef_1282) (A : M.Sub ι) :
    A.matrixLinearDef_58 (f - g) ≤ A.matrixLinearDef_58 f ⊔ A.matrixLinearDef_58 g := by
  simpa only [sub_eq_add_neg, core_arithmetic_le_lem_4740] using Sub.submodule_matrix_le_lem_6 f (-g) A

theorem sum_le_lem_1514 {J : Type*} {s : Finset J} {f : J → M.matrixLinearDef_1282} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.matrixLinearDef_58 (f j) ≤ B) : A.matrixLinearDef_58 (∑ j ∈ s, f j) ≤ B := by
  refine Finset.sum_induction f (fun g => A.matrixLinearDef_58 g ≤ B)
    (fun a b ha hb => (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le ha hb)) ?_ h
  simp [Sub.matrix_linear_le_lem_1668]

theorem core_arithmetic_iff_lem_656 (f g : M.matrixLinearDef_1282) :
    (⊤ : M.Sub ι).matrixLinearDef_58 (f * g) ≤ (⊤ : M.Sub ι).matrixLinearDef_58 f := by
  rw [Sub.matrix_linear_eq_lem_2128]
  exact Sub.core_arithmetic_le_lem_2282 f le_top

theorem core_arithmetic_iff_lem_976 {f : M.matrixLinearDef_1282} : (⊤ : M.Sub Unit).matrixLinearDef_58 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ Sub.matrix_linear_le_lem_1668 _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).matrixLinearDef_58 f).1 :=
    Sub.matrix_linear_iff_lem_84.2 ⟨fun _ => w, by simp, rfl⟩
  rw [h, Sub.matrix_eq_lem_10, Submodule.mem_bot] at hw
  exact congrFun hw ()

theorem core_arithmetic_eq_lem_13470 (u : M.matrixLinearDef_1282ˣ) (A : M.Sub ι) : (A.matrixLinearDef_58 u.1).matrixLinearDef_58 u⁻¹.1 = A := by
  rw [← Sub.matrix_linear_eq_lem_2128, Units.inv_mul, Sub.matrix_linear_eq_lem_11784]

theorem core_arithmetic_iff_lem_490 (u : M.matrixLinearDef_1282ˣ) (A : M.Sub ι) : (A.matrixLinearDef_58 u⁻¹.1).matrixLinearDef_58 u.1 = A := by
  rw [← Sub.matrix_linear_eq_lem_2128, Units.mul_inv, Sub.matrix_linear_eq_lem_11784]

theorem core_arithmetic_iff_lem_362 {e : M.matrixLinearDef_1282} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).matrixLinearDef_58 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨fun hx => ?_, fun h => Sub.matrix_linear_iff_lem_84.2 ⟨x, by simp, funext h⟩⟩
  obtain ⟨y, -, rfl⟩ := Sub.matrix_linear_iff_lem_84.1 hx
  exact fun i => LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem core_arithmetic_iff_lem_878 {e f : M.matrixLinearDef_1282} (he : e * e = e) :
    (⊤ : M.Sub Unit).matrixLinearDef_58 f ≤ (⊤ : M.Sub Unit).matrixLinearDef_58 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ core_arithmetic_iff_lem_656 e f⟩
  have hw := h (Sub.matrix_linear_iff_lem_84.2 ⟨fun _ : Unit => w, by simp, rfl⟩)
  exact (core_arithmetic_iff_lem_362 he).1 hw ()

theorem core_arithmetic_eq_lem_3276 {e e' : M.matrixLinearDef_1282} (he : e * e = e) (matrix_linear_eq_zero_lem_1192 : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).matrixLinearDef_58 e ⊓ (⊤ : M.Sub ι).matrixLinearDef_58 e' = (⊤ : M.Sub ι).matrixLinearDef_58 (e * e') := by
  refine le_antisymm (Sub.convex_measure_iff_lem.2 fun x hx => ?_)
    (le_inf (core_arithmetic_iff_lem_656 e e') (by rw [h]; exact core_arithmetic_iff_lem_656 e' e))
  rw [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, core_arithmetic_iff_lem_362 he, core_arithmetic_iff_lem_362 matrix_linear_eq_zero_lem_1192] at hx
  exact Sub.matrix_linear_iff_lem_84.2
    ⟨x, by simp, funext fun i => show e.1 (e'.1 (x i)) = x i by rw [hx.2, hx.1]⟩

theorem core_arithmetic_prop_lem_2242 {e : M.matrixLinearDef_1282} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).matrixLinearDef_58 e) ((⊤ : M.Sub ι).matrixLinearDef_58 (1 - e)) := by
  refine ⟨disjoint_iff_inf_le.2 (Sub.convex_measure_iff_lem.2 fun x hx => ?_),
    codisjoint_iff_le_sup.2 (Sub.convex_measure_iff_lem.2 fun x _ => ?_)⟩
  · rw [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, core_arithmetic_iff_lem_362 he,
      core_arithmetic_iff_lem_362 (IsIdempotentElem.one_sub he)] at hx
    rw [Sub.matrix_eq_lem_10, Submodule.mem_bot]
    exact funext fun i => by simpa [hx.1 i] using (hx.2 i).symm
  · rw [Sub.matrix_linear_eq_lem_200]
    exact Submodule.mem_sup.2 ⟨_, Sub.matrix_linear_iff_lem_84.2 ⟨x, by simp, rfl⟩,
      _, Sub.matrix_linear_iff_lem_84.2 ⟨x, by simp, rfl⟩, funext fun i => by simp⟩

end Sub
end CoreArithmeticNs170

namespace ConvexMeasureNs826
open CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_484 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub ι) : matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) ≤ matrixLinearDef_900 S := by
  linarith [convex_measure_eq_lem_1664 f S, matrix_le_lem_220 (S ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 f ⊥)]

theorem core_arithmetic_prop_lem_1832 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) {S T : M.Sub ι} (h : T ≤ S) :
    matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) - matrixLinearDef_900 (M := M) (T.matrixLinearDef_58 f) ≤ matrixLinearDef_900 S - matrixLinearDef_900 T := by
  linarith [convex_measure_eq_lem_1664 f S, convex_measure_eq_lem_1664 f T,
    tendsto_mono_exists_lem_2.monotone (inf_le_inf_right (CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 f ⊥) h)]

theorem core_arithmetic_eq_lem_25566 {J : Sort*} (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).matrixLinearDef_58 f = ⨆ j, (A j).matrixLinearDef_58 f :=
  (CoreArithmeticNs170.Sub.submodule_eq_lem_330 f).l_iSup

theorem core_arithmetic_le_lem_4348 (A B : M.Sub ι) : matrixLinearDef_900 (A ⊔ B) ≤ matrixLinearDef_900 A + matrixLinearDef_900 B := by
  linarith [convex_measure_eq_lem_6674 A B, matrix_le_lem_220 (A ⊓ B)]

theorem tendsto_eventually_lem_20 {A B : M.Sub Unit} (h : IsCompl A B) : matrixLinearDef_900 A + matrixLinearDef_900 B = M.mass_2 := by
  have := convex_measure_eq_lem_6674 A B
  rw [h.sup_eq_top, h.inf_eq_bot, convex_measure_eq_zero_lem_754, add_zero] at this
  exact this.symm

theorem core_arithmetic_le_of_tendsto_lem_6 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => matrixLinearDef_900 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  have hle : matrixLinearDef_900 (A ⊔ B) ≤ matrixLinearDef_900 B := ge_of_tendsto (by simpa using hT.const_add (matrixLinearDef_900 B)) (h.mono
    fun n hn => (tendsto_mono_exists_lem_2.monotone (sup_le hn le_sup_left)).trans (core_arithmetic_le_lem_4348 B (T n)))
  exact sup_eq_right.1
    (by_contra fun coeff_ne_zero_of_val_lem => not_le.2 (tendsto_mono_exists_lem_2 (le_sup_right.lt_of_ne' coeff_ne_zero_of_val_lem)) hle)
end ConvexMeasureNs826

end PlacedTensorLiouville
