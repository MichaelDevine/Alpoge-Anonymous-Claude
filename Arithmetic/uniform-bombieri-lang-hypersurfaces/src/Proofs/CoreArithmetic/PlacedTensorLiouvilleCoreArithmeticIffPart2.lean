module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe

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
    A.matrixLinearDef_58 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem core_arithmetic_eq_lem_20124 (f : M.matrixLinearDef_1282) (A B : M.Sub ι) : (A ⊔ B).matrixLinearDef_58 f = A.matrixLinearDef_58 f ⊔ B.matrixLinearDef_58 f :=
  (submodule_eq_lem_330 f).l_sup

theorem core_arithmetic_le_lem_1906 (f : M.matrixLinearDef_1282) : (⊥ : M.Sub ι).matrixLinearDef_58 f = ⊥ := (submodule_eq_lem_330 f).l_bot

theorem core_arithmetic_le_lem_1816 (c : R) (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (c • f) ≤ A.matrixLinearDef_58 f :=
  core_arithmetic_iff_lem_532.2 fun x hx => (A.matrixLinearDef_58 f).1.smul_mem c ⟨x, hx, rfl⟩

theorem core_arithmetic_le_lem_4740 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (-f) = A.matrixLinearDef_58 f := by
  have le : ∀ g : M.matrixLinearDef_1282, A.matrixLinearDef_58 (-g) ≤ A.matrixLinearDef_58 g := fun g => by simpa using core_arithmetic_le_lem_1816 (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem matrix_linear_le_lem_1798 (f g : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (f - g) ≤ A.matrixLinearDef_58 f ⊔ A.matrixLinearDef_58 g := by
  rw [sub_eq_add_neg, ← core_arithmetic_le_lem_4740 g]
  exact submodule_matrix_le_lem_6 f (-g) A

theorem sum_le_lem_1514 {J : Type*} {s : Finset J} {f : J → M.matrixLinearDef_1282} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.matrixLinearDef_58 (f j) ≤ B) : A.matrixLinearDef_58 (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.matrixLinearDef_58 g ≤ B) (fun g g' hg hg' => (submodule_matrix_le_lem_6 g g' A).trans (sup_le hg hg'))
    ((matrix_linear_le_lem_1668 A).trans_le bot_le) h

theorem core_arithmetic_iff_lem_656 (f g : M.matrixLinearDef_1282) : (⊤ : M.Sub ι).matrixLinearDef_58 (f * g) ≤ (⊤ : M.Sub ι).matrixLinearDef_58 f := by
  rw [matrix_linear_eq_lem_2128]
  exact core_arithmetic_le_lem_2282 f le_top

theorem core_arithmetic_iff_lem_976 {f : M.matrixLinearDef_1282} : (⊤ : M.Sub Unit).matrixLinearDef_58 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ matrix_linear_le_lem_1668 ⊤⟩
  exact congrFun (submodule_iff_lem_2.1 (core_arithmetic_iff_lem_532.1 h.le (fun _ => w) trivial)) ()

theorem core_arithmetic_eq_lem_13470 (u : M.matrixLinearDef_1282ˣ) (A : M.Sub ι) : (A.matrixLinearDef_58 u.1).matrixLinearDef_58 u⁻¹.1 = A := by
  rw [← matrix_linear_eq_lem_2128, Units.inv_mul, matrix_linear_eq_lem_11784]

theorem core_arithmetic_iff_lem_490 (u : M.matrixLinearDef_1282ˣ) (A : M.Sub ι) : (A.matrixLinearDef_58 u⁻¹.1).matrixLinearDef_58 u.1 = A := by
  rw [← matrix_linear_eq_lem_2128, Units.mul_inv, matrix_linear_eq_lem_11784]

theorem core_arithmetic_iff_lem_362 {e : M.matrixLinearDef_1282} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).matrixLinearDef_58 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem core_arithmetic_iff_lem_878 {e f : M.matrixLinearDef_1282} (he : e * e = e) :
    (⊤ : M.Sub Unit).matrixLinearDef_58 f ≤ (⊤ : M.Sub Unit).matrixLinearDef_58 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ core_arithmetic_iff_lem_656 e f⟩
  exact (core_arithmetic_iff_lem_362 he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem core_arithmetic_eq_lem_3276 {e e' : M.matrixLinearDef_1282} (he : e * e = e) (matrix_linear_eq_zero_lem_1192 : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).matrixLinearDef_58 e ⊓ (⊤ : M.Sub ι).matrixLinearDef_58 e' = (⊤ : M.Sub ι).matrixLinearDef_58 (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (core_arithmetic_iff_lem_656 e e') (h ▸ core_arithmetic_iff_lem_656 e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(core_arithmetic_iff_lem_362 matrix_linear_eq_zero_lem_1192).1 hx.2, (core_arithmetic_iff_lem_362 he).1 hx.1]

theorem core_arithmetic_prop_lem_2242 {e : M.matrixLinearDef_1282} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).matrixLinearDef_58 e) ((⊤ : M.Sub ι).matrixLinearDef_58 (1 - e)) := by
  have matrix_linear_eq_zero_lem_1192 : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [core_arithmetic_eq_lem_3276 he matrix_linear_eq_zero_lem_1192.one_sub (by noncomm_ring), matrix_linear_eq_zero_lem_1192.mul_one_sub_self, matrix_linear_le_lem_1668]
  · simpa only [add_sub_cancel, matrix_linear_eq_lem_11784] using submodule_matrix_le_lem_6 e (1 - e) (⊤ : M.Sub ι)

end Sub
end CoreArithmeticNs170

namespace ConvexMeasureNs826
open CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_484 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub ι) : matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) ≤ matrixLinearDef_900 S := by
  linarith [convex_measure_eq_lem_1664 f S, matrix_le_lem_220 (M := M) (S ⊓ Sub.IsMatrixLinearIffPred130 f ⊥)]

theorem core_arithmetic_prop_lem_1832 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) {S T : M.Sub ι} (h : T ≤ S) :
    matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) - matrixLinearDef_900 (M := M) (T.matrixLinearDef_58 f) ≤ matrixLinearDef_900 S - matrixLinearDef_900 T := by
  linarith [convex_measure_eq_lem_1664 f S, convex_measure_eq_lem_1664 f T, core_arithmetic_le_lem_1328 (M := M) (inf_le_inf_right (Sub.IsMatrixLinearIffPred130 f ⊥) h)]

theorem core_arithmetic_eq_lem_25566 {J : Sort*} (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).matrixLinearDef_58 f = ⨆ j, (A j).matrixLinearDef_58 f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.submodule_eq_lem_330 f)

theorem core_arithmetic_le_lem_4348 (A B : M.Sub ι) : matrixLinearDef_900 (A ⊔ B) ≤ matrixLinearDef_900 A + matrixLinearDef_900 B := by
  linarith [convex_measure_eq_lem_6674 A B, matrix_le_lem_220 (A ⊓ B)]

theorem tendsto_eventually_lem_20 {A B : M.Sub Unit} (h : IsCompl A B) : matrixLinearDef_900 A + matrixLinearDef_900 B = M.mass_2 := by
  rw [← convex_measure_eq_lem_6674, h.sup_eq_top, h.inf_eq_bot, convex_measure_eq_zero_lem_754, add_zero, mass_2]

theorem core_arithmetic_le_of_tendsto_lem_6 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => matrixLinearDef_900 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (core_arithmetic_le_lem_3452 le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (matrixLinearDef_900 B)) (h.mono fun n hn => ?_)
  exact (core_arithmetic_le_lem_1328 (sup_le hn le_sup_left)).trans (core_arithmetic_le_lem_4348 B (T n))
end ConvexMeasureNs826

end PlacedTensorLiouville
