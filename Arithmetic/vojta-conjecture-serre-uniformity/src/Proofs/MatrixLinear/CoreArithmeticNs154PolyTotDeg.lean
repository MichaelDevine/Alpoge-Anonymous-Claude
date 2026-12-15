module

public import Proofs.MatrixLinear.CoreArithmeticNs154LinearRecurrence
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {I : Type} [Fintype I]

namespace ArtinGaloisNs1612
variable (F : ArtinGaloisNs1612 M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def poly_tot_deg_mem_of_mvpoly_lem (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def matrixLinearDef_1292 (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.poly_tot_deg_mem_of_mvpoly_lem f Z n
def ArtinGaloisNs1492 (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ linearRecurrenceDef Z, F.p {k | h k = m} w ∈ linearRecurrenceDef Z

variable {F}
theorem CoreArithmeticNs42.matrix_linear_eq_lem_192 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem CoreArithmeticNs42.abs_le_lem_2412 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem CoreArithmeticNs42.convexMeasureDef_810 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (Z : M.Sub Unit) : c.convexMeasureDef_810 Unit Z = F.matrixLinearDef_1292 f Z := by
  refine iSup_congr fun n => ?_
  rw [matrix_linear_eq_lem_11104, matrix_linear_eq_lem_11104, matrix_linear_eq_lem_11104, hc.matrix_linear_eq_lem_192, hc.abs_le_lem_2412, ← Int.cast_one, ← Int.cast_add, hc.matrix_linear_eq_lem_192]
  rfl
theorem CoreArithmeticNs42.eq {c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (hc' : F.CoreArithmeticNs42 c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨FilteredRingGrading.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), FilteredRingGrading.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem matrix_linear_mem_of_mvpoly_poly_lem_184 (f : I → ℤ) : Monotone (F.matrixLinearDef_1292 f) := by
  obtain ⟨c, hc⟩ := F.matrix_linear_eq_lem_11694 f
  simpa only [← funext hc.convexMeasureDef_810] using c.mono_eq_lem_50 Unit
theorem matrix_linear_eq_lem_13350 (f : I → ℤ) (Z : M.Sub Unit) : val (F.matrixLinearDef_1292 f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.matrix_linear_eq_lem_11694 f
  exact hc.convexMeasureDef_810 Z ▸ c.convex_measure_eq_lem_7348 Unit Z
theorem matrix_linear_le_lem_846 (f : I → ℤ) (Y Z : M.Sub Unit) : ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 f Y) (F.matrixLinearDef_1292 f Z) ≤ ConvexMeasureNs2062.convexMeasureDef_34 Y Z :=
  ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (F.matrix_linear_mem_of_mvpoly_poly_lem_184 f) (F.matrix_linear_eq_lem_13350 f) Y Z

theorem convex_measure_le_lem_3666 {c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (hc' : F.CoreArithmeticNs42 c' g) (hB : ∀ k ∉ B, f k = g k) (X : MatrixLinearNs1896 M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : ConvexMeasureNs2062.convexMeasureDef_34 (X.convexMeasureDef_436 γ c) (X.convexMeasureDef_436 γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, CombinatoricsGraphNs2 (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.matrix_linear_le_lem_888 Bᶜ C
  refine MatrixLinearNs1896.convex_measure_le_lem_3666 hγ X c c' (F.matrix_linear_eq_lem_7096 B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← matrix_linear_eq_lem_10636]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem matrix_linear_le_lem_2052 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 f Z) (F.matrixLinearDef_1292 g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.matrix_linear_eq_lem_11694 f
  obtain ⟨c', hc'⟩ := F.matrix_linear_eq_lem_11694 g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 one, hc.convexMeasureDef_810, hc'.convexMeasureDef_810] using F.convex_measure_le_lem_3666 hc hc' hB (MatrixLinearNs1896.const Z) one

variable {F}
theorem abs_iff_lem_82 {n : ℤ} {y : M.W} :
    y ∈ linearRecurrenceDef (F.poly_tot_deg_mem_of_mvpoly_lem f Z n) ↔ ∃ z ∈ linearRecurrenceDef Z, z ∈ linearRecurrenceDef (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, core_arithmetic_eq_lem_15176, e⟩ := matrix_linear_iff_lem_72.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.combinatorics_graph_iff_lem_114.1 hy'
    rw [← h₁, ← e, map_add, prime_eq_zero_lem_26 core_arithmetic_eq_lem_15176 (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact matrix_linear_eq_zero_lem_1206 hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨matrix_linear_iff_lem_72.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (matrix_linear_eq_zero_lem_328 hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, matrix_linear_eq_zero_lem_328 hz' fun k _ h => le_of_eq h⟩
    have := F.abs_sum_mem_lem_16 Set.univ {k | f k = n} z
    rw [Set.univ_inter, matrix_linear_eq_zero_lem_878] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem matrix_linear_iff_lem_474 {n : ℤ} {z : M.W} (hz : z ∈ linearRecurrenceDef Z) (hz' : z ∈ linearRecurrenceDef (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ linearRecurrenceDef (F.matrixLinearDef_1292 f Z) := matrix_linear_le_lem_818 (le_iSup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) n) (abs_iff_lem_82.2 ⟨z, hz, hz', rfl⟩)
theorem matrix_linear_mem_lem_1072 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.matrixLinearDef_1292 f Z = s.sup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine matrix_linear_iff_lem_1138 fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := abs_iff_lem_82.1 hy
    rw [prime_eq_zero_lem_26 hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem matrix_linear_le_of_submodule_abs_lem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ linearRecurrenceDef Z, z ∈ linearRecurrenceDef (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : linearRecurrenceDef (F.matrixLinearDef_1292 f Z) ≤ T := by
  rw [matrix_linear_mem_lem_1072 (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine matrix_linear_le_of_submodule_lem_10 fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := abs_iff_lem_82.1 hy
  exact H n z hz hz'
theorem matrix_linear_le_of_abs_lem_2 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ linearRecurrenceDef Z, z ∈ linearRecurrenceDef (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ linearRecurrenceDef T) : F.matrixLinearDef_1292 f Z ≤ T :=
  matrix_linear_iff_lem_1138 fun _ hw => matrix_linear_le_of_submodule_abs_lem H hw
theorem matrix_linear_le_of_abs_lem_22 {T : M.Sub Unit} (IsConvexMeasureExistsPred82 : F.ArtinGaloisNs1492 h Z) (H : ∀ k₀, ∀ z ∈ linearRecurrenceDef Z,
    z ∈ linearRecurrenceDef (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ linearRecurrenceDef T) : F.matrixLinearDef_1292 f Z ≤ T := by
  refine matrix_linear_le_of_abs_lem_2 fun n z hz hz' => ?_
  rw [← F.abs_sum_mem_lem_42 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← matrix_linear_eq_lem_7698]
    exact H k₀ _ (IsConvexMeasureExistsPred82 _ z hz) (matrix_linear_eq_zero_lem_328 hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [prime_eq_zero_lem_26 hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem matrix_linear_eq_lem_4500 (F : ArtinGaloisNs1612 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.ArtinGaloisNs1492 f (F.matrixLinearDef_1292 (-f) Z) := by
  intro m w hw
  refine matrix_linear_le_of_submodule_abs_lem (T := (linearRecurrenceDef (F.matrixLinearDef_1292 (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [matrix_linear_le_lem_2410 (F.poly_ideal_prime_mem_lem_2 _ z) (B := {k | f k = m}) (by tiles)]
    exact matrix_linear_iff_lem_474 hz hz'
  · rw [prime_eq_zero_lem_26 (F.poly_ideal_prime_mem_lem_2 _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem abs_le_lem_726 (F : ArtinGaloisNs1612 M I) (f : I → ℤ) (A : Set I) : F.matrixLinearDef_1292 f (F.E A) = F.E A :=
  ConvexMeasureNs2062.convex_measure_le_lem_460 (matrix_linear_le_of_abs_lem_2 fun _ _ hz _ => matrix_linear_eq_zero_lem_328 hz fun _ hk _ => hk) (F.matrix_linear_eq_lem_13350 f _).ge
theorem abs_le_lem_1872 (F : ArtinGaloisNs1612 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.matrixLinearDef_1292 f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.matrix_linear_eq_lem_13350 f (Z ⊓ _)]
  congr 1
  refine le_antisymm (matrix_linear_iff_lem_1138 fun w hw => ?_)
    (le_inf (F.matrix_linear_mem_of_mvpoly_poly_lem_184 f inf_le_left) ((F.matrix_linear_mem_of_mvpoly_poly_lem_184 f inf_le_right).trans (F.abs_le_lem_726 f _).le))
  rw [← F.combinatorics_graph_iff_lem_114.1 hw.2]
  refine matrix_linear_le_of_submodule_abs_lem (T := (linearRecurrenceDef (F.matrixLinearDef_1292 f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [matrix_linear_le_lem_2410 (F.poly_ideal_prime_mem_lem_2 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact matrix_linear_iff_lem_474 ⟨hz, matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [prime_eq_zero_lem_26 (F.poly_ideal_prime_mem_lem_2 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem matrix_linear_eq_lem_11832 (IsConvexMeasureExistsPred82 : F.ArtinGaloisNs1492 h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.matrixLinearDef_1292 f Z = F.matrixLinearDef_1292 g Z := by
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (matrix_linear_le_of_abs_lem_22 IsConvexMeasureExistsPred82 fun k₀ z hz hz' => ?_) (by rw [matrix_linear_eq_lem_13350, matrix_linear_eq_lem_13350])
  rw [matrix_linear_eq_zero_lem_1206 hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact matrix_linear_iff_lem_474 hz (matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem abs_mem_lem_260 (hY : F.ArtinGaloisNs1492 h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Y) = F.matrixLinearDef_1292 g Y := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (matrix_linear_le_of_abs_lem_22 hY fun k₀ z hz hz' => ?_) (by rw [matrix_linear_eq_lem_13350, matrix_linear_eq_lem_13350, matrix_linear_eq_lem_13350])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ linearRecurrenceDef (F.matrixLinearDef_1292 f Y) :=
    matrix_linear_iff_lem_474 hz (matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := matrix_linear_iff_lem_474 (f := g) (n := g k₀) h₁ (matrix_linear_eq_zero_lem_328 hz' fun k hk _ => hk.1)
  rwa [matrix_linear_eq_lem_7698, matrix_linear_eq_zero_lem_1206 hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem matrix_linear_le_lem_1388 (hY : F.ArtinGaloisNs1492 h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Y)) (F.matrixLinearDef_1292 g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← abs_mem_lem_260 hY ref]
  refine (F.matrix_linear_le_lem_846 g _ _).trans (F.matrix_linear_le_lem_2052 (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end ArtinGaloisNs1612

def IsCardSumLePred6 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem card_le_lem_264 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : IsCardSumLePred6 x s Z ≤ s.card * M.mass_2 := by
  rw [IsCardSumLePred6]
  simpa using Finset.sum_le_card_nsmul s _ M.mass_2 fun n _ => ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_top (a := Z ⊓ x n))
theorem card_le_lem_1216 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    IsCardSumLePred6 x s Y - IsCardSumLePred6 x s Z ≤ s.card * ConvexMeasureNs2062.convexMeasureDef_34 Y Z := by
  rw [IsCardSumLePred6, IsCardSumLePred6, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (ConvexMeasureNs2062.convexMeasureDef_34 Y Z) fun n _ =>
    ((le_abs_self _).trans (ConvexMeasureNs2062.abs_le_lem_772 _ _)).trans (ConvexMeasureNs2062.mono_le_lem_122 Y Z (x n))

namespace ArtinGaloisNs1612
variable (F : ArtinGaloisNs1612 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem matrix_linear_le_lem_1462 (A : Set I) : F.matrixLinearDef_1292 g (Z ⊓ F.E A) ≤ F.matrixLinearDef_1292 g Z ⊓ F.E A :=
  le_inf (F.matrix_linear_mem_of_mvpoly_poly_lem_184 g inf_le_left) ((F.matrix_linear_mem_of_mvpoly_poly_lem_184 g inf_le_right).trans (F.abs_le_lem_726 g A).le)
theorem abs_le_lem_1128 (A : ℤ → Set I) : IsCardSumLePred6 (fun n => F.E (A n)) s Z ≤ IsCardSumLePred6 (fun n => F.E (A n)) s (F.matrixLinearDef_1292 g Z) :=
  Finset.sum_le_sum fun n _ => (F.matrix_linear_eq_lem_13350 g _).ge.trans (ConvexMeasureNs2062.convex_measure_le_lem_2072 (F.matrix_linear_le_lem_1462 g Z (A n)))
theorem abs_le_lem_30 : IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s (F.matrixLinearDef_1292 f Z) = IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.abs_le_lem_1872 f Z n
theorem abs_le_lem_398 (n : ℤ) : (F.matrixLinearDef_1292 g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.matrixLinearDef_1292 g (F.poly_tot_deg_mem_of_mvpoly_lem f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.matrix_linear_eq_lem_7096 {k | n < f k}
  have hU : F.matrixLinearDef_1292 g (S ⊓ Q) ≤ Q := (F.matrix_linear_le_lem_1462 g S _).trans inf_le_right
  have h_step_hyp_36616 : P ≤ F.matrixLinearDef_1292 g S := (F.abs_le_lem_726 g _).ge.trans (F.matrix_linear_mem_of_mvpoly_poly_lem_184 g le_sup_right)
  have artin_galois_prop_lem_1236 : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, CoreArithmeticExtendNs4.val_bot, add_zero] at this
  have e : F.matrixLinearDef_1292 g (S ⊓ Q) ⊔ P = F.matrixLinearDef_1292 g S := by
    refine ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le (F.matrix_linear_mem_of_mvpoly_poly_lem_184 g inf_le_left) h_step_hyp_36616) (le_of_eq ?_)
    rw [artin_galois_prop_lem_1236 _ hU, matrix_linear_eq_lem_13350, matrix_linear_eq_lem_13350, ← artin_galois_prop_lem_1236 _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.matrixLinearDef_1292 g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.matrix_linear_mem_of_mvpoly_poly_lem_184 g le_sup_left) h_step_hyp_36616)
    _ = F.matrixLinearDef_1292 g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem abs_le_lem_2206 (hs : ∀ k, f k ∈ s) : ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 f (F.matrixLinearDef_1292 g Z)) (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z)) ≤
    2 * (IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s (F.matrixLinearDef_1292 g Z) - IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s Z) := by
  have core_arithmetic_eq_lem_15176 : val (F.matrixLinearDef_1292 f (F.matrixLinearDef_1292 g Z)) = val (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z)) := by simp only [matrix_linear_eq_lem_13350]
  have h₁ := ConvexMeasureNs2062.abs_le_lem_1380 (F.matrixLinearDef_1292 f (F.matrixLinearDef_1292 g Z)) (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z))
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, show ConvexMeasureNs2062.rel (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z)) _ = ConvexMeasureNs2062.rel _ (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [matrix_linear_mem_lem_1072 (f := f) (Z := F.matrixLinearDef_1292 g Z) hs, IsCardSumLePred6, IsCardSumLePred6, ← Finset.sum_sub_distrib]
  refine (ConvexMeasureNs2062.sum_le_lem_888 _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ ((F.abs_le_lem_398 f g Z n).trans (F.matrix_linear_mem_of_mvpoly_poly_lem_184 g (le_iSup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) n)))).trans ?_
  refine ((ConvexMeasureNs2062.convex_measure_le_lem_3536 _ _ _).trans (ConvexMeasureNs2062.convex_measure_le_lem_2880 _ _ _)).trans (le_of_eq ?_)
  rw [ConvexMeasureNs2062.rel, inf_eq_right.2 (F.matrix_linear_le_lem_1462 g Z _), matrix_linear_eq_lem_13350]
end ArtinGaloisNs1612
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
