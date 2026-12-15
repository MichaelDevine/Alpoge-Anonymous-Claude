module

public import Proofs.MatrixLinear.CoreArithmeticNs154LinearRecurrencePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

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
  rw [(hc n).1]; congr 1; ext; simp
theorem CoreArithmeticNs42.abs_le_lem_2412 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]; congr 1; ext; simp
theorem CoreArithmeticNs42.convexMeasureDef_810 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (Z : M.Sub Unit) :
    c.convexMeasureDef_810 Unit Z = F.matrixLinearDef_1292 f Z := by
  refine iSup_congr fun m => ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]; congr 1; ext k; change (m : ℝ) + 1 ≤ f k ↔ m + 1 ≤ f k; norm_cast
  simp only [matrix_linear_eq_lem_11104, poly_tot_deg_mem_of_mvpoly_lem, e, hc.matrix_linear_eq_lem_192, hc.abs_le_lem_2412]
theorem CoreArithmeticNs42.eq {c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (hc' : F.CoreArithmeticNs42 c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨FilteredRingGrading.ext (funext fun a => (hc' a).1.trans (hc a).1.symm),
    FilteredRingGrading.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem matrix_linear_mem_of_mvpoly_poly_lem_184 (f : I → ℤ) : Monotone (F.matrixLinearDef_1292 f) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem matrix_linear_eq_lem_13350 (f : I → ℤ) (Z : M.Sub Unit) : val (F.matrixLinearDef_1292 f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.matrix_linear_eq_lem_11694 f
  rw [← hc.convexMeasureDef_810]; exact c.convex_measure_eq_lem_7348 Unit Z
theorem matrix_linear_le_lem_846 (f : I → ℤ) (Y Z : M.Sub Unit) : ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 f Y) (F.matrixLinearDef_1292 f Z) ≤ ConvexMeasureNs2062.convexMeasureDef_34 Y Z :=
  ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (F.matrix_linear_mem_of_mvpoly_poly_lem_184 f) (F.matrix_linear_eq_lem_13350 f) Y Z
theorem convex_measure_le_lem_3666 {c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c f) (hc' : F.CoreArithmeticNs42 c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : MatrixLinearNs1896 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    ConvexMeasureNs2062.convexMeasureDef_34 (X.convexMeasureDef_436 γ c) (X.convexMeasureDef_436 γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P => by
    rw [← matrix_linear_eq_lem_10636, ← matrix_linear_eq_lem_10636]; congr 1; ext k
    exact and_congr_left fun hk => by change P (f k) ↔ P (g k); rw [hB k hk]
  have := MatrixLinearNs1896.convex_measure_le_lem_3666 hγ X c c' (F.matrix_linear_eq_lem_7096 Bᶜ)
    (fun a => by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, matrix_linear_le_lem_888, and_self])
    fun a => by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ => a ≤ (n : ℝ), off fun n : ℤ => a ≤ -(n : ℝ)⟩
  rwa [compl_compl] at this
theorem matrix_linear_le_lem_2052 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 f Z) (F.matrixLinearDef_1292 g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.matrix_linear_eq_lem_11694 f; obtain ⟨c', hc'⟩ := F.matrix_linear_eq_lem_11694 g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.convex_measure_le_lem_3666 hc hc' hB (MatrixLinearNs1896.const Z) h1
  rwa [MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 h1, MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 h1, hc.convexMeasureDef_810, hc'.convexMeasureDef_810] at this
variable {F}
theorem abs_iff_lem_82 {n : ℤ} {y : M.W} :
    y ∈ linearRecurrenceDef (F.poly_tot_deg_mem_of_mvpoly_lem f Z n) ↔ ∃ z ∈ linearRecurrenceDef Z, z ∈ linearRecurrenceDef (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := matrix_linear_iff_lem_72.1 (matrix_linear_iff_lem_482.1 hy).1
    refine ⟨u, (matrix_linear_iff_lem_482.1 hu).1, (matrix_linear_iff_lem_482.1 hu).2, ?_⟩
    rw [← add_zero (F.p {k | f k = n} u), ← prime_eq_zero_lem_26 core_arithmetic_eq_lem_15176 (B := {k | f k = n}) (by tiles), ← map_add,
      matrix_linear_eq_zero_lem_1206 (matrix_linear_iff_lem_482.1 hy).2 (B' := {k | n ≤ f k}) (by tiles), map_add,
      F.combinatorics_graph_iff_lem_114.1 (matrix_linear_iff_lem_482.1 hu).2,
      F.combinatorics_graph_iff_lem_114.1 (matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 (B := {k | n ≤ f k}) fun k (hk : n < f k) => hk.le) core_arithmetic_eq_lem_15176)]
  · rintro ⟨z, hz, hz', rfl⟩
    refine matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_72.2 ⟨z, matrix_linear_iff_lem_482.2 ⟨hz, hz'⟩,
      -F.p ({k | n ≤ f k} ∩ {k | f k = n}ᶜ) z,
      neg_mem (matrix_linear_eq_zero_lem_328 hz' (C := {k | n < f k}) (by tiles)), ?_⟩,
      matrix_linear_eq_zero_lem_328 hz' (C := {k | f k ≤ n}) (by tiles)⟩
    nth_rewrite 1 [← F.combinatorics_graph_iff_lem_114.1 hz']
    rw [← F.abs_sum_mem_lem_16 _ {k | f k = n}, add_neg_cancel_right,
      matrix_linear_eq_zero_lem_1206 hz' (B' := {k | f k = n}) (by tiles)]
theorem matrix_linear_iff_lem_474 {n : ℤ} {z : M.W} (hz : z ∈ linearRecurrenceDef Z) (hz' : z ∈ linearRecurrenceDef (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ linearRecurrenceDef (F.matrixLinearDef_1292 f Z) :=
  matrix_linear_le_lem_818 (le_iSup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) n) (abs_iff_lem_82.2 ⟨z, hz, hz', rfl⟩)
theorem matrix_linear_mem_lem_1072 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.matrixLinearDef_1292 f Z = s.sup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) n)
  by_cases h : n ∈ s
  · exact Finset.le_sup h
  refine matrix_linear_iff_lem_1138 fun y hy => ?_
  obtain ⟨z, -, -, rfl⟩ := abs_iff_lem_82.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k (hk : f k = n) => h (hk ▸ hs k), matrix_linear_eq_zero_lem_1536]; exact zero_mem _
theorem matrix_linear_le_of_submodule_abs_lem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ linearRecurrenceDef Z, z ∈ linearRecurrenceDef (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    linearRecurrenceDef (F.matrixLinearDef_1292 f Z) ≤ T := by
  rw [matrix_linear_mem_lem_1072 (s := Finset.univ.image f) (by simp)]
  exact matrix_linear_le_of_submodule_lem_10 fun n _ y hy => by
    obtain ⟨z, hz, hz', rfl⟩ := abs_iff_lem_82.1 hy; exact H n z hz hz'
theorem matrix_linear_le_of_abs_lem_2 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ linearRecurrenceDef Z, z ∈ linearRecurrenceDef (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ linearRecurrenceDef T) : F.matrixLinearDef_1292 f Z ≤ T :=
  matrix_linear_iff_lem_1138 fun _ hw => matrix_linear_le_of_submodule_abs_lem H hw
theorem matrix_linear_le_of_abs_lem_22 {T : M.Sub Unit} (IsConvexMeasureExistsPred82 : F.ArtinGaloisNs1492 h Z) (H : ∀ k₀, ∀ z ∈ linearRecurrenceDef Z,
    z ∈ linearRecurrenceDef (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ linearRecurrenceDef T) : F.matrixLinearDef_1292 f Z ≤ T := by
  refine matrix_linear_le_of_abs_lem_2 fun n z hz hz' => ?_
  rw [← F.abs_sum_mem_lem_42 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases e : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := e
    rw [← F.matrix_linear_eq_lem_7698]
    exact H k₀ _ (IsConvexMeasureExistsPred82 _ z hz) (matrix_linear_eq_zero_lem_328 hz' (by tiles))
  · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk => e ⟨k, hk⟩,
      matrix_linear_eq_zero_lem_1536]; exact zero_mem _
theorem matrix_linear_eq_lem_4500 (F : ArtinGaloisNs1612 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.ArtinGaloisNs1492 f (F.matrixLinearDef_1292 (-f) Z) :=
    fun m _ hw =>
  matrix_linear_le_of_submodule_abs_lem (T := (linearRecurrenceDef (F.matrixLinearDef_1292 (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => by
    rw [Submodule.mem_comap, F.matrix_linear_eq_lem_7698]
    by_cases e : m = -n
    · rw [matrix_linear_eq_zero_lem_1206 hz' (B' := {k | (-f) k = n}) (by tiles)]; exact matrix_linear_iff_lem_474 hz hz'
    · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), matrix_linear_eq_zero_lem_1536]
      exact zero_mem _) hw
theorem abs_le_lem_726 (F : ArtinGaloisNs1612 M I) (f : I → ℤ) (A : Set I) : F.matrixLinearDef_1292 f (F.E A) = F.E A :=
  ConvexMeasureNs2062.convex_measure_le_lem_460 (matrix_linear_le_of_abs_lem_2 fun _ _ hz _ => matrix_linear_eq_zero_lem_328 hz fun _ hk _ => hk) (F.matrix_linear_eq_lem_13350 f _).ge
theorem abs_le_lem_1872 (F : ArtinGaloisNs1612 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.matrixLinearDef_1292 f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.matrix_linear_eq_lem_13350 f (Z ⊓ _)]
  refine congrArg val (le_antisymm (matrix_linear_iff_lem_1138 fun w hw => ?_)
    (le_inf (F.matrix_linear_mem_of_mvpoly_poly_lem_184 f inf_le_left) ((F.matrix_linear_mem_of_mvpoly_poly_lem_184 f inf_le_right).trans (F.abs_le_lem_726 f _).le)))
  have := matrix_linear_le_of_submodule_abs_lem (T := (linearRecurrenceDef (F.matrixLinearDef_1292 f (Z ⊓ F.E {k | n ≤ f k}))).comap (F.p {k | n ≤ f k}))
    (fun l z hz hz' => ?_) (matrix_linear_iff_lem_482.1 hw).1
  · rwa [Submodule.mem_comap, F.combinatorics_graph_iff_lem_114.1 (matrix_linear_iff_lem_482.1 hw).2] at this
  rw [Submodule.mem_comap, F.matrix_linear_eq_lem_7698]
  by_cases hl : n ≤ l
  · rw [matrix_linear_eq_zero_lem_1206 hz' (B' := {k | f k = l}) (by tiles)]
    exact matrix_linear_iff_lem_474 (matrix_linear_iff_lem_482.2 ⟨hz, matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun k (hk : l ≤ f k) => hl.trans hk) hz'⟩) hz'
  · rw [prime_eq_zero_lem_26 hz' (by tiles)]; exact zero_mem _
theorem matrix_linear_eq_lem_11832 (IsConvexMeasureExistsPred82 : F.ArtinGaloisNs1492 h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.matrixLinearDef_1292 f Z = F.matrixLinearDef_1292 g Z := by
  have key : ∀ {f g : I → ℤ}, (∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) → F.matrixLinearDef_1292 f Z ≤ F.matrixLinearDef_1292 g Z :=
    fun {f g} H => matrix_linear_le_of_abs_lem_22 IsConvexMeasureExistsPred82 fun k₀ z hz hz' => by
      rw [matrix_linear_eq_zero_lem_1206 hz' (B' := {k | g k = g k₀}) fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) => by
        have := H k k₀ hk.2; have := H k₀ k hk.2.symm; change f k = f k₀ ↔ g k = g k₀; omega]
      exact matrix_linear_iff_lem_474 hz (matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
        (H k₀ k hk.2.symm).1 hk.1) hz')
  exact le_antisymm (key H) (key fun k l e => (H k l e).symm)
theorem abs_mem_lem_260 (hY : F.ArtinGaloisNs1492 h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) :
    F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Y) = F.matrixLinearDef_1292 g Y := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (matrix_linear_le_of_abs_lem_22 hY fun k₀ z hz hz' => ?_)
    (le_of_eq (by rw [matrix_linear_eq_lem_13350, matrix_linear_eq_lem_13350, matrix_linear_eq_lem_13350]))).symm
  have hw := matrix_linear_iff_lem_474 (f := f) hz
    (matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => H k₀ k hk.2.symm hk.1) hz')
  have := matrix_linear_iff_lem_474 (f := g) hw (matrix_linear_eq_zero_lem_328 hz' fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) _ => hk.1)
  rwa [F.matrix_linear_eq_lem_7698, matrix_linear_eq_zero_lem_1206 hz' (B' := {k | g k = g k₀}) fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => by
    have := H k k₀ hk.2; have := H k₀ k hk.2.symm
    change g k = g k₀ ∧ f k = f k₀ ↔ g k = g k₀; omega] at this
theorem matrix_linear_le_lem_1388 (hY : F.ArtinGaloisNs1492 h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Y)) (F.matrixLinearDef_1292 g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by simp [S]
  let f' : I → ℤ := fun k => (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have sum_ne_zero_of_abs_lem : ∀ k ∉ B, f k = f' k := fun k hk =>
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl => H k hk l (mem.1 hl).1 (mem.1 hl).2)
  rw [← abs_mem_lem_260 (F := F) (f := f') hY fun k l e e' => Finset.sup'_le _ _ fun m hm =>
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)]
  exact (F.matrix_linear_le_lem_846 g _ _).trans (F.matrix_linear_le_lem_2052 sum_ne_zero_of_abs_lem Y)
end ArtinGaloisNs1612
def IsCardSumLePred6 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem card_le_lem_264 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) :
    IsCardSumLePred6 x s Z ≤ s.card * M.mass_2 :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ => CoreArithmeticExtendNs4.convex_measure_le_lem_156 (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem card_le_lem_1216 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    IsCardSumLePred6 x s Y - IsCardSumLePred6 x s Z ≤ s.card * ConvexMeasureNs2062.convexMeasureDef_34 Y Z := by
  rw [IsCardSumLePred6, IsCardSumLePred6, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ => (le_abs_self _).trans
    ((ConvexMeasureNs2062.abs_le_lem_772 _ _).trans (ConvexMeasureNs2062.mono_le_lem_122 Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace ArtinGaloisNs1612
variable (F : ArtinGaloisNs1612 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem matrix_linear_le_lem_1462 (A : Set I) : F.matrixLinearDef_1292 g (Z ⊓ F.E A) ≤ F.matrixLinearDef_1292 g Z ⊓ F.E A :=
  le_inf (F.matrix_linear_mem_of_mvpoly_poly_lem_184 g inf_le_left) ((F.matrix_linear_mem_of_mvpoly_poly_lem_184 g inf_le_right).trans (F.abs_le_lem_726 g A).le)
theorem abs_le_lem_1128 (A : ℤ → Set I) :
    IsCardSumLePred6 (fun n => F.E (A n)) s Z ≤ IsCardSumLePred6 (fun n => F.E (A n)) s (F.matrixLinearDef_1292 g Z) :=
  Finset.sum_le_sum fun n _ =>
    (F.matrix_linear_eq_lem_13350 g _).symm.le.trans (ConvexMeasureNs2062.convex_measure_le_lem_2072 (F.matrix_linear_le_lem_1462 g Z (A n)))
theorem abs_le_lem_30 :
    IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s (F.matrixLinearDef_1292 f Z) = IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.abs_le_lem_1872 f Z n
theorem abs_le_lem_398 (n : ℤ) :
    (F.matrixLinearDef_1292 g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.matrixLinearDef_1292 g (F.poly_tot_deg_mem_of_mvpoly_lem f Z n) := by
  refine matrix_linear_iff_lem_1138 fun w hw => ?_
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := matrix_linear_iff_lem_72.1 (matrix_linear_iff_lem_482.1 hw).1
  rw [← F.combinatorics_graph_iff_lem_114.1 (matrix_linear_iff_lem_482.1 hw).2, map_add, prime_eq_zero_lem_26 core_arithmetic_eq_lem_15176 (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (matrix_linear_le_of_submodule_abs_lem (T := (linearRecurrenceDef (F.matrixLinearDef_1292 g (F.poly_tot_deg_mem_of_mvpoly_lem f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' => ?_) hu)
  rw [Submodule.mem_comap, F.matrix_linear_eq_lem_7698, Set.inter_comm, ← F.matrix_linear_eq_lem_7698]
  exact matrix_linear_iff_lem_474 (abs_iff_lem_82.2 ⟨z, (matrix_linear_iff_lem_482.1 hz).1, (matrix_linear_iff_lem_482.1 hz).2,
    (matrix_linear_eq_zero_lem_1206 (matrix_linear_iff_lem_482.1 hz).2 (by tiles)).symm⟩) (matrix_linear_eq_zero_lem_328 hz' fun _ hk _ => hk)
theorem abs_le_lem_2206 (hs : ∀ k, f k ∈ s) : ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 f (F.matrixLinearDef_1292 g Z)) (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z)) ≤
    2 * (IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s (F.matrixLinearDef_1292 g Z) -
      IsCardSumLePred6 (fun n => F.E {k | n ≤ f k}) s Z) := by
  have sub : ∀ t : Finset ℤ, ConvexMeasureNs2062.rel (t.sup (F.poly_tot_deg_mem_of_mvpoly_lem f (F.matrixLinearDef_1292 g Z))) (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z)) ≤
      ∑ n ∈ t, (val (F.matrixLinearDef_1292 g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := fun t => by
    refine Finset.induction_on t
      (by rw [Finset.sup_empty, Finset.sum_empty]; exact (ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 bot_le).le)
      fun n t hn ih => ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (ConvexMeasureNs2062.convex_measure_le_lem_306 _ _ _).trans (add_le_add ?_ ih)
    have hX := (F.abs_le_lem_398 f g Z n).trans (F.matrix_linear_mem_of_mvpoly_poly_lem_184 g (le_iSup (F.poly_tot_deg_mem_of_mvpoly_lem f Z) n))
    refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ hX).trans ((ConvexMeasureNs2062.convex_measure_le_lem_3536 _ _ _).trans
      ((ConvexMeasureNs2062.convex_measure_le_lem_2880 _ _ _).trans_eq ?_))
    rw [ConvexMeasureNs2062.rel, inf_eq_right.2 (F.matrix_linear_le_lem_1462 g Z _), F.matrix_linear_eq_lem_13350]
  have h1 := sub s
  rw [← matrix_linear_mem_lem_1072 (F := F) (Z := F.matrixLinearDef_1292 g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := ConvexMeasureNs2062.abs_le_lem_1380 (F.matrixLinearDef_1292 f (F.matrixLinearDef_1292 g Z)) (F.matrixLinearDef_1292 g (F.matrixLinearDef_1292 f Z))
  simp only [matrix_linear_eq_lem_13350, sub_self] at h2
  simp only [IsCardSumLePred6, ConvexMeasureNs2062.convex_measure_le_lem_906]
  linarith
end ArtinGaloisNs1612
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
