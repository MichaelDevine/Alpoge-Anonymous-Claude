module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmetic270Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ProductsConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceLatticeNs

section Lattice
variable {L : Type} [CoreArithmeticExtendNs4 L]

theorem witt_subspace_eq_zero_lem_208 (e : ConvexMeasureLatticeNs L) (t : ℝ≥0) (x : FilteredRingGrading L) : e • (t • x) = t • (e • x) :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ t x

theorem witt_subspace_eq_zero_lem_188 (e : ConvexMeasureLatticeNs L) : e • (0 : FilteredRingGrading L) = 0 :=
  FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _

theorem witt_subspace_eq_lem_2906 (e : ConvexMeasureLatticeNs L) {σ : Type} (s : Finset σ) (x : σ → FilteredRingGrading L) :
    e • MatrixLinearNs370.core_arithmetic_prop_lem_1546 s x = MatrixLinearNs370.core_arithmetic_prop_lem_1546 s fun α => e • x α := by
  simp only [MatrixLinearNs370.core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => exact witt_subspace_eq_zero_lem_188 e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ih]

theorem abs_eq_lem_160 {x y : FilteredRingGrading L} {c : ℝ} (h : MatrixLinearExpansionNs x y c) (t : ℝ≥0) : MatrixLinearExpansionNs (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_2218, FilteredRingGrading.convex_measure_eq_lem_2218, NNReal.coe_zero, zero_mul]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_lem_7182 ht, key]
      exact h.1 _
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_lem_7182 ht, key]
      exact h.2 _

theorem convex_measure_prop_lem_1748 {σ : Type} (s : Finset σ) {x y : σ → FilteredRingGrading L} {c : ℝ} (h : ∀ α, MatrixLinearExpansionNs (x α) (y α) c) :
    MatrixLinearExpansionNs (MatrixLinearNs370.core_arithmetic_prop_lem_1546 s x) (MatrixLinearNs370.core_arithmetic_prop_lem_1546 s y) (s.card * c) := by
  have lists : ∀ l : List σ, MatrixLinearExpansionNs ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (0 : FilteredRingGrading L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [MatrixLinearNs370.core_arithmetic_prop_lem_1546, Finset.length_toList] using lists s.toList
end Lattice

section WittSubspaceNs1054
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem sum_eq_lem_496 (r : A → WittSubspaceNs46 p) (n : ℕ) : sumZmodDef_2 r n = ∑ k, if IsCoreArithmeticExistsPred320 A k = n then r k else 0 := by
  unfold sumZmodDef_2
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem witt_subspace_exists_lem_146 (r : A → WittSubspaceNs46 p) (k : A) : sumZmodDef_2 r (IsCoreArithmeticExistsPred320 A k) = r k := by
  rw [sum_eq_lem_496, Finset.sum_eq_single k (fun k' _ hk' => by simp [(IsCoreArithmeticExistsPred320 A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem witt_subspace_ne_zero_lem_276 (r : A → WittSubspaceNs46 p) {n : ℕ} (hn : ∀ k, IsCoreArithmeticExistsPred320 A k ≠ n) : sumZmodDef_2 r n = 0 := by
  rw [sum_eq_lem_496]
  simp [hn]

theorem sum_zmod_ne_zero_lem_2 (k : A) : IsCoreArithmeticExistsPred320 A k ≠ 0 := by
  simp [IsCoreArithmeticExistsPred320]

theorem witt_teichmuller_eq_of_matrix_lem_2 [DecidableEq A] {σ : Type} (l : A) (t : (AlgClosureLoc6 p)ˣ) (w : Matrix σ A (WittSubspaceNs46 p)) (α : σ) :
    sumZmodDef_2 (wittTeichmullerMatrixDef_2 l t w α) = (sumZmodDef_2 (w α)).update (IsCoreArithmeticExistsPred320 A l)
      (WittVector.teichmuller p (t : AlgClosureLoc6 p) * sumZmodDef_2 (w α) (IsCoreArithmeticExistsPred320 A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, IsCoreArithmeticExistsPred320 A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [witt_subspace_exists_lem_146, (IsCoreArithmeticExistsPred320 A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [wittTeichmullerMatrixDef_2]
    · simp [wittTeichmullerMatrixDef_2, hk]
  · push Not at hn
    rw [witt_subspace_ne_zero_lem_276 _ hn, witt_subspace_ne_zero_lem_276 _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem witt_subspace_prop_of_matrix_lem_30 {σ : Type} {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) (α : σ) :
    (sumZmodDef_2 (w α)).IsWittSubspaceExistsPred4 := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨IsCoreArithmeticExistsPred320 A l, by rw [witt_subspace_exists_lem_146]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem witt_subspace_prop_of_matrix_lem_28 [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (AlgClosureLoc6 p)ˣ) {w : Matrix σ A (WittSubspaceNs46 p)}
    (hw : IsFrame w) : IsFrame (wittTeichmullerMatrixDef_2 l t w) := by
  let f : (A → AlgClosureLoc6 p) →ₗ[AlgClosureLoc6 p] (A → AlgClosureLoc6 p) :=
    { toFun := fun v k => if k = l then (t : AlgClosureLoc6 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have mvpolyPolyDef_862 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using mvpolyPolyDef_862
    · simpa [f, hk] using mvpolyPolyDef_862
  have polynomial_rings_eq_lem_4394 : (fun α k => (wittTeichmullerMatrixDef_2 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, wittTeichmullerMatrixDef_2, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, wittTeichmullerMatrixDef_2, hk]
  unfold IsFrame
  rw [polynomial_rings_eq_lem_4394]
  exact hw.map' f ker
end WittSubspaceNs1054

end WittSubspaceLatticeNs

open WittSubspaceLatticeNs in
theorem witt_subspace_eq_lem_3404 : WittSubspaceLatticeNs := by
  intro h_step_hyp_22206 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l IsConvexMeasureExistsPred82 hg0 hgh h_exp_hyp_98 σ _ w a t hw
  set H := matrix_linear_prop_lem_30 m Z with h_step_hyp_47006
  have hH := h_step_hyp_22206 p m Z IsConvexMeasureExistsPred82
  let B : Matrix σ A (WittSubspaceNs46 p) → R.Ω.F := fun u => MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun α =>
    MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (sumZmodDef_2 (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have abs_sum_le_lem_246 : ∀ r : A → WittSubspaceNs46 p, sumZmodDef_2 r 0 = 0 := fun r => witt_subspace_ne_zero_lem_276 r fun k => sum_zmod_ne_zero_lem_2 k
  have term : ∀ u : Matrix σ A (WittSubspaceNs46 p), IsFrame u → ∀ α (j : Fin (m + 1)),
      H • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (sumZmodDef_2 (u α)) ((j : ℕ) + 1)) =
        h • artin_galois_eq_lem_1890 R.hφ (R.X.a g • R.Λ.line (sumZmodDef_2 (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.prop_fld_1620 g _ _ (abs_sum_le_lem_246 _) (witt_subspace_prop_of_matrix_lem_30 hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (abs_sum_le_lem_246 _) (witt_subspace_prop_of_matrix_lem_30 hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, IsCoreArithmeticExistsPred320 A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, h_exp_hyp_98 k]
    · push Not at hk
      exact absurd (witt_subspace_ne_zero_lem_276 _ hk) hn
  have expand : ∀ u : Matrix σ A (WittSubspaceNs46 p), IsFrame u →
      coreArithmeticDef_1760 R Z u a = artin_galois_eq_lem_1890 (R.hφ.comp (W.prop_fld_1460 h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • artin_galois_eq_lem_1890 R.hφ (R.X.a g • B u)
    simp only [B, witt_subspace_eq_lem_2906, witt_subspace_eq_zero_lem_208]
    show artin_galois_eq_lem_1890 (W.prop_fld_1460 H) _ = artin_galois_eq_lem_1890 (W.prop_fld_1460 h) (artin_galois_eq_lem_1890 R.hφ _)
    simp only [MatrixLinearNs370.convex_measure_eq_lem_2378, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (AbelianHeightsNs490 : ℕ) (s : (AlgClosureLoc6 p)ˣ) (Y : R.Ω.F),
      convexMeasureDef_274 ((coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l)).tor p AbelianHeightsNs490 s) • artin_galois_eq_lem_1890 (R.hφ.comp (W.prop_fld_1460 h)) (R.X.a g • Y) =
        artin_galois_eq_lem_1890 (R.hφ.comp (W.prop_fld_1460 h)) (R.X.a g • (convexMeasureDef_274 ((R.X.matrixLinearDef_216 (IsCoreArithmeticExistsPred320 A l)).tor p AbelianHeightsNs490 s) • Y)) := by
    intro AbelianHeightsNs490 s Y
    have polynomial_rings_prop_lem_952 : coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l) =
        ConvexMeasureCellNs8.map (R.hφ.comp (W.prop_fld_1460 h)) (R.X.coreArithmeticDef_2050 g (R.X.matrixLinearDef_216 (IsCoreArithmeticExistsPred320 A l))) := rfl
    rw [polynomial_rings_prop_lem_952, ← ConvexMeasureCellNs8.convex_measure_eq_lem_3018 _ (R.hφ.comp (W.prop_fld_1460 h)), ← convex_measure_eq_lem_1438, smul_smul, ← R.X.matrix_linear_eq_lem_6324, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), IsPrimeEventuallyPred8 p
      (fun AbelianHeightsNs490 => convexMeasureDef_274 ((R.X.matrixLinearDef_216 (IsCoreArithmeticExistsPred320 A l)).tor p AbelianHeightsNs490 (wittSubspaceDef_788 AbelianHeightsNs490 t)) •
        R.Λ.line (sumZmodDef_2 (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (sumZmodDef_2 (wittTeichmullerMatrixDef_2 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [witt_teichmuller_eq_of_matrix_lem_2]
    exact R.Λ.prop_fld_534 _ t _ _ (sum_zmod_ne_zero_lem_2 l) (abs_sum_le_lem_246 _) (witt_subspace_prop_of_matrix_lem_30 hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set MatrixLinearNs298 : ℝ := ∑ i, (a i : ℝ) with h_measurable_hyp_14
  have val_fld_5594 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ MatrixLinearNs298 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (MatrixLinearNs298 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with AbelianHeightsNs490 hD
  have h_nat_deg_hyp : (0 : ℝ) < (p : ℝ) ^ AbelianHeightsNs490 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ AbelianHeightsNs490 := div_nonneg val_fld_5594 h_nat_deg_hyp.le
  rw [expand w hw, expand _ (witt_subspace_prop_of_matrix_lem_28 l t hw), pull]
  refine (convex_measure_iff_lem_46 _).2 (MatrixLinearExpansionNs.smul _ ?_)
  simp only [B, witt_subspace_eq_lem_2906, witt_subspace_eq_zero_lem_208]
  have inner : ∀ α, MatrixLinearExpansionNs
      (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (convexMeasureDef_274 ((R.X.matrixLinearDef_216 (IsCoreArithmeticExistsPred320 A l)).tor p AbelianHeightsNs490 (wittSubspaceDef_788 AbelianHeightsNs490 t)) • R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1)))
      (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (sumZmodDef_2 (wittTeichmullerMatrixDef_2 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (MatrixLinearNs298 * (C / (p : ℝ) ^ AbelianHeightsNs490))) := by
    intro α
    refine convex_measure_prop_lem_1748 _ fun j => ?_
    refine (abs_eq_lem_160 ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) h_nat_deg_hyp.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (convex_measure_prop_lem_1748 _ inner).mono (le_of_eq ?_)
  ring

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
