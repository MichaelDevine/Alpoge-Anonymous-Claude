import Proofs.MatrixLinear.CoreArithmeticNs12PrimeNeZeroPart2
import Proofs.WittSubspace.CoreArithmeticNs12AbsEqPred40
import Proofs.WittSubspace.AllDegreesFormActionWittSubspaceDvdPart2
import Proofs.ConvexMeasure.MatrixLinearNs370NormalConvexMeasureEq

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace WittSubspaceNs1106
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_subspace_eq_lem_472 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) :
    wittSubspaceDef_1040 g v = Finsupp.linearCombination (WittSubspaceNs46 p) (fun l => mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem witt_subspace_eq_zero_lem_132 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0) : wittSubspaceDef_1040 g v i = 0 := by
  unfold wittSubspaceDef_1040
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [mvpolyPolyMvpolyDef_18, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_38 {a : IsSubmoduleIffPred42 p m} (ha : a ∈ MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0) : a 0 = 0 := by
  have hle : MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def zmodPrimeDef_4 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* AlgClosureLoc6 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (AlgClosureLoc6 p)

def combinatoricsGraphDef_30 : WittSubspaceAbstractNs p →+ (ℕ →₀ AlgClosureLoc6 p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p)).toAddMonoidHom

def reduce (g : MatrixLinearNs806 p m) : (ℕ →₀ AlgClosureLoc6 p) →ₗ[AlgClosureLoc6 p] (ℕ →₀ AlgClosureLoc6 p) :=
  Finsupp.linearCombination (AlgClosureLoc6 p) fun l => (g.1 (convexMeasureDef_40 l)).mapRange (zmodPrimeDef_4 p m) (map_zero _)

theorem witt_eq_of_zmod_lem_2 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittSubspaceNs46 p)) = zmodPrimeDef_4 p m x := by
  rw [map_natCast, zmodPrimeDef_4, ZMod.castHom_apply, ZMod.natCast_val]

theorem witt_eq_lem_28 (x : WittSubspaceNs46 p) (a : IsSubmoduleIffPred42 p m) :
    combinatoricsGraphDef_30 (x • mvpolyPolyMvpolyDef_18 a) = WittVector.constantCoeff x • a.mapRange (zmodPrimeDef_4 p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittSubspaceNs46 p)) =
      WittVector.constantCoeff x * zmodPrimeDef_4 p m (a i)
  rw [map_mul, witt_eq_of_zmod_lem_2]

theorem abs_eq_lem_72 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) : combinatoricsGraphDef_30 (wittSubspaceDef_1040 g v) =
    reduce g (combinatoricsGraphDef_30 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [witt_subspace_eq_lem_472]
  | add v w core_arithmetic_eq_lem_15176 hw =>
    rw [witt_subspace_eq_lem_472, map_add, ← witt_subspace_eq_lem_472,
      ← witt_subspace_eq_lem_472, map_add, core_arithmetic_eq_lem_15176, hw, map_add, map_add]
  | single l x =>
    rw [wittSubspaceDef_1040, Finsupp.sum_single_index (by rw [zero_smul]), witt_eq_lem_28]
    simp [combinatoricsGraphDef_30, reduce, Finsupp.linearCombination_single]

theorem witt_subspace_eq_lem_1828 (g : MatrixLinearNs806 p m) (a : IsSubmoduleIffPred42 p m) :
    reduce g (a.mapRange (zmodPrimeDef_4 p m) (map_zero _)) =
        (g.1 a).mapRange (zmodPrimeDef_4 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have h_prod_hyp_2 : (Finsupp.single l r : IsSubmoduleIffPred42 p m) = r • convexMeasureDef_40 l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, h_prod_hyp_2, map_smul]
    ext i
    simp

theorem inj_eq_lem_410 (g : MatrixLinearNs806 p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have h_step_hyp_16948 : (g⁻¹).1 (g.1 (convexMeasureDef_40 l)) = convexMeasureDef_40 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have h_prod_hyp_2 : reduce g (Finsupp.single l b) =
        b • (g.1 (convexMeasureDef_40 l)).mapRange (zmodPrimeDef_4 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, h_prod_hyp_2, map_smul, witt_subspace_eq_lem_1828, h_step_hyp_16948, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem witt_coeff_iff_lem (x : WittSubspaceNs46 p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem witt_subspace_eq_lem_972 (g : MatrixLinearNs806 p m) {v : WittSubspaceAbstractNs p} (core_arithmetic_eq_lem_15176 : v.IsWittSubspaceExistsPred4) :
    (wittSubspaceDef_1040 g v).IsWittSubspaceExistsPred4 := by
  obtain ⟨l, hl⟩ := core_arithmetic_eq_lem_15176
  have coeff_ne_zero_of_val_lem : combinatoricsGraphDef_30 v ≠ 0 := fun h =>
    (witt_coeff_iff_lem _).1 hl (by simpa [combinatoricsGraphDef_30] using DFunLike.congr_fun h l)
  have hne' : combinatoricsGraphDef_30 (wittSubspaceDef_1040 g v) ≠ 0 := by
    rw [abs_eq_lem_72]
    exact fun h => coeff_ne_zero_of_val_lem (inj_eq_lem_410 g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (witt_coeff_iff_lem _).2 (by simpa [combinatoricsGraphDef_30] using hi)⟩

end WittSubspaceNs1106

open WittSubspaceNs1106 in
theorem witt_subspace_ne_zero_lem_132 : WittSubspaceNs1106 := by
  intro p _ m g v i abs_sum_le_lem_246 _ h_cont_hyp_126 core_arithmetic_eq_lem_15176
  refine ⟨witt_subspace_eq_zero_lem_132 g v 0 fun l hl => ?_, witt_subspace_eq_lem_972 g core_arithmetic_eq_lem_15176,
    witt_subspace_eq_zero_lem_132 g v i, fun c => ?_⟩
  · have h_ne_zero_hyp_608 : l ≠ 0 := by
      rintro rfl
      exact hl abs_sum_le_lem_246
    have hmem : convexMeasureDef_40 l ∈ MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 := Submodule.subset_span ⟨l, h_ne_zero_hyp_608, rfl⟩
    refine witt_subspace_eq_zero_lem_38 ?_
    rw [← h_cont_hyp_126]
    exact Submodule.mem_map_of_mem hmem
  · simp only [witt_subspace_eq_lem_472, map_smul]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs536
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem core_arithmetic_eq_lem_15214 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k) = S.G (artinGaloisDef_1432 U) (m + 1) k (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ k), S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 hk]

theorem core_arithmetic_prop_lem_3678 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) := by
  rw [core_arithmetic_eq_lem_15214 S ok ι i hk]
  exact ((S.convex_measure_le_lem_3974 ok.pf hk).eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334).convex_measure_prop_lem_1182 (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))

end CoreArithmeticNs536

theorem core_arithmetic_eq_lem_24030 : CoreArithmeticNs536 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨CoreArithmeticNs536.core_arithmetic_prop_lem_3678 S ok ι i hk, ?_⟩
  rw [coreArithmeticDef_62, ← matrix_linear_eq_lem_1652]
  exact CoreArithmeticNs536.core_arithmetic_prop_lem_3678 S ok ι i le_rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 convexMeasureDef_40)

namespace CoreArithmeticNs2452

theorem core_arithmetic_eq_of_zmod_lem_182 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : IsSubmoduleIffPred42 p m) = a • convexMeasureDef_40 k := by
  simp [convexMeasureDef_40, Finsupp.smul_single]

end CoreArithmeticNs2452

open WittSubspaceNs710 CoreArithmeticNs2452 in
theorem supp_eq_lem_32 : CoreArithmeticNs2452 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => IsZmodLePred4 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, IsZmodLePred4,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, core_arithmetic_eq_of_zmod_lem_182 l _⟩
  · intro l
    rw [witt_subspace_eq_lem_2204, Finset.sum_map_toList w.support fun i =>
        wittTeichmullerDef_2 (IsZmodLePred4 (m := m) i (t i) (m + 1))]
    simp only [witt_subspace_prop_lem_716 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs1596

open WittSubspaceActionNs

theorem core_arithmetic_prop_of_prime_lem_38 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} (h : SchemesCurvesNs400) {x y : W.M.F} {c : ℝ}
    (hn : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs (h • x) (h • y) c :=
  (convex_measure_iff_lem_46 (W.prop_fld_1460 h)).2 hn

theorem core_arithmetic_prop_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : SchemesCurvesNs400} {g : MatrixLinearNs806 p m} {i k c : ℕ}
    {w : WittSubspaceAbstractNs p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (convexMeasureDef_40 k) i = 0)
    (h_step_hyp_11634 : convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (g.1 (convexMeasureDef_40 k))) :
    let a : IsSubmoduleIffPred42 p m := (p : ZMod (p ^ (m + 1))) ^ c • convexMeasureDef_40 k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι a) = polynomial_rings_iff_lem_218 ι (g.1 a) := by
  intro a
  have core_arithmetic_exists_lem_758 : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm core_arithmetic_exists_lem_758), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact submodule_prime_eq_zero_lem hH (off 0 (Ne.symm core_arithmetic_exists_lem_758))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, polynomial_rings_iff_lem_218, MatrixLinearNs370.norm_eq_lem_112]
    funext ω
    have e := congrFun h_step_hyp_11634 ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, polynomial_rings_iff_lem_218] at e ⊢
    rw [e]

end CoreArithmeticNs1596

open CoreArithmeticNs1596 WittSubspaceActionNs in
theorem core_arithmetic_eq_lem_19894 : CoreArithmeticNs1596 := by
  intro lim IsCombinatoricsGraphIffPred16 h_step_hyp_34282 hz h_step_hyp_46434 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs matrix_linear_eq_zero_lem_1390
      hw0 hwi hg0 hH
    h_cont_hyp_126 h_step_hyp_20834 hfix
  obtain ⟨u, hu, huw⟩ := IsCombinatoricsGraphIffPred16 p m w
  have IsCardAbsSumLePred2 : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι l.1) = polynomial_rings_iff_lem_218 ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact core_arithmetic_prop_of_prime_lem_16 hw0 hwi hk hH (h_cont_hyp_126 k hk).1 (h_cont_hyp_126 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_ne_zero_hyp_660 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (IsCardAbsSumLePred2 y hy).2.2.1
  have hc' : (wittTeichmullerDef_2 u').IsAbsEqPred2 (m + 1) (wittSubspaceDef_1040 g w) :=
    core_arithmetic_prop_of_prime_lem_2 (witt_subspace_eq_lem_34 (witt_subspace_eq_lem_416 g u)) (witt_subspace_prop_lem_582 g huw)
  have step : ∀ E, h • artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u)) =
      artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u')) :=
    fun E => by
      have e := h_step_hyp_34282 hz h_step_hyp_46434 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (wittSubspaceDef_346 E u) hs matrix_linear_eq_zero_lem_1390
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact IsCardAbsSumLePred2 y hy) h_step_hyp_20834 hfix
      rw [e]
      simp [u', wittSubspaceDef_346, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (IsCardAbsSumLePred2 l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (wittSubspaceDef_1040 g w) h_ne_zero_hyp_660 hc'
  have t₁ : IsPrimeEventuallyPred8 p (fun E => artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u')))
      (h • artin_galois_eq_lem_1890 hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact core_arithmetic_prop_of_prime_lem_38 h ((convex_measure_iff_lem_46 hφ).2 (hE.smul _))⟩
  have t₂ : IsPrimeEventuallyPred8 p (fun E => artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u')))
      (artin_galois_eq_lem_1890 hφ (X.a s • O.pt (wittSubspaceDef_1040 g w))) :=
    ⟨c₂, h₂.mono fun E hE => (convex_measure_iff_lem_46 hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs668
open MatrixLinearNs370
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]

private theorem convex_measure_prop_lem_818 {I : Finset CombinatoricsGraphNs16} {x x' : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (hx : ConvexMeasureConeNs26 I x)
    (hx' : ConvexMeasureConeNs26 I x') {U : W.M.Sub Unit} (hU : U ∈ IsDisjointAbsExistsPred W I) : FilteredRingGrading.ConvexMeasureShiftNs2 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, ConvexMeasureConeNs26 I y → ∀ a, ConvexMeasureNs826.matrixLinearDef_900 (U ⊓ y.step a) =
      ConvexMeasureNs826.matrixLinearDef_900 U * ConvexMeasureNs826.matrixLinearDef_900 (y.step a) := fun hy a => by
    have := convex_measure_prop_lem_1552 hU (hy.IsTensorLiouvilleLtPred hd.symm a)
    rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262, inf_comm, mul_comm] at this
  rw [FilteredRingGrading.ConvexMeasureShiftNs2, convex_measure_eq_lem_2698 (indep hx), convex_measure_eq_lem_2698 (indep hx'), h.integrable_integral_eq_of_tendsto_lem]
  ring

private theorem convex_measure_eq_lem_4306 {I : Finset CombinatoricsGraphNs16} {x x' : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (hx : ConvexMeasureConeNs26 I x)
    (hx' : ConvexMeasureConeNs26 I x') {S : W.M.Sub Unit} (hS : ConvexMeasureNs1804 W I S) : FilteredRingGrading.ConvexMeasureShiftNs2 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      FilteredRingGrading.ConvexMeasureShiftNs2 x x' U ↔ FilteredRingGrading.ConvexMeasureShiftNs2 (x.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)) (x'.convex_measure_eq_lem_126 (-(-x.integrable_integral_eq_of_tendsto_lem))) U :=
          fun {U} => by
    rw [FilteredRingGrading.ConvexMeasureShiftNs2, FilteredRingGrading.ConvexMeasureShiftNs2, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_5708]
    constructor <;> intro e <;> linarith
  have mass : mass_2 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (ConvexMeasureNs826.matrix_linear_prop_lem_266 (h.convex_measure_eq_lem_126 _) ?_
      (fun U hU => shift.1 (convex_measure_prop_lem_818 h hx hx' hU)) hS)
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_802, mass]
  ring

end CoreArithmeticNs668

theorem core_arithmetic_eq_lem_654 : CoreArithmeticNs668 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up deriv_norm_integral_le_lem_2
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.abs_eq_lem_368]
  obtain ⟨d, on⟩ := S.abs_exists_lem_318 ok hN
  exact fun t => CoreArithmeticNs668.convex_measure_eq_lem_4306 n.matrix_linear_eq_lem_3368 up deriv_norm_integral_le_lem_2 (on.IsTensorLiouvilleLtPred prime_disjoint_ne_lem t)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (primeZmodDef_40)

theorem core_arithmetic_eq_lem_2650 : IsPrimeEqPred120 := by
  intro p _ _ W h
  refine ⟨fun x y => ConvexMeasureNs210.convex_measure_eq_lem_4974 _ h x y, fun n x hu hd hx => ?_⟩
  have abs_le_lem_984 := ConvexMeasureNs826.convex_measure_prop_lem_716 _ (W.prop_fld_1460 h Unit) n.matrix_linear_eq_lem_3368 hx
  change FilteredRingGrading.WittSubspacePointsNs4 (h • n.up) (h • n.deriv_norm_integral_le_lem_2) (h • x) at abs_le_lem_984
  rwa [hu, hd] at abs_le_lem_984

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90)

namespace CoreArithmeticNs3378

theorem core_arithmetic_le_lem_3692 {L : Type} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} (h : MatrixLinearExpansionNs x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end CoreArithmeticNs3378

theorem core_arithmetic_eq_lem_3026 : CoreArithmeticNs3378 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk polynomial_rings_prop_lem_2038 h
  obtain ⟨o₁, prop_fld_1302, -, h_le_hyp_1852, h_step_hyp_10592⟩ := S.matrix_linear_exists_lem_466 (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, val_fld_2618, -, h_eq_hyp_4378, -⟩ := S.matrix_linear_exists_lem_466 (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) j) =
      S.G (artinGaloisDef_1432 U) (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) :=
    fun j hj => (S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _)).trans (S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 hj)
  have h_le_hyp_5400 : ∀ j ≤ m + 1, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i}
      (S.G (artinGaloisDef_1432 U) (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m))) := by
    intro j hj
    have := ((S.convex_measure_le_lem_3974 ok.pf hj).eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 (ι := ι) (l := i))).on prime_eq_lem_96.ge
    simpa [MatrixLinearNs370.WittSubspaceNs122.ArtinGaloisNs2186, MatrixLinearNs370.WittSubspaceNs122.core_arithmetic_le_lem_6] using this
  have top : S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) =
      S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) :=
    (congrArg _ (matrix_linear_eq_lem_1652 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : ConvexMeasureCellNs8 W.M := ⟨_, o₁, prop_fld_1302⟩
  let n₂ : ConvexMeasureCellNs8 W.M := ⟨_, o₂, val_fld_2618⟩
  obtain ⟨x₁, y₁⟩ := polynomial_rings_prop_lem_2038 n₁ (h_le_hyp_5400 _ le_rfl) h_le_hyp_1852
  obtain ⟨x₂, y₂⟩ := polynomial_rings_prop_lem_2038 n₂ (h_le_hyp_5400 _ hk) h_eq_hyp_4378
  have base : MatrixLinearExpansionNs (x ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) k (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) (m + 1)
      (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i)))
      (y ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) k (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) (m + 1)
          (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i))) 0 := by
    rw [h]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl
  have abs_le_lem_1434 := MatrixLinearExpansionNs.witt_subspace_prop_lem_2 prop_fld_1302 (prop_fld_1302.convex_measure_eq_lem_6714 x₁ (h_step_hyp_10592 k hk))
      (prop_fld_1302.convex_measure_eq_lem_6714 y₁ (h_step_hyp_10592 k hk)) base
  exact CoreArithmeticNs3378.core_arithmetic_le_lem_3692 (abs_le_lem_1434.witt_subspace_prop_lem_2 val_fld_2618 x₂ y₂)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end
