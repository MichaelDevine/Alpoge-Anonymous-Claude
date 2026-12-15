module
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSites
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsMem326
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmodLe
public import Proofs.CoreArithmetic.CoreArithmeticNs962WittSubspaceEq
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEq

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime]

def IsAbsPropPred (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem zmod_eq_of_bij_lem_20 {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (zmodZmodDef p j x, IsAbsPropPred p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (IsAbsPropPred p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [zmodZmodDef, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : CoreArithmeticNs3798 p m}

abbrev IsCoreArithmeticIffPred60 (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : CombinatoricsGraphNs16 := val_iff_lem_8 (p ^ (m + 1)) (ι l)

def IsAbsNePred (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset CombinatoricsGraphNs16 := (IsZmodLePred12 (p ^ (m + 1)) ι d).erase (IsCoreArithmeticIffPred60 p m ι l)

omit [Fact p.Prime] in
theorem prime_disjoint_ne_lem : Disjoint {IsCoreArithmeticIffPred60 p m ι l} (IsAbsNePred p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem prime_lt_lem_30 {k : ℕ} (hk : k < d) (ne : k ≠ l) : IsCoreArithmeticIffPred60 p m ι k ∈ IsAbsNePred p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (CoreArithmeticNs962.core_arithmetic_iff_lem_1022.1 e)), CoreArithmeticNs962.core_arithmetic_iff_lem_872.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem prime_mem_lem_16 (hl : l < d) : IsAbsNePred p m ι l d ∪ {IsCoreArithmeticIffPred60 p m ι l} = IsZmodLePred12 (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (CoreArithmeticNs962.core_arithmetic_iff_lem_872.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem prime_eq_zero_lem_4 {I : Finset CombinatoricsGraphNs16} (h : IsCoreArithmeticIffPred60 p m ι l ∈ I) : DependsOn (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (I : Set CombinatoricsGraphNs16) := by
  rw [polynomial_rings_iff_lem_218, convexMeasureDef_40, matrix_linear_eq_lem_716]
  exact CoreArithmeticNs962.core_arithmetic_exists_lem_612 h

omit [Fact p.Prime] in
theorem submodule_eq_zero_lem_18 {a : IsSubmoduleIffPred42 p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem matrix_linear_prop_lem_1262 (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (zmodDef_204 ι N) (IsAbsNePred p m ι l d : Set CombinatoricsGraphNs16) := fun ω ω' e => funext fun a => by
  simp only [zmodDef_204, polynomial_rings_iff_lem_218, sum_eq_lem_32]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (CoreArithmeticNs962.core_arithmetic_exists_lem_612 (prime_lt_lem_30 ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (submodule_eq_zero_lem_18 (h' a.2))

theorem prime_eq_lem_96 : (WittSubspaceNs122.core_arithmetic_le_lem_6 {IsCoreArithmeticIffPred60 p m ι l}).Is (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  rw [polynomial_rings_iff_lem_218, convexMeasureDef_40, matrix_linear_eq_lem_716]
  exact convex_measure_lt_lem_230 (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem matrix_linear_eq_lem_12532 : IsPrimeIffPred22 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) := zmod_iff_lem_54 1 l

theorem matrix_linear_eq_lem_8334 : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532

variable {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : ConvexMeasureSitesNs2 p γ lam)
namespace WittSubspaceNs1120
include ok

theorem artin_galois_exists_of_card_lem {n j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ∃ y, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 E y ∧
    S.G γ n j E ⊞₂ y = lam • IsMvpolyPolyIdealEqZeroPred12 W E ∧
    ∀ j' ≤ j, lam * tensorLiouvilleDef_126 (S.G γ n j' E) (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ tensorLiouvilleDef_126 (S.G γ n j' E) (S.G γ n j E) + tensorLiouvilleDef_126 (S.G γ n j' E) y := by
  have bij := zmod_eq_of_bij_lem_20 (p := p) hj
  have two : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p j ∘ E) (IsAbsPropPred p n j ∘ E)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (.ofBijective _ bij)
  obtain ⟨u₁, tensorLiouvilleDef_56, ind⟩ := convex_measure_iff_lem_102.1 two
  have co := S.convex_measure_le_lem_4352 ok.pf lam j
  have h_step_hyp_52440 : ConvexMeasureConeNs14 (lam • IsMvpolyPolyIdealEqZeroPred12 W (IsAbsPropPred p n j ∘ E)) := (convex_measure_eq_lem_3042 tensorLiouvilleDef_56.1).smul lam
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (IsAbsPropPred p n j ∘ E) (lam • IsMvpolyPolyIdealEqZeroPred12 W (IsAbsPropPred p n j ∘ E)) := (closed_abs_eq_lem_2 _).1.smul lam _ (convex_measure_eq_lem_6708 tensorLiouvilleDef_56.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (zmodZmodDef p j ∘ E) := fun j' h => by rw [← S.convex_measure_eq_zero_lem_166 h hj]
  have convex_measure_eq_lem_1910 := fun j' (h : j' ≤ j) => S.convex_measure_le_lem_3974 ok.pf h
  refine ⟨S.co γ lam j (zmodZmodDef p j ∘ E) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 W (IsAbsPropPred p n j ∘ E),
    (convex_measure_eq_lem_350 ind (co.coreArithmeticDef_824 _ u₁) (co.eqv.polynomial_rings_exists_lem u₁) IsArtinGaloisExistsPred252).2 h_step_hyp_52440,
    (closed_abs_eq_lem_2 E).1.box _ ((co.eqv.polynomial_rings_exists_lem u₁).mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 E _)) _ (IsArtinGaloisExistsPred252.mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (S.co _ _ _ _),
      ← (convex_measure_eq_lem_3186 ind.symm h_step_hyp_52440 IsArtinGaloisExistsPred252 (co.eqv.polynomial_rings_exists_lem u₁) ((convex_measure_eq_lem_1910 j le_rfl).eqv.polynomial_rings_exists_lem u₁)).2, convex_measure_eq_lem_5090 (S.co _ _ _ _),
      S.convex_measure_eq_lem_1078 ok.pf ok.le u₁, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_5090, ← (convex_measure_eq_zero_lem_1022 ind).1]
    exact congrArg _ (convex_measure_eq_lem_5488 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 E fun x => (zmodZmodDef p j x, IsAbsPropPred p n j x))
      fun _ _ e => bij.1 e)
  · have lower := convex_measure_le_lem_3684 (S.G γ n j' E) (S.co γ lam j (zmodZmodDef p j ∘ E)) (lam • IsMvpolyPolyIdealEqZeroPred12 W (IsAbsPropPred p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W E), S.convex_measure_eq_lem_2468 ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.convex_measure_eq_lem_5576 ok.pf ok.le h u₁, convex_measure_eq_zero_lem_192 ind ((convex_measure_eq_lem_1910 j' h).coreArithmeticDef_824 _ u₁) ((convex_measure_eq_lem_1910 j' h).eqv.polynomial_rings_exists_lem u₁) IsArtinGaloisExistsPred252] at lower
    linarith

theorem matrix_linear_exists_lem_466 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    FilteredRingGrading.ConvexMeasureShiftNs (S.G γ (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) o ∧ ConvexMeasureConeNs14 o ∧ ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι l} o ∧
      ∀ j' ≤ j, FilteredRingGrading.WittSubspacePointsNs4 (S.G γ (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) o (S.G γ (m + 1) j' (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.artin_galois_exists_of_card_lem ok hj (matrix_linear_eq_lem_8334 (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.convex_measure_le_lem_3974 ok.pf (h.trans hj)).eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 (ι := ι) (l := l))).on prime_eq_lem_96.ge
  obtain ⟨matrix_linear_eq_lem_3368, hN', val_fld_6358, polynomial_rings_prop_lem_2038⟩ := convex_measure_le_lem_1380 ⟨hN, fix.on prime_eq_lem_96.ge⟩ (on j le_rfl) (by rw [sum, prime_eq_lem_96.top])
  refine ⟨_, matrix_linear_eq_lem_3368, hN', by simpa [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.core_arithmetic_le_lem_6] using val_fld_6358, fun j' h => polynomial_rings_prop_lem_2038 _ (on j' h) ?_⟩
  rw [prime_eq_lem_96.top]
  exact prod j' h

theorem matrix_linear_eq_lem_12442 (hl : l < d) :
    (core_arithmetic_prop_lem_1546 (Finset.range d) fun k => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m))) =
      S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) ⊞₂
        core_arithmetic_prop_lem_1546 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m)) := by
  have co := S.convex_measure_le_lem_4352 ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_mem_lem_294 (convex_measure_iff_lem_316.1 (matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m))) fun k => ⟨co.coreArithmeticDef_824 _ matrix_linear_eq_lem_8334, co.eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact convex_measure_eq_lem_5106 flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem matrix_linear_prop_lem_2352 (hl : l < d) (log_eventually_lem_8 : ∀ k, d ≤ k → convexMeasureDef_40 k ∈ N) (mem : convexMeasureDef_40 l ∈ N) :
    ConvexMeasureConeNs26 (IsAbsNePred p m ι l d) (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := IsAbsNePred p m ι l d
  set E := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)
  have h_step_hyp_50974 : N₀.FG := matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) (inf_le_left.trans inf_le_right)
  have line : mvpolyPolyDef_42 (convexMeasureDef_40 l) (m + 1) ≤ N ⊓ low p m d := by
    rw [matrix_linear_eq_lem_1652, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (mvpolyPolyDef_42 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) (m + 1)) (hyp 1 l) := matrix_linear_eq_lem_1652 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) ▸ matrix_linear_eq_lem_7954 1 l
  have split : S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N₀ := by
    rw [← S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 le_rfl, S.core_arithmetic_eq_lem_21074 ok.pf (submodule_eq_lem_286 _ _) h_step_hyp_50974,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.matrix_linear_eq_zero_lem_1636 ok.pf, convex_measure_eq_lem_2852, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.convex_measure_le_lem_4352 ok.pf lam (m + 1)
  have top := S.convex_measure_le_lem_3974 ok.pf (le_refl (m + 1))
  have sum := S.convex_measure_eq_lem_1078 ok.pf ok.le (matrix_linear_eq_lem_8334 (ι := ι) (l := l) (m := m))
  have h_step_hyp_11494 : ConvexMeasureConeNs2 (IsPrimeLePred116 J) (S.IsMatrixLinearExistsPred640 γ ι N₀) := (S.matrix_linear_eq_lem_4984 ok.pf h_step_hyp_50974).2.1.mono
    (CoreArithmeticConeNs.core_arithmetic_eq_lem_3122 (matrix_linear_prop_lem_1262 (inf_le_left.trans inf_le_right) inf_le_right))
  set C := core_arithmetic_prop_lem_1546 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m))
  have complex_analytic_mem_lem_166 : ConvexMeasureConeNs2 (IsPrimeLePred116 J) C := (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun k hk => (co.eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334).mono
    (CoreArithmeticConeNs.core_arithmetic_eq_lem_3122 (prime_eq_zero_lem_4
      (prime_lt_lem_30 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have h_step_hyp_49036 : DependsOn E ({IsCoreArithmeticIffPred60 p m ι l} : Finset CombinatoricsGraphNs16) := prime_eq_zero_lem_4 (Finset.mem_singleton_self _)
  have ind : Indep E (IsPrimeLePred116 J) := convex_measure_prop_of_disjoint_lem_2 h_step_hyp_49036 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J) prime_disjoint_ne_lem
  have o := ((disjoint_eq_lem_36 (W := W) (IsZmodLePred12 (p ^ (m + 1)) ι d)).smul lam).symm
  have abs_exists_lem_12 : ∀ {y : W.M.F}, ConvexMeasureConeNs2 E y → ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) y := fun h =>
    (h.convex_measure_prop_lem_1182 h_step_hyp_49036).mono (prime_mem_lem_16 hl ▸ Finset.subset_union_right)
  have h_step_hyp_11276 : ∀ {y : W.M.F}, ConvexMeasureConeNs2 (IsPrimeLePred116 J) y → ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) y := fun h =>
    (h.convex_measure_prop_lem_1182 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J)).mono (Finset.erase_subset _ _)
  have abs_le_lem_984 := fun {y : W.M.F} (h : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) y) =>
    ((disjoint_eq_lem_36 _).convex_measure_eq_lem_2440 h.polynomial_rings_prop_lem_2038 lam).symm
  have cone := (closed_disjoint_abs_exists_lem (X := W.M.F) (IsZmodLePred12 (p ^ (m + 1)) ι d)).1
  have linear_recurrence_eq_of_matrix_lem_4 := (closed_abs_eq_lem_2 _).1.box _ h_step_hyp_11494 _ complex_analytic_mem_lem_166
  have artin_galois_mem_lem_222 : ConvexMeasureConeNs2 E (lam • IsMvpolyPolyIdealEqZeroPred12 W E) := (closed_abs_eq_lem_2 _).1.smul lam _ (convex_measure_eq_lem_6708 ⟨_, h_step_hyp_49036⟩)
  have drop : convexMeasureDef_424 W J = IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ convexMeasureDef_424 W (IsZmodLePred12 (p ^ (m + 1)) ι d) := by
    rw [convex_measure_eq_of_disjoint_lem_68 prime_disjoint_ne_lem.symm, prime_mem_lem_16 hl, ← prime_eq_lem_96.top]
    rfl
  rw [S.matrix_linear_eq_lem_10188 ok log_eventually_lem_8, split, matrixLinearDef_632, S.matrix_linear_eq_lem_12442 ok hl,
    ← o.convex_measure_eq_lem_1594 (abs_le_lem_984 (cone.box _ (abs_exists_lem_12 (top.eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334)) _ (h_step_hyp_11276 h_step_hyp_11494)))
      (abs_le_lem_984 (cone.box _ (abs_exists_lem_12 (co.eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334)) _ (h_step_hyp_11276 complex_analytic_mem_lem_166))),
    (convex_measure_eq_lem_7626 ind (top.coreArithmeticDef_824 _ matrix_linear_eq_lem_8334) (co.coreArithmeticDef_824 _ matrix_linear_eq_lem_8334) (sum ▸ (convex_measure_eq_lem_3042 ⟨_, h_step_hyp_49036⟩).smul lam)
      (top.eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334) (co.eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334) h_step_hyp_11494 complex_analytic_mem_lem_166).2.2, sum, convex_measure_eq_lem_5090 (lam • IsMvpolyPolyIdealEqZeroPred12 W E),
    o.convex_measure_eq_lem_1594 (abs_le_lem_984 (h_step_hyp_11276 linear_recurrence_eq_of_matrix_lem_4)) (abs_le_lem_984 (abs_exists_lem_12 artin_galois_mem_lem_222)), ← convex_measure_eq_lem_5054, ← drop]
  exact (closed_disjoint_abs_exists_lem J).1.box _ (linear_recurrence_eq_of_matrix_lem_4.convex_measure_prop_lem_1182 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J)) _
    ((closed_disjoint_abs_exists_lem J).1.smul lam _ (CoreArithmeticConeNs.matrix_linear_eq_lem_10510 J))

theorem abs_exists_lem_318 (h : MatrixLinearNs2552 1 l N) : ∃ d, ConvexMeasureConeNs26 (IsAbsNePred p m ι l d) (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 fg
    exact ⟨d, S.matrix_linear_eq_lem_7706 fg ▸ (S.matrix_linear_eq_lem_4984 ok.pf fg).2.1.convex_measure_prop_lem_1182 (matrix_linear_prop_lem_1262 hd le)⟩
  · obtain ⟨d, log_eventually_lem_8, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.matrix_linear_prop_lem_2352 ok hl log_eventually_lem_8 mem⟩

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
