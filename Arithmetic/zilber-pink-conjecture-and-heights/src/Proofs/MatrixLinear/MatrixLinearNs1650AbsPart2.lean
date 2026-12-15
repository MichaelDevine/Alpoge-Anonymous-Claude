module
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmodLePart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962CombinatoricsGraphIff
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime]

def IsAbsPropPred (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem zmod_eq_of_bij_lem_20 {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (zmodZmodDef p j x, IsAbsPropPred p n j x) := by
  have lt : ∀ x : ZMod (p ^ n), x.val / p ^ j < p ^ (n - j) := fun x =>
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact x.val_lt)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ ?_, ?_⟩
  · have e₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.fst e)
    have e₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.snd e)
    rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at e₂
    rw [← Nat.div_add_mod x.val (p ^ j), ← Nat.div_add_mod y.val (p ^ j), e₁, e₂]
  · simp [← pow_add, Nat.add_sub_of_le h]
variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : CoreArithmeticNs3798 p m}

abbrev IsCoreArithmeticIffPred60 (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : CombinatoricsGraphNs16 := val_iff_lem_8 (p ^ (m + 1)) (ι l)

def IsAbsNePred (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset CombinatoricsGraphNs16 :=
  (IsZmodLePred12 (p ^ (m + 1)) ι d).erase (IsCoreArithmeticIffPred60 p m ι l)

omit [Fact p.Prime] in
theorem prime_disjoint_ne_lem : Disjoint {IsCoreArithmeticIffPred60 p m ι l} (IsAbsNePred p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
theorem prime_lt_lem_30 {k : ℕ} (hk : k < d) (ne : k ≠ l) : IsCoreArithmeticIffPred60 p m ι k ∈ IsAbsNePred p m ι l d :=
  Finset.mem_erase.2
    ⟨fun e => ne (ι.injective (CoreArithmeticNs962.core_arithmetic_iff_lem_1022.1 e)), CoreArithmeticNs962.core_arithmetic_iff_lem_872.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
theorem prime_mem_lem_16 (hl : l < d) : IsAbsNePred p m ι l d ∪ {IsCoreArithmeticIffPred60 p m ι l} = IsZmodLePred12 (p ^ (m + 1)) ι d := by
  rw [IsAbsNePred, Finset.union_comm, ← Finset.insert_eq,
    Finset.insert_erase (CoreArithmeticNs962.core_arithmetic_iff_lem_872.2 ⟨l, hl, rfl⟩)]
omit [Fact p.Prime] in
theorem prime_eq_zero_lem_4 {I : Finset CombinatoricsGraphNs16} (h : IsCoreArithmeticIffPred60 p m ι l ∈ I) :
    DependsOn (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (I : Set CombinatoricsGraphNs16) := by
  simp only [polynomial_rings_iff_lem_218, convexMeasureDef_40, matrix_linear_eq_lem_716]
  exact CoreArithmeticNs962.core_arithmetic_exists_lem_612 h
omit [Fact p.Prime] in
private theorem submodule_supp_eq_lem_4 : hyp (1 : MatrixLinearNs806 p m) l = Finsupp.supported _ _ {l}ᶜ :=
  (Finsupp.supported_eq_span_single _ _).symm
omit [Fact p.Prime] in
theorem submodule_eq_zero_lem_18 {a : IsSubmoduleIffPred42 p m} (h : a ∈ hyp 1 l) : a l = 0 :=
  (Finsupp.mem_supported' _ _).1 (submodule_supp_eq_lem_4 ▸ h) l (by simp)
omit [Fact p.Prime] in
theorem matrix_linear_prop_lem_1262 (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (zmodDef_204 ι N) (IsAbsNePred p m ι l d : Set CombinatoricsGraphNs16) :=
  fun ω ω' e => funext fun a => MatrixLinearNs2036.matrix_linear_prop_of_supp_zmod_lem ι subset_rfl fun n hn => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact e _ (prime_lt_lem_30 ((Finsupp.mem_supported _ _).1 (h a.2) hk)
      fun e' => Finsupp.mem_support_iff.1 hk (e' ▸ submodule_eq_zero_lem_18 (h' a.2)))
theorem prime_eq_lem_96 : (WittSubspaceNs122.core_arithmetic_le_lem_6 {IsCoreArithmeticIffPred60 p m ι l}).Is (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  simp only [polynomial_rings_iff_lem_218, convexMeasureDef_40, matrix_linear_eq_lem_716]
  exact convex_measure_lt_lem_230 (MatrixLinearNs580.prime_zmod_le_lem_6 (p := p) (j := m)) _
theorem matrix_linear_eq_lem_12532 : IsPrimeIffPred22 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) :=
  zmod_iff_lem_54 1 l
theorem matrix_linear_eq_lem_8334 : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) :=
  matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532
variable {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  (ok : ConvexMeasureSitesNs2 p γ lam)
namespace WittSubspaceNs1120
include ok

theorem artin_galois_exists_of_card_lem {n j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ∃ y, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 E y ∧
    S.G γ n j E ⊞₂ y = lam • IsMvpolyPolyIdealEqZeroPred12 W E ∧
    ∀ j' ≤ j, lam * tensorLiouvilleDef_126 (S.G γ n j' E) (IsMvpolyPolyIdealEqZeroPred12 W E) ≤
      tensorLiouvilleDef_126 (S.G γ n j' E) (S.G γ n j E) + tensorLiouvilleDef_126 (S.G γ n j' E) y := by
  have hγ := ok.pf
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1
    (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p j ∘ E) fun ω => IsAbsPropPred p n j (E ω)) from
      hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ (zmod_eq_of_bij_lem_20 hj))))
  have up : ∀ i ≤ j, S.G γ n i E = S.G γ j i (zmodZmodDef p j ∘ E) := fun i hi =>
    (congrFun (S.convex_measure_eq_zero_lem_166 hi hj) E).symm
  have fU := (closed_abs_eq_lem_2 (fun ω => IsAbsPropPred p n j (E ω))).1.smul lam _ (convex_measure_eq_lem_6708 (W := W) h₂.1)
  have fN := (convex_measure_eq_lem_3042 (W := W) h₂.1).smul lam
  have cN := (S.convex_measure_le_lem_4352 hγ lam j).coreArithmeticDef_824 _ h₁
  have IsSumEqPred54 := (S.convex_measure_le_lem_4352 hγ lam j).eqv.polynomial_rings_exists_lem h₁
  refine ⟨_ ⊞₂ S.co γ lam j (zmodZmodDef p j ∘ E), (convex_measure_eq_lem_350 ind.symm fN fU IsSumEqPred54).2 cN,
    (closed_abs_eq_lem_2 E).1.box _ (ConvexMeasureConeNs2.mono fU fun _ _ e => congrArg (IsAbsPropPred p n j) e) _
      (IsSumEqPred54.mono fun _ _ e => congrArg (zmodZmodDef p j) e), ?_,
    fun j' hj' => ?_⟩
  · rw [up j le_rfl, convex_measure_eq_lem_5090,
      ← (convex_measure_eq_lem_3186 ind.symm fN fU IsSumEqPred54 ((S.convex_measure_le_lem_3974 hγ le_rfl).eqv.polynomial_rings_exists_lem h₁)).2,
      convex_measure_eq_lem_5090 (S.co _ _ _ _), S.convex_measure_eq_lem_1078 hγ ok.le h₁, convex_measure_eq_lem_5090, ← convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 ind).1]
    exact congrArg _ (convex_measure_eq_lem_5488 (fun _ _ e => by simp only [mvpoly_poly_eq_lem_28, Function.comp, e])
      fun _ _ e => (zmod_eq_of_bij_lem_20 hj).1 e)
  · have d := convex_measure_eq_zero_lem_192 ind ((S.convex_measure_le_lem_3974 hγ hj').coreArithmeticDef_824 _ h₁) ((S.convex_measure_le_lem_3974 hγ hj').eqv.polynomial_rings_exists_lem h₁) fU
    have c := S.convex_measure_eq_lem_5576 hγ ok.le hj' h₁
    rw [← up j' hj'] at d c
    have b := convex_measure_le_lem_3684 (S.G γ n j' E) (lam • IsMvpolyPolyIdealEqZeroPred12 W fun ω => IsAbsPropPred p n j (E ω))
      (S.co γ lam j (zmodZmodDef p j ∘ E))
    rw [convex_measure_eq_lem_500, S.convex_measure_eq_lem_2468 hγ (hj'.trans hj) hE, S.gram γ γ n j' j E hγ hγ (hj'.trans hj) hj hE,
      min_eq_left hj']
    linarith
theorem matrix_linear_exists_lem_466 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    FilteredRingGrading.ConvexMeasureShiftNs (S.G γ (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) o ∧ ConvexMeasureConeNs14 o ∧ ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι l} o ∧
      ∀ j' ≤ j, FilteredRingGrading.WittSubspacePointsNs4 (S.G γ (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) o
        (S.G γ (m + 1) j' (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) := by
  have hB := prime_eq_lem_96 (p := p) (m := m) (ι := ι) (l := l)
  have hE : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := matrix_linear_eq_lem_8334
  obtain ⟨y, coreArithmeticDef_1844, norm_le_lem_508, sum, IsMvpolyPolyCardExistsPred10⟩ := S.artin_galois_exists_of_card_lem ok hj hE
  have on : ∀ {x : W.M.F}, ConvexMeasureConeNs2 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) x → (WittSubspaceNs122.core_arithmetic_le_lem_6 {IsCoreArithmeticIffPred60 p m ι l}).ArtinGaloisNs2186 x :=
    fun h => h.on hB.ge
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, val_fld_6358, polynomial_rings_prop_lem_2038⟩ := convex_measure_le_lem_1380 ⟨coreArithmeticDef_1844, on norm_le_lem_508⟩ (on ((S.convex_measure_le_lem_3974 ok.pf hj).eqv.polynomial_rings_exists_lem hE))
    (by rw [hB.top]; exact sum)
  exact ⟨_, matrix_linear_eq_lem_3368, coreArithmeticDef_824, MatrixLinearNs2036.matrix_linear_iff_lem_1192.1 val_fld_6358, fun j' hj' =>
    polynomial_rings_prop_lem_2038 _ (on ((S.convex_measure_le_lem_3974 ok.pf (hj'.trans hj)).eqv.polynomial_rings_exists_lem hE)) (by rw [hB.top]; exact IsMvpolyPolyCardExistsPred10 j' hj')⟩
theorem matrix_linear_eq_lem_12442 (hl : l < d) :
    (core_arithmetic_prop_lem_1546 (Finset.range d) fun k => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m))) =
      S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) ⊞₂
        core_arithmetic_prop_lem_1546 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m)) := by
  have ind : CombinatoricsGraphNs454 fun k : Finset.range d => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m) := by
    simpa [polynomial_rings_iff_lem_218, convexMeasureDef_40, matrix_linear_eq_lem_716] using (convex_measure_iff_lem_316.1
      (convex_measure_eq_lem_5760 (MatrixLinearNs580.prime_zmod_le_lem_6 (p := p) (j := m))
        ((Function.Embedding.subtype (· ∈ Finset.range d)).trans ι))).2
  exact (MatrixLinearNs2036.convex_measure_eq_lem_4064 (Z := fun k => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m)) ind fun k _ =>
    ⟨(S.convex_measure_le_lem_4352 ok.pf lam _).coreArithmeticDef_824 _ matrix_linear_eq_lem_8334, (S.convex_measure_le_lem_4352 ok.pf lam _).eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334⟩).erase
      (Finset.mem_range.2 hl)
theorem matrix_linear_prop_lem_2352 (hl : l < d) (log_eventually_lem_8 : ∀ k, d ≤ k → convexMeasureDef_40 k ∈ N) (mem : convexMeasureDef_40 l ∈ N) :
    ConvexMeasureConeNs26 (IsAbsNePred p m ι l d) (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  have hd : IsCoreArithmeticIffPred60 p m ι l ∈ IsZmodLePred12 (p ^ (m + 1)) ι d := CoreArithmeticNs962.core_arithmetic_iff_lem_872.2 ⟨l, hl, rfl⟩
  have hE : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := matrix_linear_eq_lem_8334
  have IsConvexMeasureEqPred148 := prime_eq_zero_lem_4 hd
  have co := S.convex_measure_le_lem_4352 ok.pf lam (m + 1)
  have complexAnalyticDef_134 := S.convex_measure_eq_lem_1078 ok.pf ok.le hE
  have hA : mvpolyPolyDef_42 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) (m + 1) = Finsupp.supported _ _ {l} := by
    rw [mvpolyPolyDef_42, Nat.sub_self, pow_zero, one_smul, Finsupp.supported_eq_span_single, Set.image_singleton]
  have hle : mvpolyPolyDef_42 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) (m + 1) ≤ N ⊓ low p m d :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.2
      ⟨N.smul_mem _ mem, (low p m d).smul_mem _ (Finsupp.single_mem_supported _ _ hl)⟩)
  have sup : mvpolyPolyDef_42 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) (m + 1) ⊔ hyp 1 l ⊓ (N ⊓ low p m d) = N ⊓ low p m d := by
    rw [← sup_inf_assoc_of_le _ hle, hA, submodule_supp_eq_lem_4, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ, top_inf_eq]
  have inf : mvpolyPolyDef_42 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) (m + 1) ⊓ (hyp 1 l ⊓ (N ⊓ low p m d)) = ⊥ := by
    rw [hA, submodule_supp_eq_lem_4, ← inf_assoc, ← Finsupp.supported_inter, Set.inter_compl_self,
      Finsupp.supported_empty, bot_inf_eq]
  have le' : hyp 1 l ⊓ (N ⊓ low p m d) ≤ low p m d := inf_le_right.trans inf_le_right
  have fg := matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) le'
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := (S.matrix_linear_eq_lem_4984 (ι := ι) ok.pf fg).2.1.mono
    (MatrixLinearNs2036.combinatorics_graph_eq_lem_6060 (matrix_linear_prop_lem_1262 le' inf_le_left))
  have schemesCurvesDef_832 : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsAbsNePred p m ι l d)) (core_arithmetic_prop_lem_1546 ((Finset.range d).erase l) _) :=
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun k hk => (co.eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334).mono (MatrixLinearNs2036.combinatorics_graph_eq_lem_6060
      (prime_eq_zero_lem_4 (prime_lt_lem_30 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk))))
  have mvpolyPolyAbsDef_50 := (S.convex_measure_le_lem_3974 ok.pf le_rfl).eqv.polynomial_rings_exists_lem hE
  have mvpoly_poly_submodule_exists_lem_8 := co.eqv.polynomial_rings_exists_lem hE
  have matrix_linear_eq_lem_3368 := convex_measure_eq_zero_lem_706 ((convex_measure_eq_lem_5090 _ _).trans (disjoint_eq_lem_36 (W := W) (IsZmodLePred12 (p ^ (m + 1)) ι d))) lam
  have par := fun {x : W.M.F} (h : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) x) =>
    (CoreArithmeticConeNs.convex_measure_eq_zero_lem_354 h).symm.abs_eq_lem_10 lam
  have lc := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.convex_measure_prop_lem_1182 (MatrixLinearNs2036.convex_measure_eq_lem_6710 _)
  have h_le_hyp_10052 := schemesCurvesDef_832.convex_measure_prop_lem_1182 (MatrixLinearNs2036.convex_measure_eq_lem_6710 _)
  have pc := par (lc.mono (Finset.erase_subset _ _))
  have pB := par (h_le_hyp_10052.mono (Finset.erase_subset _ _))
  have hF : IsMvpolyPolyIdealEqZeroPred12 W (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 {IsCoreArithmeticIffPred60 p m ι l}) := prime_eq_lem_96.top.symm
  rw [S.matrix_linear_eq_lem_10188 ok log_eventually_lem_8, ← sup, ← convex_measure_eq_lem_2852 (S.IsMatrixLinearExistsPred640 γ ι (_ ⊔ _)), ← S.matrix_linear_eq_zero_lem_1636 (ι := ι) (m := m) ok.pf,
    ← inf,
    ← S.core_arithmetic_eq_lem_21074 (ι := ι) (N := mvpolyPolyDef_42 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) (m + 1)) ok.pf (Submodule.fg_span_singleton _) fg,
    S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 le_rfl, matrixLinearDef_632, S.matrix_linear_eq_lem_12442 ok hl,
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 ((par (mvpolyPolyAbsDef_50.convex_measure_prop_lem_1182 IsConvexMeasureEqPred148)).box matrix_linear_eq_lem_3368 pc)
      ((par (mvpoly_poly_submodule_exists_lem_8.convex_measure_prop_lem_1182 IsConvexMeasureEqPred148)).box matrix_linear_eq_lem_3368 pB),
    (convex_measure_eq_lem_7626 (convex_measure_prop_of_disjoint_lem_2 (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
      (MatrixLinearNs2036.convex_measure_eq_lem_6710 _) prime_disjoint_ne_lem) ((S.convex_measure_le_lem_3974 ok.pf le_rfl).coreArithmeticDef_824 _ hE)
      (co.coreArithmeticDef_824 _ hE) (by rw [complexAnalyticDef_134]; exact (convex_measure_eq_lem_3042 hE.1).smul lam)
      mvpolyPolyAbsDef_50 mvpoly_poly_submodule_exists_lem_8 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 schemesCurvesDef_832).2.2, complexAnalyticDef_134, convex_measure_eq_lem_5090 (lam • _),
    ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (pc.box matrix_linear_eq_lem_3368 pB) ((par ((convex_measure_eq_lem_6708 (W := W) hE.1).convex_measure_prop_lem_1182 IsConvexMeasureEqPred148)).smul lam),
    hF, ← convex_measure_eq_lem_5054, ← prime_mem_lem_16 hl, ← convex_measure_eq_of_disjoint_lem_68 prime_disjoint_ne_lem.symm]
  exact (closed_disjoint_abs_exists_lem _).1.box _ ((closed_disjoint_abs_exists_lem _).1.box _ lc _ h_le_hyp_10052) _
    ((closed_disjoint_abs_exists_lem _).1.smul _ _ (CoreArithmeticConeNs.matrix_linear_eq_lem_10510 _))
theorem abs_exists_lem_318 (h : MatrixLinearNs2552 1 l N) : ∃ d, ConvexMeasureConeNs26 (IsAbsNePred p m ι l d) (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  rcases h with ⟨fg, hy⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 fg
    refine ⟨d, ?_⟩
    rw [S.matrix_linear_eq_lem_7706 fg]
    exact (S.matrix_linear_eq_lem_4984 ok.pf fg).2.1.convex_measure_prop_lem_1182 (matrix_linear_prop_lem_1262 hd hy)
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    exact ⟨max d (l + 1), S.matrix_linear_prop_lem_2352 ok (lt_max_of_lt_right l.lt_succ_self)
      (fun k hk => hd k (le_of_max_le_left hk)) mem⟩
end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
