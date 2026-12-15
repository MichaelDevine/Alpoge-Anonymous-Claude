module
public import Proofs.CombinatoricsGraph.ArtinGaloisNs748CombinatoricsGraph552
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs666CombinatoricsGraphIff
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTaggedCoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370
open ArtinDedekindLSeries.ArtinGaloisNs748.CombinatoricsGraphNs666

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K)

def CoreArithmeticCopyNs (I : Finset CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : W.M.Sub κ) : Prop :=
  CoreArithmeticNs170.ConvexMeasureNs104 {U | ∃ (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ), x.ConvexMeasureNs1992 I ∧ U = (W.F x).step a} κ S

def CombinatoricsGraphStruct10 : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε

theorem combinatorics_graph_prop_lem_1278 {I J : Finset CombinatoricsGraphNs16} (hIJ : I ⊆ J) {κ : Type} [Fintype κ] {S : W.M.Sub κ}
    (hS : CoreArithmeticCopyNs W I S) : CoreArithmeticCopyNs W J S := by
  unfold CoreArithmeticCopyNs at hS ⊢
  refine matrix_linear_eq_lem_4282 ?_ hS
  rintro _ ⟨x, a, hx, hU⟩
  exact ⟨x, a, hx.convex_measure_eq_lem_60 hIJ, hU⟩

theorem core_arithmetic_exists_lem_954 {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.ConvexMeasureNs104 S) : ∃ I, CoreArithmeticCopyNs W I S := by
  unfold ConvexMeasureNs210.ConvexMeasureNs104 at hS
  induction hS with
  | gen hU =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := hU
    exact ⟨I, CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x, a, hx, rfl⟩⟩
  | bot ι => exact ⟨∅, CoreArithmeticNs170.ConvexMeasureNs104.bot ι⟩
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    obtain ⟨I, hA⟩ := h_step_hyp_39254
    obtain ⟨J, hB⟩ := h_step_hyp_59888
    exact ⟨I ∪ J, CoreArithmeticNs170.ConvexMeasureNs104.inf (combinatorics_graph_prop_lem_1278 W Finset.subset_union_left hA)
      (combinatorics_graph_prop_lem_1278 W Finset.subset_union_right hB)⟩
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    obtain ⟨I, hA⟩ := h_step_hyp_39254
    obtain ⟨J, hB⟩ := h_step_hyp_59888
    exact ⟨I ∪ J, CoreArithmeticNs170.ConvexMeasureNs104.sup (combinatorics_graph_prop_lem_1278 W Finset.subset_union_left hA)
      (combinatorics_graph_prop_lem_1278 W Finset.subset_union_right hB)⟩
  | map t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, CoreArithmeticNs170.ConvexMeasureNs104.map t hA⟩
  | comap t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, CoreArithmeticNs170.ConvexMeasureNs104.comap t hA⟩

theorem combinatorics_graph_prop_lem_1544 {I : Finset CombinatoricsGraphNs16} {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : Renaming g.1 I) {κ : Type} [Fintype κ]
    {S : W.M.Sub κ} (hS : CoreArithmeticCopyNs W I S) : CoreArithmeticCopyNs W I ((W.act.hom g).app κ S) := by
  unfold CoreArithmeticCopyNs at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [W.core_arithmetic_eq_lem_21950 g x a ⟨I, hx⟩]
    exact CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x.move g.1, a, hx.move (Renaming.convex_measure_eq_lem_6970 hg).1 (Renaming.convex_measure_eq_lem_6970 hg).2, rfl⟩
  | bot ι => rw [BotHomClass.map_bot]; exact CoreArithmeticNs170.ConvexMeasureNs104.bot ι
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [InfHomClass.map_inf]; exact CoreArithmeticNs170.ConvexMeasureNs104.inf h_step_hyp_39254 h_step_hyp_59888
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [SupHomClass.map_sup]; exact CoreArithmeticNs170.ConvexMeasureNs104.sup h_step_hyp_39254 h_step_hyp_59888
  | map t _ ih => rw [(W.act.hom g).core_arithmetic_eq_lem_4674]; exact CoreArithmeticNs170.ConvexMeasureNs104.map t ih
  | comap t _ ih => rw [(W.act.hom g).matrix_fld_26]; exact CoreArithmeticNs170.ConvexMeasureNs104.comap t ih

abbrev CombinatoricsGraphStruct8 : Type := {p : ConvexMeasureNs406 CombinatoricsGraphNs16 × ℝ // p.1.CombinatoricsGraphNs34}

def abelian_heights_eq_lem_2828 (o : Option CombinatoricsGraphStruct8) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F p.1.1).step p.1.2

def IsCombinatoricsGraphExistsPred38 (o : Option CombinatoricsGraphStruct8) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F (p.1.1.IsSumEqPred 0)).step p.1.2

theorem combinatorics_graph_eq_lem_1050 {ι : Type} [Finite ι] (a : ι → Option CombinatoricsGraphStruct8) :
    ∃ s : SchemesCurvesNs400 CombinatoricsGraphNs16, ∀ i, IsCombinatoricsGraphExistsPred38 W (a i) = (W.act.hom s).app Unit (abelian_heights_eq_lem_2828 W (a i)) := by
  obtain ⟨I, hI⟩ := ConvexMeasureNs406.CoreArithmeticStruct82 (fun i => (a i).elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 fun p => p.1.1) (fun i => by
    show ((a i).elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 fun p => p.1.1).CombinatoricsGraphNs34
    cases a i with
    | none => exact ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩
    | some p => exact p.2)
  obtain ⟨σ, s, -, hs, hσ, -⟩ := combinatorics_graph_exists_lem_220 I
  refine ⟨s, fun i => ?_⟩
  have hx : ((a i).elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 fun p => p.1.1).ConvexMeasureNs1992 I := hI i
  revert hx
  cases a i with
  | none =>
    intro _
    show (⊤ : W.M.Sub Unit) = (W.act.hom s).app Unit ⊤
    exact (TopHomClass.map_top _).symm
  | some p =>
    intro hx
    change p.1.1.ConvexMeasureNs1992 I at hx
    show (W.F (p.1.1.IsSumEqPred 0)).step p.1.2 = (W.act.hom s).app Unit ((W.F p.1.1).step p.1.2)
    rw [W.core_arithmetic_eq_lem_21950 s p.1.1 p.1.2 p.2, combinatorics_graph_eq_lem_904 hx hs hσ]

theorem combinatorics_graph_prop_of_matrix_lem_12 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option CombinatoricsGraphStruct8) (t : Matrix κ ι K) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (abelian_heights_eq_lem_2828 W (a i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (IsCombinatoricsGraphExistsPred38 W (a i))) := by
  obtain ⟨s, hs⟩ := combinatorics_graph_eq_lem_1050 W a
  have hk : ConvexMeasureNs826.ConvexMeasureNs748 (W.act.hom s) := fun ι _ S => W.prop_fld_1460 s ι S
  have e : (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (IsCombinatoricsGraphExistsPred38 W (a i)) : W.M.Sub κ) =
      (W.act.hom s).app κ (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (abelian_heights_eq_lem_2828 W (a i))) := by
    rw [hk.matrix_linear_eq_lem_13568]
    refine iSup_congr fun i => ?_
    rw [hs i]
    exact ((W.act.hom s).core_arithmetic_eq_lem_4674 _ _).symm
  rw [e, W.prop_fld_1460]

theorem core_arithmetic_eq_lem_12112 {κ : Type} [Fintype κ] {f f' : W.M.Sub κ → W.M.Sub κ}
    (hf : ∀ a b, ConvexMeasureNs2062.convexMeasureDef_34 (f a) (f b) = ConvexMeasureNs2062.convexMeasureDef_34 a b) (hf' : ∀ a b, ConvexMeasureNs2062.convexMeasureDef_34 (f' a) (f' b) = ConvexMeasureNs2062.convexMeasureDef_34 a b)
    {D : Set (W.M.Sub κ)} (hD : ∀ a, ∀ ε > 0, ∃ b ∈ D, ConvexMeasureNs2062.convexMeasureDef_34 a b < ε) (h : ∀ b ∈ D, f b = f' b)
    (a : W.M.Sub κ) : f a = f' a := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨b, hb, hab⟩ := hD a (ε / 2) (half_pos hε)
  calc ConvexMeasureNs2062.convexMeasureDef_34 (f a) (f' a) ≤ ConvexMeasureNs2062.convexMeasureDef_34 (f a) (f b) + ConvexMeasureNs2062.convexMeasureDef_34 (f b) (f' a) := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ _ _
    _ = ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a b := by rw [hf, h b hb, hf', ConvexMeasureNs2062.convex_measure_le_lem_2826 b a]
    _ < 0 + ε := by linarith

theorem combinatorics_graph_eq_lem_5494 (χ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
    (hχ : ∀ (I : Finset CombinatoricsGraphNs16) (s : SchemesCurvesNs400 CombinatoricsGraphNs16) (σ : Equiv.Perm CombinatoricsGraphNs16),
      (∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), CoreArithmeticCopyNs W I S → χ.app κ S = (W.act.hom s).app κ S)
    (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.ConvexMeasureNs104 S) :
    χ.app κ ((W.act.hom g).app κ S) = (W.act.hom (IsCoreArithmeticEqPred10 g)).app κ (χ.app κ S) := by
  obtain ⟨I, hI⟩ := core_arithmetic_exists_lem_954 W hS
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2
  obtain ⟨σ, s, -, hs, hσ, -⟩ := combinatorics_graph_exists_lem_220 (I ∪ J)
  have hg : Renaming g.1 (I ∪ J) := matrix_eq_zero_lem_168.mono Finset.subset_union_right
  have hS' : CoreArithmeticCopyNs W (I ∪ J) S := combinatorics_graph_prop_lem_1278 W Finset.subset_union_left hI
  rw [hχ _ s σ hs hσ _ (combinatorics_graph_prop_lem_1544 W hg hS'), hχ _ s σ hs hσ _ hS', ← W.act.mul, ← W.act.mul,
    ← combinatorics_graph_eq_lem_3944 hg σ s hs hσ, inv_mul_cancel_right]

theorem combinatorics_graph_mem_lem_390 (hd : CombinatoricsGraphStruct10 W) :
    ∃ cp : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170, ConvexMeasureNs826.ConvexMeasureNs748 cp ∧
      (∀ (I : Finset CombinatoricsGraphNs16) (s : SchemesCurvesNs400 CombinatoricsGraphNs16) (σ : Equiv.Perm CombinatoricsGraphNs16),
        (∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 n) →
        ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), CoreArithmeticCopyNs W I S → cp.app κ S = (W.act.hom s).app κ S) ∧
      ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
        cp.app κ ((W.act.hom g).app κ S) = (W.act.hom (IsCoreArithmeticEqPred10 g)).app κ (cp.app κ S) := by
  have hgen : ∀ (ι : Type) [Fintype ι],
      ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := W.M.Sub ι) {A | CoreArithmeticNs170.ConvexMeasureNs104 (Set.range (abelian_heights_eq_lem_2828 W)) ι A} = Set.univ := by
    intro ι _
    refine Set.eq_univ_of_forall fun S => ?_
    simp only [ConvexMeasureNs2062.core_arithmetic_eq_lem_154, Set.mem_setOf_eq]
    intro ε hε
    obtain ⟨S', hS', hd'⟩ := hd ι S ε hε
    refine ⟨S', matrix_linear_eq_lem_4282 ?_ hS', hd'⟩
    rintro _ ⟨x, a, hx, rfl⟩
    exact ⟨some ⟨(x, a), hx⟩, rfl⟩
  obtain ⟨χ, hχ, hk⟩ := ConvexMeasureNs826.matrix_linear_prop_lem_2252 (M := W.M) (N := W.M) (U := abelian_heights_eq_lem_2828 W) (V := IsCombinatoricsGraphExistsPred38 W)
    rfl rfl (fun a t => combinatorics_graph_prop_of_matrix_lem_12 W a t) hgen
  have h2 : ∀ (I : Finset CombinatoricsGraphNs16) (s : SchemesCurvesNs400 CombinatoricsGraphNs16) (σ : Equiv.Perm CombinatoricsGraphNs16),
      (∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), CoreArithmeticCopyNs W I S → χ.app κ S = (W.act.hom s).app κ S := by
    intro I s σ hs hσ κ _ S hS
    unfold CoreArithmeticCopyNs at hS
    induction hS with
    | gen hU =>
      obtain ⟨x, a, hx, rfl⟩ := hU
      have e : χ.app Unit ((W.F x).step a) = (W.F (x.IsSumEqPred 0)).step a := hχ (some ⟨(x, a), ⟨I, hx⟩⟩)
      rw [e, W.core_arithmetic_eq_lem_21950 s x a ⟨I, hx⟩, combinatorics_graph_eq_lem_904 hx hs hσ]
    | bot ι => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [InfHomClass.map_inf, InfHomClass.map_inf, h_step_hyp_39254, h_step_hyp_59888]
    | sup _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [SupHomClass.map_sup, SupHomClass.map_sup, h_step_hyp_39254, h_step_hyp_59888]
    | map t _ ih => rw [χ.core_arithmetic_eq_lem_4674, (W.act.hom s).core_arithmetic_eq_lem_4674, ih]
    | comap t _ ih => rw [χ.matrix_fld_26, (W.act.hom s).matrix_fld_26, ih]
  refine ⟨χ, hk, h2, fun g κ _ S => ?_⟩
  have hg : ConvexMeasureNs826.ConvexMeasureNs748 (W.act.hom g) := fun ι _ S => W.prop_fld_1460 g ι S
  have hg' : ConvexMeasureNs826.ConvexMeasureNs748 (W.act.hom (IsCoreArithmeticEqPred10 g)) := fun ι _ S => W.prop_fld_1460 (IsCoreArithmeticEqPred10 g) ι S
  exact core_arithmetic_eq_lem_12112 W (f := fun S => χ.app κ ((W.act.hom g).app κ S))
    (f' := fun S => (W.act.hom (IsCoreArithmeticEqPred10 g)).app κ (χ.app κ S))
    (fun a b => by simp only [hk.convexMeasureDef_34, hg.convexMeasureDef_34]) (fun a b => by simp only [hk.convexMeasureDef_34, hg'.convexMeasureDef_34])
    (D := {S | W.ConvexMeasureNs104 S}) (fun a ε hε => hd κ a ε hε) (fun b hb => combinatorics_graph_eq_lem_5494 W χ h2 g hb) S

variable {W} (hd : CombinatoricsGraphStruct10 W)

def computable_eq_lem_48 : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170 := (combinatorics_graph_mem_lem_390 W hd).choose

theorem combinatorics_graph_eq_lem_6212 : ConvexMeasureNs826.ConvexMeasureNs748 (computable_eq_lem_48 hd) := (combinatorics_graph_mem_lem_390 W hd).choose_spec.1

def IsCombinatoricsGraphMemPred4 (y : W.M.F) : W.M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 (computable_eq_lem_48 hd) (fun A => combinatorics_graph_eq_lem_6212 hd Unit A) y

theorem combinatorics_graph_eq_lem_5462 {I S₀ : Finset CombinatoricsGraphNs16} {σ : Equiv.Perm CombinatoricsGraphNs16} {s : SchemesCurvesNs400 CombinatoricsGraphNs16}
    (hs : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 n)
    (h_eq_hyp_2056 : ∀ n ∉ S₀, σ n = n) {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) : IsCombinatoricsGraphMemPred4 hd y = s • y := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [IsCombinatoricsGraphMemPred4, ConvexMeasureNs826.convex_measure_eq_lem_6416, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926]
  have hfix : ∀ (h : SchemesCurvesNs400 CombinatoricsGraphNs16) (J : Finset CombinatoricsGraphNs16), Renaming h.1 J → Disjoint I J →
      (W.act.hom h).app Unit (y.step a) = y.step a := fun h J hh matrix_eq_zero_lem_168 => by
    have e := congrArg (fun z : W.M.F => z.step a) (hy h J hh matrix_eq_zero_lem_168)
    simpa only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926] using e
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨S', hS', hZS⟩ := hd Unit (y.step a) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'⟩ := core_arithmetic_exists_lem_954 W hS'
  obtain ⟨σ', s', S₁, hs', hσ', hS₁⟩ := combinatorics_graph_exists_lem_220 (K' ∪ I)
  have hcp : (computable_eq_lem_48 hd).app Unit S' = (W.act.hom s').app Unit S' :=
    (combinatorics_graph_mem_lem_390 W hd).choose_spec.2.1 (K' ∪ I) s' σ' hs' hσ' S' (combinatorics_graph_prop_lem_1278 W Finset.subset_union_left hK')
  have matrix_eq_zero_lem_168 : Renaming (s⁻¹ * s').1 ((S₀ ∪ S₁) \ I) :=
    combinatorics_graph_prop_lem_112 hs hs' (fun n hn => (hσ' n (Finset.mem_union_right _ hn)).trans (hσ n hn).symm) h_eq_hyp_2056 hS₁
  have hss : (W.act.hom s').app Unit (y.step a) = (W.act.hom s).app Unit (y.step a) := by
    calc (W.act.hom s').app Unit (y.step a) = (W.act.hom (s * (s⁻¹ * s'))).app Unit (y.step a) := by
          rw [mul_inv_cancel_left]
      _ = (W.act.hom s).app Unit (y.step a) := by rw [W.act.mul, hfix _ _ matrix_eq_zero_lem_168 Finset.disjoint_sdiff]
  have hka : ConvexMeasureNs826.ConvexMeasureNs748 (W.act.hom s') := fun ι _ S => W.prop_fld_1460 s' ι S
  calc ConvexMeasureNs2062.convexMeasureDef_34 ((computable_eq_lem_48 hd).app Unit (y.step a)) ((W.act.hom s).app Unit (y.step a))
      ≤ ConvexMeasureNs2062.convexMeasureDef_34 ((computable_eq_lem_48 hd).app Unit (y.step a)) ((computable_eq_lem_48 hd).app Unit S') +
        ConvexMeasureNs2062.convexMeasureDef_34 ((computable_eq_lem_48 hd).app Unit S') ((W.act.hom s).app Unit (y.step a)) := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ _ _
    _ = ConvexMeasureNs2062.convexMeasureDef_34 (y.step a) S' + ConvexMeasureNs2062.convexMeasureDef_34 S' (y.step a) := by
        rw [(combinatorics_graph_eq_lem_6212 hd).convexMeasureDef_34, hcp, ← hss, hka.convexMeasureDef_34]
    _ < 0 + ε := by rw [ConvexMeasureNs2062.convex_measure_le_lem_2826 S']; linarith

theorem combinatorics_graph_eq_lem_5772 (I : Finset CombinatoricsGraphNs16) : ∃ g : SchemesCurvesNs400 CombinatoricsGraphNs16, ∀ y : W.M.F, ConvexMeasureConeNs26 I y → IsCombinatoricsGraphMemPred4 hd y = g • y := by
  obtain ⟨σ, s, S₀, hs, hσ, h_eq_hyp_2056⟩ := combinatorics_graph_exists_lem_220 I
  exact ⟨s, fun y hy => combinatorics_graph_eq_lem_5462 hd hs hσ h_eq_hyp_2056 hy⟩

theorem combinatorics_graph_eq_lem_3776 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : W.M.F) : IsCombinatoricsGraphMemPred4 hd (g • y) = IsCoreArithmeticEqPred10 g • IsCombinatoricsGraphMemPred4 hd y := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [IsCombinatoricsGraphMemPred4, ConvexMeasureNs826.convex_measure_eq_lem_6416, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926]
  exact (combinatorics_graph_mem_lem_390 W hd).choose_spec.2.2 g (y.step a)

theorem combinatorics_graph_prop_lem_268 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) :
    ConvexMeasureConeNs26 (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) (IsCombinatoricsGraphMemPred4 hd y) := by
  obtain ⟨σ, s, S₀, hs, hσ, h_eq_hyp_2056⟩ := combinatorics_graph_exists_lem_220 I
  rw [combinatorics_graph_eq_lem_5462 hd hs hσ h_eq_hyp_2056 hy]
  intro g I' hg hd'
  have hk : Renaming (s⁻¹ * g * s).1 (I'.image σ.symm) := combinatorics_graph_prop_lem_1588 hs hg
  have hdisj : Disjoint I (I'.image σ.symm) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    exact Finset.disjoint_left.1 hd' (Finset.mem_image_of_mem (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0) hn)
      (by rw [← hσ _ hn, σ.apply_symm_apply]; exact hm)
  calc g • s • y = s • (s⁻¹ * g * s) • y := by
        rw [smul_smul, smul_smul]
        congr 1
        group
    _ = s • y := by rw [hy _ _ hk hdisj]

end ArtinDedekindLSeries.ArtinGaloisNs748
