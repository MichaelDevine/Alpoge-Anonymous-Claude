module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLtPart2
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs720ZmodEq760
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1810

theorem convex_measure_prop_lem_1222 (E : SchemesCurvesNs564 L) {Γ : Type} {Z : towerBound → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, ConvexMeasureConeNs2 Z (u i)) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  suffices h : ∀ l : List σ, ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => convex_measure_eq_zero_lem_972 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ConvexMeasureNs506.convex_measure_eq_lem_178 (hu x) ih

end ArtinGaloisNs1810

namespace ArtinGaloisNs1810

theorem artin_galois_ne_lem_144 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → ConvexMeasureNs884 L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X)
    (ha : ∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) (x : ι) :
    E.artinGaloisDef_332 a q X = E.ℛ.matrix_linear_exists_lem_470 (a x) (q x) (X x) ⊞₂
      E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have h_step_hyp_38152 : ∀ z, MatrixLinearNs1134 (X z) := fun z => ((convex_measure_iff_lem_316 (E := X)).1 matrix_eq_zero_lem_168).1 z
  have hT : ∀ z, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z) with hy
  have hN : ∀ z, ConvexMeasureConeNs14 (y z) := fun z => E.ℛ.coreArithmeticDef_824 (X z) (hT z) (ha z).2.2.2.2 (h_step_hyp_38152 z)
  have hF : ∀ z, ConvexMeasureConeNs2 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_step_hyp_38152 z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have h_step_hyp_48280 : MatrixLinearNs1134 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 (Equiv.piCongrLeft (fun z => convexMeasureDef_696 E.w.D (q z)) e).symm
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2438 matrix_eq_zero_lem_168 y hN hF e
  have h2 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 h_step_hyp_48280 (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold SchemesCurvesNs564.artinGaloisDef_332
  rw [← h1, h2]
  rfl

end ArtinGaloisNs1810

namespace ArtinGaloisNs2074

theorem matrix_card_le_lem_8 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (G : Matrix ι ι ℤ)
      (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] [∀ i, NeZero (h_step_hyp_62858 i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (mvpoly_poly_tot_deg_eq_lem_10 i)) → (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) E.top) →
      (∀ i, E.P ^ r ∣ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) → (∀ i, h_step_hyp_62858 i * E.Υ ≤ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, mvpoly_poly_tot_deg_eq_lem_10 i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 (fun i => computable_eq_lem_108 (X i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D H))) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D H))) +
          (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := SchemesCurvesNs564.ideal_exists_lem (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) (κ + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r a c s G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 _ _ X D H hι hr _ diff_det_eq_of_matrix_lem_6 ha hs hc _ h_step_hyp_56208 _ _ hU
  haveI : E.w.W.IsDense := Ext.artin_galois_eq_lem_1964 E.w.toExt
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_right _ _)
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_sqrt_le_hyp_14 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 1) :=
    hι.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set prop_fld_668 : towerBound → (∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_le_hyp_12488
  obtain ⟨_, h_step_hyp_20882, _⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨h_step_hyp_36800, _, _⟩ := convex_measure_iff_lem_102.1 h_step_hyp_20882
  have h_le_hyp_12454 : ∀ i, MatrixLinearNs1134 (D i) := fun i => ((convex_measure_iff_lem_316 (E := D)).1 h_step_hyp_36800).1 i
  have hU' : MatrixLinearNs1134 (fun ω => ((fun i => computable_eq_lem_108 (X i) (D i) ω), prop_fld_668 ω)) := by
    let e : ((∀ i, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) × (∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))) ≃
        ((∀ i, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) × (∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (mvpoly_poly_tot_deg_eq_lem_10 i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (mvpoly_poly_tot_deg_eq_lem_10 i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
  have h_lin_indep_hyp_70 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ val_fld_588 (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have h_step_hyp_10218 : E.IsArtinGaloisPropPred54 (matrixDef_102 E G r D H) := ArtinGaloisNs2762.artin_galois_prop_of_matrix_det_lem_6 E G r D H h_lin_indep_hyp_70 h_step_hyp_56208 diff_det_eq_of_matrix_lem_6 h_step_hyp_20882
  have h_step_hyp_18228 : ∀ i, MatrixLinearNs1134 (matrixDef_102 E G r D H i) := fun i => ((convex_measure_iff_lem_316 (E := matrixDef_102 E G r D H)).1 h_step_hyp_10218).1 i
  have h_card_hyp_30 : ∀ i, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hc i).2.2.2.1⟩
  have h_sum_hyp_338 : ∀ i, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m s :=
    fun i => ⟨(hs i).1, (hs i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hs i).2.2.2.1⟩
  set v := E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D H) with core_arithmetic_eq_lem_15176
  have h_step_hyp_40802 : ConvexMeasureConeNs2 prop_fld_668 v := by
    refine ArtinGaloisNs1810.convex_measure_prop_lem_1222 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (h_card_hyp_30 i) (hc i).2.2.2.2 (h_step_hyp_18228 i)).mono ?_
    intro o o' h
    have hD : ∀ j, D j o = D j o' := fun j => congrFun (congrArg Prod.fst h) j
    have hH : ∀ j, H j o = H j o' := fun j => congrFun (congrArg Prod.snd h) j
    show matrixDef_102 E G r D H i o = matrixDef_102 E G r D H i o'
    unfold matrixDef_102 SchemesCurvesNs564.matrixDef_884 SchemesCurvesNs564.tensor_liouville_le_lem_2
    simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, hD, hH]
  have h_step_hyp_43026 : E.CoreArithmeticNs236 v := by
    have ht := hTS E h_step_hyp_29610 (μ := Empty) m c (fun _ => E.top) (matrixDef_102 E G r D H)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) h_sqrt_le_hyp_14 (by simp; positivity) hc h_step_hyp_18228
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = 0 := fun u => by simp [core_arithmetic_prop_lem_1546]
    simp only [one_smul, h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at ht
    exact ht
  set B := E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D with hB
  have h_step_hyp_54916 : ConvexMeasureConeNs2 prop_fld_668 B :=
    ArtinGaloisNs1810.convex_measure_prop_lem_1222 E _ _ fun i =>
      (E.ℛ.fix (D i) (h_sum_hyp_338 i) (hs i).2.2.2.2 (h_le_hyp_12454 i)).mono (fun o o' h => congrFun (congrArg Prod.fst h) i)
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → ConvexMeasureNs884 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a' i) (q' i)) →
      MatrixLinearNs1134 (fun ω => ((fun i => X'' i ω), prop_fld_668 ω)) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a' q' X'' ⊞₂ B)) (E.S.zmodZmodDef v) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef B) (E.S.zmodZmodDef v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ a mvpoly_poly_tot_deg_eq_lem_10 (fun i => computable_eq_lem_108 (X i) (D i)) le_rfl hι ha hU'
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs0 : E.artinGaloisDef_332 a' q' X'' = 0 := by
      unfold SchemesCurvesNs564.artinGaloisDef_332
      simp [core_arithmetic_prop_lem_1546]
    rw [hs0, CoreArithmeticNs3666.convex_measure_eq_lem_2438, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_ideal_norm_ideal_hyp_2
    rcases isEmpty_or_nonempty ν' with hem | coeff_ne_zero_of_val_lem
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_ideal_norm_ideal_hyp_2
    obtain ⟨x⟩ := coeff_ne_zero_of_val_lem
    have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X'' := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω i => X'' i ω) (E' := prop_fld_668) h_ideal_norm_ideal_hyp_2
    have h_eq_hyp_310 := ArtinGaloisNs1810.artin_galois_ne_lem_144 E m a' q' X'' matrix_eq_zero_lem_168 hF x
    let T' : towerBound → (∀ z : {z // z ≠ x}, convexMeasureDef_696 E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), prop_fld_668 ω)
    have hP : MatrixLinearNs1134 (fun ω => (X'' x ω, T' ω)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_ideal_norm_ideal_hyp_2 ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => convexMeasureDef_696 E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), prop_fld_668 ω)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X'' x) (E' := T') hP
    have hJs : E.IsArtinGaloisPropPred54 (fun z : {z // z ≠ x} => X'' z.1) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := prop_fld_668) polynomial_rings_le_lem_644
    have hXs : ∀ z : {z // z ≠ x}, MatrixLinearNs1134 (X'' z.1) :=
      fun z => ((convex_measure_iff_lem_316 (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_mem_hyp_962 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) polynomial_rings_le_lem_644
    have hT : ∀ z, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hF z).2.2.2.1⟩
    set IsCombinatoricsGraphLtPred14 := E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with h_prod_mem_hyp_4
    have h_step_hyp_49276 : ConvexMeasureConeNs2 T' IsCombinatoricsGraphLtPred14 :=
      (ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2052 hJs _
        (fun z => E.ℛ.coreArithmeticDef_824 (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_step_hyp_38618 : ConvexMeasureConeNs2 T' B := h_step_hyp_54916.mono (fun o o' h => congrArg Prod.snd h)
    have h_step_hyp_13408 : ConvexMeasureConeNs2 T' v := h_step_hyp_40802.mono (fun o o' h => congrArg Prod.snd h)
    have h_step_hyp_31624 : MatrixLinearNs1134 (X'' x) := ((convex_measure_iff_lem_316 (E := X'')).1 matrix_eq_zero_lem_168).1 x
    have h_abs_le_hyp_118 : ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (a' x) (q' x) (X'' x)) := E.ℛ.coreArithmeticDef_824 (X'' x) (hT x) (hF x).2.2.2.2 h_step_hyp_31624
    have h_ne_zero_hyp_1302 : ConvexMeasureConeNs2 (X'' x) (E.ℛ.matrix_linear_exists_lem_470 (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 h_step_hyp_31624
    have h_eq_hyp_7968 := (convex_measure_eq_lem_3186 (convex_measure_iff_lem_102.1 hP).2.2 h_abs_le_hyp_118 h_ne_zero_hyp_1302 h_step_hyp_49276 h_step_hyp_38618).2
    have h_step_hyp_18114 : E.CoreArithmeticNs236 (IsCombinatoricsGraphLtPred14 ⊞₂ B) := by
      let Q : {z // z ≠ x} ⊕ ι → ℕ := Sum.elim (fun z => q' z.1) h_step_hyp_62858
      let A : {z // z ≠ x} ⊕ ι → ConvexMeasureNs884 L := Sum.elim (fun z => a' z.1) (fun _ => s)
      haveI hQ : ∀ i, NeZero (Q i) := fun i => match i with
        | .inl z => (inferInstance : NeZero (q' z.1))
        | .inr i => (inferInstance : NeZero (h_step_hyp_62858 i))
      let CombinatoricsGraphNs270 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (Q i) := fun i =>
        Sum.rec (motive := fun i => towerBound → convexMeasureDef_696 E.w.D (Q i)) (fun z => X'' z.1) (fun i => D i) i
      have hAD : MatrixLinearNs1134 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω))) := by
        have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 polynomial_rings_le_lem_644 (Equiv.prodAssoc _ _ _).symm
        exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω)))
          (E' := fun ω (i : ι) => H i ω) h1
      have h_le_hyp_6646 : MatrixLinearNs1134 (fun o i => CombinatoricsGraphNs270 i o) := by
        have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hAD (Equiv.sumPiEquivProdPi (fun i => convexMeasureDef_696 E.w.D (Q i))).symm
        convert h using 1
        funext o i
        cases i <;> rfl
      have h_step_hyp_57858 : ∀ i, MatrixLinearNs1134 (CombinatoricsGraphNs270 i) := fun i => ((convex_measure_iff_lem_316 (E := CombinatoricsGraphNs270)).1 h_le_hyp_6646).1 i
      have hFs : ∀ i, E.ArtinGaloisNs1154 m (A i) (Q i) := by
        rintro (z | i)
        · exact hF z.1
        · exact hs i
      have hTs : ∀ i, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (A i) :=
        fun i => ⟨(hFs i).1, (hFs i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hFs i).2.2.2.1⟩
      have h_le_hyp_5110 : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (A i) (Q i) (CombinatoricsGraphNs270 i)) :=
        fun i => E.ℛ.coreArithmeticDef_824 (CombinatoricsGraphNs270 i) (hTs i) (hFs i).2.2.2.2 (h_step_hyp_57858 i)
      have polynomial_rings_eq_lem_5492 : ∀ i, ConvexMeasureConeNs2 (CombinatoricsGraphNs270 i) (E.ℛ.matrix_linear_exists_lem_470 (A i) (Q i) (CombinatoricsGraphNs270 i)) :=
        fun i => E.ℛ.fix (CombinatoricsGraphNs270 i) (hTs i) (hFs i).2.2.2.2 (h_step_hyp_57858 i)
      have hsplit := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_5210 h_le_hyp_6646 (fun i => E.ℛ.matrix_linear_exists_lem_470 (A i) (Q i) (CombinatoricsGraphNs270 i)) h_le_hyp_5110 polynomial_rings_eq_lem_5492
      have norm_le_lem_26 : (Fintype.card ({z // z ≠ x} ⊕ ι) : ℝ) ≤ E.Z ^ (κ + 1) := by
        rw [Fintype.card_sum, Nat.cast_add, pow_succ]
        have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
        have h2 : 2 * E.Z ^ κ ≤ E.Z ^ κ * E.Z := by nlinarith [pow_pos h_diff_hyp κ]
        linarith
      have ht := hTS E h_step_hyp_29610 (μ := Empty) m A Q CombinatoricsGraphNs270 (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        norm_le_lem_26 (by simp; positivity) hFs h_step_hyp_57858 (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = 0 := fun u => by simp [core_arithmetic_prop_lem_1546]
      have ht' : E.CoreArithmeticNs236 (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.ℛ.matrix_linear_exists_lem_470 (A i) (Q i) (CombinatoricsGraphNs270 i)) := by
        simpa only [one_smul, h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] using ht
      rw [hsplit] at ht'
      rw [h_prod_mem_hyp_4, hB]
      unfold SchemesCurvesNs564.artinGaloisDef_332
      exact ht'
    have hs1 := hST E h_step_hyp_23638 m (q' x) (a' x) (X'' x) T' (IsCombinatoricsGraphLtPred14 ⊞₂ B) v (hF x) hP (ConvexMeasureNs506.convex_measure_eq_lem_178 h_step_hyp_49276 h_step_hyp_38618)
      h_step_hyp_13408 h_step_hyp_18114 h_step_hyp_43026
    rw [h_eq_hyp_310, ← h_eq_hyp_7968]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
