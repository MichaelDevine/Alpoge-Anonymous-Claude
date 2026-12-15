module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmetic270Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134Part2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962PolynomialRingsLe
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs894

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

theorem matrix_linear_eq_lem_4784 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) (h : SchemesCurvesNs400) (a : ℕ) :
    (coreArithmeticDef_270 R h 1 a).up = h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ) (coreArithmeticDef_62 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m)) := by
  have one : artin_galois_eq_lem_1890 (R.X.act.convex_measure_eq_lem_6806 1) (R.X.matrixLinearDef_216 a).up = (R.X.matrixLinearDef_216 a).up := FilteredRingGrading.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← MatrixLinearNs850.matrix_linear_eq_lem_11110, ← one]
  exact FilteredRingGrading.ext (funext fun _ => rfl)

theorem matrix_linear_eq_lem_2060 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) (h : SchemesCurvesNs400) (a : ℕ) :
    (coreArithmeticDef_270 R h 1 a).deriv_norm_integral_le_lem_2 = h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ) (hyp (1 : MatrixLinearNs806 p m) a) := by
  have one : artin_galois_eq_lem_1890 (R.X.act.convex_measure_eq_lem_6806 1) (R.X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 = (R.X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 := FilteredRingGrading.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (submodule_eq_lem_464 1 a)), ← MatrixLinearNs850.matrix_linear_mem_lem_578, ← one]
  exact FilteredRingGrading.ext (funext fun _ => rfl)

theorem matrix_linear_prop_lem_2250 [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι a} (S.IsMatrixLinearExistsPred624 γ lam ι (coreArithmeticDef_62 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m))) := by
  rw [S.matrix_linear_eq_lem_7706 (Submodule.fg_span_singleton _)]
  refine (S.matrix_linear_eq_lem_4984 hγ (Submodule.fg_span_singleton _)).2.1.convex_measure_prop_lem_1182 fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show polynomial_rings_iff_lem_218 ι v.1 ω = polynomial_rings_iff_lem_218 ι v.1 ω'
  rw [← hc, polynomial_rings_iff_lem_218, MatrixLinearNs370.norm_eq_lem_112]
  exact congrArg (c * ·) (prime_eq_zero_lem_4 (Finset.mem_singleton_self _) e)

theorem matrix_linear_prop_lem_1440 {X : Type} [MulAction MatrixLinearNs370.convexMeasureDef_312 X] {y : X} {n : CombinatoricsGraphNs16} (hy : MatrixLinearNs370.ConvexMeasureConeNs26 {n} y)
    (σ : Equiv.Perm CombinatoricsGraphNs16) (g : MatrixLinearNs370.convexMeasureDef_312)
    (hg : ∀ I : Finset CombinatoricsGraphNs16, ConvexMeasureNs106.move g.1 (coreArithmeticDef_826 I) = coreArithmeticDef_826 (I.image σ) ∧
      ConvexMeasureNs106.move g.1 (IsTensorLiouvilleLtPred I) = IsTensorLiouvilleLtPred (I.image σ)) :
    MatrixLinearNs370.ConvexMeasureConeNs26 {σ n} (g • y) := by
  have hB : (MatrixLinearNs370.WittSubspaceNs122.mk g {n}).ArtinGaloisNs2186 (g • y) := by
    show MatrixLinearNs370.ConvexMeasureConeNs26 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (MatrixLinearNs370.WittSubspaceNs122.convex_measure_iff_lem_140 (B := ⟨g, {n}⟩) (B' := MatrixLinearNs370.WittSubspaceNs122.core_arithmetic_le_lem_6 {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [MatrixLinearNs370.WittSubspaceNs122.ArtinGaloisNs2186, MatrixLinearNs370.WittSubspaceNs122.core_arithmetic_le_lem_6] using this
  · show ConvexMeasureNs106.move g.1 (coreArithmeticDef_826 {n}) = ConvexMeasureNs106.move (1 : MatrixLinearNs370.convexMeasureDef_312).1 (coreArithmeticDef_826 {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show ConvexMeasureNs106.move g.1 (IsTensorLiouvilleLtPred {n}) = ConvexMeasureNs106.move (1 : MatrixLinearNs370.convexMeasureDef_312).1 (IsTensorLiouvilleLtPred {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end MatrixLinearNs894

open MatrixLinearNs894 in
theorem matrix_linear_eq_lem_3470 : MatrixLinearNs894 := by
  intro cs core_arithmetic_eq_lem_13686 idealDef_134 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' IsConvexMeasureExistsPred82 hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → MatrixLinearNs370.towerBound → ZMod (p ^ (m + 1)) := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)
  obtain ⟨I, hI⟩ := (matrix_linear_prop_lem_30 m Z).2
  obtain ⟨I', hI'⟩ := (matrix_linear_prop_lem_30 m Z').2
  set M := (I ∪ I').sup (fun n : CombinatoricsGraphNs16 => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have log_eventually_lem_8 : ∀ b, MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : CombinatoricsGraphNs16 => n.2) hb
    simp only [MatrixLinearNs370.val_iff_lem_8, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (IsCoreArithmeticExistsPred320 A) F
  have core_arithmetic_eq_zero_lem_600 : Function.Injective t := by
    have low : ∀ x, IsCoreArithmeticExistsPred320 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((IsCoreArithmeticExistsPred320 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := IsCoreArithmeticExistsPred320 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : CombinatoricsGraphNs16 → CombinatoricsGraphNs16 := fun n => (n.1, τ n.2)
  let I₀ : Finset CombinatoricsGraphNs16 := Finset.univ.image fun k => MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [core_arithmetic_eq_zero_lem_600 this]
  obtain ⟨σ, S₀, keep, h_step_hyp_63234, fix⟩ := CombinatoricsGraphSwapNs.combinatorics_graph_exists_lem_80 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c k)) = MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (t k) := fun k => by
    rw [h_step_hyp_63234 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, core_arithmetic_exists_lem_1016⟩ := convex_measure_eq_lem_6346 σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : MatrixLinearNs370.convexMeasureDef_312 := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, MatrixLinearNs370.convex_measure_eq_lem_1760 π (E (c k)) = E (t k) := fun k => by
    funext ω
    show polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (c k)) (g₀.symm ω) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (t k)) ω
    simp only [polynomial_rings_iff_lem_218, convexMeasureDef_40, MatrixLinearNs370.matrix_linear_eq_lem_716]
    show (((g₀.symm ω (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → MatrixLinearNs370.towerBound → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have h_step_hyp_15386 : ∀ {J : Finset CombinatoricsGraphNs16} {g : MatrixLinearNs370.convexMeasureDef_312}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, MatrixLinearNs370.convex_measure_eq_lem_1760 g (V b) = V b := fun matrix_eq_zero_lem_168 sub b =>
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 matrix_eq_zero_lem_168 (Finset.disjoint_singleton_right.2 fun h => log_eventually_lem_8 b (sub h))
      (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → MatrixLinearNs370.towerBound → ZMod (p ^ (m + 1))), MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => Y α ω) →
      (∀ b, MatrixLinearNs370.convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y) (V b) = V b) →
      ∀ k, MatrixLinearNs370.convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show MatrixLinearNs370.convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y) (MatrixLinearNs370.convex_measure_eq_lem_1760 π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have deriv_norm_eventually_lem : ∀ (Y : A → MatrixLinearNs370.towerBound → ZMod (p ^ (m + 1))), MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => Y α ω) →
      (∀ b, MatrixLinearNs370.convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y) (V b) = V b) → MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_1048 ι (1 : MatrixLinearNs806 p m) c).convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → MatrixLinearNs370.towerBound → ZMod (p ^ (m + 1))) (hY : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => Y α ω))
      (hc : ∀ b, MatrixLinearNs370.convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y) (V b) = V b) (b : B),
      IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R) (Sum.elim Y V) (.inr b)
        (coreArithmeticDef_270 R (matrix_linear_prop_lem_30 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨idealDef_134 p W D S U lam m hU hUI ok R (Sum.elim Y V) (matrix_linear_prop_lem_30 m Y * π) 1 (.inr b) (deriv_norm_eventually_lem Y hY hc) rfl (submodule_eq_lem_66 _)
             (carry Y hY hc),
      tm cs core_arithmetic_eq_lem_13686 p W D S U lam m hU hUI ok R (Sum.elim Y V) (matrix_linear_prop_lem_30 m Y * π) 1 (.inr b) (deriv_norm_eventually_lem Y hY hc) rfl (submodule_eq_lem_66 _)
        (carry Y hY hc)⟩
  have hV := h_step_hyp_15386 hI Finset.subset_union_left
  have hV' := h_step_hyp_15386 hI' Finset.subset_union_right
  refine ⟨V, deriv_norm_eventually_lem Z IsConvexMeasureExistsPred82 hV, deriv_norm_eventually_lem Z' hZ' hV', fun b => ⟨_, level Z IsConvexMeasureExistsPred82 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset CombinatoricsGraphNs16} {g : MatrixLinearNs370.convexMeasureDef_312}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      MatrixLinearNs370.ConvexMeasureConeNs26 {MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g matrix_eq_zero_lem_168 sub y hy
    rw [mul_smul]
    refine matrix_linear_prop_lem_1440 hy σ π core_arithmetic_exists_lem_1016 g J matrix_eq_zero_lem_168 (Finset.disjoint_singleton_left.2 fun h => log_eventually_lem_8 b (sub ?_))
    rw [hσ] at h
    exact h
  have up := matrix_linear_prop_lem_2250 S ok.pf lam ι m (c (.inr b))
  have deriv_norm_integral_le_lem_2 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine ConvexMeasureCellNs8.ext ?_ ?_
  · rw [matrix_linear_eq_lem_4784, matrix_linear_eq_lem_4784, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [matrix_linear_eq_lem_2060, matrix_linear_eq_lem_2060, move hI Finset.subset_union_left deriv_norm_integral_le_lem_2, move hI' Finset.subset_union_right deriv_norm_integral_le_lem_2]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
