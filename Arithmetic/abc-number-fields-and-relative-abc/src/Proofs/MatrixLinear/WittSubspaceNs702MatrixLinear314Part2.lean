import Proofs.MatrixLinear.WittSubspaceNs702SubmoduleSuppAbsPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs1532

theorem matrix_linear_prop_lem_314 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (N : ConvexMeasureCellNs8 M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.WittSubspacePointsNs4 (u α)) : N.WittSubspacePointsNs4 (MatrixLinearNs370.core_arithmetic_prop_lem_1546 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.WittSubspacePointsNs4 (u α)) → N.WittSubspacePointsNs4 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
    | cons a l ih =>
      intro hl
      exact N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem matrix_linear_prop_lem_2280 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    WittSubspaceNs908 (Finsupp.single a 1) (mvpolyPolyDef_42 (convexMeasureDef_40 c : IsSubmoduleIffPred42 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => mvpolyPolyDef_42 (convexMeasureDef_40 c : IsSubmoduleIffPred42 p m) i ⊓ suppAbsDef p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Dg : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
include ok

private theorem combinatorics_graph_eq_lem_3244 {m : ℕ} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312) {a : IsSubmoduleIffPred42 p m}
    (ha : IsPrimeIffPred22 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a i) =
        S.G (artinGaloisDef_1432 U) (m + 1) i (convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

end MatrixLinearNs1532

open MatrixLinearNs1532 in
theorem matrix_linear_le_lem_134 : MatrixLinearNs1532 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_eq_hyp_9790 a
  refine matrix_linear_prop_lem_314 _ _ _ fun k _ => matrix_linear_prop_lem_314 _ _ _ fun j _ =>
      (coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l)).matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (artinGaloisDef_1432 U) (m + 1) ((j : ℕ) + 1) (Z k) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 _ ((R.hφ.comp (W.prop_fld_1460 h)) Unit)
      (R.X.act.convexMeasureDef_370 g (R.X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)) ((j : ℕ) + 1)))) := by
    rw [← h_eq_hyp_9790 k, ← combinatorics_graph_eq_lem_3244 S ok _ h (zmod_iff_lem_54 g _) hj, ← R.val _ (.inl (submodule_eq_lem_286 _ _)),
      R.X.zmod_eq_lem_226 g _ (.inl (submodule_eq_lem_286 _ _)), matrix_linear_eq_lem_4340]
    rfl
  rw [e]
  refine (MatrixLinearNs370.convex_measure_prop_lem_716 _ _).2 ((MatrixLinearNs370.convex_measure_prop_lem_716 _ _).2 ?_)
  exact R.X.sum_mem_lem_1840 (.inl (submodule_eq_lem_286 _ _)) (matrix_linear_prop_lem_2280 _ _ _)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs894

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

theorem matrix_linear_eq_lem_4784 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) (h : SchemesCurvesNs400)
    (a : ℕ) :
    (coreArithmeticDef_270 R h 1 a).up = h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ)
        (coreArithmeticDef_62 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m)) := by
  have one : artin_galois_eq_lem_1890 (R.X.act.convex_measure_eq_lem_6806 1) (R.X.matrixLinearDef_216 a).up = (R.X.matrixLinearDef_216 a).up :=
      FilteredRingGrading.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← MatrixLinearNs850.matrix_linear_eq_lem_11110, ← one]
  exact FilteredRingGrading.ext (funext fun _ => rfl)

theorem matrix_linear_eq_lem_2060 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) (h : SchemesCurvesNs400)
    (a : ℕ) :
    (coreArithmeticDef_270 R h 1 a).deriv_norm_integral_le_lem_2 = h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : MatrixLinearNs806 p m) a) := by
  have one : artin_galois_eq_lem_1890 (R.X.act.convex_measure_eq_lem_6806 1) (R.X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 = (R.X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 :=
      FilteredRingGrading.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (submodule_eq_lem_464 1 a)), ← MatrixLinearNs850.matrix_linear_mem_lem_578, ← one]
  exact FilteredRingGrading.ext (funext fun _ => rfl)

theorem matrix_linear_prop_lem_2250 [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι a} (S.IsMatrixLinearExistsPred624 γ lam ι (coreArithmeticDef_62 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m))) := by
  rw [S.matrix_linear_eq_lem_7706 (Submodule.fg_span_singleton _)]
  refine (S.matrix_linear_eq_lem_4984 hγ (Submodule.fg_span_singleton _)).2.1.convex_measure_prop_lem_1182 fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show polynomial_rings_iff_lem_218 ι v.1 ω = polynomial_rings_iff_lem_218 ι v.1 ω'
  rw [← hc, polynomial_rings_iff_lem_218, MatrixLinearNs370.norm_eq_lem_112]
  exact congrArg (c * ·) (prime_eq_zero_lem_4 (Finset.mem_singleton_self _) e)

theorem matrix_linear_prop_lem_1440 {X : Type} [MulAction MatrixLinearNs370.convexMeasureDef_312 X] {y : X} {n : CombinatoricsGraphNs16}
    (hy : MatrixLinearNs370.ConvexMeasureConeNs26 {n} y)
    (σ : Equiv.Perm CombinatoricsGraphNs16) (g : MatrixLinearNs370.convexMeasureDef_312)
    (hg : ∀ I : Finset CombinatoricsGraphNs16, ConvexMeasureNs106.move g.1 (coreArithmeticDef_826 I) = coreArithmeticDef_826 (I.image σ) ∧
      ConvexMeasureNs106.move g.1 (IsTensorLiouvilleLtPred I) = IsTensorLiouvilleLtPred (I.image σ)) :
    MatrixLinearNs370.ConvexMeasureConeNs26 {σ n} (g • y) := by
  have hB : (MatrixLinearNs370.WittSubspaceNs122.mk g {n}).ArtinGaloisNs2186 (g • y) := by
    show MatrixLinearNs370.ConvexMeasureConeNs26 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (MatrixLinearNs370.WittSubspaceNs122.convex_measure_iff_lem_140 (B := ⟨g, {n}⟩) (B' := MatrixLinearNs370.WittSubspaceNs122.core_arithmetic_le_lem_6 {σ n}) ?_ ?_
      (g • y)).1 hB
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
  have hσ : ∀ k, σ (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c k)) = MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (t k) :=
      fun k => by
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
    show (((g₀.symm ω (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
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
      (∀ b, MatrixLinearNs370.convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y) (V b) = V b) →
          MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_1048 ι (1 : MatrixLinearNs806 p m) c).convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → MatrixLinearNs370.towerBound → ZMod (p ^ (m + 1)))
      (hY : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => Y α ω))
      (hc : ∀ b, MatrixLinearNs370.convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Y) (V b) = V b) (b : B),
      IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R) (Sum.elim Y V) (.inr b)
        (coreArithmeticDef_270 R (matrix_linear_prop_lem_30 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨idealDef_134 p W D S U lam m hU hUI ok R (Sum.elim Y V) (matrix_linear_prop_lem_30 m Y * π) 1 (.inr b) (deriv_norm_eventually_lem Y hY hc) rfl
             (submodule_eq_lem_66 _)
             (carry Y hY hc),
      tm cs core_arithmetic_eq_lem_13686 p W D S U lam m hU hUI ok R (Sum.elim Y V) (matrix_linear_prop_lem_30 m Y * π) 1 (.inr b)
          (deriv_norm_eventually_lem Y hY hc) rfl (submodule_eq_lem_66 _)
        (carry Y hY hc)⟩
  have hV := h_step_hyp_15386 hI Finset.subset_union_left
  have hV' := h_step_hyp_15386 hI' Finset.subset_union_right
  refine ⟨V, deriv_norm_eventually_lem Z IsConvexMeasureExistsPred82 hV, deriv_norm_eventually_lem Z' hZ' hV', fun b => ⟨_, level Z IsConvexMeasureExistsPred82 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset CombinatoricsGraphNs16} {g : MatrixLinearNs370.convexMeasureDef_312}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      MatrixLinearNs370.ConvexMeasureConeNs26 {MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g matrix_eq_zero_lem_168 sub y hy
    rw [mul_smul]
    refine matrix_linear_prop_lem_1440 hy σ π core_arithmetic_exists_lem_1016 g J matrix_eq_zero_lem_168
        (Finset.disjoint_singleton_left.2 fun h => log_eventually_lem_8 b (sub ?_))
    rw [hσ] at h
    exact h
  have up := matrix_linear_prop_lem_2250 S ok.pf lam ι m (c (.inr b))
  have deriv_norm_integral_le_lem_2 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine ConvexMeasureCellNs8.ext ?_ ?_
  · rw [matrix_linear_eq_lem_4784, matrix_linear_eq_lem_4784, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [matrix_linear_eq_lem_2060, matrix_linear_eq_lem_2060, move hI Finset.subset_union_left deriv_norm_integral_le_lem_2,
        move hI' Finset.subset_union_right deriv_norm_integral_le_lem_2]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs302

variable {p m : ℕ}

theorem sum_eq_of_zmod_lem_36 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → IsSubmoduleIffPred42 p m) :
    polynomial_rings_iff_lem_218 ι (∑ k, c k • u k) = fun ω => ∑ k, c k * polynomial_rings_iff_lem_218 ι (u k) ω := by
  funext ω
  let L : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => polynomial_rings_iff_lem_218 ι a ω
      map_add' := fun a b => congrFun (MatrixLinearNs370.zmod_eq_lem_1160 ι a b) ω
      map_smul' := fun r a => congrFun (MatrixLinearNs370.norm_eq_lem_112 ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem sum_zmod_ne_zero_lem_2 {A : Type} [Fintype A] (k : A) : IsCoreArithmeticExistsPred320 A k ≠ 0 := by
  simp [IsCoreArithmeticExistsPred320]

theorem sum_eq_of_zmod_lem_12 {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • convexMeasureDef_40 (j k') : IsSubmoduleIffPred42 p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, convexMeasureDef_40, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem sum_eq_zero_of_zmod_lem {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (sum_zmod_ne_zero_lem_2 k).symm]

theorem matrix_linear_eq_lem_9488 {a b : ℕ} (u : IsSubmoduleIffPred42 p m) (h : b ≠ a) : (convexMeasureDef_476 a u).1 (convexMeasureDef_40 b) = convexMeasureDef_40 b := by
  rw [matrix_linear_eq_lem_12624]
  simp [h]

theorem matrix_linear_eq_lem_13528 {a : ℕ} {u : IsSubmoduleIffPred42 p m} (h : u a = 1) : (convexMeasureDef_476 a u).1 (convexMeasureDef_40 a) = u := by
  rw [matrix_linear_eq_lem_12624]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem submodule_ne_zero_lem_20 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [matrix_linear_eq_lem_120, Submodule.mem_map, zmod_iff_lem_72]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((convexMeasureDef_476 a u).1 x) a = 0
    rw [matrix_linear_eq_lem_12624]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (convexMeasureDef_476 a u).1 w = w; rw [matrix_linear_eq_lem_12624, hw, zero_smul, add_zero]⟩

theorem matrix_linear_eq_lem_1134 {a : ℕ} {u : IsSubmoduleIffPred42 p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [matrix_linear_eq_lem_120, Submodule.mem_map, zmod_iff_lem_72]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((convexMeasureDef_476 a u).1 x) 0 = 0
    rw [matrix_linear_eq_lem_12624]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(convexMeasureDef_476 a (-u)).1 w, ?_, ?_⟩
    · rw [matrix_linear_eq_lem_12624]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (convexMeasureDef_476 a u).1 ((convexMeasureDef_476 a (-u)).1 w) = w
      rw [matrix_linear_eq_lem_12624, matrix_linear_eq_lem_12624]
      simp

variable [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem matrix_linear_eq_lem_6608 (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : IsSubmoduleIffPred42 p m}
    (hu : IsPrimeIffPred22 u) :
    S.IsMatrixLinearExistsPred624 γ lam ι (coreArithmeticDef_62 u) = S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι u) := by
  rw [show coreArithmeticDef_62 u = mvpolyPolyDef_42 u (m + 1) from (matrix_linear_eq_lem_1652 u).symm, S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 hγ hu le_rfl]

end MatrixLinearNs302

open MatrixLinearNs302 in
theorem matrix_linear_eq_lem_4570 : MatrixLinearNs302 := by
  intro core_arithmetic_eq_lem_2186 move polynomial_rings_prop_lem_2038 h_step_hyp_31516 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : IsSubmoduleIffPred42 p m := ∑ k, c k • convexMeasureDef_40 (i k) with h_eq_hyp_6104
  set v' : IsSubmoduleIffPred42 p m := ∑ k, c k • convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) with h_step_hyp_13970
  have core_arithmetic_eq_lem_15176 : v (i l) = 1 := by rw [h_eq_hyp_6104, sum_eq_of_zmod_lem_12, hc]
  have hv' : v' (IsCoreArithmeticExistsPred320 A l) = 1 := by rw [h_step_hyp_13970, sum_eq_of_zmod_lem_12, hc]
  have extend_apply : ∀ k, Function.extend (IsCoreArithmeticExistsPred320 A) (fun k => ι (i k)) id (IsCoreArithmeticExistsPred320 A k) =
      ι (i k) :=
    fun k => (IsCoreArithmeticExistsPred320 A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : CombinatoricsGraphNs16 => (n.1, Function.extend (IsCoreArithmeticExistsPred320 A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (IsCoreArithmeticExistsPred320 A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [MatrixLinearNs370.val_iff_lem_8, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, h_step_hyp_6148, h_step_hyp_59844⟩ := CombinatoricsGraphSwapNs.combinatorics_graph_exists_lem_80 _ _ inj fun _ _ => rfl
  have h_step_hyp_52050 : ∀ k, σ (MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (IsCoreArithmeticExistsPred320 A k)) =
      MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_step_hyp_6148 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_eq_hyp_9790, happ, matrix_linear_mem_of_ideal_lem_42⟩ := convex_measure_eq_lem_6346 σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T h_step_hyp_59844
  let h : MatrixLinearNs370.convexMeasureDef_312 := ⟨h₀, ⟨T, h_eq_hyp_9790⟩⟩
  have h_step_hyp_20834 : ∀ k, MatrixLinearNs370.convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m)) =
      polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (i k)) := by
    intro k
    funext ω
    simp only [polynomial_rings_iff_lem_218, convexMeasureDef_40, MatrixLinearNs370.matrix_linear_eq_lem_716, MatrixLinearNs370.convex_measure_eq_lem_1760, Function.comp_apply, MatrixLinearNs370.artinGaloisDef_50,
      Function.Embedding.refl_apply]
    rw [← h_step_hyp_52050 k, ← happ (h₀.symm ω)]
    simp
  have sumDef_264 : MatrixLinearNs370.convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) v') = polynomial_rings_iff_lem_218 ι v := by
    rw [h_step_hyp_13970, h_eq_hyp_6104, sum_eq_of_zmod_lem_36, sum_eq_of_zmod_lem_36]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_step_hyp_20834 k]
    rfl
  set g : MatrixLinearNs806 p m := convexMeasureDef_476 (IsCoreArithmeticExistsPred320 A l) v'
  have hg0 : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 := matrix_linear_eq_lem_9488 v' (sum_zmod_ne_zero_lem_2 l).symm
  have hg1 : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 :=
      matrix_linear_eq_lem_1134 (sum_zmod_ne_zero_lem_2 l) (by rw [h_step_hyp_13970]; exact sum_eq_zero_of_zmod_lem c)
  have IsConvexMeasureExistsPred82 : ∀ k, MatrixLinearNs370.convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) =
      Function.update (fun k => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) l (polynomial_rings_iff_lem_218 ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [matrix_linear_eq_lem_13528 hv', Function.update_self, sumDef_264]
    · rw [matrix_linear_eq_lem_9488 v' ((IsCoreArithmeticExistsPred320 A).injective.ne hk), Function.update_of_ne hk, h_step_hyp_20834 k]
  have h_step_hyp_21332 : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => Function.update (fun k => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) l
      (polynomial_rings_iff_lem_218 ι v) α ω) := by
    have := (MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_1048 (Function.Embedding.refl ℕ) g (IsCoreArithmeticExistsPred320 A)).convex_measure_eq_lem_1760 h
    convert this using 1
    funext ω α
    rw [← IsConvexMeasureExistsPred82 α]
    rfl
  refine ⟨coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l), ⟨polynomial_rings_prop_lem_2038 p W D S U lam m hU hI ok R _ h g l h_step_hyp_21332 hg0 hg1 IsConvexMeasureExistsPred82,
    h_step_hyp_31516 core_arithmetic_eq_lem_2186 move p W D S U lam m hU hI ok R _ h g l h_step_hyp_21332 hg0 hg1 IsConvexMeasureExistsPred82⟩, ?_, ?_⟩
  · change h • artin_galois_eq_lem_1890 R.hφ (R.X.a g • (R.X.matrixLinearDef_216 (IsCoreArithmeticExistsPred320 A l)).up) = _
    rw [MatrixLinearNs850.matrix_linear_eq_lem_11110, R.X.matrix_linear_eq_lem_3236 g (.inl (Submodule.fg_span_singleton _)), coreArithmeticDef_62, submodule_eq_lem_10,
        Set.image_singleton,
      matrix_linear_eq_lem_13528 hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          matrix_linear_eq_lem_6608 S ok.pf lam _ (zmod_eq_lem_702 hv'),
      matrix_linear_eq_lem_6608 S ok.pf lam _ (zmod_eq_lem_702 core_arithmetic_eq_lem_15176),
          (S.convex_measure_le_lem_3974 ok.pf le_rfl).eqv h _ (matrix_linear_eq_lem_4522 (zmod_eq_lem_702 hv')), sumDef_264]
  · change h • artin_galois_eq_lem_1890 R.hφ (R.X.a g • (R.X.matrixLinearDef_216 (IsCoreArithmeticExistsPred320 A l)).deriv_norm_integral_le_lem_2) = _
    have hneg : h • MatrixLinearNs370.convexMeasureDef_424 W {IsCoreArithmeticIffPred60 p m (Function.Embedding.refl ℕ) (IsCoreArithmeticExistsPred320 A l)} =
        MatrixLinearNs370.convexMeasureDef_424 W {IsCoreArithmeticIffPred60 p m ι (i l)} := by
      have e := MatrixLinearNs370.WittSubspaceNs122.convex_measure_eq_lem_6070 (W := W)
          (B := ⟨h, {IsCoreArithmeticIffPred60 p m (Function.Embedding.refl ℕ) (IsCoreArithmeticExistsPred320 A l)}⟩)
        (B' := MatrixLinearNs370.WittSubspaceNs122.core_arithmetic_le_lem_6 {IsCoreArithmeticIffPred60 p m ι (i l)}) (by
          show ConvexMeasureNs106.move h₀ (IsTensorLiouvilleLtPred _) = ConvexMeasureNs106.move (1 : Equiv.Perm towerBound) (IsTensorLiouvilleLtPred _)
          rw [(matrix_linear_mem_of_ideal_lem_42 _).2, Finset.image_singleton, ConvexMeasureNs106.ideal_eq_lem_112]
          exact congrArg (fun n => IsTensorLiouvilleLtPred ({n} : Finset CombinatoricsGraphNs16)) (h_step_hyp_52050 l))
      simpa [MatrixLinearNs370.WittSubspaceNs122.mvpoly_poly_eq_lem_14, MatrixLinearNs370.WittSubspaceNs122.core_arithmetic_le_lem_6] using e
    rw [MatrixLinearNs850.matrix_linear_mem_lem_578, R.X.matrix_linear_eq_lem_3236 g (.inr (submodule_eq_lem_464 1 _)), submodule_ne_zero_lem_20,
        R.val _ (.inr (submodule_eq_lem_464 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (IsCoreArithmeticExistsPred320 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, MatrixLinearNs370.convex_measure_eq_lem_3814, smul_comm h lam,
      (S.convex_measure_le_lem_4352 ok.pf lam (m + 1)).eqv h _ (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532), h_step_hyp_20834 l, hneg]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end
