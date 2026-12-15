import Proofs.PolynomialRings.ConvexMeasureNs386MatrixLinearLe
import Proofs.MatrixLinear.ConvexMeasureNs386MatrixLinearNs100
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.ComplexAnalytic.ComplexAnalyticNs6AbsEq1334

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix Complex PureShimura Filter Topology CoreArithmeticNs3622 MixedShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.MatrixLinearNs1428 (sym mvpolyPolySuppDef_10 matrixLinearDef_920 matrix_eq_lem_2478 core_arithmetic_eq_lem_766)
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {x z : B.P r} {l : B.L r} {γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} {δ : matrixLinearDef_768 B.D.n}

structure MvpolyPolyStruct30 : Prop where
  (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred162) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.MatrixLinearNs1428.IsDiffOnDiffNormLePred8) (val_fld_3720 : OptimalSubvarieties.MatrixLinearNs1428.IsAnalyticNormAbsExistsPred2) (matrix_linear_le_lem_562 : OptimalSubvarieties.MatrixLinearNs1428.IsDerivInjExistsPred8) (core_arithmetic_eq_lem_23120 : OptimalSubvarieties.MatrixLinearNs1428.IsDiscrFinrankLogExistsPred22) (val_fld_4138 : OptimalSubvarieties.MatrixLinearNs1428.IsDerivInjAbsExistsPred)
variable (M) in
structure MatrixLinearNs556 (W : Set (B.P r)) (G : ComplexAnalyticNs6.CoreArithmeticNs1034) (Φ : ComplexAnalyticNs6.complexAnalyticDef_90 G → B.P r) (π : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G →* MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n) : Prop where
  convex_eq_lem_2 : Convex ℝ G.X
  im : Φ '' G.X = W ∧ W ⊆ B.X r
  IsMatrixLinearLePred72 : ∀ h, h ∈ π.range ↔ (h.1 ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M ∧ h.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ matrix_linear_eq_lem_120 h.1 h.2 z ∈ W
  matrix_linear_eq_lem_6810 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => diff_deriv_eq_lem (Φ v)) v ∧ Function.Injective (fderiv ℂ (fun v => diff_deriv_eq_lem (Φ v)) v) ∧
    ∀ h, Φ (ComplexAnalyticNs6.complexAnalyticDef_36 h v) = matrix_linear_eq_lem_120 (π h).1 (π h).2 (Φ v)
  matrix_linear_prop_lem_1924 : ∀ K ⊆ B.X r, IsCompact K → ∃ K' ⊆ G.X ∩ Φ ⁻¹' abelian_heights_le_lem_94 M K, IsCompact K' ∧ ∀ v ∈ G.X, ∀ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M,
    matrix_linear_eq_lem_120 γ δ (Φ v) ∈ K → ∃ h, ComplexAnalyticNs6.complexAnalyticDef_36 h v ∈ K'
theorem cont_mem_lem_16 (h : z ∈ submoduleAbsDef l x) : z ∈ B.X r := matrix_linear_mem_lem_1662 h.1.1 h.2.1
theorem cont_exists_lem_14 (y : CoreArithmeticStruct38) : ContinuousOn diff_deriv_eq_lem (B.X r) := continuousOn_pi.2 (Sum.rec
  (fun i => (continuous_fst.matrix_elem i.1 i.2).continuousOn)
  fun i => continuousOn_pi.1 ((y.val_fld_2438 B.D).1.comp continuousOn_snd fun _ m => m.2) i)
theorem split (c : ComplexAnalyticNs6.ComplexAnalyticNs30 B.D) : ∃ (L₁ : _ →L[ℂ] MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_90 (g + r)) (L₂ : _ →L[ℂ] Fin c.N → ℂ) (R : _ × _ →L[ℂ] _),
    ∀ z ∈ B.X r, L₁ (diff_deriv_eq_lem z) = mvpolyPolySuppDef_10 z.1 ∧ L₂ (diff_deriv_eq_lem z) = c.cd z.2 ∧ R (mvpolyPolySuppDef_10 z.1, c.cd z.2) = diff_deriv_eq_lem z := by
  obtain ⟨L, h⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ fun p => Sum.inl p.1),
    LinearMap.toContinuousLinearMap (L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr), LinearMap.toContinuousLinearMap (LinearMap.pi (Sum.elim
      (fun p : OptimalSubvarieties.EuclideanPlaneR2 (g + r) => entryLinearMap ℂ ℂ p.1 p.2 ∘ₗ matrixLinearDef_920 ∘ₗ .fst ℂ _ _) fun i => .proj i ∘ₗ c.B.mulVecLin ∘ₗ .snd ℂ _ _)),
    fun z m => ⟨rfl, (congrArg L (c.bij.2 _ m.2).2.2).symm.trans (LinearMap.congr_fun h _), funext (Sum.rec
      (fun p => congrFun (congrFun (matrix_eq_lem_2478 m.1.1) p.1) p.2) (congrFun (c.bij.2 _ m.2).2.2))⟩⟩
variable (a : CoreArithmeticStruct268)
include a
theorem artin_galois_ne_zero_of_matrix_det_lem (h : OptimalSubvarieties.MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (m : T ∈ OptimalSubvarieties.absDef_574 g r) : (MatrixLinearNs2372.den γ.1 T).det ≠ 0 := by
  obtain ⟨-, γ₀, -, -, e, -⟩ := (a.l.val_fld_346 g r).2.2.1 γ h
  rw [(a.l.val_fld_1226 g r).2.2.1 γ h, ← e]
  exact (((a.G.f.val_fld_4024 g).2.1 γ₀).2 _ m.2).1
variable (y : CoreArithmeticStruct38)
include y
theorem convex_measure_iff_lem_136 (h : γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (h' : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) (m : z ∈ B.X r) : matrix_linear_eq_lem_120 γ δ z ∈ B.X r :=
  ⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l h) m.1, (((y.lv _ M).1 δ).1 h').1.2.le ⟨_, m.2, rfl⟩⟩
omit y in
theorem convex_measure_iff_lem_314 (h : γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (m : z ∈ B.X r) : z ∈ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef l x ↔ matrix_linear_eq_lem_120 γ⁻¹ δ⁻¹ z ∈ submoduleAbsDef l x :=
  ⟨fun ⟨_, u, e⟩ => by rwa [← e, norm_exists_lem_180 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l h) _ (cont_mem_lem_16 u)],
    fun u => ⟨_, u, by simpa only [inv_inv] using norm_exists_lem_180 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l (inv_mem h)) δ⁻¹ m⟩⟩
theorem convex_measure_mem_lem_358 (j : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred162) (h : γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (h' : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) : ∃ ψ : _ → OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ,
    ∀ z ∈ B.X r, AnalyticAt ℂ ψ (diff_deriv_eq_lem z) ∧ ψ (diff_deriv_eq_lem z) = diff_deriv_eq_lem (matrix_linear_eq_lem_120 γ δ z) := by
  obtain ⟨c, -⟩ := y.norm_exists_lem_134 B.D
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) c
  refine ⟨fun u => R (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ (L₁ u), c.cd (arithmeticAction δ (c.pt (L₂ u)))), fun z m => ⟨(R.analyticAt _).comp (.prod
    (((j _ _).2 γ ((matrix_eq_lem_2478 m.1.1).symm ▸ artin_galois_ne_zero_of_matrix_det_lem a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l h) m.1)).1.comp_of_eq (L₁.analyticAt _) (s z m).1)
    ((c.artin_galois_prop_lem_1672 δ (((y.lv _ M).1 δ).1 h').1 _ (c.bij.2 _ m.2).1).comp_of_eq (L₂.analyticAt _) (s z m).2.1)), ?_⟩⟩
  simp only [(s z m).1, (s z m).2.1, (c.bij.2 _ m.2).2.1, MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36, matrix_eq_lem_2478 m.1.1]
  exact (s _ (convex_measure_iff_lem_136 a y h h' m)).2.2
variable (M) in
def artin_galois_exists_of_submodule_lem (W : Set (B.P r)) : Subgroup (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n) where
  carrier := {h | (h.1 ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M ∧ h.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ matrix_linear_eq_lem_120 h.1 h.2 z ∈ W}
  one_mem' := ⟨⟨one_mem _, one_mem _⟩, fun z _ => (submodule_eq_lem_66 z).symm.subst (motive := fun u => z ∈ W ↔ u ∈ W) .rfl⟩
  mul_mem' := fun u v => ⟨⟨mul_mem u.1.1 v.1.1, mul_mem u.1.2 v.1.2⟩, fun z m => ((v.2 z m).trans (u.2 _ (convex_measure_iff_lem_136 a y v.1.1 v.1.2 m))).trans
    (by rw [← submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l v.1.1) (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u.1.1) _ _ m]; rfl)⟩
  inv_mem' := fun u => ⟨⟨inv_mem u.1.1, inv_mem u.1.2⟩, fun z m => ((u.2 _ (convex_measure_iff_lem_136 a y (inv_mem u.1.1) (inv_mem u.1.2) m)).trans
    (by rw [← submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l (inv_mem u.1.1)) (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u.1.1) _ _ m, mul_inv_cancel, mul_inv_cancel, submodule_eq_lem_66])).symm⟩
theorem polynomial_rings_eq_lem_2166 (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (j : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred162) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (n : ArtinGaloisNs1668 l x) :
    ∃ G Φ π, MatrixLinearNs556 M (submoduleAbsDef l x) G Φ π := by
  obtain ⟨m, ch, V₀, V, φ, -, A, -, s⟩ := finrank_eq_lem_22 a y d (matrix_linear_mem_lem_1662 n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  obtain ⟨Ω, Φ, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704, core_arithmetic_le_lem_6436, core_arithmetic_le_lem_3714, b, core_arithmetic_le_lem_4550⟩ := A.artin_galois_eq_lem_7100 w k
  rw [← e] at core_arithmetic_le_lem_1704
  obtain ⟨ψ, p⟩ := A.IsSuppAbsLePred
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun u e => core_arithmetic_le_lem_3714 0 core_arithmetic_le_lem_1400
    (((log_card_sum_le_lem (core_arithmetic_le_lem_6436 0 core_arithmetic_le_lem_1400) (poly_eq_lem_2 0 u) (by simp)).unique ((hasDerivAt_const 0 (diff_deriv_eq_lem x)).congr_of_eventuallyEq (.of_forall fun q =>
      congrArg diff_deriv_eq_lem ((core_arithmetic_le_lem_4550 _ x A.mem).2 (A.zero.trans (show Fintype.linearCombination ℂ b _ = 0 by simp [e]).symm)).2))).trans
        (map_zero _).symm))
  have core_arithmetic_le_lem_4728 : ∀ v ∈ Ω, Φ v ∈ submoduleAbsDef l x := fun v m => core_arithmetic_le_lem_1704.le ⟨v, m, rfl⟩
  have core_arithmetic_le_lem_2850 : ∀ v ∈ Ω, L (ψ (diff_deriv_eq_lem (Φ v))) = v := fun v m => by
    rw [(p _ (cont_mem_lem_16 (core_arithmetic_le_lem_4728 v m))).2, (core_arithmetic_le_lem_4550 v _ (cont_mem_lem_16 (core_arithmetic_le_lem_4728 v m))).1 ⟨m, rfl⟩]; exact LinearMap.congr_fun hL v
  have core_arithmetic_le_lem_3670 : ∀ z ∈ submoduleAbsDef l x, L (ψ (diff_deriv_eq_lem z)) ∈ Ω ∧ Φ (L (ψ (diff_deriv_eq_lem z))) = z := fun z m => by
    obtain ⟨v, m', rfl⟩ := core_arithmetic_le_lem_1704.ge m
    rw [core_arithmetic_le_lem_2850 v m']; exact ⟨m', rfl⟩
  have core_arithmetic_le_lem_3792 := fun (h : artin_galois_exists_of_submodule_lem M a y (submoduleAbsDef l x)) v m => core_arithmetic_le_lem_3670 _ ((h.2.2 _ (cont_mem_lem_16 (core_arithmetic_le_lem_4728 v m))).1 (core_arithmetic_le_lem_4728 v m))
  have matrix_linear_eq_lem_6810 : ∀ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ ρ : _ → Fin (finrankDef_12 l x) → ℂ, ∀ z ∈ B.X r, AnalyticAt ℂ ρ (diff_deriv_eq_lem z) ∧
      ρ (diff_deriv_eq_lem z) = L (ψ (diff_deriv_eq_lem (matrix_linear_eq_lem_120 γ δ z))) := fun γ u δ v =>
    let ⟨ρ, h⟩ := convex_measure_mem_lem_358 a y j u v
    ⟨fun q => L (ψ (ρ q)), fun z m => ⟨((LinearMap.toContinuousLinearMap L).analyticAt _).comp
      ((p _ (convex_measure_iff_lem_136 a y u v m)).1.comp_of_eq (h z m).1 (h z m).2), congrArg (L ∘ ψ) (h z m).2⟩⟩
  let G : ComplexAnalyticNs6.CoreArithmeticNs1034 := ⟨_, Empty, artin_galois_exists_of_submodule_lem M a y (submoduleAbsDef l x), Ω, fun h v => L (ψ (diff_deriv_eq_lem (matrix_linear_eq_lem_120 h.1.1 h.1.2 (Φ v)))), 1, 1, 1, 1, matrix_linear_le_lem_2040, fun v m =>
    ⟨(congrArg (L ∘ ψ ∘ diff_deriv_eq_lem) (submodule_eq_lem_66 _)).trans (core_arithmetic_le_lem_2850 v m), fun h => ⟨(core_arithmetic_le_lem_3792 h v m).1,
      let ⟨ρ, k⟩ := matrix_linear_eq_lem_6810 _ h.2.1.1 _ h.2.1.2
      ((k _ (cont_mem_lem_16 (core_arithmetic_le_lem_4728 v m))).1.comp (f := fun v => diff_deriv_eq_lem (Φ v)) (core_arithmetic_le_lem_6436 v m)).congr ((matrix_linear_le_lem_2040.eventually_mem m).mono fun v m =>
        (k _ (cont_mem_lem_16 (core_arithmetic_le_lem_4728 v m))).2), fun h' => by
      rw [(core_arithmetic_le_lem_3792 h v m).2, ← submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l h.2.1.1) (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l h'.2.1.1) _ _ (cont_mem_lem_16 (core_arithmetic_le_lem_4728 v m))]; rfl⟩⟩,
    one_mul _, one_mul _⟩
  refine ⟨G, Φ, Subgroup.subtype _, polynomial_rings_le_lem_1078, ⟨core_arithmetic_le_lem_1704, fun _ => cont_mem_lem_16⟩, Subgroup.ext_iff.1 (Subgroup.range_subtype _), fun v m => ⟨core_arithmetic_le_lem_6436 v m, core_arithmetic_le_lem_3714 v m, fun h =>
    (congrArg Φ (ComplexAnalyticNs6.complex_analytic_eq_lem_334 (g := G) h m)).trans (core_arithmetic_le_lem_3792 h v m).2⟩, fun K s k => ?_⟩
  have f := (lc g r B M l x M0 n K s k).1
  choose! β u δ v e using fun Z (h : Z ∈ {Z | (∃ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, Z = matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef l x) ∧ (Z ∩ K).Nonempty}) => h.1
  have core_arithmetic_le_lem_5312 := fun Z h z m => (Set.ext_iff.1 (e Z h) z).trans (convex_measure_iff_lem_314 a (u Z h) m)
  refine ⟨⋃ Z ∈ _, (fun z => L (ψ (diff_deriv_eq_lem (matrix_linear_eq_lem_120 (β Z)⁻¹ (δ Z)⁻¹ z)))) '' (Z ∩ K), Set.iUnion₂_subset fun Z h => Set.image_subset_iff.2
    fun z m => ?_, f.isCompact_biUnion fun Z h => IsCompact.image_of_continuousOn ?_ ?_, fun w m γ' u' δ' v' q => ?_⟩
  · have := core_arithmetic_le_lem_3670 _ ((core_arithmetic_le_lem_5312 Z h z (s m.2)).1 m.1)
    exact ⟨this.1, _, inv_mem (u Z h), _, inv_mem (v Z h), z, m.2, this.2⟩
  · obtain ⟨η, -, -, -, t⟩ := (t g r B).1 _ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l (u Z h)) _ (core_arithmetic_le_lem_6248 y.lv _ LinearRecurrenceNs110 (v Z h))
    obtain ⟨l', -, -, -, t⟩ := t l
    rw [e Z h, (t x n).2.2.1]
    exact k.of_isClosed_subset (lc g r B M l' _ M0 (t x n).1 K s k).2 Set.inter_subset_right
  · obtain ⟨ρ, k⟩ := matrix_linear_eq_lem_6810 _ (inv_mem (u Z h)) _ (inv_mem (v Z h))
    exact ContinuousOn.congr (f := fun z => ρ (diff_deriv_eq_lem z)) (fun z m => (k z (s m.2)).1.continuousAt.comp_continuousWithinAt
      ((cont_exists_lem_14 y z (s m.2)).mono fun _ m => s m.2)) fun z m => (k z (s m.2)).2.symm
  · have h : matrix_linear_eq_lem_120 γ' δ' '' submoduleAbsDef l x ∈ {Z | (∃ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, Z = matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef l x) ∧ (Z ∩ K).Nonempty} :=
      ⟨⟨γ', u', δ', v', rfl⟩, _, ⟨_, core_arithmetic_le_lem_4728 w m, rfl⟩, q⟩
    have mu := fun z m => submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u') (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l (inv_mem (u _ h))) δ' (δ (matrix_linear_eq_lem_120 γ' δ' '' submoduleAbsDef l x))⁻¹ (x := z) m
    refine ⟨⟨(_, _), ⟨mul_mem (inv_mem (u _ h)) u', mul_mem (inv_mem (v _ h)) v'⟩, fun z m => ?_⟩,
      Set.mem_biUnion h ⟨_, ⟨⟨_, core_arithmetic_le_lem_4728 w m, rfl⟩, q⟩, by rw [ComplexAnalyticNs6.complex_analytic_eq_lem_334 (g := G) _ m]; simp only [G, mu _ (cont_mem_lem_16 (core_arithmetic_le_lem_4728 w m))]⟩⟩
    rw [mu z m, ← core_arithmetic_le_lem_5312 _ h _ (convex_measure_iff_lem_136 a y u' v' m), convex_measure_iff_lem_314 a u' (convex_measure_iff_lem_136 a y u' v' m), norm_exists_lem_180 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u') _ m]
end MixedShimura.ConvexMeasureNs386
