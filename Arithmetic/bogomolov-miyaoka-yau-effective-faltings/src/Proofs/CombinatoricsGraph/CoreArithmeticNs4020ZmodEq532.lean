import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CombinatoricsGraphNs634

theorem zmod_eq_lem_532 {N n : ℕ} [NeZero N] {Δ : Type} {E : towerBound → Fin n → ZMod N} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E)
    (hi : Indep E Z) : ∃ E' : towerBound → Fin (n + 1) → ZMod N, MatrixLinearNs1134 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod N) (hE.1.mvpoly_poly_eq_lem_28 hi.2.1)
  have hFE : Indep F E := hFi.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 F) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E Z)
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E F) := convex_measure_iff_lem_102.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (mvpoly_poly_eq_lem_28 E F) Z := (hFi.convex_measure_eq_lem_18 hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (mvpoly_poly_eq_lem_28 E F ω), CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z), fun ω a => ?_⟩
  simp [e, mvpoly_poly_eq_lem_28]

end CombinatoricsGraphNs634

theorem combinatorics_graph_subset_lem_6 (h_step_hyp_18666 : CoreArithmeticNs3904) (h_step_hyp_8724 : CoreArithmeticNs2918) : CombinatoricsGraphNs634 := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq norm_le_lem_540 hη hI hu hA hk hlk core_arithmetic_eq_lem_15176 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.coreArithmeticDef_324 i).1]
      exact hI i (by omega)
    · rw [(c.coreArithmeticDef_324 i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, ConvexMeasureConeNs2 (IsPrimeLePred116 I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).core_arithmetic_eq_lem_22754 (v a)).mono hsub).core_arithmetic_eq_lem_90).2 ω ω' e
  have h_step_hyp_54798 : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have h_le_hyp_15204 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    h_step_hyp_54798 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨convex_measure_eq_lem_7566 (convex_measure_prop_of_inj_zmod_lem h_le_hyp_15204 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', h_exp_le_hyp_114, hi', h_step_hyp_6646⟩ := CombinatoricsGraphNs634.zmod_eq_lem_532 hE hi
  have hf : IsConvexMeasureEqPred184 (fun ω (a : Fin (n + 1)) => matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) (IsPrimeLePred116 I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, Chain2.X, artinGaloisDef_50, IsPrimeLePred116] at h ⊢
    rw [h]
  have h_step_hyp_398 : MatrixLinearNs1134 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) := (ConvexMeasureNs506.shift h_exp_le_hyp_114 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) (IsPrimeLePred116 I) := (ConvexMeasureNs506.shift h_exp_le_hyp_114 hi' hf).2
  have s0 : zmodZmodDef_258 E' i 0 = E := by
    funext ω a
    simp [zmodZmodDef_258, h_step_hyp_6646]
  have h_step_hyp_57694 : zmodZmodDef_258 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) i 0 =
      fun ω a => E ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω := by
    funext ω a
    simp [zmodZmodDef_258, h_step_hyp_6646]
  have ht : 0 < t := by linarith [hN.artinGaloisDef_934.2.1]
  have one := h_step_hyp_18666 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_hyp_54798 h_exp_le_hyp_114 hi' label
  have two := h_step_hyp_18666 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_hyp_54798 h_step_hyp_398 hi'' label
  rw [s0] at one
  rw [h_step_hyp_57694] at two
  have IsSumZmodLePred8 := sum_le_lem_792 p h_le_hyp_15204
    (fun a => IsConvexMeasureLePred18 L n (zmodZmodDef_258 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => IsConvexMeasureLePred18 L n (zmodZmodDef_258 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_step_hyp_8724 L c i (v a) hN hP hq norm_le_lem_540 hI hu hA (core_arithmetic_eq_lem_15176 a) h_exp_le_hyp_114 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) (fun a =>
        IsConvexMeasureLePred18 L n (zmodZmodDef_258 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) (fun a =>
        IsConvexMeasureLePred18 L n (zmodZmodDef_258 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ core_arithmetic_exists_lem_758]
    exact IsSumZmodLePred8.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.artinGaloisDef_934.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end Arithmetic2.E.CoreArithmeticNs4020
