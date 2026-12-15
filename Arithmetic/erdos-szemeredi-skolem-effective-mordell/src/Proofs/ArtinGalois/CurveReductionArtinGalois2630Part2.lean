module
public import Proofs.ArtinGalois.CurveReductionSumExistsPrime
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs182
public import Proofs.ArtinGalois.CurveReductionArtinGalois2856

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem CoreArithmeticNs970.ArtinGaloisNs2492.artin_galois_prop_lem_2630 {s : ArtinGaloisNs502} {φ A : Type} [CommRing A] {t : CoreArithmeticNs970 s φ A}
    {c : CoreArithmeticNs3926 s φ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} (h : t.ArtinGaloisNs2492 c) (hs : s.CoreArithmeticNs3446 (G^[i] b))
    (hc : c.CoreArithmeticNs3446 (G^[i] b)) (IsPolyCoeffNatDegLePred6 : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 A) (G^[i] b)) :
    WittSubspaceNs182 (G^[i + 20] b) (t.core_arithmetic_le_lem_12 c) (t.sumDef_10 c) := by
  classical
  set K₀ := Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822 with hK₀
  obtain ⟨D, hD, hDf⟩ := CoreArithmeticNs3828.ArtinGaloisNs2492.sum_exists_of_prime_lem_2 hG h.base h.classes IsPolyCoeffNatDegLePred6.classes
  have hk : s.σ.coreArithmeticDef_362 + c.A + 13 + D * (3 + K₀) ≤ G^[i + 20] b := by
    have hF : Fintype.card (CoreArithmeticStruct444 s.σ.g) ≤ G^[i + 11] b :=
      Fintype.card_eq_nat_card.trans_le (card_le_lem_760 hG hs.model.genus)
    have hT : s.coreArithmeticDef_822 ≤ G^[i + 11] b := hG.up (hs.deg_le_lem_70 hG) (by omega)
    have hK : K₀ ≤ G^[i + 12] b := hG.tensor_liouville_le_lem_8 hF hT
    have h3 : 3 + K₀ ≤ G^[i + 13] b := hG.log_le_lem_14 (hG.combinatorics_graph_le_lem_30 (i := i + 10) (by norm_num)) hK
    have h_ne_zero_hyp_1494 : D * (3 + K₀) ≤ G^[i + 14] b := hG.tensor_liouville_le_lem_8 (hG.up hD (by omega)) h3
    have hP : s.σ.coreArithmeticDef_362 ≤ G^[i + 14] b := hG.up (hs.model.core_arithmetic_le_lem_2126 hG) (by omega)
    have hA : c.A ≤ G^[i + 14] b := hG.up hc.matrixLinearDef_136 (by omega)
    have h₁ : s.σ.coreArithmeticDef_362 + c.A ≤ G^[i + 15] b := hG.log_le_lem_14 hP hA
    have h₂ : s.σ.coreArithmeticDef_362 + c.A + 13 ≤ G^[i + 16] b :=
      hG.log_le_lem_14 h₁ (hG.combinatorics_graph_le_lem_30 (i := i + 13) (by norm_num))
    have h₃ : s.σ.coreArithmeticDef_362 + c.A + 13 + D * (3 + K₀) ≤ G^[i + 17] b :=
      hG.log_le_lem_14 h₂ (hG.up h_ne_zero_hyp_1494 (by omega))
    exact hG.up h₃ (by omega)
  refine WittSubspaceNs182.mono ?_ hk
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩
  intro p _ hp x₀
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, j, hM, hj, hj', hmp⟩ := artin_galois_le_lem_446 (n := 4) (by norm_num) hp3
  have hg := s.σ.two_le
  let w : CoreArithmeticNs88 s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  have hC : ∀ x : ArtinGaloisNs1010 p A, Nonempty (IsMvpolyPolyInfPlaceExistsPred4 (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).base.core) := fun x =>
    (h.map x.combinatoricsGraphDef_30).base.core.matrix_linear_nonempty_lem_16 (matrix_linear_eq_lem_13626 _ (by omega))
  let CoreArithmeticNs2664 : ∀ x : ArtinGaloisNs1010 p A, IsMvpolyPolyInfPlaceExistsPred4 (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).base.core := fun x => (hC x).some
  have hf : ∀ x : ArtinGaloisNs1010 p A, submoduleDef_316 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs2664 x).ξ 4 ≤
      Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) (Set.range ((t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artinGaloisDef_674 (CoreArithmeticNs2664 x))) :=
    fun x =>
    (h.map x.combinatoricsGraphDef_30).base.submodule_le_lem_184 (CoreArithmeticNs2664 x) (CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le)
  have hα : ∀ x : ArtinGaloisNs1010 p A, ∀ f, ArtinGaloisNs2106 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs2664 x).ξ ((t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artinGaloisDef_674 (CoreArithmeticNs2664 x))
      (fun a => if a = c.pivot then 1 else 0) ((t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1522 c (CoreArithmeticNs2664 x) f) := fun x f =>
    (h.map x.combinatoricsGraphDef_30).artin_galois_eq_lem_196 (CoreArithmeticNs2664 x) f
  have hη : submoduleDef_316 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs2664 x₀).ξ j ≤ Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
      (Set.range fun a => (t.schemesCurvesDef_528 x₀.combinatoricsGraphDef_30).base.matrixLinearDef_150 (CoreArithmeticNs2664 x₀) ⟨w, a⟩) :=
    (h.map x₀.combinatoricsGraphDef_30).base.submodule_le_lem_184 (CoreArithmeticNs2664 x₀) w
  have h_step_hyp_48218 := (t.schemesCurvesDef_528 x₀.combinatoricsGraphDef_30).base.matrix_linear_mem_lem_2204 (CoreArithmeticNs2664 x₀) ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : MatrixLinearNs370.AlgClosureLoc6 p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, coeff_ne_zero_of_val_lem⟩ := ArtinGaloisNs2106.prod_exists_of_submodule_lem
    ((t.schemesCurvesDef_528 x₀.combinatoricsGraphDef_30).base.artin_galois_eq_lem_6484 (CoreArithmeticNs2664 x₀))
    ((t.schemesCurvesDef_528 x₀.combinatoricsGraphDef_30).base.matrix_linear_le_lem_1288 (CoreArithmeticNs2664 x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) h_step_hyp_48218 hδ
  let Φ : PrimePrimeStruct2 p A := fun x => sumDef_82 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs2664 x).ξ
    (((∏ n, (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artinGaloisDef_674 (CoreArithmeticNs2664 x) (τ n)) *
      (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).base.matrixLinearDef_150 (CoreArithmeticNs2664 x) ⟨w, a⟩) • (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1522 c (CoreArithmeticNs2664 x) f₀ ^ p)
  refine ⟨Φ, coeff_ne_zero_of_val_lem, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q h_step_hyp_63258 hQ using fun l => hDf p f (c.line f l) (c.core_arithmetic_eq_lem_3954 f l) (c.artinGaloisDef_1042 p f l τ ⟨w, a⟩)
  have IsConvexMeasureExistsPred82 : t.classes.core_arithmetic_le_lem_12 c.toCoreArithmeticStruct222 t.base f ⊆ t.core_arithmetic_le_lem_12 c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have h_step_hyp_24042 : ∀ z ∈ t.core_arithmetic_le_lem_12 c f, IsWittSubspaceLtPred p z ∈ wittSubmoduleWittDef_2 p (t.core_arithmetic_le_lem_12 c f) 1 := fun z hz => submodule_mem_lem_422 hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      wittSubmoduleWittDef_2 p (t.core_arithmetic_le_lem_12 c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.artinGaloisDef_1042 p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.card_sum_le_lem_2 p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.artinGaloisDef_1042 p f l τ ⟨w, a⟩ i + 1)
    · exact submodule_le_lem_70 IsConvexMeasureExistsPred82 (by omega) (((h_step_hyp_63258 l) _).1 hi)
    · rw [((h_step_hyp_63258 l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨IsWittSubspaceLtPred p (t.base.abs_eq_lem_636 ^ c.ε f) ^ r * (∏ n, IsWittSubspaceLtPred p (t.θ f (τ n))) *
      ∑ l, IsWittSubspaceLtPred p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : IsWittSubspaceLtPred p (t.base.abs_eq_lem_636 ^ c.ε f) ^ r ∈ wittSubmoduleWittDef_2 p (t.core_arithmetic_le_lem_12 c f) (r * 1) :=
      witt_subspace_eq_of_witt_abs_lem (h_step_hyp_24042 _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, IsWittSubspaceLtPred p (t.θ f (τ n)) ∈ wittSubmoduleWittDef_2 p (t.core_arithmetic_le_lem_12 c f) (∑ _n : Fin m, 1) :=
      card_prod_mem_lem_12 _ fun n _ => h_step_hyp_24042 _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, IsWittSubspaceLtPred p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
        wittSubmoduleWittDef_2 p (t.core_arithmetic_le_lem_12 c f) (p * 1 + D * (m + 1 + p + p * K₀ + 1)) :=
      Submodule.sum_mem _ fun l _ =>
        witt_subspace_mem_lem_228 (witt_subspace_eq_of_witt_abs_lem (h_step_hyp_24042 _ (Set.mem_union_right _ ⟨l, rfl⟩)) p) (hcoeff l)
    refine submodule_le_lem_70 subset_rfl ?_ (witt_subspace_mem_lem_228 (witt_subspace_mem_lem_228 h1 h2) h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hN : D * (m + 1 + p + p * K₀ + 1) ≤ D * (3 + K₀) * p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)
    nlinarith
  · funext x
    have hx := (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).base.artin_galois_eq_lem_6484 (CoreArithmeticNs2664 x)
    have hmono := prod_mem_lem_370 (k := MatrixLinearNs370.AlgClosureLoc6 p) (x := (CoreArithmeticNs2664 x).ξ) (n := 4) (j := j)
      (f := fun n => (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artinGaloisDef_674 (CoreArithmeticNs2664 x) (τ n))
      (fun n => (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).base.matrix_linear_mem_lem_2204 (CoreArithmeticNs2664 x) ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, τ n⟩)
      ((t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).base.matrix_linear_mem_lem_2204 (CoreArithmeticNs2664 x) ⟨w, a⟩)
    have h4 : 4 * m + j + p = p * 4 + 1 := hM
    have h_step_hyp_6248 : (t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).sumDef_10 c f = x.combinatoricsGraphDef_30 (t.sumDef_10 c f) := by
      simp only [CoreArithmeticNs970.sumDef_10, CoreArithmeticNs970.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, map_mul, map_pow]
    change sumDef_82 _ _ _ = _
    rw [ArtinGaloisNs2106.artin_galois_eq_of_submodule_lem_10 hx h4 (hf x) (hα x f₀) (hα x f) hmono,
      (h.map x.combinatoricsGraphDef_30).artin_galois_prop_of_prime_prod_lem (CoreArithmeticNs2664 x) f τ ⟨w, a⟩ (show 6 ≤ j by omega) (show j ≤ 9 by omega)
        (show 4 * m + j + p = p * 4 + 1 from hM) hr (fun l => hQ l x (CoreArithmeticNs2664 x)), h_step_hyp_6248]
    have hL : ∀ z, IsWittSubspaceLtPred p z x = x.combinatoricsGraphDef_30 z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl


end Arithmetic2.CurveReduction
