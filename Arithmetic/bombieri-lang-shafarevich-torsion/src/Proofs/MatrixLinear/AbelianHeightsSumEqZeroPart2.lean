module
public import Proofs.CoreArithmetic.AbelianHeightsAbs216
public import Proofs.CombinatoricsGraph.AbelianHeightsNormProdEqPart2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

theorem sum_eq_zero_of_submodule_lem_6 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (h_mem_hyp_2074 : Submodule.span K (Set.range v) = ⊤) :
    ∃ γ : κ → L, ∀ u : κ → K, ∑ j, u j • v (γ j) = 0 → u = 0 := by
  classical
  obtain ⟨t, ht, primeSpectrumIdealPrimeDef, hti⟩ := exists_linearIndependent K (Set.range v)
  let B := Module.Basis.mk hti (by rw [Subtype.range_coe, primeSpectrumIdealPrimeDef, h_mem_hyp_2074])
  let _ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  choose γ hγ using fun j => ht (e j).2
  refine ⟨γ, fun u hu => funext fun j => Fintype.linearIndependent_iff.1 (hti.comp e e.injective) u ?_ j⟩
  simpa only [Function.comp_apply, ← hγ] using hu

theorem sum_ne_zero_of_submodule_lem_2 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (h_mem_hyp_2074 : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ a : κ → K, a ≠ 0 ∧ ∀ l, ∑ i, a i * v l i = 0 := by
  classical
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h_mem_hyp_2074) inferInstance
  let a : κ → K := fun i => f fun j => if i = j then 1 else 0
  have matrix_eq_lem_2288 : ∀ u : κ → K, f u = ∑ i, a i * u i := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => core_arithmetic_eq_zero_lem_46 (LinearMap.ext fun u => ?_), fun l => ?_⟩
  · rw [matrix_eq_lem_2288 u, ha0]
    simp
  · rw [← matrix_eq_lem_2288]
    have hm : f (v l) ∈ (Submodule.span K (Set.range v)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, rfl⟩)
    rwa [hf, Submodule.mem_bot] at hm

theorem sum_ne_zero_lem_82 {κ L : Type} [Fintype κ] (w : κ → L → combinatoricsGraphDef_64 g)
    (h : ∀ y : absDef_104 g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l, ∑ i, c i * (w i l).1 y = 0) :
    ∃ q : κ → combinatoricsGraphDef_64 g, q ≠ 0 ∧ ∀ l, ∑ i, q i * w i l = 0 := by
  classical
  have inj : Function.Injective (algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g))) :=
    IsFractionRing.injective _ _
  by_cases h_mem_hyp_2074 : Submodule.span (FractionRing (combinatoricsGraphDef_64 g))
      (Set.range fun l i => algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) (w i l)) = ⊤
  · exfalso
    obtain ⟨γ, hγ⟩ := sum_eq_zero_of_submodule_lem_6 _ h_mem_hyp_2074
    let A : Matrix κ κ (combinatoricsGraphDef_64 g) := Matrix.of fun i j => w i (γ j)
    have hA : A.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, h_not_hyp_8⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hsum : ∑ j, algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) (u j) •
          (fun i => algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) (w i (γ j))) = 0 := by
        funext i
        have hi := congrArg (algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g))) (congrFun h_not_hyp_8 i)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, map_sum, map_mul,
          map_zero] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hi]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hu := hγ _ hsum
      refine hu0 (funext fun j => inj ?_)
      rw [Pi.zero_apply, map_zero]
      exact congrFun hu j
    obtain ⟨y, hy⟩ : ∃ y : absDef_104 g, A.det.1 y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hA (Subtype.ext ?_)
      funext y
      rw [hno y]
      rfl
    obtain ⟨c, hc, polynomial_rings_eq_lem_148⟩ := h y
    have diff_det_eq_of_matrix_lem_6 : (A.map fun f => f.1 y).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc, funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, A] using polynomial_rings_eq_lem_148 (γ j)
    have hy' : A.det.1 y = (A.map fun f => f.1 y).det := by
      have := AlgHom.map_det (MatrixLinearNs2920.value_2 y) A
      rw [AlgHom.mapMatrix_apply] at this
      exact this
    exact hy (hy'.trans diff_det_eq_of_matrix_lem_6)
  · obtain ⟨a, ha, hrel⟩ := sum_ne_zero_of_submodule_lem_2 _ h_mem_hyp_2074
    have h_sum_hyp_324 : ∀ l, ∑ i, a i * algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) (w i l) = 0 := hrel
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (combinatoricsGraphDef_64 g)) Finset.univ a
    choose q hq using fun i => hb i (Finset.mem_univ i)
    have polynomial_rings_eq_lem_496 : algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) (b : combinatoricsGraphDef_64 g) ≠ 0 :=
      (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
    refine ⟨q, fun polynomial_rings_eq_lem_1442 => ha (funext fun i => ?_), fun l => inj ?_⟩
    · have h_ideal_mem_hyp_54 := hq i
      rw [polynomial_rings_eq_lem_1442, Pi.zero_apply, map_zero, Algebra.smul_def] at h_ideal_mem_hyp_54
      exact (mul_eq_zero.1 h_ideal_mem_hyp_54.symm).resolve_left polynomial_rings_eq_lem_496
    · rw [map_sum, map_zero]
      simp only [map_mul, hq, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, h_sum_hyp_324 l, mul_zero]

theorem sum_eq_lem_2524 {κ : Type} [Fintype κ] (l : List (Fin g)) (a : κ → combinatoricsGraphDef_64 g)
    (G : κ → combinatoricsGraphDef_514 g) :
    l.foldr (fun j G => combinatoricsGraphDef_480 j G) (∑ i, combinatoricsGraphDef_602 g (a i) * G i) =
      ∑ i, combinatoricsGraphDef_602 g (a i) * l.foldr (fun j G => combinatoricsGraphDef_480 j G) (G i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih, map_sum, Derivation.leibniz, combinatorics_graph_eq_zero_lem_156, mul_zero,
      add_zero, smul_eq_mul]

theorem matrix_linear_eq_zero_lem_660 {G : combinatoricsGraphDef_514 g} {y : matrixDef_596 g → ℂ}
    (hG : ∀ x : absDef_116 g, (fun s => x.1 (.inl s)) = y → G.1 x = 0) (j : Fin g) (x : absDef_116 g)
    (hx : (fun s => x.1 (.inl s)) = y) : (combinatoricsGraphDef_480 j G).1 x = 0 := by
  have hl : ∀ t : ℂ, (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : combinatoricsGraphDef_252 g → ℂ) (.inl s)) =
      fun s => x.1 (.inl s) := fun t => funext fun s => by simp
  have hmem : ∀ t : ℂ, x.1 + t • Pi.single (.inr (some j)) 1 ∈ absDef_116 g := fun t => by
    show (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : combinatoricsGraphDef_252 g → ℂ) (.inl s)) ∈ absDef_104 g
    rw [hl]
    exact x.2
  have hD : (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr (some j)) 1) G).1 x = 0 := by
    refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ G (F := MatrixLinearNs2920.extend_2 G)
      (fun z => (MatrixLinearNs2920.matrix_linear_eq_lem_10724 G z).symm) x ?_
    have hc : (fun t : ℂ => MatrixLinearNs2920.extend_2 G (x.1 + t • Pi.single (.inr (some j)) 1)) = fun _ => 0 := by
      funext t
      rw [show x.1 + t • Pi.single (.inr (some j)) 1 = (⟨_, hmem t⟩ : absDef_116 g).1 from rfl,
        MatrixLinearNs2920.matrix_linear_eq_lem_10724]
      refine hG _ ?_
      rw [← hx]
      exact hl t
    rw [hc]
    exact hasDerivAt_const _ _
  show (2 * Real.pi * I : ℂ)⁻¹ * (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr (some j)) 1) G).1 x = 0
  rw [hD, mul_zero]

theorem prod_eq_lem_370 {M m : ℕ} (β : Fin m → CoreArithmeticNs3768 g M) (x : absDef_116 g) :
    MatrixLinearNs2920.value_2 x (∏ j, combinatoricsGraphDef_348 M (β j)) = x.1 (.inr none) ^ m *
      ∏ j, matrixDef_900 0 M (matrixDef_182 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k)))
        (β j) := by
  have hθ : ∀ c : CoreArithmeticNs3768 g M, MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_348 M c) = x.1 (.inr none) *
      matrixDef_900 0 M (matrixDef_182 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k))) c :=
    fun _ => rfl
  rw [map_prod]
  simp only [hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sum_prod_ne_zero_of_card_lem {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {κ : Type} [Fintype κ]
    (hκ : (m * M ^ 2) ^ g < Fintype.card κ) (β : κ → Fin m → CoreArithmeticNs3768 g M) :
    ∃ q : κ → combinatoricsGraphDef_64 g, q ≠ 0 ∧ ∑ i, combinatoricsGraphDef_602 g (q i) * ∏ j, combinatoricsGraphDef_348 M (β i j) = 0 := by
  classical
  have witt_subspace_eq_zero_lem_174 : ∀ (a : κ → combinatoricsGraphDef_64 g) (l : List (Fin g)),
      absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G)
        (∑ i, combinatoricsGraphDef_602 g (a i) * ∏ j, combinatoricsGraphDef_348 M (β i j))) =
        ∑ i, a i * absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G) (∏ j, combinatoricsGraphDef_348 M (β i j))) := by
    intro a l
    rw [sum_eq_lem_2524, map_sum]
    simp only [map_mul, core_arithmetic_eq_lem_11242]
  have matrix_linear_exists_lem_288 : ∀ y : absDef_104 g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l : List (Fin g), ∑ i, c i *
      (absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G) (∏ j, combinatoricsGraphDef_348 M (β i j)))).1 y = 0 := by
    intro y
    have hτ : Siegel (matrixDef_182 y.1) := y.2
    choose lc hlc using fun i => sum_prod_eq_of_matrix_lem_8 hM hm hτ (β i)
    have h_lin_indep_not_hyp : ¬ LinearIndependent ℂ lc := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 h_lin_indep_not_hyp
    have hcu : ∀ u, ∑ i, c i * lc i u = 0 := fun u => by
      simpa [Finset.sum_apply] using congrFun hc u
    refine ⟨c, fun h => hi₀ (by simp [h]), fun l => ?_⟩
    have hH : ∀ x : absDef_116 g, (fun s => x.1 (.inl s)) = y.1 →
        (∑ i, combinatoricsGraphDef_602 g (algebraMap ℂ (combinatoricsGraphDef_64 g) (c i)) * ∏ j, combinatoricsGraphDef_348 M (β i j)).1 x = 0 := by
      intro x hx
      have core_arithmetic_eq_lem_15176 : ∀ G : combinatoricsGraphDef_514 g, G.1 x = MatrixLinearNs2920.value_2 x G := fun _ => rfl
      have ha : ∀ i, MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_602 g (algebraMap ℂ (combinatoricsGraphDef_64 g) (c i))) = c i := fun _ => rfl
      rw [core_arithmetic_eq_lem_15176, map_sum]
      simp only [map_mul, ha, prod_eq_lem_370]
      rw [hx]
      simp only [hlc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 := congrArg (fun s => x.1 (.inr none) ^ m * s *
        matrixDef_814 0 (m * M) ((m : ℂ)⁻¹ • matrixDef_182 y.1) (fun j => ((u j : ℕ) : ℝ) / M)
          ((1 : ℂ) • fun k => x.1 (.inr (some k)))) (hcu u)
      simp only [zero_mul, mul_zero, Finset.mul_sum, Finset.sum_mul] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD : ∀ l : List (Fin g), ∀ x : absDef_116 g, (fun s => x.1 (.inl s)) = y.1 →
        (l.foldr (fun j G => combinatoricsGraphDef_480 j G)
          (∑ i, combinatoricsGraphDef_602 g (algebraMap ℂ (combinatoricsGraphDef_64 g) (c i)) * ∏ j, combinatoricsGraphDef_348 M (β i j))).1 x = 0 := by
      intro l
      induction l with
      | nil => exact hH
      | cons j l ih => exact matrix_linear_eq_zero_lem_660 ih j
    have h1 : (absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G)
        (∑ i, combinatoricsGraphDef_602 g (algebraMap ℂ (combinatoricsGraphDef_64 g) (c i)) * ∏ j, combinatoricsGraphDef_348 M (β i j)))).1 y = 0 :=
      hD l ⟨Sum.elim y.1 fun t => t.elim (y.1 none) fun _ => 0, y.2⟩ rfl
    have core_arithmetic_eq_lem_15176 : ∀ G : combinatoricsGraphDef_64 g, G.1 y = MatrixLinearNs2920.value_2 y G := fun _ => rfl
    rw [witt_subspace_eq_zero_lem_174, core_arithmetic_eq_lem_15176, map_sum] at h1
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  obtain ⟨q, polynomial_rings_eq_lem_1442, hq⟩ := sum_ne_zero_lem_82 _ matrix_linear_exists_lem_288
  refine ⟨q, polynomial_rings_eq_lem_1442, core_arithmetic_eq_zero_lem_176 (m := m) ?_ fun l => ?_⟩
  · intro x x' hxx'
    have hl : (fun s => x.1 (.inl s)) = fun s => x'.1 (.inl s) := funext fun s => hxx' _ (by simp)
    have hz : (fun k => x.1 (.inr (some k))) = fun k => x'.1 (.inr (some k)) :=
      funext fun k => hxx' _ (by simp)
    have core_arithmetic_eq_lem_15176 : ∀ (z : absDef_116 g) (G : combinatoricsGraphDef_514 g), G.1 z = MatrixLinearNs2920.value_2 z G := fun _ _ => rfl
    have hb : ∀ (z : absDef_116 g) (G : combinatoricsGraphDef_64 g),
        MatrixLinearNs2920.value_2 z (combinatoricsGraphDef_602 g G) = MatrixLinearNs2920.extend_2 G fun s => z.1 (.inl s) :=
      fun z G => (MatrixLinearNs2920.matrix_linear_eq_lem_10724 G ⟨_, z.2⟩).symm
    rw [core_arithmetic_eq_lem_15176 x, core_arithmetic_eq_lem_15176 x', map_sum, map_sum]
    simp only [map_mul, hb, prod_eq_lem_370]
    rw [hl, hz, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [witt_subspace_eq_zero_lem_174]
    exact hq l

end Arithmetic2.AbelianHeights
