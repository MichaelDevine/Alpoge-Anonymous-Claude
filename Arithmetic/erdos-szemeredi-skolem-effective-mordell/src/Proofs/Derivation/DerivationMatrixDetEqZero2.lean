module
public import Proofs.Matrix.MatrixLinearMapAlgHom4
public import Proofs.Matrix.MatrixComplexNorm20
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

theorem sum_eq_zero_of_submodule_lem_4 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (h_step_26873 : Submodule.span K (Set.range v) = ⊤) :
    ∃ γ : κ → L, ∀ u : κ → K, ∑ j, u j • v (γ j) = 0 → u = 0 := by
  classical
  obtain ⟨t, ht, aux_sym_1270, hti⟩ := exists_linearIndependent K (Set.range v)
  let B := Module.Basis.mk hti (by rw [Subtype.range_coe, aux_sym_1270, h_step_26873])
  let _ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  choose γ hγ using fun j => ht (e j).2
  refine ⟨γ, fun u hu => funext fun j => Fintype.linearIndependent_iff.1 (hti.comp e e.injective) u ?_ j⟩
  simpa only [Function.comp_apply, ← hγ] using hu

theorem sum_ne_zero_of_submodule_lem_2 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (h_step_26873 : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ a : κ → K, a ≠ 0 ∧ ∀ l, ∑ i, a i * v l i = 0 := by
  classical
  obtain ⟨f, aux_sym_706, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h_step_26873) inferInstance
  let a : κ → K := fun i => f fun j => if i = j then 1 else 0
  have aux_sym_8343 : ∀ u : κ → K, f u = ∑ i, a i * u i := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => aux_sym_706 (LinearMap.ext fun u => ?_), fun l => ?_⟩
  · rw [aux_sym_8343 u, ha0]
    simp
  · rw [← aux_sym_8343]
    have hm : f (v l) ∈ (Submodule.span K (Set.range v)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, rfl⟩)
    rwa [hf, Submodule.mem_bot] at hm

theorem sum_ne_zero_of_complex_lem {κ L : Type} [Fintype κ] (w : κ → L → aux_sym_765 g)
    (h : ∀ y : aux_sym_1936 g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l, ∑ i, c i * (w i l).1 y = 0) :
    ∃ q : κ → aux_sym_765 g, q ≠ 0 ∧ ∀ l, ∑ i, q i * w i l = 0 := by
  classical
  have inj : Function.Injective (algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g))) :=
    IsFractionRing.injective _ _
  by_cases h_step_26873 : Submodule.span (FractionRing (aux_sym_765 g))
      (Set.range fun l i => algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) (w i l)) = ⊤
  · exfalso
    obtain ⟨γ, hγ⟩ := sum_eq_zero_of_submodule_lem_4 _ h_step_26873
    let A : Matrix κ κ (aux_sym_765 g) := Matrix.of fun i j => w i (γ j)
    have hA : A.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, h_step_1139⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hsum : ∑ j, algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) (u j) •
          (fun i => algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) (w i (γ j))) = 0 := by
        funext i
        have hi := congrArg (algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g))) (congrFun h_step_1139 i)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, map_sum, map_mul,
          map_zero] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hi]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hu := hγ _ hsum
      refine hu0 (funext fun j => inj ?_)
      rw [Pi.zero_apply, map_zero]
      exact congrFun hu j
    obtain ⟨y, hy⟩ : ∃ y : aux_sym_1936 g, A.det.1 y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hA (Subtype.ext ?_)
      funext y
      rw [hno y]
      rfl
    obtain ⟨c, hc, aux_sym_446⟩ := h y
    have aux_sym_6395 : (A.map fun f => f.1 y).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc, funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, A] using aux_sym_446 (γ j)
    have hy' : A.det.1 y = (A.map fun f => f.1 y).det := by
      have := AlgHom.map_det (AuxNs6910.aux_sym_42 y) A
      rw [AlgHom.mapMatrix_apply] at this
      exact this
    exact hy (hy'.trans aux_sym_6395)
  · obtain ⟨a, ha, hrel⟩ := sum_ne_zero_of_submodule_lem_2 _ h_step_26873
    have h_step_49645 : ∀ l, ∑ i, a i * algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) (w i l) = 0 := hrel
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (aux_sym_765 g)) Finset.univ a
    choose q hq using fun i => hb i (Finset.mem_univ i)
    have aux_sym_989 : algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) (b : aux_sym_765 g) ≠ 0 :=
      (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
    refine ⟨q, fun aux_sym_2439 => ha (funext fun i => ?_), fun l => inj ?_⟩
    · have h_step_42409 := hq i
      rw [aux_sym_2439, Pi.zero_apply, map_zero, Algebra.smul_def] at h_step_42409
      exact (mul_eq_zero.1 h_step_42409.symm).resolve_left aux_sym_989
    · rw [map_sum, map_zero]
      simp only [map_mul, hq, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, h_step_49645 l, mul_zero]

theorem sum_of_list_lem_10 {κ : Type} [Fintype κ] (l : List (Fin g)) (a : κ → aux_sym_765 g)
    (G : κ → auxDef_10433 g) :
    l.foldr (fun j G => aux_sym_7453 j G) (∑ i, algHomComplexDef_21 g (a i) * G i) =
      ∑ i, algHomComplexDef_21 g (a i) * l.foldr (fun j G => aux_sym_7453 j G) (G i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih, map_sum, Derivation.leibniz, aux_eq_zero_lem_545, mul_zero,
      add_zero, smul_eq_mul]

theorem eq_zero_of_complex_lem_64 {G : auxDef_10433 g} {y : optionDef_95 g → ℂ}
    (hG : ∀ x : complexDef_120 g, (fun s => x.1 (.inl s)) = y → G.1 x = 0) (j : Fin g) (x : complexDef_120 g)
    (hx : (fun s => x.1 (.inl s)) = y) : (aux_sym_7453 j G).1 x = 0 := by
  have hl : ∀ t : ℂ, (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : optionDef_54 g → ℂ) (.inl s)) =
      fun s => x.1 (.inl s) := fun t => funext fun s => by simp
  have hmem : ∀ t : ℂ, x.1 + t • Pi.single (.inr (some j)) 1 ∈ complexDef_120 g := fun t => by
    show (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : optionDef_54 g → ℂ) (.inl s)) ∈ aux_sym_1936 g
    rw [hl]
    exact x.2
  have hD : (AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr (some j)) 1) G).1 x = 0 := by
    refine AuxNs6910.eq_of_complex_deriv_lem_18 _ G (F := AuxNs6910.aux_sym_383 G)
      (fun z => (AuxNs6910.aux_eq_lem_12587 G z).symm) x ?_
    have hc : (fun t : ℂ => AuxNs6910.aux_sym_383 G (x.1 + t • Pi.single (.inr (some j)) 1)) = fun _ => 0 := by
      funext t
      rw [show x.1 + t • Pi.single (.inr (some j)) 1 = (⟨_, hmem t⟩ : complexDef_120 g).1 from rfl,
        AuxNs6910.aux_eq_lem_12587]
      refine hG _ ?_
      rw [← hx]
      exact hl t
    rw [hc]
    exact hasDerivAt_const _ _
  show (2 * Real.pi * I : ℂ)⁻¹ * (AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr (some j)) 1) G).1 x = 0
  rw [hD, mul_zero]

theorem complex_prod_eq_lem_7 {M m : ℕ} (β : Fin m → aux_sym_10374 g M) (x : complexDef_120 g) :
    AuxNs6910.aux_sym_42 x (∏ j, auxDef_6720 M (β j)) = x.1 (.inr none) ^ m *
      ∏ j, matrixComplexMultisetDef_6 0 M (matrixDef_67 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k)))
        (β j) := by
  have hθ : ∀ c : aux_sym_10374 g M, AuxNs6910.aux_sym_42 x (auxDef_6720 M c) = x.1 (.inr none) *
      matrixComplexMultisetDef_6 0 M (matrixDef_67 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k))) c :=
    fun _ => rfl
  rw [map_prod]
  simp only [hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sum_prod_ne_zero_of_card_lem {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {κ : Type} [Fintype κ]
    (hκ : (m * M ^ 2) ^ g < Fintype.card κ) (β : κ → Fin m → aux_sym_10374 g M) :
    ∃ q : κ → aux_sym_765 g, q ≠ 0 ∧ ∑ i, algHomComplexDef_21 g (q i) * ∏ j, auxDef_6720 M (β i j) = 0 := by
  classical
  have aux_sym_6647 : ∀ (a : κ → aux_sym_765 g) (l : List (Fin g)),
      algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G)
        (∑ i, algHomComplexDef_21 g (a i) * ∏ j, auxDef_6720 M (β i j))) =
        ∑ i, a i * algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G) (∏ j, auxDef_6720 M (β i j))) := by
    intro a l
    rw [sum_of_list_lem_10, map_sum]
    simp only [map_mul, aux_eq_lem_7222]
  have aux_sym_2202 : ∀ y : aux_sym_1936 g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l : List (Fin g), ∑ i, c i *
      (algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G) (∏ j, auxDef_6720 M (β i j)))).1 y = 0 := by
    intro y
    have hτ : AuxNs1421 (matrixDef_67 y.1) := y.2
    choose lc hlc using fun i => complex_sum_exists_of_matrix_lem hM hm hτ (β i)
    have h_step_32633 : ¬ LinearIndependent ℂ lc := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 h_step_32633
    have hcu : ∀ u, ∑ i, c i * lc i u = 0 := fun u => by
      simpa [Finset.sum_apply] using congrFun hc u
    refine ⟨c, fun h => hi₀ (by simp [h]), fun l => ?_⟩
    have hH : ∀ x : complexDef_120 g, (fun s => x.1 (.inl s)) = y.1 →
        (∑ i, algHomComplexDef_21 g (algebraMap ℂ (aux_sym_765 g) (c i)) * ∏ j, auxDef_6720 M (β i j)).1 x = 0 := by
      intro x hx
      have aux_sym_6589 : ∀ G : auxDef_10433 g, G.1 x = AuxNs6910.aux_sym_42 x G := fun _ => rfl
      have ha : ∀ i, AuxNs6910.aux_sym_42 x (algHomComplexDef_21 g (algebraMap ℂ (aux_sym_765 g) (c i))) = c i := fun _ => rfl
      rw [aux_sym_6589, map_sum]
      simp only [map_mul, ha, complex_prod_eq_lem_7]
      rw [hx]
      simp only [hlc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 := congrArg (fun s => x.1 (.inr none) ^ m * s *
        matrixComplexMultisetDef_4 0 (m * M) ((m : ℂ)⁻¹ • matrixDef_67 y.1) (fun j => ((u j : ℕ) : ℝ) / M)
          ((1 : ℂ) • fun k => x.1 (.inr (some k)))) (hcu u)
      simp only [zero_mul, mul_zero, Finset.mul_sum, Finset.sum_mul] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD : ∀ l : List (Fin g), ∀ x : complexDef_120 g, (fun s => x.1 (.inl s)) = y.1 →
        (l.foldr (fun j G => aux_sym_7453 j G)
          (∑ i, algHomComplexDef_21 g (algebraMap ℂ (aux_sym_765 g) (c i)) * ∏ j, auxDef_6720 M (β i j))).1 x = 0 := by
      intro l
      induction l with
      | nil => exact hH
      | cons j l ih => exact eq_zero_of_complex_lem_64 ih j
    have h1 : (algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G)
        (∑ i, algHomComplexDef_21 g (algebraMap ℂ (aux_sym_765 g) (c i)) * ∏ j, auxDef_6720 M (β i j)))).1 y = 0 :=
      hD l ⟨Sum.elim y.1 fun t => t.elim (y.1 none) fun _ => 0, y.2⟩ rfl
    have aux_sym_6589 : ∀ G : aux_sym_765 g, G.1 y = AuxNs6910.aux_sym_42 y G := fun _ => rfl
    rw [aux_sym_6647, aux_sym_6589, map_sum] at h1
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  obtain ⟨q, aux_sym_2439, hq⟩ := sum_ne_zero_of_complex_lem _ aux_sym_2202
  refine ⟨q, aux_sym_2439, eq_zero_of_list_lem_6 (m := m) ?_ fun l => ?_⟩
  · intro x x' hxx'
    have hl : (fun s => x.1 (.inl s)) = fun s => x'.1 (.inl s) := funext fun s => hxx' _ (by simp)
    have hz : (fun k => x.1 (.inr (some k))) = fun k => x'.1 (.inr (some k)) :=
      funext fun k => hxx' _ (by simp)
    have aux_sym_6589 : ∀ (z : complexDef_120 g) (G : auxDef_10433 g), G.1 z = AuxNs6910.aux_sym_42 z G := fun _ _ => rfl
    have hb : ∀ (z : complexDef_120 g) (G : aux_sym_765 g),
        AuxNs6910.aux_sym_42 z (algHomComplexDef_21 g G) = AuxNs6910.aux_sym_383 G fun s => z.1 (.inl s) :=
      fun z G => (AuxNs6910.aux_eq_lem_12587 G ⟨_, z.2⟩).symm
    rw [aux_sym_6589 x, aux_sym_6589 x', map_sum, map_sum]
    simp only [map_mul, hb, complex_prod_eq_lem_7]
    rw [hl, hz, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [aux_sym_6647]
    exact hq l

end aux_sym_5167.aux_sym_6953
