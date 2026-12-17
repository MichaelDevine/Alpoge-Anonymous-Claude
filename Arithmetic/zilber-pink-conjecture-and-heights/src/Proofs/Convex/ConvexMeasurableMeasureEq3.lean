module
public import Proofs.Measure.MeasureIntegralMatrix16
import Proofs.Measure.MeasureIntegrableIntegral77

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxNs1060
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem aux_eq_lem_11755 {N : Type} [AuxClass N] [DecidableEq N] (F : aux_sym_1917 N → M.F) (s : aux_sym_10109 N ρ κ) :
    integralCardDef F s = aux_sym_1282 s.v (fun i => F (s.x i)) s.β := by
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold integralCardDef
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem aux_sym_9713 (U : M.Sub Unit) : AuxStruct26.Sub.aux_sym_139 (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [AuxStruct26.Sub.aux_iff_lem_2056]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v)
include hm aux_sym_6589
theorem integrable_lem_32 (y : κ → M.F) (β : κ → ℝ) : Integrable (matrixCardDef_6 v y β) := by
  rw [aux_lt_lem_835 hm aux_sym_6589]; exact aux_sym_6440.integrable_lt_lem _
theorem aux_eq_lem_12683 (y : κ → M.F) (β : κ → ℝ) : aux_sym_1282 v y β = aux_sym_1282 v (fun i => (y i).aux_sym_366 (β i)) 0 := by
  simp only [aux_sym_1282, matrixCardDef_6, aux_sym_6440.aux_sym_3903, Pi.zero_apply, sub_zero]
theorem dist_sum_le_lem_12 (y y' : κ → M.F) (β : κ → ℝ) : |aux_sym_1282 v y β - aux_sym_1282 v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, aux_sym_1282 v z 0 - aux_sym_1282 v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => aux_sym_6440.integrable_lem_73 (z i) (z' i)
    rw [aux_sym_1282, aux_sym_1282, ← integral_sub (integrable_lem_32 hm aux_sym_6589 z 0) (integrable_lem_32 hm aux_sym_6589 z' 0)]
    calc _ ≤ ∫ b, ∑ i, AuxStruct315.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((integrable_lem_32 hm aux_sym_6589 z 0).sub (integrable_lem_32 hm aux_sym_6589 z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [matrixCardDef_6] using
                sum_le_of_matrix_lem_20 v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, AuxStruct315.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          aux_sym_6440.integral_dist_le_lem_6 (aux_sym_3844.aux_sym_10508.trans hm) (z i) (z' i)
  have h := fun y y' : κ → M.F => key (fun i => (y i).aux_sym_366 (β i)) fun i => (y' i).aux_sym_366 (β i)
  simp only [aux_sym_6440.dist_eq_lem_94, ← aux_eq_lem_12683 hm aux_sym_6589] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem eq_of_nnreal_lem_316 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * aux_sym_1282 v y β := by
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_1602 hm aux_sym_6589, eq_of_nnreal_lem_278, aux_sym_6440.aux_sym_1080]
theorem convex_lem_16 (y : κ → M.F) : ConvexOn ℝ Set.univ (aux_sym_1282 v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := aux_sym_6440.aux_le_lem_7189
    (le_of_nnreal_lem_66 aux_sym_6589 y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080, ← aux_eq_lem_1602 hm aux_sym_6589, ← aux_eq_lem_1602 hm aux_sym_6589,
    ← aux_eq_lem_1602 hm aux_sym_6589] at this
end

theorem integral_lem_16 (hm : M.aux_sym_127 = 1) (y y' : M.F) (ϑ : ℝ) :
    aux_sym_1282 (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂aux_sym_6440.aux_decl_825 y y' := by
  have aux_sym_6589 : matrixDef_298 (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := auxDef_11958 aux_sym_6589 (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (aux_eq_lem_1152 aux_sym_6589 _ _ b).trans ?_
    simp [matrixISupDef_2, iSup_bool_eq, aux_sym_9713, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.aux_decl_3 = (aux_sym_6440.aux_decl_825 y y').map fun p => max p.1 (p.2 + ϑ) := aux_sym_6440.aux_eq_lem_9475 J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := aux_sym_6440.aux_decl_825 y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, aux_sym_6440.aux_eq_lem_1601, aux_sym_6440.aux_eq_lem_4120,
      aux_sym_6440.aux_eq_lem_8665] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [AuxStruct315.aux_sym_4634 (y.step a) (y'.step (a - ϑ))]
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_sym_6440.aux_sym_181, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem matrix_sum_eq_lem_22 [DecidableEq ρ] (hm : M.aux_sym_127 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    aux_sym_1282 (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).aux_sym_181 + β j) := by
  have e : ∀ j, (y j).aux_sym_181 + β j = ∫ b, (val (((y j).aux_sym_366 (β j)).step b) -
      if b < 0 then aux_sym_127 (M.Sub Unit) else 0) := fun j => by
    rw [← aux_sym_6440.integral_lt_lem_2, aux_sym_6440.aux_eq_lem_11344, aux_sym_3844.aux_sym_10508, hm, mul_one]
  simp only [e, aux_sym_1282]
  rw [← integral_finsetSum _ fun j _ => aux_sym_6440.integrable_lt_lem _]
  congr 1; funext b
  simp only [matrixCardDef_6, matrix_sum_eq_lem_20, aux_sym_6440.aux_sym_3903, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_sym_10508, hm,
    Finset.sum_sub_distrib]
  split_ifs <;> simp

theorem tendsto_nhds_of_matrix_lem_18 {I : Type*} (l : Filter I) {A : Type} (M : I → aux_sym_3844.{u} K) (hM : ∀ i, (M i).aux_sym_127 = 1)
    (y : ∀ i, A → (M i).F) (N : aux_sym_3844.{u} K) (hN : N.aux_sym_127 = 1) (z : A → N.F) (aux_sym_2268 : ∀ a b, (z a).aux_decl_3 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      matrixDef_298 v → Tendsto (fun i => aux_sym_1282 v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (aux_sym_1282 v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun k => (a k).elim ⊤ (auxDef_2234 (y i)))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun k => (a k).elim ⊤ (auxDef_2234 z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : aux_sym_3844.{u} K} (w : A → L.F),
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun k => (a k).elim ⊤ (auxDef_2234 w)) =
      auxDef_13151 v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold auxDef_13151
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [auxDef_2234, aux_sym_6440.aux_sym_8603]
  have hI : ∀ {L : aux_sym_3844.{u} K} (hL : L.aux_sym_127 = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, auxDef_13151 v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (aux_sym_1282 (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                 (Sum.elim β fun _ => t) -
          aux_sym_1282 (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => integral_matrix_eq_lem (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine tendsto_nhds_of_integral_lem (g := fun i => auxDef_13151 v (fun k => (a' k).elim 0 (y i)) β)
    (G := auxDef_13151 v (fun k => (a' k).elim 0 z) β) (fun i => aux_lem_6063 _ _ _) (aux_lem_6063 _ _ _)
    (continuous_of_matrix_lem_3 _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [aux_sym_6440.aux_sym_8603, (Set.mem_Iio.1 hc).le]
    | some p => simpa using aux_sym_6440.continuous_lem_199 (z p.1) (aux_sym_2268 p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := matrix_lem_11 (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

section Laws
variable {N : Type} [AuxClass N] [DecidableEq N] {M : aux_sym_3844.{u} ℚ} (hm : M.aux_sym_127 = 1) (Q : aux_sym_1917 N → Prop)
  (F : aux_sym_1917 N → M.F)
include hm

omit hm [Fintype κ] [DecidableEq N] in
private theorem of_matrix_lem_334 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : aux_sym_10109 N ρ κ)
    (s' : aux_sym_10109 N ρ' κ') (b : ℝ) : matrixCardDef_6 t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      matrixCardDef_6 s.v (fun i => F (s.x i)) s.β b + matrixCardDef_6 s'.v (fun i => F (s'.x i)) s'.β b +
        (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (F (s.x i)).step (b - s.β i)) +
            aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [matrixCardDef_6, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring

theorem aux_lem_3318 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : aux_sym_10109 N ρ κ)
    (s' : aux_sym_10109 N ρ' κ') (h : s.AuxNs91 Q) (h' : s'.AuxNs91 Q) :
    integralCardDef F (s.aux_sym_39 s') = integralCardDef F s + integralCardDef F s' := by
  simp only [aux_eq_lem_11755, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, aux_sym_1282]
  rw [← integral_add (integrable_lem_32 hm h.2 _ _) (integrable_lem_32 hm h'.2 _ _)]
  congr 1; funext b
  rw [of_matrix_lem_334, matrix_lem_71]
  simp
theorem le_of_matrix_lem_99 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : aux_sym_10109 N ρ κ)
    (s' : aux_sym_10109 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.AuxNs91 Q)
    (h' : s'.AuxNs91 Q) (e : p * p' = 1) (e' : p' * p = 1) (aux_sym_6589 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integralCardDef F s' ≤ integralCardDef F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : aux_sym_9362 ℚ p' * aux_sym_9362 ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [aux_eq_lem_11755, aux_eq_lem_11755]
  refine integral_mono (integrable_lem_32 hm h'.2 _ _) (integrable_lem_32 hm h.2 _ _) fun b => ?_
  simp only [matrixCardDef_6, hc]
  refine sub_le_sub_right ?_ _
  rw [aux_sym_6589, Matrix.mul_assoc, ← eq_of_matrix_lem_829, eq_of_matrix_lem_321 hp]
  refine aux_le_lem_1915 (le_of_matrix_lem_109 _ _ fun i i' aux_sym_8036 => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' aux_sym_8036
  rw [hx]; exact (F _).anti (by linarith)
theorem le_of_matrix_lem_62 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : aux_sym_10109 N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : aux_sym_10109 N ρ' κ') (h : s.AuxNs91 Q) (h' : s'.AuxNs91 Q) (h'' : (s.aux_sym_55 w s').AuxNs91 Q) :
    integralCardDef F (s.aux_sym_39 s') ≤ integralCardDef F (s.aux_sym_55 w s') := by
  rw [aux_lem_3318 hm Q F s s' h h']
  simp only [aux_eq_lem_11755, aux_sym_10109.aux_sym_55, aux_sym_1282]
  rw [← integral_add (integrable_lem_32 hm h.2 _ _) (integrable_lem_32 hm h'.2 _ _)]
  refine integral_mono ((integrable_lem_32 hm h.2 _ _).add (integrable_lem_32 hm h'.2 _ _))
    (integrable_lem_32 hm h''.2 _ _) fun b => ?_
  have := matrix_le_lem_39 s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [of_matrix_lem_334]
  linarith
theorem card_eq_lem_103 [DecidableEq ρ] (s : aux_sym_10109 N ρ κ) (c : ℝ) (h : s.AuxNs91 Q) :
    integralCardDef F (s.aux_sym_2890 fun i => s.β i + c) = integralCardDef F s + Fintype.card ρ * c := by
  have aux_sym_6589 : matrixDef_298 s.v := h.2
  rw [aux_eq_lem_11755, aux_eq_lem_11755]
  simp only [aux_sym_10109.aux_sym_2890]
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_7387, aux_sym_6440.aux_eq_lem_11344, aux_sym_3844.aux_eq_lem_7075, hm]
  ring
theorem aux_eq_lem_3787 [DecidableEq κ] (s : aux_sym_10109 N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integralCardDef F (s.aux_decl_835 i q 0) = integralCardDef F s := by
  have e : ∀ U : κ → M.Sub Unit, matrixISupDef_2 (s.aux_decl_835 i q 0).v U = matrixISupDef_2 s.v U := fun U => by
    unfold matrixISupDef_2
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [aux_sym_10109.aux_decl_835] using aux_eq_lem_14109 (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [aux_sym_10109.aux_decl_835, hk]
  simp only [aux_eq_lem_11755, aux_sym_1282, matrixCardDef_6, e]
  simp [aux_sym_10109.aux_decl_835]
end Laws

end aux_sym_4249
