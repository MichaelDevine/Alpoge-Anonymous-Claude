module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614LogCardSum
public import Proofs.CoreArithmetic.CoreArithmeticNs3614WittSubspaceMain

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : ConvexMeasureNs2180 B} (t : CoreArithmeticNs3194 D Z W) (T : ConvexMeasureNs1988 B Z W V X) (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev ArtinGaloisNs144 : Type := W₀ × (Z₀ → t.MatrixLinearNs380) × Option Z₀

def coreArithmeticDef_954 (D : ConvexMeasureNs2180 B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def IsCoreArithmeticEqPred20 (b : B) : Finset (ArtinGaloisNs144 Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def IsCoreArithmeticMemPred22 : (∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : D.A => ArtinGaloisNs144 Z₀ W₀ t) p) → ℚ :=
  ((T.tensorKronecker T₀).coreArithmeticDef_88 D.node (IsCoreArithmeticEqPred20 Z₀ W₀ t)).abelian_heights_le_lem (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * propIndicator (z.1.2 ∈ s b) * propIndicator (z.2.2.2 = coreArithmeticDef_954 D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev CoreArithmeticStruct406 : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.MatrixLinearNs380)

def coreArithmeticDef_646 (h : CoreArithmeticStruct406 Z₀ W₀ X X₀ t) (b : B) : ArtinGaloisNs144 Z₀ W₀ t := (h.1.2.2 b, h.2 b, coreArithmeticDef_954 D b (h.1.2.1 b))

def IsAbsMemPred54 (h : CoreArithmeticStruct406 Z₀ W₀ X X₀ t) : ℚ :=
  propIndicator (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    IsCoreArithmeticEqPred178 t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def IsAbsAbsEqPred2 : ∀ p, CoreArithmeticStruct406 Z₀ W₀ X X₀ t → matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => ArtinGaloisNs144 Z₀ W₀ t) p → ℚ
  | .inl v, h, x => propIndicator (x = h.1.1 v)
  | .inr q, h, x => propIndicator (q.isLeft → x = coreArithmeticDef_646 t h (polynomial_rings_dvd_of_mvpoly_poly_lem D q))

def IsAbsEqPred34 {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    matrix_linear_mem_lem_2650 Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → matrix_linear_mem_lem_2650 Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_mem_lem_1136 {A M : Type} (node : A → B) (MatrixLinearNs2340 : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) : T.coreArithmeticDef_88 node MatrixLinearNs2340 z w x =
      propIndicator ((∀ b, (z b).2 ∈ MatrixLinearNs2340 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [ConvexMeasureNs1988.coreArithmeticDef_88, propIndicator, ite_mul, one_mul, zero_mul]
  congr

theorem core_arithmetic_eq_lem_22434 (x : ∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => ArtinGaloisNs144 Z₀ W₀ t) p) :
    mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (IsAbsAbsEqPred2 t) x = IsCoreArithmeticMemPred22 t T T₀ s fun p => IsAbsEqPred34 p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.MatrixLinearNs380) × (B → Z) → B → (Z × Z₀) × ArtinGaloisNs144 Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, coreArithmeticDef_954 D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [IsCoreArithmeticMemPred22, ConvexMeasureNs1988.abelian_heights_le_lem, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun coreArithmeticDef_610 _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (coreArithmeticDef_610.2 b, l b, coreArithmeticDef_954 D b (coreArithmeticDef_610.1 b)) ∈ IsCoreArithmeticEqPred20 Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [IsCoreArithmeticEqPred20, coreArithmeticDef_954, hb]
      simp only [IsAbsMemPred54, IsCoreArithmeticEqPred178, ConvexMeasureNs1988.abelian_heights_le_lem, Fintype.prod_sum_type, IsAbsAbsEqPred2, prod_eq_lem_438, e, core_arithmetic_mem_lem_1136, ConvexMeasureNs1988.tensorKronecker, tensorKronecker,
        IsAbsEqPred34, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = coreArithmeticDef_646 t ((fun v => x (.inl v), coreArithmeticDef_610), l) (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [core_arithmetic_eq_lem_7614 key]
      simp only [coreArithmeticDef_646, polynomial_rings_dvd_of_mvpoly_poly_lem, Sum.elim_inl, implies_true, core_arithmetic_eq_zero_lem_910]
      ring
    · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (core_arithmetic_eq_zero_lem_742 core_arithmetic_eq_lem_15176.symm))
  · have : ∃ b, (z b).2.2.2 ≠ coreArithmeticDef_954 D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [core_arithmetic_eq_zero_lem_742 hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_le_lem_224 {b : B} (hb : ¬D.pt b = true) : Real.log (IsCoreArithmeticEqPred20 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.MatrixLinearNs380) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.MatrixLinearNs380) := by
    have := Real.log_natCast_nonneg (Fintype.card t.MatrixLinearNs380)
    positivity
  simp only [IsCoreArithmeticEqPred20, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def absDef_146 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, matrix_linear_mem_lem_2650 Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def coreArithmeticDef_2852 (p : V ⊕ Q D) (h : CoreArithmeticStruct406 Z₀ W₀ X X₀ t)
    (x : matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => ArtinGaloisNs144 Z₀ W₀ t) p) : ℚ :=
  IsAbsAbsEqPred2 t p h x * propIndicator (∀ b, p ∈ IsAbsExistsPred304 V (fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) → absDef_146 p x = some (coreArithmeticDef_646 t h b))

def absDef_100 (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.AbelianHeightsNs490) → ℚ :=
  core_arithmetic_eq_lem_23790 (fun _ : D.J => Z₀ → t.AbelianHeightsNs490) fun j => IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def coreArithmeticDef_2396 : CoreArithmeticNs2198 Z₀ W₀ X X₀ t ≃ CoreArithmeticStruct406 Z₀ W₀ X X₀ t × (D.J → Z₀ → t.AbelianHeightsNs490) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem abs_eq_lem_866 : TensorRestricts (IsCoreArithmeticEqPred1650 t T T₀ s ∅) (tensorKronecker (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (coreArithmeticDef_2852 t)) (absDef_100 t Z₀ V)) := by
  rw [IsCoreArithmeticEqPred1650, absDef_100, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (coreArithmeticDef_2396 t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.core_arithmetic_eq_lem_20506 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [IsAbsPropPred52, coreArithmeticDef_2852, IsAbsAbsEqPred2, ConvexMeasureNs1208, coreArithmeticDef_2396]
  refine Loc.core_arithmetic_prop_lem_1552 (core_arithmetic_eq_lem_6966 eq_equivalence (core_arithmetic_prop_lem_2674
      (fun j => IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (coreArithmeticDef_646 t (coreArithmeticDef_2396 t h).1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q), (coreArithmeticDef_2396 t h).2))
    (fun (y : ArtinGaloisNs144 Z₀ W₀ t × (D.J → Z₀ → t.AbelianHeightsNs490)) (x : towerBound Z₀ W₀ t) => propIndicator (q.isLeft → x.1.2 = y.1.1) *
      propIndicator (MatrixLinearNs622 ∅ q → some x.1.1 = y.1.2.2) *
        propIndicator (x.2.1 = fun ι => core_arithmetic_eq_lem_13762 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [core_arithmetic_eq_lem_13762, show m j = m' j from hm j (by simp)]
    · simp only [core_arithmetic_eq_lem_13762, show m j = m' j from hm j (by simp)]
  · rw [prod_eq_lem_524, coreArithmeticDef_2852, IsAbsAbsEqPred2, ← prod_eq_lem_524]
    congr 1
    refine core_arithmetic_eq_lem_7614 ⟨fun k => Option.some.inj (k.2 _ (core_arithmetic_iff_lem_92.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact core_arithmetic_iff_lem_92.1 hb ▸ congrArg some k
  · simp only [IsAbsPropPred52, gen, core_arithmetic_eq_lem_9318 t (core_arithmetic_iff_lem_848 q)]
    congr 2
    · refine core_arithmetic_eq_lem_7614 (forall_congr' fun hq => ?_)
      have matrix_linear_exists_lem_288 : D.pt (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = true := (hq.resolve_left (core_arithmetic_iff_lem_848 q)).2
      simp [coreArithmeticDef_646, coreArithmeticDef_954, coreArithmeticDef_2396, matrix_linear_exists_lem_288]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (F : Flat) (y : V → EuclideanPlaneR2)
include hD

omit [Fintype B] [DecidableEq V] in
theorem core_arithmetic_eq_lem_11468 (b : B) : (IsAbsExistsPred304 V fun q : Q D => q.isLeft ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.combinatorics_graph_eq_lem_462 b
  ⟨.inr (.inl a), core_arithmetic_iff_lem_92.2 ⟨rfl, ha⟩⟩

theorem log_card_sum_le_lem_70 [Fintype W] (hΦ : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorKronecker T₀) y D.node D.pos Φ fun b => integralDef_36 (D.mvpoly_poly_val_exists_lem b))
    (h0 : IsCoreArithmeticEqPred1650 t T T₀ s ∅ ≠ 0) : F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ s ∅) (D.coreArithmeticDef_1124 y)) ≤
      Φ + (∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.core_arithmetic_eq_lem_36 b := by
  have hsub : ∀ b, (IsAbsExistsPred304 V fun q : Q D => q.isLeft ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) ⊆ IsAbsExistsPred304 V fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b :=
    fun b => abs_subset_lem_28 fun _ h => h.2
  have h_mem_hyp_2456 : ∀ b, ∀ u ∈ IsAbsExistsPred304 V fun q : Q D => q.isLeft ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b, ∀ (h : CoreArithmeticStruct406 Z₀ W₀ X X₀ t) x,
      IsAbsAbsEqPred2 t u h x ≠ 0 → absDef_146 u x = some (coreArithmeticDef_646 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (core_arithmetic_iff_lem_814 v)
    · obtain ⟨hq, rfl⟩ := core_arithmetic_iff_lem_92.1 hu
      exact congrArg some (core_arithmetic_eq_lem_4918 hx hq)
  have hres := abs_eq_lem_866 t T T₀ s
  have h1 : mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (coreArithmeticDef_2852 t) ≠ 0 := fun h =>
    hres.matrix_linear_ne_zero_lem_18 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : IsCoreArithmeticMemPred22 t T T₀ s ≠ 0 := fun h => core_arithmetic_ne_zero_lem_698 (core_arithmetic_eq_lem_11468 hD) hsub h_mem_hyp_2456 h1
    (funext fun x => by rw [core_arithmetic_eq_lem_22434, h]; rfl)
  have v1 : F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticMemPred22 t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.tensor_liouville_le_of_prod_lem (Sum.map id Sum.inl) (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (IsAbsAbsEqPred2 t)) (IsCoreArithmeticMemPred22 t T T₀ s) (fun _ _ => 1)
    IsAbsEqPred34 (fun x => by rw [core_arithmetic_eq_lem_22434, prod_const_one, one_mul]) (D.coreArithmeticDef_1124 y)
  rw [show D.coreArithmeticDef_1124 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) * Real.log (IsCoreArithmeticEqPred20 Z₀ W₀ t b).card ≤ ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.MatrixLinearNs380)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.polynomial_rings_lt_lem_46 b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_card_le_lem_224 t hb) (abs_le_lem_2134 (abs_eq_lem_1112 b))
  have matrix_linear_le_lem_1238 := log_card_sum_le_lem_74 F (D.coreArithmeticDef_1124 y) (IsAbsMemPred54 t T T₀ s) (fun _ => absDef_146) (fun b h => some (coreArithmeticDef_646 t h b))
    (core_arithmetic_eq_lem_11468 hD) hsub h_mem_hyp_2456
  simp only [abs_eq_lem_1288, abs_eq_lem_38] at matrix_linear_le_lem_1238
  have primeSpectrumIdealPrimeDef_4 := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (abs_le_lem_916 (r := fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (ArtinGaloisNs144 Z₀ W₀ t))))
  have v6 : F.val (core_arithmetic_eq_lem_4396 (absDef_100 t Z₀ V) (D.coreArithmeticDef_1124 y)) =
      Fintype.card Z₀ * ∑ j, D.mvpolyPolySuppDef j * Real.log (Fintype.card t.AbelianHeightsNs490) := by
    simp only [absDef_100, log_card_sum_eq_lem_20, abs_eq_lem_1288, matrix_abs_eq_zero_lem_10, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have h_step_hyp_39770 : F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ s ∅) (D.coreArithmeticDef_1124 y)) ≤ _ := (F.tensor_liouville_le_lem_2 hres _).trans (F.tensor_liouville_le_lem_8 ..)
  change F.val (core_arithmetic_eq_lem_4396 (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (coreArithmeticDef_2852 t)) _) ≤ _ at matrix_linear_le_lem_1238
  simp only [← sum_mul] at v3
  simp only [log_card_sum_eq_lem_16, ← sum_mul] at v6 ⊢
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
