module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614LogCardSumPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3614WittSubspaceMainPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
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

def coreArithmeticDef_646 (h : CoreArithmeticStruct406 Z₀ W₀ X X₀ t) (b : B) : ArtinGaloisNs144 Z₀ W₀ t :=
  (h.1.2.2 b, h.2 b, coreArithmeticDef_954 D b (h.1.2.1 b))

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
      propIndicator ((∀ b, (z b).2 ∈ MatrixLinearNs2340 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [ConvexMeasureNs1988.coreArithmeticDef_88, propIndicator]
  split_ifs <;> simp

private theorem core_arithmetic_mem_lem_898 (b : B) (w : W₀) (l : Z₀ → t.MatrixLinearNs380) (ι : Z₀) :
    (w, l, coreArithmeticDef_954 D b ι) ∈ IsCoreArithmeticEqPred20 Z₀ W₀ t b := by
  unfold IsCoreArithmeticEqPred20 coreArithmeticDef_954; split_ifs <;> simp

theorem core_arithmetic_eq_lem_22434 (x : ∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => ArtinGaloisNs144 Z₀ W₀ t) p) :
    mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (IsAbsAbsEqPred2 t) x =
      IsCoreArithmeticMemPred22 t T T₀ s fun p => IsAbsEqPred34 p (x (Sum.map id Sum.inl p)) := by
  rw [IsCoreArithmeticMemPred22, ConvexMeasureNs1988.abelian_heights_le_lem]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.MatrixLinearNs380)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, coreArithmeticDef_954 D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun convexMeasureDef_152 hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (core_arithmetic_eq_zero_lem_742 fun e => core_arithmetic_eq_lem_15176 e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun polynomial_rings_lt_lem_158 _ => sum_congr rfl fun l _ => ?_
    simp only [IsAbsMemPred54, IsCoreArithmeticEqPred178, ConvexMeasureNs1988.abelian_heights_le_lem, mul_sum, sum_mul]
    refine sum_congr rfl fun submoduleDef_176 _ => ?_
    simp [core_arithmetic_mem_lem_1136, ConvexMeasureNs1988.tensorKronecker, PlacedTensorLiouville.tensorKronecker, IsAbsEqPred34, core_arithmetic_mem_lem_898, Fintype.prod_sum_type, IsAbsAbsEqPred2, coreArithmeticDef_646, polynomial_rings_dvd_of_mvpoly_poly_lem,
      prod_mul_distrib, prod_eq_lem_438, Sum.forall]
    ring
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
    obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
    simp only [funext_iff, Prod.mk.injEq, forall_and] at h ⊢
    exact ⟨⟨⟨h.1.2, h.2.1⟩, h.2.2.1⟩, h.1.1⟩
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ coreArithmeticDef_954 D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (H b).symm))⟩
    rw [prod_eq_zero (mem_univ b) (by rw [core_arithmetic_eq_zero_lem_742 hb, mul_zero]), zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_le_lem_224 {b : B} (hb : ¬D.pt b = true) : Real.log (IsCoreArithmeticEqPred20 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.MatrixLinearNs380) := by
  rw [IsCoreArithmeticEqPred20, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul, Real.log_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [Real.log_mul (Nat.cast_pos.2 h).ne' (pow_ne_zero _ (Nat.cast_pos.2 Fintype.card_pos).ne'),
      Real.log_pow]

def absDef_146 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, matrix_linear_mem_lem_2650 Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def coreArithmeticDef_2852 (p : V ⊕ Q D) (h : CoreArithmeticStruct406 Z₀ W₀ X X₀ t)
    (x : matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => ArtinGaloisNs144 Z₀ W₀ t) p) : ℚ :=
  IsAbsAbsEqPred2 t p h x * propIndicator (∀ b, p ∈ IsAbsExistsPred304 V (fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) → absDef_146 p x = some (coreArithmeticDef_646 t h b))

def absDef_100 (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :
    (V ⊕ Q D → D.J → Z₀ → t.AbelianHeightsNs490) → ℚ :=
  core_arithmetic_eq_lem_23790 (fun _ : D.J => Z₀ → t.AbelianHeightsNs490) fun j => IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def coreArithmeticDef_2396 : CoreArithmeticNs2198 Z₀ W₀ X X₀ t ≃ CoreArithmeticStruct406 Z₀ W₀ X X₀ t × (D.J → Z₀ → t.AbelianHeightsNs490) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem abs_eq_lem_866 :
    TensorRestricts (IsCoreArithmeticEqPred1650 t T T₀ s ∅) (tensorKronecker (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (coreArithmeticDef_2852 t)) (absDef_100 t Z₀ V)) := by
  rw [absDef_100, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (coreArithmeticDef_2396 t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.core_arithmetic_eq_lem_20506 (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [IsAbsPropPred52, coreArithmeticDef_2852, IsAbsAbsEqPred2, ConvexMeasureNs1208, coreArithmeticDef_2396]
  refine Loc.core_arithmetic_prop_lem_1552 (core_arithmetic_eq_lem_6966 eq_equivalence (core_arithmetic_prop_lem_2674
    (fun j => IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (coreArithmeticDef_646 t (coreArithmeticDef_2396 t h).1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q), (coreArithmeticDef_2396 t h).2))
    (fun y o => propIndicator (q.isLeft → o.1.2 = y.1.1) * propIndicator (MatrixLinearNs622 ∅ q → some o.1.1 = y.1.2.2) *
      propIndicator (o.2.1 = fun ι => core_arithmetic_eq_lem_13762 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [ConvexMeasureNs1208] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [core_arithmetic_eq_lem_13762, hl]
  · simp only [coreArithmeticDef_2852, IsAbsAbsEqPred2, absDef_146, core_arithmetic_iff_lem_92, Option.some_inj, ← prod_eq_lem_524]
    exact core_arithmetic_eq_lem_7614 ⟨fun k => ⟨k.1.2 _ rfl, k.2⟩,
      fun k => ⟨⟨fun _ => k.1, fun b hb => hb ▸ k.1⟩, k.2⟩⟩
  · have hg : MatrixLinearNs622 ∅ q → (coreArithmeticDef_646 t (coreArithmeticDef_2396 t h).1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)).2.2 = some (h.1.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) :=
      fun hH => if_pos (hH.resolve_left (core_arithmetic_iff_lem_848 q)).2
    simp only [IsAbsPropPred52, gen, core_arithmetic_eq_lem_9318 t (core_arithmetic_iff_lem_848 q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (core_arithmetic_eq_lem_7614 (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => propIndicator (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))

variable {ε γ₀ Φ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (F : Flat) (y : V → EuclideanPlaneR2)
include hD

omit [Fintype B] [DecidableEq V] in
theorem core_arithmetic_eq_lem_11468 (b : B) : (IsAbsExistsPred304 V fun q : Q D => q.isLeft ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.combinatorics_graph_eq_lem_462 b
  exact ⟨.inr (.inl a), core_arithmetic_iff_lem_92.2 ⟨rfl, rfl⟩⟩

theorem log_card_sum_le_lem_70 [Fintype W]
    (hΦ : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorKronecker T₀) y D.node D.pos Φ fun b => integralDef_36 (D.mvpoly_poly_val_exists_lem b))
    (h0 : IsCoreArithmeticEqPred1650 t T T₀ s ∅ ≠ 0) : F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ s ∅) (D.coreArithmeticDef_1124 y)) ≤
      Φ + (∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.core_arithmetic_eq_lem_36 b := by
  have hres := abs_eq_lem_866 t T T₀ s
  have hK : mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (coreArithmeticDef_2852 t) ≠ 0 := fun h =>
    hres.matrix_linear_ne_zero_lem_18 h0 (by rw [h]; funext; simp [tensorKronecker])
  have hf : ∀ b, ∀ u ∈ IsAbsExistsPred304 V (fun q : Q D => q.isLeft ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b), ∀ (h : CoreArithmeticStruct406 Z₀ W₀ X X₀ t) x,
      IsAbsAbsEqPred2 t u h x ≠ 0 → absDef_146 u x = some (coreArithmeticDef_646 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (core_arithmetic_iff_lem_814 v)
    · obtain ⟨hl, rfl⟩ := core_arithmetic_iff_lem_92.1 hu
      exact congrArg some (core_arithmetic_eq_lem_4918 hx hl)
  have hL : IsCoreArithmeticMemPred22 t T T₀ s ≠ 0 := fun h => core_arithmetic_ne_zero_lem_698 (core_arithmetic_eq_lem_11468 hD)
    (fun b => abs_subset_lem_28 fun q h => h.2) hf hK (funext fun z => by rw [core_arithmetic_eq_lem_22434, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (core_arithmetic_eq_lem_4396 (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (coreArithmeticDef_2852 t)) (D.coreArithmeticDef_1124 y)) ≤
      F.val (core_arithmetic_eq_lem_4396 (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (IsAbsAbsEqPred2 t)) (D.coreArithmeticDef_1124 y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      log_card_sum_le_lem_74 F _ _ (fun _ => absDef_146) (fun b h => some (coreArithmeticDef_646 t h b)) (core_arithmetic_eq_lem_11468 hD)
        (fun b => abs_subset_lem_28 fun q h => h.2) hf⟩
    rw [abs_eq_lem_1288, abs_eq_lem_1288, abs_eq_lem_38]
    linarith [abs_le_lem_916 hD (r := fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) fun _ h => h]
  have v3 := F.tensor_liouville_le_of_prod_lem (Sum.map id Sum.inl) (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (IsAbsAbsEqPred2 t)) (IsCoreArithmeticMemPred22 t T T₀ s)
    (fun _ _ => 1) IsAbsEqPred34 (fun z => by rw [core_arithmetic_eq_lem_22434]; simp) (D.coreArithmeticDef_1124 y)
  rw [show D.coreArithmeticDef_1124 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from
    funext fun p => by cases p <;> rfl] at v3
  have matrix_linear_le_lem_1238 : F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticMemPred22 t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) * Real.log (IsCoreArithmeticEqPred20 Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have primeSpectrumIdealPrimeDef_4 : ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) * Real.log (IsCoreArithmeticEqPred20 Z₀ W₀ t b).card ≤
      ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (integralDef_36 (D.mvpoly_poly_val_exists_lem b) * Real.log (Fintype.card t.MatrixLinearNs380))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b = true
      · simp [hD.polynomial_rings_lt_lem_46 b hb]
      · nlinarith [log_card_le_lem_224 (Z₀ := Z₀) (W₀ := W₀) t hb, abs_le_lem_2134 (abs_eq_lem_1112 (D := D) b)]
  rw [sum_add_distrib] at primeSpectrumIdealPrimeDef_4
  have v6 : F.val (core_arithmetic_eq_lem_4396 (absDef_100 t Z₀ V) (D.coreArithmeticDef_1124 y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.mvpolyPolySuppDef j * Real.log (Fintype.card t.AbelianHeightsNs490)) := by
    rw [absDef_100, log_card_sum_eq_lem_20]
    exact sum_congr rfl fun j _ => by
      rw [abs_eq_lem_1288, matrix_abs_eq_zero_lem_10, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [log_card_sum_eq_lem_16, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.tensor_liouville_le_lem_2 hres (D.coreArithmeticDef_1124 y),
    F.tensor_liouville_le_lem_8 (mvpoly_poly_lin_indep_le_lem (IsAbsMemPred54 t T T₀ s) (coreArithmeticDef_2852 t)) (absDef_100 t Z₀ V) (D.coreArithmeticDef_1124 y)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
