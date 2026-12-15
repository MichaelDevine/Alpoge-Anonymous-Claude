import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.PolynomialRings.WittSubspaceNs1048CoreArithmetic16
import Proofs.MatrixLinear.MatrixLinearNs1766MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs1766ShiftMatrixLinearEq

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 ConvexMeasureSitesNs polynomial_rings_prop_of_mvpoly_poly_lem_412 MatrixLinearNs1280 ConvexMeasureStruct138 CoreArithmeticNs1034 ConvexMeasureNs1122 coreArithmeticDef_584 artinGaloisDef_1574)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1766 (matrix_linear_eq_zero_lem_1066 matrix_linear_eq_zero_lem_400 matrix_linear_eq_zero_lem_10
  matrix_linear_eq_zero_lem_1618 matrix_linear_le_of_prime_supp_lem submoduleDef_12 matrix_linear_prop_lem_2228 matrix_linear_eq_lem_8404)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 wittDef_82 matrixLinearDef_1512 affineHeight wittSubspaceDef_564 Lift abs_exists_lem_108 IsSubmoduleEqPred6 absDef_436 val)

section IsLogCardExistsPred8
variable {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {B : Type}

private def IsConvexMeasureLtPred46 (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem convex_measure_eq_lem_7068 {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    IsConvexMeasureLtPred46 p D (d + p ^ D • s) = IsConvexMeasureLtPred46 p D d + s :=
  funext fun β => by
    simp only [IsConvexMeasureLtPred46, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem convex_measure_mem_lem_348 (p : ℕ) (G : MatrixLinearNs1280 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (IsConvexMeasureLtPred46 p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.card_abs_prod_le_lem (IsConvexMeasureLtPred46 p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem convex_measure_mem_lem_162 {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem convex_measure_eq_lem_3870 (p : ℕ) (G : MatrixLinearNs1280 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (IsConvexMeasureLtPred46 p D) G.π t = G.card_abs_prod_le_lem (IsConvexMeasureLtPred46 p D ⁻¹' {t}) := by
  rw [← convex_measure_mem_lem_348]
  classical
  convert (convex_measure_mem_lem_162 _ t).symm

private def convexMeasureDef_472 (p : ℕ) (G : MatrixLinearNs1280 N (B → ℕ)) (D : ℕ) : MatrixLinearNs1280 N (B → ℕ) where
  π := Finsupp.mapDomain (IsConvexMeasureLtPred46 p D) G.π
  idem t := by rw [convex_measure_eq_lem_3870, G.matrix_linear_lt_lem_34, Set.inter_self]
  matrix_linear_eq_zero_lem_1342 t t' h := by
    rw [convex_measure_eq_lem_3870, convex_measure_eq_lem_3870, G.matrix_linear_lt_lem_34, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      matrix_linear_eq_zero_lem_1066]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem convex_measure_eq_lem_1598 (p : ℕ) (G : MatrixLinearNs1280 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (convexMeasureDef_472 p G D).π t = G.card_abs_prod_le_lem (IsConvexMeasureLtPred46 p D ⁻¹' {t}) :=
  convex_measure_eq_lem_3870 p G D t

private theorem convex_measure_eq_lem_5182 (p : ℕ) (G : MatrixLinearNs1280 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (convexMeasureDef_472 p G D).core_arithmetic_prop_lem_12 H = G.core_arithmetic_prop_lem_12 (IsConvexMeasureLtPred46 p D ⁻¹' H) := by
  change Sub.matrixLinearDef_58 ((convexMeasureDef_472 p G D).card_abs_prod_le_lem H) ⊤ = Sub.matrixLinearDef_58 (G.card_abs_prod_le_lem _) ⊤
  rw [← convex_measure_mem_lem_348]
  rfl

private theorem convex_measure_le_lem_3746 {ι : Type} {G : MatrixLinearNs1280 N ι} {S : N.Sub Unit} (h : G.MatrixLinearNs130 S)
    (s : Set ι) : S.matrixLinearDef_58 (G.card_abs_prod_le_lem s) ≤ S := by
  classical
  unfold MatrixLinearNs1280.card_abs_prod_le_lem Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.matrixLinearDef_58 f ≤ S)
    (fun f g hf hg => (Sub.submodule_matrix_le_lem_6 f g S).trans (sup_le hf hg))
    ((Sub.matrix_linear_le_lem_1668 S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.matrix_linear_le_lem_1668 S).trans_le bot_le

private theorem convex_measure_prop_lem_1042 {p D : ℕ} {G : MatrixLinearNs1280 N (B → ℕ)} {S : N.Sub Unit} (h : G.MatrixLinearNs130 S) :
    (convexMeasureDef_472 p G D).MatrixLinearNs130 S :=
  fun t => by rw [convex_measure_eq_lem_1598]; exact convex_measure_le_lem_3746 h _

private theorem convex_measure_eq_lem_6318 {p : ℕ} (hp : 0 < p) {G : MatrixLinearNs1280 N (B → ℕ)} {D : ℕ} {f : N.toCoreArithmeticNs170.matrixLinearDef_1282}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (convexMeasureDef_472 p G D).π t = (convexMeasureDef_472 p G D).π (t + s) * f := by
  rw [convex_measure_eq_lem_1598, convex_measure_eq_lem_1598]
  set A := IsConvexMeasureLtPred46 p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ IsConvexMeasureLtPred46 p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, convex_measure_eq_lem_7068 hp]
    exact add_left_inj s
  have split : G.card_abs_prod_le_lem A + G.card_abs_prod_le_lem Aᶜ = 1 := by
    rw [← G.matrix_linear_lt_of_disjoint_lem disjoint_compl_right, Set.union_compl_self, G.disjoint_eq_lem_24]
  calc f * G.card_abs_prod_le_lem A = G.card_abs_prod_le_lem (IsConvexMeasureLtPred46 p D ⁻¹' {t + s}) * f * G.card_abs_prod_le_lem A :=
        (matrix_linear_eq_zero_lem_400 G h fun d hd => (mem d).2 hd).symm
    _ = G.card_abs_prod_le_lem (IsConvexMeasureLtPred46 p D ⁻¹' {t + s}) * f * (G.card_abs_prod_le_lem A + G.card_abs_prod_le_lem Aᶜ) := by
        rw [mul_add, matrix_linear_eq_zero_lem_10 (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end IsLogCardExistsPred8

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem convex_measure_le_lem_1840 (D : ℕ) (d : ConvexMeasureNs106 dep → ℕ) (β : ConvexMeasureNs106 dep) :
    convexMeasureDef_572 p (IsConvexMeasureLtPred46 p D d) β ≤ MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D d β ∧
      MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D d β ≤ convexMeasureDef_572 p (IsConvexMeasureLtPred46 p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one core_arithmetic_exists_lem_758).2 hk
  simp only [convexMeasureDef_572, IsConvexMeasureLtPred46]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo core_arithmetic_exists_lem_758.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi core_arithmetic_exists_lem_758.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem abs_le_lem_2364 {D : ℕ} {d : ConvexMeasureNs106 dep → ℕ} {β : ConvexMeasureNs106 dep} {y r : ℝ}
    (h : |y - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D d β| ≤ r) :
    |y - convexMeasureDef_572 p (IsConvexMeasureLtPred46 p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := convex_measure_le_lem_1840 (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem convex_measure_le_lem_706 {D : ℕ} {d w : ConvexMeasureNs106 dep → ℕ} {β : ConvexMeasureNs106 dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D (d + w) β ≤
      MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D (d + w) β =
      MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measurable_abs_le_lem_4 (P : ConvexMeasureNs1122) (a : ConvexMeasureNs106 dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurable_eq_lem_226).sub_const _).abs) measurable_const

variable {N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)}

omit [Finite ι] in
private theorem convex_measure_le_lem_3358 {E : Type} [Ring E] [Algebra (CoreArithmeticNs2718 p) E] {C : ConvexMeasureNs106 dep → ℕ}
    {t : CombinatoricsGraphNs4 C →₀ E} {Q Q' : (ConvexMeasureNs106 dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    abs_exists_lem_108 p (CoreArithmeticNs2718 p) t Q ≤ abs_exists_lem_108 p (CoreArithmeticNs2718 p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem convex_measure_eq_lem_2080 (a : ConvexMeasureStruct138 N (artinGaloisDef_1574 dep)) {D : ℕ} {s : CombinatoricsGraphNs4 dep} {f : N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : f ∈ IsSubmoduleEqPred6 p (CoreArithmeticNs2718 p) D a.T s) (d : ConvexMeasureNs106 dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show absDef_436 p I = p ^ D • (s : ConvexMeasureNs106 dep → ℕ) from funext hI]
    exact a.prop_fld_918 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem abs_exists_lem_84 (a : ConvexMeasureStruct138 N (artinGaloisDef_1574 dep)) {Q : (ConvexMeasureNs106 dep → ℕ) → Prop}
    {f : N.toCoreArithmeticNs170.matrixLinearDef_1282} (h : f ∈ abs_exists_lem_108 p (CoreArithmeticNs2718 p) a.T Q) (H : Set (ConvexMeasureNs106 dep → ℕ)) :
    (a.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f ≤ a.G.core_arithmetic_prop_lem_12 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := submoduleDef_12 _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact matrix_linear_le_of_prime_supp_lem _ (a.prop_fld_918 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem convex_measure_eq_zero_lem_948 (a : ConvexMeasureStruct138 N (artinGaloisDef_1574 dep)) {Q : (ConvexMeasureNs106 dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.toCoreArithmeticNs170.matrixLinearDef_1282} (h : f ∈ abs_exists_lem_108 p (CoreArithmeticNs2718 p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (CoreArithmeticNs2718 p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (CoreArithmeticNs2718 p)).2
    (matrix_linear_eq_zero_lem_1618 a.G fun d => by rw [a.prop_fld_918, hQ d _ hI, zero_mul])

variable {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ} {X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ} {P : ConvexMeasureNs1122} {D : ℕ} {η : ℝ}

private theorem convex_measure_eq_zero_lem_800 (g : PrimeSumStruct X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : CombinatoricsGraphNs4 (PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.convexMeasureDef_112 (artinGaloisDef_1574 dep))) (β : ConvexMeasureNs106 dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ absDef_436 p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine matrix_linear_eq_zero_lem_1618 g.a.G fun d => ?_
  have zero : g.a.G.π (d + absDef_436 p I) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have top := g.L.top _ coeff_ne_zero_of_val_lem β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + absDef_436 p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.prop_fld_918, zero, zero_mul]

private theorem convex_measure_eq_zero_of_card_sum_lem (g : PrimeSumStruct X P D η)
    (hp : Fintype.card (ConvexMeasureNs106 dep) * (P.R + P.Δ + 2) < p) {f : g.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : f ∈ abs_exists_lem_108 p (CoreArithmeticNs2718 p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine convex_measure_eq_zero_lem_948 g.a (fun d w hw => ?_) h
  by_contra coeff_ne_zero_of_val_lem
  have up : ∑ β, MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D (d + w) β ≤
      Fintype.card (ConvexMeasureNs106 dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D (d + w) β ≤ ∑ _β : ConvexMeasureNs106 dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ coeff_ne_zero_of_val_lem β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def convexMeasureDef_202 (g : PrimeSumStruct X P D η) :
    PolynomialRingsNs26 X P η (convexMeasureDef_472 p g.a.G D) (convexMeasureDef_572 p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  prop_fld_2162 := g.L.prop_fld_2162
  length := g.L.length
  IsMatrixLinearIffPred80 S h := convex_measure_prop_lem_1042 (g.L.IsMatrixLinearIffPred80 S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(convex_measure_le_lem_1840 (p := p) D d β).1]
  le_lift t := by
    rw [convex_measure_eq_lem_5182]
    refine g.a.G.combinatorics_graph_le_lem_32 fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.convex_measure_le_of_measurable_lem_48
      (P.measurable_abs_lt_lem.inter (measurable_abs_le_lem_4 P _ _))
      (P.measurable_abs_lt_lem.inter (measurable_abs_le_lem_4 P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : IsConvexMeasureLtPred46 p D d = t := hd
    rw [← e]
    linarith [abs_le_lem_2364 (p := p) (hy β)]
  lift_le E hE := by
    rw [convex_measure_eq_lem_5182]
    refine (g.L.lift_le E hE).trans (g.a.G.matrix_linear_eq_zero_lem_30 fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [abs_le_lem_2364 (p := p) (hy β)]

private theorem convex_measure_le_of_sum_lem_20 (g : PrimeSumStruct X P D η) (z : ConvexMeasureNs106 dep → ℤ) (T : Finset (ConvexMeasureNs106 dep))
    {J : g.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (matrix_eq_zero_lem_168 : J ∈ abs_exists_lem_108 p (CoreArithmeticNs2718 p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : ConvexMeasureNs106 dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - convexMeasureDef_572 p t β)) :
    ((convexMeasureDef_472 p g.a.G D).core_arithmetic_prop_lem_12 {t}).matrixLinearDef_58 (coreArithmeticDef_584 g.a.T (wittDef_82 p (CoreArithmeticNs2718 p) z) * J) ≤
      g.L.lift (X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 c) := by
  rw [convex_measure_eq_lem_5182, Sub.matrix_linear_eq_lem_2128]
  refine ((Sub.submodule_eq_lem_330 _).monotone_l (abs_exists_lem_84 g.a matrix_eq_zero_lem_168 _)).trans
    (g.a.G.matrix_linear_le_lem_1798 fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : IsConvexMeasureLtPred46 p D d = t := hd
  have h₁ := convex_measure_le_lem_706 (p := p) (d := d) (hw β hβ)
  have h₂ := (convex_measure_le_lem_1840 (p := p) D d β).2
  rw [← e]
  linarith

private theorem sum_eq_lem_38 {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem supp_lt_lem_6 {β : ConvexMeasureNs106 dep} {s : CombinatoricsGraphNs4 dep}
    (IsPolyCoeffNatDegLePred6 : ∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) (Finsupp.single β 1))
    (h_le_hyp_2630 : affineHeight p (Finsupp.single β 1) < affineHeight p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ matrixLinearDef_1512 p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : ConvexMeasureNs106 dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ wittSubspaceDef_564 {l} l' := fun l l' => by
    simp only [wittSubspaceDef_564]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (wittSubspaceDef_564 {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      wittSubspaceDef_564 {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := IsPolyCoeffNatDegLePred6 l
    rwa [matrixLinearDef_1512, matrixLinearDef_1512, single, sum_eq_lem_38] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [affineHeight, affineHeight, single, sum_eq_lem_38] at h_le_hyp_2630
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have tower : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra coeff_ne_zero_of_val_lem
    have h := deg γ.1.1
    have zero : wittSubspaceDef_564 {γ.1.1} β.1.1 = 0 := by simp [wittSubspaceDef_564, Ne.symm coeff_ne_zero_of_val_lem]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (wittSubspaceDef_564 {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (wittSubspaceDef_564 {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [wittSubspaceDef_564, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨tower γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : ConvexMeasureNs106 dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (wittSubspaceDef_564 {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : wittSubspaceDef_564 {β.1.1} γ'.1.1 = 1 := by simp [wittSubspaceDef_564, tower γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : wittSubspaceDef_564 {β.1.1} β.1.1 = 1 := by simp [wittSubspaceDef_564]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have h_ne_zero_hyp_934 : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, h_ne_zero_hyp_934, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [matrix_linear_eq_lem_8404 IsPolyCoeffNatDegLePred6 1, matrixLinearDef_1512, single]
    simp

omit [Finite ι] in
private theorem mvpoly_poly_supp_mem_lem_110 [Fintype ι] {E : Type} [Ring E] [Algebra (CoreArithmeticNs2718 p) E]
    {T : CombinatoricsGraphNs4 (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.convexMeasureDef_112 dep) →₀ E} {e : (ι → ℤ) → CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep}
    {ϱ : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₐ[CoreArithmeticNs2718 p] E} {ν : ConvexMeasureNs106 dep → E} (hl : Lift p (CoreArithmeticNs2718 p) D T e ϱ ν) (β : ConvexMeasureNs106 dep) :
    ∃ r : CombinatoricsGraphNs4 dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ IsSubmoduleEqPred6 p (CoreArithmeticNs2718 p) D T s ∧ (s ∈ r.support →
        (∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) (Finsupp.single β 1)) ∧
          affineHeight p (Finsupp.single β 1) < affineHeight p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : CombinatoricsGraphNs4 dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' coeff_ne_zero_of_val_lem _ => by simp [Ne.symm coeff_ne_zero_of_val_lem],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra coeff_ne_zero_of_val_lem
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (CoreArithmeticNs2718 p)).1 (SetLike.le_def.1 (iSup_le fun h => (coeff_ne_zero_of_val_lem h).elim) (hr s)))

omit [Finite ι] in
private theorem convex_measure_lt_lem_54 (β : ConvexMeasureNs106 dep) : polynomial_rings_prop_of_mvpoly_poly_lem_412 {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]

end Action

theorem convex_measure_eq_lem_5092 : IsPrimeCardExistsPred10 := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.coreArithmeticDef_16 p dep (CoreArithmeticNs2718 p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : ConvexMeasureNs106 dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toCoreArithmeticNs170.matrixLinearDef_1282 D g.a.T g.a.rep fun I β hI =>
    convex_measure_eq_zero_lem_800 g (cut β) I β hI
  choose r hr using mvpoly_poly_supp_mem_lem_110 hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := convexMeasureDef_472 p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            core_arithmetic_exists_lem_1016 := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact convex_measure_eq_lem_6318 hp0 (convex_measure_eq_lem_2080 g.a (hlift.convex_measure_eq_zero_lem_1016 β)) t
            prop_fld_1000 := fun β s t => convex_measure_eq_lem_6318 hp0 (convex_measure_eq_lem_2080 g.a ((hr β).2 s).1) t
            supp_mem_fld := fun β s hs => supp_lt_lem_6 (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨matrix_linear_prop_lem_2228 g.a.rep (hlift.convex_measure_eq_zero_lem_1016 β) (hlift.convex_measure_eq_zero_lem_1016 β'),
                matrix_linear_prop_lem_2228 g.a.rep (hlift.convex_measure_eq_zero_lem_1016 β) ((hr β').2 s').1,
                matrix_linear_prop_lem_2228 g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := convexMeasureDef_202 g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, matrix_eq_zero_lem_168, h_sum_hyp_8⟩ := hlift.point z
    rw [sub_eq_zero.1 (convex_measure_eq_zero_of_card_sum_lem g hp h_sum_hyp_8)]
    exact convex_measure_le_of_sum_lem_20 g _ T (convex_measure_le_lem_3358 (fun w hw β _ => hw β) matrix_eq_zero_lem_168) t c hc
  · obtain ⟨J, matrix_eq_zero_lem_168, f, core_arithmetic_eq_zero_lem_46, hf⟩ := hlift.top β
    refine ⟨f, core_arithmetic_eq_zero_lem_46, fun t c hc => ?_⟩
    rw [← hf, ← convex_measure_lt_lem_54 β]
    refine convex_measure_le_of_sum_lem_20 g _ {β} (convex_measure_le_lem_3358 (fun w hw β' hβ' => ?_) matrix_eq_zero_lem_168) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end Arithmetic2.EffectiveAbcEngine
