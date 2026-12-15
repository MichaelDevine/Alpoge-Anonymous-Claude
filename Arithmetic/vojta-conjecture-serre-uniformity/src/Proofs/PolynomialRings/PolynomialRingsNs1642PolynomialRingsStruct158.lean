import Proofs.MatrixLinear.PolynomialRingsNs1642GradingMatrixLinearEq

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 MatrixLinearNs1280 InjSurjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 matrixLinearDef_1512 wittSubspaceDef_564)

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine.PolynomialRingsNs1642

section CoreArithmeticNs2216
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : ConvexMeasureBlocksNs2 p dep) (h : ℕ)

abbrev PolynomialRingsStruct158 : Type := AddMonoidAlgebra Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 (CombinatoricsGraphNs4 dep)

abbrev polynomialRingsDef_706 : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 →+* PolynomialRingsStruct158 Z := AddMonoidAlgebra.singleZeroRingHom

theorem polynomial_rings_eq_lem_1368 (f : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282) :
    polynomialRingsDef_706 Z f = AddMonoidAlgebra.single 0 f := rfl

def polynomialRingsDef_902 (β : ConvexMeasureNs106 dep) : PolynomialRingsStruct158 Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def suppSumDef_6 (β : ConvexMeasureNs106 dep) : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : ConvexMeasureNs106 dep) (v : ℕ) : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 := Z.G.card_abs_prod_le_lem {t | t β = v}

def polynomialRingsDef_1226 (p h : ℕ) (β : ConvexMeasureNs106 dep) : ℕ := p ^ β.1.2 * h

def sumDef_156 (β : ConvexMeasureNs106 dep) : PolynomialRingsStruct158 Z :=
  ∑ v ∈ Finset.range (polynomialRingsDef_1226 p h β + 1), (polynomialRingsDef_902 Z β - polynomialRingsDef_706 Z (suppSumDef_6 Z β)) ^ v *
    polynomialRingsDef_706 Z (Z.ν β ^ (polynomialRingsDef_1226 p h β - v) * slice Z β v)

def mvpolyPolyAbsDef_36 (β : ConvexMeasureNs106 dep) : PolynomialRingsStruct158 Z :=
  ∑ v ∈ Finset.range (polynomialRingsDef_1226 p h β + 1), polynomialRingsDef_902 Z β ^ v *
    polynomialRingsDef_706 Z (Z.ν β ^ (polynomialRingsDef_1226 p h β - v) * slice Z β v)

def linear_recurrence_eq_of_computable_lem_4 (F : ConvexMeasureNs106 dep → PolynomialRingsStruct158 Z) : List (ConvexMeasureNs106 dep) → PolynomialRingsStruct158 Z
  | [] => 1
  | β :: l => linear_recurrence_eq_of_computable_lem_4 F l * F β

theorem mvpoly_poly_supp_lt_lem_2 (β : ConvexMeasureNs106 dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + suppSumDef_6 Z β := by
  rw [Z.generator β, suppSumDef_6, Finsupp.sum]

theorem polynomial_rings_lt_of_supp_lem_2 {β : ConvexMeasureNs106 dep} {s : CombinatoricsGraphNs4 dep} (hs : s ∈ (Z.r β).support) {γ : ConvexMeasureNs106 dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.supp_mem_fld β s hs).1 γ hγ).2

theorem polynomial_rings_eq_zero_of_supp_lem_2 {β j : ConvexMeasureNs106 dep} (hj : j.1.2 ≤ β.1.2) {s : CombinatoricsGraphNs4 dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (polynomial_rings_lt_of_supp_lem_2 Z hs hjs))

theorem polynomial_rings_eq_lem_7136 (β : ConvexMeasureNs106 dep) (n : ℕ) : MatrixLinearGradingNs Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : ConvexMeasureNs106 dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using MatrixLinearGradingNs.pow Z.G (Z.core_arithmetic_exists_lem_1016 β) n

theorem polynomial_rings_prop_lem_1334 {j k : ConvexMeasureNs106 dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  matrix_linear_prop_lem_1570 Z.G (polynomial_rings_eq_lem_7136 Z k n) fun t => by simp [hjk]

theorem polynomial_rings_prop_lem_1446 (k : ConvexMeasureNs106 dep) {s : CombinatoricsGraphNs4 dep} {j : ConvexMeasureNs106 dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  matrix_linear_prop_lem_1570 Z.G (Z.prop_fld_1000 k s) fun t => by simp [hsj]

theorem polynomial_rings_prop_lem_756 {k j : ConvexMeasureNs106 dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (suppSumDef_6 Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => polynomial_rings_prop_lem_1446 Z k (polynomial_rings_eq_zero_of_supp_lem_2 Z hj hs) v

theorem polynomial_rings_eq_lem_1598 (k j : ConvexMeasureNs106 dep) (n : ℕ) : Commute (suppSumDef_6 Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem polynomial_rings_eq_lem_692 (k j : ConvexMeasureNs106 dep) : Commute (suppSumDef_6 Z k) (suppSumDef_6 Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem mvpoly_poly_ne_lem_12 (β : ConvexMeasureNs106 dep) (F : PolynomialRingsStruct158 Z) : Commute (polynomialRingsDef_902 Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem mvpoly_poly_prop_lem_256 {j k : ConvexMeasureNs106 dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (sumDef_156 Z h j) (polynomialRingsDef_706 Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [mvpoly_poly_supp_lt_lem_2]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (mvpoly_poly_ne_lem_12 Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using polynomial_rings_eq_lem_1598 Z j k 1) (polynomial_rings_eq_lem_692 Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (polynomial_rings_eq_lem_1598 Z k j _).symm
  · exact Commute.add_right (by simpa using (polynomial_rings_prop_lem_1334 Z hjk 1 v).symm)
      (polynomial_rings_prop_lem_756 Z hj v).symm

theorem abs_eq_lem_336 (β : ConvexMeasureNs106 dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.card_abs_prod_le_lem {t | t β + 1 = v} := by
  rw [slice, abs_mem_lem_308 Z.G (Z.core_arithmetic_exists_lem_1016 β)]
  congr 2
  ext t; simp

theorem mvpoly_poly_eq_lem_1612 (β : ConvexMeasureNs106 dep) :
    sumDef_156 Z h β * polynomialRingsDef_706 Z (Z.ϱ (MvPolynomial.X β)) = polynomialRingsDef_902 Z β * sumDef_156 Z h β -
      (polynomialRingsDef_902 Z β - polynomialRingsDef_706 Z (suppSumDef_6 Z β)) ^ (polynomialRingsDef_1226 p h β + 1) *
        polynomialRingsDef_706 Z (slice Z β (polynomialRingsDef_1226 p h β)) := by
  set A := polynomialRingsDef_902 Z β - polynomialRingsDef_706 Z (suppSumDef_6 Z β) with hA
  set T := polynomialRingsDef_1226 p h β
  have h_prod_mem_hyp_4 : Commute (polynomialRingsDef_706 Z (suppSumDef_6 Z β)) (sumDef_156 Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (mvpoly_poly_ne_lem_12 Z β _).symm (Commute.refl _)) v
    · exact polynomial_rings_eq_lem_1598 Z β β _
    · exact polynomial_rings_prop_lem_756 Z le_rfl v
  have h_eq_hyp_2426 : sumDef_156 Z h β * polynomialRingsDef_706 Z (Z.ν β) =
      A * sumDef_156 Z h β - A ^ (T + 1) * polynomialRingsDef_706 Z (slice Z β T) := by
    simp only [sumDef_156, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * polynomialRingsDef_706 Z (Z.ν β ^ (T - 0) * slice Z β 0) * polynomialRingsDef_706 Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, abs_eq_lem_336]
      simp [matrix_linear_eq_zero_lem_1066]
    have hT : A * (A ^ T * polynomialRingsDef_706 Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * polynomialRingsDef_706 Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * polynomialRingsDef_706 Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          polynomialRingsDef_706 Z (Z.ν β)
        = A ^ (u + 1) * polynomialRingsDef_706 Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * polynomialRingsDef_706 Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [abs_eq_lem_336, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * polynomialRingsDef_706 Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [mvpoly_poly_supp_lt_lem_2, map_add, mul_add, h_eq_hyp_2426, ← h_prod_mem_hyp_4.eq, hA]
  noncomm_ring

theorem polynomial_rings_eq_lem_4118 (F : ConvexMeasureNs106 dep → PolynomialRingsStruct158 Z) (l₁ l₂ : List (ConvexMeasureNs106 dep)) :
    linear_recurrence_eq_of_computable_lem_4 Z F (l₁ ++ l₂) = linear_recurrence_eq_of_computable_lem_4 Z F l₂ * linear_recurrence_eq_of_computable_lem_4 Z F l₁ := by
  induction l₁ with
  | nil => simp [linear_recurrence_eq_of_computable_lem_4]
  | cons β l ih => simp [linear_recurrence_eq_of_computable_lem_4, ih, mul_assoc]

theorem polynomial_rings_prop_lem_52 (F : ConvexMeasureNs106 dep → PolynomialRingsStruct158 Z) (x : PolynomialRingsStruct158 Z) (l : List (ConvexMeasureNs106 dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (linear_recurrence_eq_of_computable_lem_4 Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def polynomialRingsDef_652 (l : List (ConvexMeasureNs106 dep)) (x : ConvexMeasureNs106 dep → ℕ) : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  (l.map fun β => Z.ν β ^ x β).prod

def prodDef_62 (l : List (ConvexMeasureNs106 dep)) (x : ConvexMeasureNs106 dep → ℕ) : CombinatoricsGraphNs4 dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem polynomial_rings_eq_lem_3908 (β γ : ConvexMeasureNs106 dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem polynomial_rings_eq_lem_4106 (l : List (ConvexMeasureNs106 dep)) (x y : ConvexMeasureNs106 dep → ℕ) :
    polynomialRingsDef_652 Z l (x + y) = polynomialRingsDef_652 Z l x * polynomialRingsDef_652 Z l y := by
  induction l with
  | nil => simp [polynomialRingsDef_652]
  | cons β l ih =>
    simp only [polynomialRingsDef_652, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact polynomial_rings_eq_lem_3908 Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem polynomial_rings_eq_lem_3678 {l₁ l₂ : List (ConvexMeasureNs106 dep)} (hl : l₁.Perm l₂) (x : ConvexMeasureNs106 dep → ℕ) :
    polynomialRingsDef_652 Z l₁ x = polynomialRingsDef_652 Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    polynomial_rings_eq_lem_3908 Z β γ _ _))

theorem polynomial_rings_exists_lem_400 (l : List (ConvexMeasureNs106 dep)) (x : ConvexMeasureNs106 dep → ℕ) :
    ∃ δ, MatrixLinearGradingNs Z.G (polynomialRingsDef_652 Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [polynomialRingsDef_652]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show MatrixLinearGradingNs Z.G (Z.ν β ^ x β * polynomialRingsDef_652 Z l x) _ from
      (polynomial_rings_eq_lem_7136 Z β (x β)).mul Z.G hδ⟩

theorem polynomial_rings_prop_lem_364 {β γ : ConvexMeasureNs106 dep} (h_ne_hyp_96 : β ≠ γ) (m : CombinatoricsGraphNs4 dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (mvpolyPolyAbsDef_36 Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((mvpoly_poly_ne_lem_12 Z γ _).symm).pow_right v
  · rw [polynomial_rings_eq_lem_1368]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((polynomial_rings_eq_lem_3908 Z β γ _ _).mul_right (polynomial_rings_prop_lem_1334 Z h_ne_hyp_96.symm k v))

theorem polynomial_rings_le_lem_1106 (β : ConvexMeasureNs106 dep) (u : ConvexMeasureNs106 dep → ℕ) :
    mvpolyPolyAbsDef_36 Z h β * polynomialRingsDef_706 Z (Z.G.π u) = if u β ≤ polynomialRingsDef_1226 p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (polynomialRingsDef_1226 p h β - u β)) *
        polynomialRingsDef_706 Z (Z.G.π u) else 0 := by
  classical
  have h_abs_hyp_36 : ∀ v, polynomialRingsDef_902 Z β ^ v * polynomialRingsDef_706 Z (Z.ν β ^ (polynomialRingsDef_1226 p h β - v) * slice Z β v) *
      polynomialRingsDef_706 Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (polynomialRingsDef_1226 p h β - u β)) * polynomialRingsDef_706 Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, matrix_linear_mem_lem_1570]
    by_cases core_arithmetic_eq_lem_15176 : u β = v
    · subst core_arithmetic_eq_lem_15176
      simp only [Set.mem_ofPred_eq, ite_true, polynomialRingsDef_902, AddMonoidAlgebra.single_pow, one_pow,
        polynomial_rings_eq_lem_1368, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [core_arithmetic_eq_lem_15176]
  rw [mvpolyPolyAbsDef_36, Finset.sum_mul]
  simp only [h_abs_hyp_36]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem polynomial_rings_le_lem_972 (u : ConvexMeasureNs106 dep → ℕ) (l : List (ConvexMeasureNs106 dep)) (hl : l.Nodup) :
    linear_recurrence_eq_of_computable_lem_4 Z (mvpolyPolyAbsDef_36 Z h) l * polynomialRingsDef_706 Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ polynomialRingsDef_1226 p h β then AddMonoidAlgebra.single (prodDef_62 l u)
        (polynomialRingsDef_652 Z l fun β => polynomialRingsDef_1226 p h β - u β) * polynomialRingsDef_706 Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [linear_recurrence_eq_of_computable_lem_4, prodDef_62, polynomialRingsDef_652, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [linear_recurrence_eq_of_computable_lem_4, mul_assoc, polynomial_rings_le_lem_1106]
    by_cases hβ : u β ≤ polynomialRingsDef_1226 p h β
    · rw [ite_eq_left hβ]
      have hc := polynomial_rings_prop_lem_52 Z (mvpolyPolyAbsDef_36 Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (polynomialRingsDef_1226 p h β - u β))) l
        fun γ hγ => (polynomial_rings_prop_lem_364 Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases h_prod_mem_hyp_4 : ∀ γ ∈ l, u γ ≤ polynomialRingsDef_1226 p h γ
      · have core_arithmetic_eq_lem_7230 : ∀ γ ∈ β :: l, u γ ≤ polynomialRingsDef_1226 p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, h_prod_mem_hyp_4 γ hγ]
        rw [ite_eq_left h_prod_mem_hyp_4, ite_eq_left core_arithmetic_eq_lem_7230, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [prodDef_62, polynomialRingsDef_652]
      · rw [ite_eq_right h_prod_mem_hyp_4, ite_eq_right fun h' => h_prod_mem_hyp_4 fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def disjointDef (dep : ι → ℕ) : List (ConvexMeasureNs106 dep) :=
  (Finset.univ : Finset (ConvexMeasureNs106 dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def polynomialRingsDef_258 : PolynomialRingsStruct158 Z := linear_recurrence_eq_of_computable_lem_4 Z (sumDef_156 Z h) (disjointDef dep)

omit [DecidableEq ι] in
theorem polynomial_rings_eq_lem_1176 : (disjointDef dep).Perm (Finset.univ : Finset (ConvexMeasureNs106 dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem polynomial_rings_mem_lem_556 : (disjointDef dep).Nodup := polynomial_rings_eq_lem_1176.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem polynomial_rings_le_lem_1498 (β : ConvexMeasureNs106 dep) : β ∈ disjointDef dep :=
  polynomial_rings_eq_lem_1176.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem polynomial_rings_le_lem_1266 : (disjointDef dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : ConvexMeasureNs106 dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (ConvexMeasureNs106 dep)).toList
  unfold disjointDef
  simpa using this

theorem polynomial_rings_eq_lem_1058 : (disjointDef dep).toFinset = Finset.univ := by
  ext β; simp [polynomial_rings_le_lem_1498]


def IsSuppLePred2 (p : ℕ) (β : ConvexMeasureNs106 dep) : ι → ℝ := fun l => wittSubspaceDef_564 {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem supp_mem_lem {β : ConvexMeasureNs106 dep} {S : Finset (ConvexMeasureNs106 dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : CombinatoricsGraphNs4 dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := polynomial_rings_lt_of_supp_lem_2 Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section h_step_hyp_47354
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : ConvexMeasureNs106 dep → V)

theorem polynomial_rings_prop_lem_720 (β : ConvexMeasureNs106 dep) (S : Finset (ConvexMeasureNs106 dep)) :
    MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt S) (polynomialRingsDef_902 Z β) (wt β) :=
  matrix_linear_prop_lem_1598 β

theorem polynomial_rings_prop_of_supp_lem_12 {β : ConvexMeasureNs106 dep} {S : Finset (ConvexMeasureNs106 dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt S) (polynomialRingsDef_706 Z (suppSumDef_6 Z β)) x := by
  rw [suppSumDef_6, map_sum]
  refine sum_mem_lem_1842 _ fun s hs => ?_
  rw [polynomial_rings_eq_lem_1368]
  refine matrix_linear_prop_lem_584 (Z.prop_fld_1000 β s) fun t => ?_
  rw [matrix_linear_eq_of_supp_lem_24 wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem polynomial_rings_prop_lem_1730 {β : ConvexMeasureNs106 dep} {S : Finset (ConvexMeasureNs106 dep)} (hβ : β ∉ S) (k v : ℕ) :
    MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S))
      (polynomialRingsDef_706 Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt (insert β S)) (sumDef_222 wt (insert β S))
      (polynomialRingsDef_706 Z (Z.ν β ^ k)) 0 := by
    rw [polynomial_rings_eq_lem_1368]
    exact matrix_linear_prop_lem_584 (polynomial_rings_eq_lem_7136 Z β k) fun t => by
      rw [matrix_linear_eq_lem_10224 wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S))
      (polynomialRingsDef_706 Z (slice Z β v)) (-(v • wt β)) := by
    rw [polynomial_rings_eq_lem_1368, slice]
    exact matrix_linear_prop_lem_658 fun t ht => by
      rw [matrix_linear_eq_lem_10094 wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem polynomial_rings_prop_of_supp_lem_10 {β : ConvexMeasureNs106 dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (ConvexMeasureNs106 dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S)) (sumDef_156 Z h β) 0 := by
  have hA := (polynomial_rings_prop_lem_720 Z wt β (insert β S)).core_arithmetic_prop_lem_12
    (polynomial_rings_prop_of_supp_lem_12 Z wt (fun s hs => supp_mem_lem Z hS hs) hwt)
  refine sum_mem_lem_1842 _ fun v _ => ((hA.pow v).mul (polynomial_rings_prop_lem_1730 Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem polynomial_rings_prop_lem_1968 (β : ConvexMeasureNs106 dep) {S : Finset (ConvexMeasureNs106 dep)} (hβ : β ∉ S) :
    MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S)) (mvpolyPolyAbsDef_36 Z h β) 0 :=
  sum_mem_lem_1842 _ fun v _ => (((polynomial_rings_prop_lem_720 Z wt β (insert β S)).pow v).mul
    (polynomial_rings_prop_lem_1730 Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem polynomial_rings_prop_of_supp_lem_4 {β : ConvexMeasureNs106 dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (ConvexMeasureNs106 dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S))
      (sumDef_156 Z h β - mvpolyPolyAbsDef_36 Z h β) (wt β) := by
  have hd := fun s hs => supp_mem_lem Z hS (β := β) (s := s) hs
  have hB := polynomial_rings_prop_lem_720 Z wt β (insert β S)
  have hA := hB.core_arithmetic_prop_lem_12 (polynomial_rings_prop_of_supp_lem_12 Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt (insert β S)) (sumDef_222 wt (insert β S))
      (polynomialRingsDef_902 Z β - polynomialRingsDef_706 Z (suppSumDef_6 Z β) - polynomialRingsDef_902 Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact matrix_linear_eq_lem_5298.core_arithmetic_prop_lem_12 (polynomial_rings_prop_of_supp_lem_12 Z wt hd hwt)
  rw [sumDef_156, mvpolyPolyAbsDef_36, ← Finset.sum_sub_distrib]
  refine sum_mem_lem_1842 _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.matrix_linear_prop_lem_22 hB hAB v).mul (polynomial_rings_prop_lem_1730 Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem polynomial_rings_le_lem_872 (F : ConvexMeasureNs106 dep → PolynomialRingsStruct158 Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S)) (F β) 0)
    (l : List (ConvexMeasureNs106 dep)) : ∀ S : Finset (ConvexMeasureNs106 dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (S ∪ l.toFinset)) (linear_recurrence_eq_of_computable_lem_4 Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [linear_recurrence_eq_of_computable_lem_4] using (matrix_linear_eq_lem_5344 fun _ => le_rfl :
      MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS h_mvpoly_poly_le_hyp_2 h_step_hyp_24042
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h_mvpoly_poly_le_hyp_2
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) h_mvpoly_poly_le_hyp_2.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h_mvpoly_poly_le_hyp_2.1 b hb, h_step_hyp_24042 γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => h_step_hyp_24042 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [linear_recurrence_eq_of_computable_lem_4] using hl.mul hβ

theorem polynomial_rings_prop_lem_1924 (F F₀ : ConvexMeasureNs106 dep → PolynomialRingsStruct158 Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (ConvexMeasureNs106 dep)) : ∀ S : Finset (ConvexMeasureNs106 dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt S) (sumDef_222 wt (S ∪ l.toFinset))
        (linear_recurrence_eq_of_computable_lem_4 Z F l - linear_recurrence_eq_of_computable_lem_4 Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [linear_recurrence_eq_of_computable_lem_4] using matrix_linear_eq_lem_5298
  | cons β l ih =>
    intro S hnd hS h_mvpoly_poly_le_hyp_2 h_step_hyp_24042
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h_mvpoly_poly_le_hyp_2
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have h_le_hyp_10802 : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [h_mvpoly_poly_le_hyp_2.1 b hb, h_step_hyp_24042 γ hγ b (List.mem_cons_of_mem _ hb)]
    have h_eq_hyp_2298 := hS β (by simp)
    have h_le_hyp_7360 : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => h_step_hyp_24042 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem h_mvpoly_poly_le_hyp_2.2 h_le_hyp_10802
    have h₂ := polynomial_rings_le_lem_872 Z wt F₀ hF₀ l (insert β S) hnd.2 hmem h_mvpoly_poly_le_hyp_2.2 h_le_hyp_10802
    rw [e] at h₁ h₂
    have split : linear_recurrence_eq_of_computable_lem_4 Z F (β :: l) - linear_recurrence_eq_of_computable_lem_4 Z F₀ (β :: l) =
        (linear_recurrence_eq_of_computable_lem_4 Z F l - linear_recurrence_eq_of_computable_lem_4 Z F₀ l) * F β + linear_recurrence_eq_of_computable_lem_4 Z F₀ l * (F β - F₀ β) := by
      simp only [linear_recurrence_eq_of_computable_lem_4]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S h_eq_hyp_2298 h_le_hyp_7360)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S h_eq_hyp_2298 h_le_hyp_7360)).mono (le_of_eq (add_zero _).symm))

theorem polynomial_rings_prop_of_supp_lem_14
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    MatrixLinearGradingNs2 Z.G wt (sumDef_222 wt ∅) (sumDef_222 wt Finset.univ) (polynomialRingsDef_258 Z h) 0 := by
  have := polynomial_rings_le_lem_872 Z wt (sumDef_156 Z h)
    (fun β _ hβ hS => polynomial_rings_prop_of_supp_lem_10 Z h wt (hwt β) hβ hS) (disjointDef dep) ∅ polynomial_rings_mem_lem_556
    (by simp) polynomial_rings_le_lem_1266 (by simp)
  rwa [Finset.empty_union, polynomial_rings_eq_lem_1058] at this
end h_step_hyp_47354

end CoreArithmeticNs2216
end Arithmetic2.EffectiveAbcEngine.PolynomialRingsNs1642
