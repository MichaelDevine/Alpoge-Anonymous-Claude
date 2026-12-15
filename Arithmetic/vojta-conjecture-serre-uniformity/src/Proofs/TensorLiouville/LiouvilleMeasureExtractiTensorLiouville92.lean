module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446
import Proofs.TensorLiouville.CoreArithmeticNs726MatrixLinearExpansion
import Proofs.CoreArithmetic.CoreArithmeticNs726AbsEqZero
import Proofs.CoreArithmetic.CoreArithmeticNs726ProdEqZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def tensorLiouvilleDef_92 (y : V → EuclideanPlaneR2) : Set EuclideanPlaneR2 := convexHull ℝ (Set.range y)

def tensorLiouvilleDef_54 (y : V → EuclideanPlaneR2) (v : V) : tensorLiouvilleDef_92 y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def IsCompactConvexSubsetPred (R : Set EuclideanPlaneR2) (K : B → Set EuclideanPlaneR2) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def ConvexMeasureNs1540 (F : Flat) {R : Set EuclideanPlaneR2} {G : ℝ} (K : B → Set EuclideanPlaneR2) (ψ : TensorLiouvilleExtNs R B G) : Prop :=
  ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlaneR2) ∈ K b) → ψ.I b pos ≤ integralDef_36 (K b)

def MatrixLinearNs1182 (F : Flat) (T : ConvexMeasureNs1988 B Z W V X) (y : V → EuclideanPlaneR2) (K : B → Set EuclideanPlaneR2) : ℝ :=
  sInf {r | ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ ∧ r = ψ.val T (tensorLiouvilleDef_54 y)}

variable (F : Flat) {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem tensor_liouville_eq_lem_714 {R : Set EuclideanPlaneR2} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = IsAbsLePred4 node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem tensor_liouville_eq_of_surj_lem {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) {ψ : TensorLiouvilleExtNs R B G} (h : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ integralDef_36 (IsAbsLePred4 node (Subtype.val ∘ pos) b)) :
    ConvexMeasureNs1540 F (fun b => convexHull ℝ (IsAbsLePred4 node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have coeff_ne_zero_of_val_lem : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (IsAbsLePred4 node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h_eq_hyp_1442 := CoreArithmeticNs726.core_arithmetic_le_lem_3802 hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [tensor_liouville_eq_lem_714] at h_eq_hyp_1442
  linarith [hI b]

theorem ConvexMeasureNs1540.tensor_liouville_eq_lem_410 {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) {K : B → Set EuclideanPlaneR2} {ψ : TensorLiouvilleExtNs R B G} (h : ConvexMeasureNs1540 F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlaneR2) ∈ K (node a)) :
    IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => integralDef_36 (K b) := by
  intro M _ MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.tensor_liouville_le_lem_64 _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.log_card_sum_eq_lem_22 hG h0 y node pos MatrixLinearNs2340 (CoreArithmeticNs726.core_arithmetic_nonempty_lem_4 coeff_ne_zero_of_val_lem)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem ConvexMeasureNs1540.mono {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) {K K' : B → Set EuclideanPlaneR2} {ψ : TensorLiouvilleExtNs R B G} (h : ConvexMeasureNs1540 F K ψ)
    (hK : IsCompactConvexSubsetPred R K) (hK' : IsCompactConvexSubsetPred R K') (h_subset_hyp_216 : ∀ b, K b ⊆ K' b) : ConvexMeasureNs1540 F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := convex_measure_le_lem_4130 (hK b).2.1.isBounded (hK b).1 hε
  have coeff_ne_zero_of_val_lem : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have h_eq_hyp_1442 := CoreArithmeticNs726.core_arithmetic_le_lem_3802 hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => h_subset_hyp_216 b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at h_eq_hyp_1442
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem tensor_liouville_le_lem_200 {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → TensorLiouvilleExtNs R B G)
    (hΨ : ∀ i, (Ψ i).SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id) {K : B → Set EuclideanPlaneR2}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlaneR2) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ integralDef_36 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : TensorLiouvilleExtNs R B G, ConvexMeasureNs1540 F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := TensorLiouvilleExtNs.tendsto_eq_lem_416 hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem tensor_liouville_le_lem_14 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem tensor_liouville_le_lem_256 {K : B → Set EuclideanPlaneR2} {ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y)} (h : ConvexMeasureNs1540 F K ψ) :
    MatrixLinearNs1182 F T y K ≤ ψ.val T (tensorLiouvilleDef_54 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.tensor_liouville_le_lem_6 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem tensor_liouville_lt_lem_40 [Nonempty V] : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) fun _ : B => tensorLiouvilleDef_92 y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem tensor_liouville_le_lem_56 (hy : 0 < Flat.PolynomialRingsNs1990 y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, convex_measure_eq_zero_lem_996] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem convex_measure_le_lem_2322 (pos : A → tensorLiouvilleDef_92 y) : F.g (Subtype.val ∘ pos) ≤ Flat.PolynomialRingsNs1990 y := by
  rw [CoreArithmeticNs726.abs_eq_zero_lem_252, ← convex_measure_eq_lem_5086]
  exact convex_measure_le_lem_1976 _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.PolynomialRingsNs1990 y)
include h0 hy

private theorem tensor_liouville_le_lem_120 (node : A → B) (pos : A → tensorLiouvilleDef_92 y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorPower n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id ∧ ψ.val T (tensorLiouvilleDef_54 y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := tensor_liouville_le_lem_56 hy
  tensor_liouville_le_lem_130 F.toLogPlacedTensorCost Subtype.val hy (fun _ _ _ => convex_measure_le_lem_2322 F) h0 (tensorLiouvilleDef_54 y) node pos s r h

private theorem tensor_liouville_prop_lem_64 {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → tensorLiouvilleDef_92 y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := CoreArithmeticNs726.core_arithmetic_exists_lem_858 F.toLogPlacedTensorCost T y c
  obtain ⟨ψ, hψ, -, hI⟩ := tensor_liouville_le_lem_120 F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have coeff_ne_zero_of_val_lem : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h_eq_hyp_1442 := CoreArithmeticNs726.core_arithmetic_le_lem_3802 hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := abs_le_lem_2134 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem core_arithmetic_exists_of_closed_abs_lem {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ ∧ ψ.val T (tensorLiouvilleDef_54 y) = MatrixLinearNs1182 F T y K := by
  obtain ⟨h_eq_hyp_6376, h_step_hyp_51394⟩ := tensor_liouville_prop_lem_64 F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ ∧
      ψ.val T (tensorLiouvilleDef_54 y) < MatrixLinearNs1182 F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y),
      ConvexMeasureNs1540 F K ψ ∧ r = ψ.val T (tensorLiouvilleDef_54 y)}) ⟨_, h_eq_hyp_6376, h_step_hyp_51394, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ zmodDef_48 using hseq
  obtain ⟨ψ, hψ, hle⟩ := tensor_liouville_le_lem_200 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (tensorLiouvilleDef_54 y)
    (s := MatrixLinearNs1182 F T y K) fun ε hε => (tensor_liouville_le_lem_14 hε).mono fun i hi => by linarith [zmodDef_48 i]
  exact ⟨ψ, hψ, hle.antisymm (tensor_liouville_le_lem_256 F hψ)⟩

theorem tensor_liouville_le_lem_104 {K K' : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) (hK' : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K')
    (h : ∀ b, K b ⊆ K' b) : MatrixLinearNs1182 F T y K' ≤ MatrixLinearNs1182 F T y K := by
  obtain ⟨ψ, hψ, zmodDef_48⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hK
  exact zmodDef_48 ▸ tensor_liouville_le_lem_256 F (hψ.mono F hy hK hK' h)

theorem tensor_liouville_exists_lem_60 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.tensorPower ν).abelian_heights_le_lem u θ ≠ 0 ∧
    ν * (MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) - ε) ≤ F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower ν).abelian_heights_le_lem u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := tensor_liouville_le_lem_56 hy
  have core_arithmetic_eq_lem_7230 := CoreArithmeticNs726.core_arithmetic_le_lem_2966 F.toLogPlacedTensorCost y fun ν hν u θ hθ coeff_ne_zero_of_val_lem => (hcon ν hν u θ hθ coeff_ne_zero_of_val_lem).le
  let pos : B × V → tensorLiouvilleDef_92 y := fun a => tensorLiouvilleDef_54 y a.2
  obtain ⟨ψ, hψ, zmodDef_48, hI⟩ := tensor_liouville_le_lem_120 F h0 hy Prod.fst pos fun n =>
    CoreArithmeticNs726.core_arithmetic_eq_lem_22902 F.toLogPlacedTensorCost y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (tensorLiouvilleDef_54 y) pos ▸ convex_measure_le_lem_2322 F (Sum.elim (tensorLiouvilleDef_54 y) pos)) (core_arithmetic_eq_lem_7230 n)
  have h_step_hyp_52066 : ∀ b, IsAbsLePred4 Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := tensor_liouville_eq_of_surj_lem F hy hψ Prod.fst_surjective pos fun b => by
    rw [h_step_hyp_52066, ← convex_measure_eq_lem_5086]
    exact hI b
  simp only [h_step_hyp_52066] at hadm
  have hle : MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ≤ ψ.val T (tensorLiouvilleDef_54 y) := tensor_liouville_le_lem_256 F hadm
  linarith

private theorem sum_exists_lem_230 {L : B → Set EuclideanPlaneR2} (hL : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) L) (coreArithmeticDef_2592 : ℕ → B → Set EuclideanPlaneR2)
    (hKs : ∀ i, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) (coreArithmeticDef_2592 i)) (hsub : ∀ i b, coreArithmeticDef_2592 i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, MatrixLinearNs1182 F T y (coreArithmeticDef_2592 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, integralDef_36 (coreArithmeticDef_2592 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K ∧ (∀ b, K b ⊆ L b) ∧ MatrixLinearNs1182 F T y K ≤ s ∧ ∑ b, integralDef_36 (K b) ≤ m := by
  choose K hK h_step_hyp_47996 using fun b => CoreArithmeticNs726.compact_convex_eventually_lem (hyperfilter ℕ) (hL b).2.1 (fun i => coreArithmeticDef_2592 i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ zmodDef_48 using fun i => core_arithmetic_exists_of_closed_abs_lem F h0 hy (hKs i)
    refine (tensor_liouville_le_lem_200 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (tensorLiouvilleDef_54 y) (s := s) fun ε hε => (tensor_liouville_le_lem_14 hε).mono fun i hi => by
        linarith [zmodDef_48 i, hs i]).elim fun ψ hψ => (tensor_liouville_le_lem_256 F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [h_step_hyp_47996 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := CoreArithmeticNs726.card_le_lem_1020 hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := convex_measure_le_lem_1208 (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, h_not_hyp_112⟩ := ((tensor_liouville_le_lem_14 hδ).and (eventually_all.2 fun b => h_step_hyp_47996 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => convex_measure_le_lem_1208 (hKs i b).2.1.isBounded hδ.le (h_not_hyp_112 b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem sum_le_lem_512 : ∃ K : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K ∧
    MatrixLinearNs1182 F T y K ≤ MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ∧ ∀ K' : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K' →
      MatrixLinearNs1182 F T y K' ≤ MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) → ∑ b, integralDef_36 (K b) ≤ ∑ b, integralDef_36 (K' b) := by
  have hV := tensor_liouville_le_lem_56 hy
  let D : Set ℝ := {r | ∃ K : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K ∧
    MatrixLinearNs1182 F T y K ≤ MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ∧ r = ∑ b, integralDef_36 (K b)}
  have coeff_ne_zero_of_val_lem : D.Nonempty := ⟨_, _, tensor_liouville_lt_lem_40, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => abs_le_lem_2134 (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt coeff_ne_zero_of_val_lem
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose coreArithmeticDef_2592 hKs hΦ hsum using hr
  obtain ⟨K, hK, -, h_eq_hyp_5780, hKV⟩ := sum_exists_lem_230 F h0 hy tensor_liouville_lt_lem_40 coreArithmeticDef_2592 hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, h_eq_hyp_5780, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem sum_le_lem_1264 : ∃ K : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K ∧
    MatrixLinearNs1182 F T y K = MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlaneR2,
      IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (integralDef_36 (K b) - integralDef_36 (K' b)) →
      MatrixLinearNs1182 F T y K + θ ≤ MatrixLinearNs1182 F T y K' := by
  have hV := tensor_liouville_le_lem_56 hy
  obtain ⟨K, hK, hΦ, h_eq_hyp_4524⟩ := sum_le_lem_512 F h0 hy
  refine ⟨K, hK, hΦ.antisymm (tensor_liouville_le_lem_104 F h0 hy hK tensor_liouville_lt_lem_40 fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose coreArithmeticDef_2592 hKs hsub h_step_hyp_50860 hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, h_step_hyp_48670, hV'⟩ := sum_exists_lem_230 F h0 hy hK coreArithmeticDef_2592 hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, integralDef_36 (K b) - δ) fun i => by
      have h := h_step_hyp_50860 i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_eq_hyp_4524 K' hK' (h_step_hyp_48670.trans hΦ)]

private theorem tensor_liouville_le_lem_132 {K P : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) {c : B → EuclideanPlaneR2} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorPower n) y node (c ∘ node) (n * C) 0) (h_le_hyp_8702 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, CoreArithmeticNs726.submoduleSubmoduleDef (c b) τ '' K b ⊆ P b) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id ∧
      ψ.val T (tensorLiouvilleDef_54 y) ≤ (1 - τ) * MatrixLinearNs1182 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → tensorLiouvilleDef_92 y), (∀ a, (pos a : EuclideanPlaneR2) ∈ P b) →
        ψ.I b pos ≤ integralDef_36 (P b) + η := by
  classical
  obtain ⟨h_eq_hyp_6376, h_step_hyp_51394, zmodDef_48⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hK
  choose S hS hSK hV using fun b => convex_measure_le_lem_4130 (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : EuclideanPlaneR2) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let h_step_hyp_53390 : (Σ b, S b) → tensorLiouvilleDef_92 y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → tensorLiouvilleDef_92 y := fun a => ⟨CoreArithmeticNs726.submoduleSubmoduleDef (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) h_le_hyp_8702 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := tensor_liouville_le_lem_120 F h0 hy Sigma.fst pos₁ (s := (1 - τ) * MatrixLinearNs1182 F T y K + τ * C)
    (r := fun b => (1 - τ) * integralDef_36 (K b)) fun n => by
      have h := CoreArithmeticNs726.core_arithmetic_eq_lem_2106 (h_step_hyp_51394.tensor_liouville_eq_lem_410 F hy (CoreArithmeticNs726.core_arithmetic_ne_zero_lem_650 h0 n) (tensorLiouvilleDef_54 y) Sigma.fst h_step_hyp_53390 hmem)
        (hC _ Sigma.fst n) h_le_hyp_8702 hτ1
      rw [h_eq_hyp_6376.pow, zmodDef_48, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have coeff_ne_zero_of_val_lem : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      CoreArithmeticNs726.submoduleSubmoduleDef (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have h_eq_hyp_1442 := CoreArithmeticNs726.core_arithmetic_le_lem_3802 hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, CoreArithmeticNs726.tensor_liouville_eq_lem_434 (S b).finite_toSet.isBounded (hS b) _ hτ1] at h_eq_hyp_1442
  nlinarith [hI b, hV b, mul_nonneg h_le_hyp_8702 hη.le]

private theorem tensor_liouville_le_lem_32 {K P : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) {c : B → EuclideanPlaneR2} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorPower n) y node (c ∘ node) (n * C) 0) (h_le_hyp_8702 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, CoreArithmeticNs726.submoduleSubmoduleDef (c b) τ '' K b ⊆ P b) :
    MatrixLinearNs1182 F T y P ≤ (1 - τ) * MatrixLinearNs1182 F T y K + τ * C := by
  choose Ψ hΨ zmodDef_48 hI using fun i : ℕ =>
    tensor_liouville_le_lem_132 F h0 hy hK hc hC h_le_hyp_8702 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := tensor_liouville_le_lem_200 F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (tensor_liouville_le_lem_14 hε).mono fun i hi => by linarith [hI i b A pos hp])
    (tensorLiouvilleDef_54 y) fun ε hε => Eventually.of_forall fun i => (zmodDef_48 i).trans (le_add_of_nonneg_right hε.le)
  exact (tensor_liouville_le_lem_256 F hψ).trans hle

theorem tensor_liouville_le_lem_260 {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlaneR2, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlaneR2) ⊆ K b) ∧
      MatrixLinearNs1182 F T y (fun b => convexHull ℝ (S b : Set EuclideanPlaneR2)) ≤ MatrixLinearNs1182 F T y K + ε := by
  choose c hc matrix_linear_eq_of_mvpoly_poly_lem_444 using fun b => CoreArithmeticNs726.tensor_liouville_subset_of_compact_convex_lem (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, val_fld_5594, hC⟩ := CoreArithmeticNs726.core_arithmetic_exists_lem_858 F.toLogPlacedTensorCost T y c
  have h_lt_hyp_398 : 0 < C + ε := by positivity
  have h_le_hyp_8702 : 0 < ε / (C + ε) := div_pos hε h_lt_hyp_398
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one h_lt_hyp_398).2 (le_add_of_nonneg_left val_fld_5594)
  choose S hS hSK h_step_hyp_52528 using fun b => matrix_linear_eq_of_mvpoly_poly_lem_444 b _ h_le_hyp_8702 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (tensor_liouville_le_lem_32 F h0 hy hK hc hC h_le_hyp_8702.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) h_step_hyp_52528).trans ?_⟩
  obtain ⟨ψ, -, zmodDef_48⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hK
  have hΦ : 0 ≤ MatrixLinearNs1182 F T y K := zmodDef_48 ▸ ψ.tensor_liouville_le_lem_6 _ _
  have h_step_hyp_34098 := div_mul_cancel₀ ε h_lt_hyp_398.ne'
  nlinarith [mul_nonneg h_le_hyp_8702.le hΦ, mul_pos h_le_hyp_8702 hε]
end

end PlacedTensorLiouville.LiouvilleMeasureExtraction
