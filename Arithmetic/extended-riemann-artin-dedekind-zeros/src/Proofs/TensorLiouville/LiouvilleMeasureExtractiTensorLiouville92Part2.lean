module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446Part2
import Proofs.TensorLiouville.CoreArithmeticNs726MatrixLinearExpansionPart2
import Proofs.CoreArithmetic.CoreArithmeticNs726AbsEqZeroPart2
import Proofs.CoreArithmetic.CoreArithmeticNs726ProdEqZeroPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def tensorLiouvilleDef_92 (y : V → EuclideanPlaneR2) : Set EuclideanPlaneR2 := convexHull ℝ (Set.range y)

def tensorLiouvilleDef_54 (y : V → EuclideanPlaneR2) (v : V) : tensorLiouvilleDef_92 y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def IsCompactConvexSubsetPred (R : Set EuclideanPlaneR2) (K : B → Set EuclideanPlaneR2) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def ConvexMeasureNs1540 (F : Flat) {R : Set EuclideanPlaneR2} {G : ℝ} (K : B → Set EuclideanPlaneR2) (ψ : TensorLiouvilleExtNs R B G) : Prop :=
  ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlaneR2) ∈ K b) →
      ψ.I b pos ≤ integralDef_36 (K b)

def MatrixLinearNs1182 (F : Flat) (T : ConvexMeasureNs1988 B Z W V X) (y : V → EuclideanPlaneR2) (K : B → Set EuclideanPlaneR2) : ℝ :=
  sInf {r | ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ ∧ r = ψ.val T (tensorLiouvilleDef_54 y)}

variable (F : Flat) {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2}

theorem tensor_liouville_eq_of_surj_lem {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) {ψ : TensorLiouvilleExtNs R B G}
    (h : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ integralDef_36 (IsAbsLePred4 node (Subtype.val ∘ pos) b)) :
    ConvexMeasureNs1540 F (fun b => convexHull ℝ (IsAbsLePred4 node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (IsAbsLePred4 node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h1 := CoreArithmeticNs726.core_arithmetic_le_lem_3802 hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) =
      IsAbsLePred4 node (Subtype.val ∘ pos) b := by
    rw [IsAbsLePred4, Set.image_eq_range]; rfl
  rw [e, convex_measure_eq_lem_2460 hfin.isBounded] at h1
  rw [convex_measure_eq_lem_2460 hfin.isBounded]
  linarith [hI b]

theorem ConvexMeasureNs1540.tensor_liouville_eq_lem_410 {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) {K : B → Set EuclideanPlaneR2} {ψ : TensorLiouvilleExtNs R B G}
    (h : ConvexMeasureNs1540 F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : EuclideanPlaneR2) ∈ K (node a)) :
    IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b => integralDef_36 (K b) := by
  intro M _ MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem
  have e := h.1 ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.tensor_liouville_le_lem_64 _ _ u θ).trans ?_
  rw [ψ.log_card_sum_eq_lem_22 hG h0 y node pos MatrixLinearNs2340 fun b => CoreArithmeticNs726.core_arithmetic_nonempty_lem_4 coeff_ne_zero_of_val_lem b]
  gcongr with b
  exact h.2 b _ _ fun a => by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem ConvexMeasureNs1540.mono {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) {K K' : B → Set EuclideanPlaneR2} {ψ : TensorLiouvilleExtNs R B G}
    (h : ConvexMeasureNs1540 F K ψ) (hK : IsCompactConvexSubsetPred R K) (hK' : IsCompactConvexSubsetPred R K') (h_subset_hyp_216 : ∀ b, K b ⊆ K' b) :
    ConvexMeasureNs1540 F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, h_nonempty_hyp_44, hSK, hS⟩ := convex_measure_le_lem_4130 (hK b).2.1.isBounded (hK b).1 hε
  have : Nonempty S := h_nonempty_hyp_44.to_subtype
  let q : S → R := fun s => ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := CoreArithmeticNs726.core_arithmetic_le_lem_3802 hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s => h_subset_hyp_216 b (hSK s.2)
  have h2 := h.2 b S q fun s => hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set EuclideanPlaneR2) := by ext p; simp [q]
  rw [e] at h1
  linarith

private theorem tensor_liouville_le_lem_200 {R : Set EuclideanPlaneR2} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → TensorLiouvilleExtNs R B G) (hΨ : ∀ i, (Ψ i).SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id) {K : B → Set EuclideanPlaneR2}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : EuclideanPlaneR2) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ integralDef_36 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : TensorLiouvilleExtNs R B G, ConvexMeasureNs1540 F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := TensorLiouvilleExtNs.tendsto_eq_lem_416 hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i => hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem tensor_liouville_le_lem_14 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem tensor_liouville_le_lem_256 {K : B → Set EuclideanPlaneR2} {ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y)} (h : ConvexMeasureNs1540 F K ψ) :
    MatrixLinearNs1182 F T y K ≤ ψ.val T (tensorLiouvilleDef_54 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.tensor_liouville_le_lem_6 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem tensor_liouville_lt_lem_40 [Nonempty V] : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) fun _ : B => tensorLiouvilleDef_92 y :=
  fun _ => ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem tensor_liouville_le_lem_56 (hy : 0 < Flat.PolynomialRingsNs1990 y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ => 0, convex_measure_eq_zero_lem_996] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

omit [DecidableEq V] in
private theorem convex_measure_le_lem_2322 (pos : A → tensorLiouvilleDef_92 y) : F.g (Subtype.val ∘ pos) ≤ Flat.PolynomialRingsNs1990 y := by
  rw [CoreArithmeticNs726.abs_eq_zero_lem_252, convex_measure_eq_lem_5086, ← convex_measure_eq_lem_2460 (Set.finite_range y).isBounded]
  exact abs_le_lem_514 (Set.range_subset_iff.2 fun a => (pos a).2)
    ((Set.finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.PolynomialRingsNs1990 y)
include h0 hy

private theorem tensor_liouville_le_lem_120 (node : A → B) (pos : A → tensorLiouvilleDef_92 y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorPower n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id ∧
      ψ.val T (tensorLiouvilleDef_54 y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have := tensor_liouville_le_lem_56 hy
  exact tensor_liouville_le_lem_130 F.toLogPlacedTensorCost Subtype.val hy (by intro V' _ _ p; exact convex_measure_le_lem_2322 F p) h0
    (tensorLiouvilleDef_54 y) node pos s r h

private theorem tensor_liouville_prop_lem_64 {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ := by
  choose c hc using fun b => (hK b).1
  let p : B → tensorLiouvilleDef_92 y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := CoreArithmeticNs726.core_arithmetic_exists_lem_858 F.toLogPlacedTensorCost T y c
  obtain ⟨ψ, hψ, -, hI⟩ := tensor_liouville_le_lem_120 F h0 hy id p (s := C) (r := 0) fun n => hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [CoreArithmeticNs726.core_arithmetic_le_lem_3802 hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} => p a) fun a => by obtain ⟨a, rfl⟩ := a; exact hc a,
    abs_le_lem_2134 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => p a)).isBounded]

theorem core_arithmetic_exists_of_closed_abs_lem {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ ∧ ψ.val T (tensorLiouvilleDef_54 y) = MatrixLinearNs1182 F T y K := by
  obtain ⟨h_eq_hyp_6376, h_step_hyp_51394⟩ := tensor_liouville_prop_lem_64 F h0 hy hK
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ConvexMeasureNs1540 F K ψ ∧ r = ψ.val T (tensorLiouvilleDef_54 y)})
    ⟨_, h_eq_hyp_6376, h_step_hyp_51394, rfl⟩
    (lt_add_of_pos_right (MatrixLinearNs1182 F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := tensor_liouville_le_lem_200 F hy (hyperfilter ℕ) Ψ (fun i => (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i => ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (tensorLiouvilleDef_54 y) (s := MatrixLinearNs1182 F T y K) fun ε hε =>
      (tensor_liouville_le_lem_14 hε).mono fun i hi => by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (tensor_liouville_le_lem_256 F hψ)⟩

theorem tensor_liouville_le_lem_104 {K K' : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) (hK' : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K')
    (h : ∀ b, K b ⊆ K' b) : MatrixLinearNs1182 F T y K' ≤ MatrixLinearNs1182 F T y K := by
  obtain ⟨ψ, hψ, e⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hK
  exact (tensor_liouville_le_lem_256 F (hψ.mono F hy hK hK' h)).trans_eq e

theorem tensor_liouville_exists_lem_60 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.tensorPower ν).abelian_heights_le_lem u θ ≠ 0 ∧
    ν * (MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) - ε) ≤ F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower ν).abelian_heights_le_lem u θ) y) := by
  have := tensor_liouville_le_lem_56 hy
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have h_step_hyp_52066 : ∀ b, IsAbsLePred4 Prod.fst (Subtype.val ∘ fun p : B × V => tensorLiouvilleDef_54 y p.2) b =
      Set.range y := by
    intro b; ext q; simp [IsAbsLePred4, tensorLiouvilleDef_54]
  obtain ⟨ψ, hψ, zmodDef_48, hI⟩ := tensor_liouville_le_lem_120 F h0 hy Prod.fst (fun p : B × V => tensorLiouvilleDef_54 y p.2)
    (r := fun _ => Flat.PolynomialRingsNs1990 y) fun n => CoreArithmeticNs726.core_arithmetic_eq_lem_22902 F.toLogPlacedTensorCost y _ _
      (by
        rw [CoreArithmeticNs726.abs_eq_zero_lem_252, convex_measure_eq_lem_5086]
        refine abs_le_lem_514 ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (CoreArithmeticNs726.core_arithmetic_le_lem_2966 F.toLogPlacedTensorCost y (fun ν hν u θ hθ hc => (coeff_ne_zero_of_val_lem ν hν u θ hθ hc).le) n)
  have hadm := tensor_liouville_eq_of_surj_lem F hy hψ Prod.fst_surjective (fun p : B × V => tensorLiouvilleDef_54 y p.2)
    fun b => (hI b).trans_eq (by rw [h_step_hyp_52066, convex_measure_eq_lem_5086])
  simp only [h_step_hyp_52066] at hadm
  linarith [(tensor_liouville_le_lem_256 F hadm : MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ≤ _)]

private theorem sum_exists_lem_230 {L : B → Set EuclideanPlaneR2} (hL : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) L)
    (coreArithmeticDef_2592 : ℕ → B → Set EuclideanPlaneR2) (hKs : ∀ i, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) (coreArithmeticDef_2592 i)) (hsub : ∀ i b, coreArithmeticDef_2592 i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, MatrixLinearNs1182 F T y (coreArithmeticDef_2592 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, integralDef_36 (coreArithmeticDef_2592 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K ∧ (∀ b, K b ⊆ L b) ∧ MatrixLinearNs1182 F T y K ≤ s ∧ ∑ b, integralDef_36 (K b) ≤ m := by
  choose K hK h_step_hyp_47996 using fun b => CoreArithmeticNs726.compact_convex_eventually_lem (hyperfilter ℕ) (hL b).2.1
    (fun i => coreArithmeticDef_2592 i b) fun i => (hKs i b).imp_right (And.imp_right (And.imp_right fun _ => hsub i b))
  have core_arithmetic_eq_lem_7230 := fun δ (hδ : (0 : ℝ) < δ) => Filter.eventually_all.2 fun b => h_step_hyp_47996 b δ hδ
  choose h_step_hyp_50902 hψs h_step_hyp_34334 using fun i => core_arithmetic_exists_of_closed_abs_lem F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := tensor_liouville_le_lem_200 F hy (hyperfilter ℕ) h_step_hyp_50902 (fun i => (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, prop_fld_1244, h_le_hyp_7184⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [core_arithmetic_eq_lem_7230 δ prop_fld_1244] with i hi
      choose q hq h_diff_hyp_96 using fun a => (hi b).1 _ (hp a)
      let q' : A → tensorLiouvilleDef_92 y := fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := CoreArithmeticNs726.card_le_lem_1020 hy (hψs i).1 b pos q' h_diff_hyp_96
      have h2 := (hψs i).2 b A q' hq
      linarith [convex_measure_le_lem_1208 (hK b).2.1.isBounded prop_fld_1244.le (hi b).2])
    (tensorLiouvilleDef_54 y) (s := s) fun ε hε => (tensor_liouville_le_lem_14 hε).mono fun i hi => by
      rw [h_step_hyp_34334 i]; linarith [hs i]
  refine ⟨K, fun b => (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b => (hK b).2.2.2, (tensor_liouville_le_lem_256 F hψ).trans hle, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, prop_fld_1244, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((tensor_liouville_le_lem_14 prop_fld_1244).and (core_arithmetic_eq_lem_7230 δ prop_fld_1244)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) =>
    convex_measure_le_lem_1208 (hKs i b).2.1.isBounded prop_fld_1244.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

private theorem sum_le_lem_512 : ∃ K : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K ∧
    MatrixLinearNs1182 F T y K ≤ MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ∧ ∀ K' : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K' →
      MatrixLinearNs1182 F T y K' ≤ MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) → ∑ b, integralDef_36 (K b) ≤ ∑ b, integralDef_36 (K' b) := by
  have := tensor_liouville_le_lem_56 hy
  let S := {t | ∃ K' : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K' ∧
    MatrixLinearNs1182 F T y K' ≤ MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ∧ t = ∑ b, integralDef_36 (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ => abs_le_lem_2134 (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt (s := S)
    ⟨_, _, tensor_liouville_lt_lem_40, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose coreArithmeticDef_2592 hKs hΦ he using ht
  obtain ⟨K, hK, -, h_eq_hyp_5780, h_le_hyp_10896⟩ := sum_exists_lem_230 F h0 hy tensor_liouville_lt_lem_40 coreArithmeticDef_2592 hKs
    (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i => (he i).ge.trans (hlt i).le
  exact ⟨K, hK, h_eq_hyp_5780, fun K' hK' h_step_hyp_48670 => h_le_hyp_10896.trans (csInf_le hbdd ⟨K', hK', h_step_hyp_48670, rfl⟩)⟩

theorem sum_le_lem_1264 : ∃ K : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K ∧
    MatrixLinearNs1182 F T y K = MatrixLinearNs1182 F T y (fun _ => tensorLiouvilleDef_92 y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlaneR2,
      IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (integralDef_36 (K b) - integralDef_36 (K' b)) →
      MatrixLinearNs1182 F T y K + θ ≤ MatrixLinearNs1182 F T y K' := by
  have := tensor_liouville_le_lem_56 hy
  obtain ⟨K, hK, h_eq_hyp_5780, h_eq_hyp_4524⟩ := sum_le_lem_512 F h0 hy
  refine ⟨K, hK, le_antisymm h_eq_hyp_5780 (tensor_liouville_le_lem_104 F h0 hy hK tensor_liouville_lt_lem_40 fun b => (hK b).2.2.2),
    fun δ hδ => ?_⟩
  by_contra hno
  push_neg at hno
  choose coreArithmeticDef_2592 hKs hsub h_mem_hyp_26 hΦs using fun i : ℕ => hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', h_eq_hyp_5634, -, h_step_hyp_55744, h_lt_hyp_580⟩ := sum_exists_lem_230 F h0 hy hK coreArithmeticDef_2592 hKs hsub
    (m := ∑ b, integralDef_36 (K b) - δ) (fun i => (hΦs i).le) fun i => by
      have := h_mem_hyp_26 i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_eq_hyp_4524 K'' h_eq_hyp_5634 (h_step_hyp_55744.trans h_eq_hyp_5780)]

private theorem tensor_liouville_le_lem_132 {K P : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) {c : B → EuclideanPlaneR2}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorPower n) y node (c ∘ node) (n * C) 0) (h_le_hyp_8702 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, CoreArithmeticNs726.submoduleSubmoduleDef (c b) τ '' K b ⊆ P b) :
    ∃ ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y), ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id ∧
      ψ.val T (tensorLiouvilleDef_54 y) ≤ (1 - τ) * MatrixLinearNs1182 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → tensorLiouvilleDef_92 y),
        (∀ a, (pos a : EuclideanPlaneR2) ∈ P b) → ψ.I b pos ≤ integralDef_36 (P b) + η := by
  classical
  obtain ⟨h_eq_hyp_6376, h_step_hyp_51394, e₀⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hK
  choose S h_nonempty_hyp_44 hSK h_mem_hyp_4116 using fun b => convex_measure_le_lem_4130 (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : EuclideanPlaneR2) ∈ K a.1 := fun a => hSK a.1 a.2.2
  have hr : ∀ b, K b ⊆ tensorLiouvilleDef_92 y := fun b => (hK b).2.2.2
  let p : (Σ b, S b) → tensorLiouvilleDef_92 y := fun a => ⟨CoreArithmeticNs726.submoduleSubmoduleDef (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) h_le_hyp_8702 (by ring)⟩
  obtain ⟨ψ, hψ, zmodDef_48, hI⟩ := tensor_liouville_le_lem_120 F h0 hy Sigma.fst p
    (s := (1 - τ) * MatrixLinearNs1182 F T y K + τ * C) (r := fun b => (1 - τ) * integralDef_36 (K b)) fun n => by
      intro M _ MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem
      have h3 := CoreArithmeticNs726.core_arithmetic_eq_lem_2106 (h_step_hyp_51394.tensor_liouville_eq_lem_410 F hy (CoreArithmeticNs726.core_arithmetic_ne_zero_lem_650 h0 n)
        (tensorLiouvilleDef_54 y) Sigma.fst (fun a => ⟨a.2, hr _ (hm a)⟩) hm) (hC _ Sigma.fst n) h_le_hyp_8702 hτ1
        M MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem
      simp only [h_eq_hyp_6376.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, zmodDef_48, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := h_nonempty_hyp_44 b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := CoreArithmeticNs726.core_arithmetic_le_lem_3802 hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} => p a) fun a => by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := abs_le_lem_514 (K := CoreArithmeticNs726.submoduleSubmoduleDef (c b) τ '' (S b : Set EuclideanPlaneR2)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => p a)).isBounded
  rw [CoreArithmeticNs726.tensor_liouville_eq_lem_434 (S b).finite_toSet.isBounded (Finset.coe_nonempty.2 (h_nonempty_hyp_44 b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (h_mem_hyp_4116 b) (sub_nonneg.2 hτ1), hI b, mul_nonneg h_le_hyp_8702 hη.le]

private theorem tensor_liouville_le_lem_32 {K P : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) {c : B → EuclideanPlaneR2}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorPower n) y node (c ∘ node) (n * C) 0) (h_le_hyp_8702 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, CoreArithmeticNs726.submoduleSubmoduleDef (c b) τ '' K b ⊆ P b) :
    MatrixLinearNs1182 F T y P ≤ (1 - τ) * MatrixLinearNs1182 F T y K + τ * C := by
  choose Ψ hΨ zmodDef_48 hI using fun i : ℕ => tensor_liouville_le_lem_132 F h0 hy hK hc hC h_le_hyp_8702 hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := tensor_liouville_le_lem_200 F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (tensor_liouville_le_lem_14 hε).mono fun i hi => (hI i b A pos hp).trans (by linarith))
    (tensorLiouvilleDef_54 y) fun ε hε => .of_forall fun i => (zmodDef_48 i).trans (le_add_of_nonneg_right hε.le)
  exact (tensor_liouville_le_lem_256 F hψ).trans hle

theorem tensor_liouville_le_lem_260 {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlaneR2, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlaneR2) ⊆ K b) ∧
      MatrixLinearNs1182 F T y (fun b => convexHull ℝ (S b : Set EuclideanPlaneR2)) ≤ MatrixLinearNs1182 F T y K + ε := by
  choose c hc matrix_linear_eq_of_mvpoly_poly_lem_444 using fun b =>
    CoreArithmeticNs726.tensor_liouville_subset_of_compact_convex_lem (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, val_fld_5594, hC⟩ := CoreArithmeticNs726.core_arithmetic_exists_lem_858 F.toLogPlacedTensorCost T y c
  have h_lt_hyp_398 : 0 < C + ε := by linarith
  have h_le_hyp_8702 : 0 < ε / (C + ε) := div_pos hε h_lt_hyp_398
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one h_lt_hyp_398).2 (by linarith)
  choose S h_nonempty_hyp_44 hSK hsub using fun b => matrix_linear_eq_of_mvpoly_poly_lem_444 b _ h_le_hyp_8702 hτ1
  refine ⟨S, fun b => ⟨h_nonempty_hyp_44 b, hSK b⟩, ?_⟩
  have h1 := tensor_liouville_le_lem_32 F h0 hy hK hc hC h_le_hyp_8702.le hτ1
    (P := fun b => convexHull ℝ (S b : Set EuclideanPlaneR2))
    (fun b => ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hK
  have h_step_hyp_7622 : 0 ≤ MatrixLinearNs1182 F T y K := e ▸ ψ.tensor_liouville_le_lem_6 _ _
  have h_step_hyp_34098 : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h_lt_hyp_398]; nlinarith
  nlinarith [mul_nonneg h_le_hyp_8702.le h_step_hyp_7622]
end

end PlacedTensorLiouville.LiouvilleMeasureExtraction
