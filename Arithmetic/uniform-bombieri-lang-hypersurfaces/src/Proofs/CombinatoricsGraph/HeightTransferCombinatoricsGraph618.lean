module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraph22
public import Proofs.CombinatoricsGraph.HeightTransferMatrixLinearNs298

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.HeightTransfer
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (combinatoricsGraphDef_556 : I ≃ I') (eT : T ↪ T')
def combinatoricsGraphDef_618 : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  combinatoricsGraphDef_556.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def combinatoricsGraphDef_56 (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT) y 0
lemma combinatorics_graph_eq_lem_1754 (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT p) = y p :=
  (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT).injective.extend_apply ..
lemma combinatorics_graph_eq_lem_536 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_556 i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  combinatorics_graph_eq_lem_1754 combinatoricsGraphDef_556 eT y (i, .inl (.inl b))
lemma combinatorics_graph_eq_lem_3278 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_556 i, .inr u) = y (i, .inr u) :=
  combinatorics_graph_eq_lem_1754 combinatoricsGraphDef_556 eT y (i, .inr u)
lemma combinatorics_graph_eq_lem_3876 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_556 i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (combinatorics_graph_eq_lem_1754 combinatoricsGraphDef_556 eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, combinatoricsGraphDef_56, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [combinatoricsGraphDef_618] at h
    exact q ⟨s, h.2⟩
lemma combinatorics_graph_eq_of_inj_surj_lem (y : I × ((Bool ⊕ T) ⊕ U) → F) : CoreArithmeticInjNs2 (combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y) = CoreArithmeticInjNs2 y := by
  rw [supp_sum_mem_lem, supp_sum_mem_lem]
  simp only [IsCombinatoricsGraphExistsPred22, combinatoricsGraphDef_556.surjective.forall, combinatoricsGraphDef_556.surjective.exists, combinatorics_graph_eq_lem_536, combinatorics_graph_eq_lem_3278, combinatorics_graph_eq_lem_3876, funext_iff, cont_le_lem_6,
    combinatoricsGraphDef_556.injective.eq_iff]
lemma combinatorics_graph_eq_lem_1556 {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT a = p) → y p = 0) :
    y = combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT fun p => y (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT p) := funext fun p => by
  by_cases q : ∃ a, combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [combinatorics_graph_eq_lem_1754]
  · rw [h p q, combinatoricsGraphDef_56, Function.extend_apply' _ _ _ q]; rfl
end

variable {J WittSubspaceNs754 R L S T : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : TensorLiouvilleNs32} {γ : ℝ}

structure CoreArithmeticNs1872 (WittSubspaceNs754 R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : WittSubspaceNs754 ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : PolynomialRingsNs1906 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : coreArithmeticDef_830 (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : CoreArithmeticNs1872 WittSubspaceNs754 R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (ConvexMeasureNs1100 (Bool ⊕ R) w ⊕ Bool × L → F) → ConvexMeasureNs1494)

def CoreArithmeticNs1872.combinatoricsGraphDef_556 (J : Type) : J × PolynomialRingsNs1906 (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem (c : J × (Bool ⊕ WittSubspaceNs754) → F) (z : J × L → F) (y : (J × PolynomialRingsNs1906 (Bool ⊕ R)) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w → F) : ConvexMeasureNs1494 :=
  core_arithmetic_eq_lem_23790 E.e₁ E.e₂ E.e₃ A (mvpoly_poly_eq_lem_10 g M E.e₄ E.e₅ c (combinatoricsGraphDef_88 g M c n)) (fun p => IsSumLtPred g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def CoreArithmeticNs1872.PolynomialRingsNs2010 (z : (J × (Bool ⊕ WittSubspaceNs754) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ p, (¬ ∃ a, combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ a = p) → z (.inr p) = 0) *
    E.matrix_linear_prop_of_matrix_lem g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ p))

variable {A}
lemma combinatorics_graph_prop_lem_860 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    TensorLiouvilleNs122 (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ combinatoricsGraphDef_22 M * (n + card (MatrixLinearNs1324 (t + 1) L) + 1) +
      1000 * (s + card (PolynomialRingsNs1906 (Bool ⊕ R) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w) + card (CombinatoricsGraphNs720 (Bool ⊕ R) k w L) + 1)))
      (E.PolynomialRingsNs2010 g M A) := by
  rcases isEmpty_or_nonempty J with matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun z => by simp [CoreArithmeticNs1872.PolynomialRingsNs2010, CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem, core_arithmetic_eq_lem_23790]
  let ι := (J × (Bool ⊕ WittSubspaceNs754) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := card_prod_eq_lem_10 fun j : J => tensor_liouville_eq_lem_614 (κ := ι ⊕ J × MatrixLinearNs1324 (t + 1) L)
    (core_arithmetic_prop_lem_3148 E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ ((j, p.1), p.2))))
  have matrix_linear_prop_of_val_lem_8 := combinatorics_graph_eq_lem_2328 g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := card_eq_lem_458 fun p => tensor_liouville_eq_lem_718 (ι := ι) (.polynomialRingsDef_42 (.inr p)) (.polynomialRingsDef_42 (.inr p)) (.polynomialRingsDef_42 (.inr p)) fun a _ _ =>
    (¬ ∃ a, combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ a = p) → a = 0
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (zero.mul matrix_linear_prop_of_val_lem_8) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma combinatorics_graph_le_lem_3022 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) (z) :
    WittSubspaceNs1200 i (i + 1) (E.PolynomialRingsNs2010 g M A z) ∧ norm_integral_eq_of_measurable_lem D (E.PolynomialRingsNs2010 g M A z) ≤ 2 ^ (card J * (card (CombinatoricsGraphNs720 (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (.sum_prod_mem_of_mvpoly_poly_lem fun _ _ => (core_arithmetic_le_lem_1768 _ _ _ A hA ..).1),
    core_arithmetic_le_lem_2902.trans (prod_le_lem_148 fun _ => (core_arithmetic_le_lem_1768 _ _ _ A hA ..).2)⟩

lemma sum_eq_lem_2200 (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → ConvexMeasureNs1494) :
    ∑ y, G y * (E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) =
      ∑ y, G (combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y) * (E.matrix_linear_prop_of_matrix_lem g M A c z y * CoreArithmeticInjNs2 y) := by
  simp only [CoreArithmeticNs1872.PolynomialRingsNs2010, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (propIndicator _), sum_exists_lem_210]
  exact sum_congr rfl fun y _ => by
    change G (combinatoricsGraphDef_56 _ _ y) * (E.matrix_linear_prop_of_matrix_lem g M A c z (fun p => combinatoricsGraphDef_56 _ _ y _) * CoreArithmeticInjNs2 (combinatoricsGraphDef_56 _ _ y)) = _
    simp only [combinatorics_graph_eq_lem_1754, combinatorics_graph_eq_of_inj_surj_lem]

lemma combinatorics_graph_exists_lem_104 {c z y} (h : E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0) :
    ∃ y₀, y = combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y₀ ∧ E.matrix_linear_prop_of_matrix_lem g M A c z y₀ * CoreArithmeticInjNs2 y₀ ≠ 0 := by
  rw [CoreArithmeticNs1872.PolynomialRingsNs2010, mul_assoc] at h
  have e := combinatorics_graph_eq_lem_1556 (y := y) _ _ (prod_eq_lem_388 (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← combinatorics_graph_eq_of_inj_surj_lem (E.combinatoricsGraphDef_556 J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma combinatorics_graph_eq_lem_1086 (y : (J × PolynomialRingsNs1906 (Bool ⊕ R)) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact combinatorics_graph_eq_lem_536 (E.combinatoricsGraphDef_556 J) E.e₇ y (j, _) r

def absDef_294 (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma combinatorics_graph_le_lem_2304 (y : (J × PolynomialRingsNs1906 (Bool ⊕ R)) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w → F) : absDef_294 (combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y) = card_le_of_mvpoly_poly_lem_20 y := by
  funext b; simp only [absDef_294, card_le_of_mvpoly_poly_lem_20, combinatorics_graph_eq_lem_1086]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : ConvexMeasureReductionNs D i p γ A) {c : J × (Bool ⊕ WittSubspaceNs754) → F} {μ : J → J}
  (hμ : PolynomialRingsNs1368 c μ)
include hk hn h hμ

theorem combinatorics_graph_eq_lem_4908 : ConvexMeasureNs88 D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => propIndicator (∀ a b, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) fun _ y => absDef_294 y := by
  obtain ⟨π, h1, h2⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (core_arithmetic_eq_lem_5392 (combinatorics_graph_eq_lem_6276 E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    IsSumLtPred g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => core_arithmetic_eq_lem_7614 ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [sum_eq_lem_2200, combinatorics_graph_le_lem_2304, CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem]

theorem combinatorics_graph_le_lem_1094 (z y) (H : E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * absDef_294 y b := by
  obtain ⟨π, h1, -⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := combinatorics_graph_exists_lem_104 E g M H
  simp only [combinatorics_graph_le_lem_2304, combinatorics_graph_eq_lem_1086]
  exact combinatorics_graph_le_lem_1170 E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem combinatorics_graph_eq_lem_6336 : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := combinatorics_graph_ne_zero_lem_32 E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := combinatorics_graph_exists_lem_104 E g M H
  exact (combinatorics_graph_eq_lem_1086 E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem sum_eq_lem_2454 (h_det_ne_zero_hyp_26 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeight (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (mvpoly_poly_eq_lem_10 g M E.e₄ E.e₅ c (combinatoricsGraphDef_88 g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) * (E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) := by
  obtain ⟨π, h1, -⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((sum_eq_lem_2316 E.e₁ E.e₂ E.e₃ hk h_det_ne_zero_hyp_26 h h1 fun j => α (E.combinatoricsGraphDef_556 J j)).core_arithmetic_prop_lem_12 (fun (z : J × L → F) p =>
    IsSumLtPred g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [combinatorics_graph_eq_lem_1722]
      split_ifs with t
      exacts [e _ (by simp [(combinatorics_graph_eq_lem_5996 t).2]), rfl]
    · simp only [combinatorics_graph_iff_lem_508]
      split_ifs with t
      exacts [e _ (by simp [t.2, combinatorics_graph_iff_lem_356, t]), rfl]
  · have e1 : wt (fun j => α (E.combinatoricsGraphDef_556 J j)) = wt α := card_equiv (E.combinatoricsGraphDef_556 J) (by simp)
    rw [e1]
    simp [CoreArithmeticNs1872.combinatoricsGraphDef_556, E.flag]
  · simp only [sum_eq_lem_2200, (E.combinatoricsGraphDef_556 J).surjective.forall, combinatorics_graph_eq_lem_536, CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem]

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
