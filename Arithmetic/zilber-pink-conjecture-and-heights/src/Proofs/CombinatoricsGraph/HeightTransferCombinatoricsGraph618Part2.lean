module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraph22Part2
public import Proofs.CombinatoricsGraph.HeightTransferMatrixLinearNs298Part2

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
def combinatoricsGraphDef_56 (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F :=
  Function.extend (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT) y 0
lemma combinatorics_graph_eq_lem_1754 (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT p) = y p := by
  exact (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT).injective.extend_apply y 0 p
lemma combinatorics_graph_eq_lem_536 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) :
    combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_556 i, .inl (.inl b)) = y (i, .inl (.inl b)) := by
  exact combinatorics_graph_eq_lem_1754 combinatoricsGraphDef_556 eT y (i, .inl (.inl b))
lemma combinatorics_graph_eq_lem_3278 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) :
    combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_556 i, .inr u) = y (i, .inr u) := by
  exact combinatorics_graph_eq_lem_1754 combinatoricsGraphDef_556 eT y (i, .inr u)
lemma combinatorics_graph_eq_lem_3876 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y (combinatoricsGraphDef_556 i, .inl (.inr t)) =
      Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases ht : ∃ a, eT a = t
  · obtain ⟨a, rfl⟩ := ht
    exact (combinatorics_graph_eq_lem_1754 combinatoricsGraphDef_556 eT y (i, .inl (.inr a))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 a).symm
  rw [combinatoricsGraphDef_56, Function.extend_apply', Function.extend_apply' _ _ _ ht]
  · rfl
  rintro ⟨⟨i', (b | a) | u⟩, h⟩ <;> simp_all [combinatoricsGraphDef_618]
lemma combinatorics_graph_eq_of_inj_surj_lem (y : I × ((Bool ⊕ T) ⊕ U) → F) : CoreArithmeticInjNs2 (combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT y) = CoreArithmeticInjNs2 y := by
  rw [supp_sum_mem_lem, supp_sum_mem_lem]
  refine core_arithmetic_eq_lem_7614 ?_
  simp only [IsCombinatoricsGraphExistsPred22, combinatoricsGraphDef_556.surjective.forall, combinatoricsGraphDef_556.surjective.exists, combinatorics_graph_eq_lem_536, combinatorics_graph_eq_lem_3278, combinatorics_graph_eq_lem_3876,
    combinatoricsGraphDef_556.injective.eq_iff, (Function.extend_injective eT.injective 0).eq_iff]
lemma combinatorics_graph_eq_lem_1556 {y : I' × ((Bool ⊕ T') ⊕ U) → F}
    (h : ∀ p, (¬ ∃ a, combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT a = p) → y p = 0) :
    y = combinatoricsGraphDef_56 combinatoricsGraphDef_556 eT fun p => y (combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT p) := by
  funext p
  by_cases hp : ∃ a, combinatoricsGraphDef_618 combinatoricsGraphDef_556 eT a = p
  · obtain ⟨a, rfl⟩ := hp
    rw [combinatorics_graph_eq_lem_1754]
  rw [h p hp, combinatoricsGraphDef_56, Function.extend_apply' _ _ _ hp]
  rfl
end

variable {J WittSubspaceNs754 R L S T : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype R] [Fintype L] [Fintype S]
  [Fintype T]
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

def CoreArithmeticNs1872.combinatoricsGraphDef_556 (J : Type) : J × PolynomialRingsNs1906 (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) :=
  (Equiv.refl J).prodCongr E.e₆
def CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem (c : J × (Bool ⊕ WittSubspaceNs754) → F) (z : J × L → F)
    (y : (J × PolynomialRingsNs1906 (Bool ⊕ R)) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w → F) : ConvexMeasureNs1494 :=
  core_arithmetic_eq_lem_23790 E.e₁ E.e₂ E.e₃ A (mvpoly_poly_eq_lem_10 g M E.e₄ E.e₅ c (combinatoricsGraphDef_88 g M c n))
    (fun p => IsSumLtPred g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def CoreArithmeticNs1872.PolynomialRingsNs2010 (z : (J × (Bool ⊕ WittSubspaceNs754) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) :
    ConvexMeasureNs1494 :=
  propIndicator (∀ p, (¬ ∃ a, combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ a = p) → z (.inr p) = 0) *
    E.matrix_linear_prop_of_matrix_lem g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p)))
      fun p => z (.inr (combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ p))

variable {A}
lemma combinatorics_graph_prop_lem_860 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    TensorLiouvilleNs122 (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) +
      50 * 2 ^ combinatoricsGraphDef_22 M * (n + card (MatrixLinearNs1324 (t + 1) L) + 1) +
      1000 * (s + card (PolynomialRingsNs1906 (Bool ⊕ R) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w) + card (CombinatoricsGraphNs720 (Bool ⊕ R) k w L) +
        1)))
      (E.PolynomialRingsNs2010 g M A) := by
  rcases isEmpty_or_nonempty J with matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun z => by simp [CoreArithmeticNs1872.PolynomialRingsNs2010, CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem, core_arithmetic_eq_lem_23790, propIndicator]
  exact (combinatorics_graph_eq_lem_2328 g M E.e₄ E.e₅ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) hn ((card_eq_lem_458 fun q =>
    tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 (Sum.inl (Sum.inr q))) (.const 0) (.const 0) fun a _ _ =>
      (¬ ∃ a', combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ a' = q) → a = 0).mul (card_prod_eq_lem_10 fun j =>
    (core_arithmetic_prop_lem_3148 E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).isLt.trans_le hk)).comp
      (g := fun x =>
      Sum.elim (fun q => x (Sum.inr (j, q)))
        fun q => x (Sum.inl (Sum.inr (combinatoricsGraphDef_618 (E.combinatoricsGraphDef_556 J) E.e₇ ((j, q.1), q.2)))))
      fun i => by cases i <;> exact .polynomialRingsDef_42 _))).mono
    (le_of_eq (by simp only [Fintype.card_prod]; ring)) fun x => rfl

lemma combinatorics_graph_le_lem_3022 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) (z) :
    WittSubspaceNs1200 i (i + 1) (E.PolynomialRingsNs2010 g M A z) ∧
      norm_integral_eq_of_measurable_lem D (E.PolynomialRingsNs2010 g M A z) ≤ 2 ^ (card J * (card (CombinatoricsGraphNs720 (Bool ⊕ R) k w L) + 4 * s)) := by
  refine ⟨(TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => (core_arithmetic_le_lem_1768 E.e₁ E.e₂ E.e₃ A hA _ _).1),
    core_arithmetic_le_lem_2902.trans ?_⟩
  exact prod_le_lem_148 fun j => (core_arithmetic_le_lem_1768 E.e₁ E.e₂ E.e₃ A hA _ _).2

lemma sum_eq_lem_2200 (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → ConvexMeasureNs1494) :
    ∑ y, G y * (E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) =
      ∑ y, G (combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y) * (E.matrix_linear_prop_of_matrix_lem g M A c z y * CoreArithmeticInjNs2 y) := by
  simp only [CoreArithmeticNs1872.PolynomialRingsNs2010, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _)]
  rw [sum_exists_lem_210]
  simp only [← combinatoricsGraphDef_56.eq_1, combinatorics_graph_eq_lem_1754, combinatorics_graph_eq_of_inj_surj_lem]

lemma combinatorics_graph_exists_lem_104 {c z y} (h : E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0) :
    ∃ y₀, y = combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y₀ ∧ E.matrix_linear_prop_of_matrix_lem g M A c z y₀ * CoreArithmeticInjNs2 y₀ ≠ 0 := by
  simp only [CoreArithmeticNs1872.PolynomialRingsNs2010, Sum.elim_inl, Sum.elim_inr, mul_assoc] at h
  have hy := combinatorics_graph_eq_lem_1556 (E.combinatoricsGraphDef_556 J) E.e₇ (prod_eq_lem_388 (left_ne_zero_of_mul h))
  refine ⟨_, hy, ?_⟩
  rw [← combinatorics_graph_eq_of_inj_surj_lem (E.combinatoricsGraphDef_556 J) E.e₇, ← hy]
  exact right_ne_zero_of_mul h

lemma combinatorics_graph_eq_lem_1086 (y : (J × PolynomialRingsNs1906 (Bool ⊕ R)) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) =
      y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag s b]
  exact combinatorics_graph_eq_lem_536 (E.combinatoricsGraphDef_556 J) E.e₇ y (j, .inr (s, some (.inl b))) r

def absDef_294 (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma combinatorics_graph_le_lem_2304 (y : (J × PolynomialRingsNs1906 (Bool ⊕ R)) × coreArithmeticDef_2398 (Bool ⊕ R) (t + 1) w → F) :
    absDef_294 (combinatoricsGraphDef_56 (E.combinatoricsGraphDef_556 J) E.e₇ y) = card_le_of_mvpoly_poly_lem_20 y := by
  funext b
  simp only [absDef_294, card_le_of_mvpoly_poly_lem_20, combinatorics_graph_eq_lem_1086]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : ConvexMeasureReductionNs D i p γ A) {c : J × (Bool ⊕ WittSubspaceNs754) → F}
  {μ : J → J}
  (hμ : PolynomialRingsNs1368 c μ)
include hk hn h hμ

theorem combinatorics_graph_eq_lem_4908 : ConvexMeasureNs88 D i p (2 * card J) (card J * card L)
    (fun z : J × L → F =>
      propIndicator (∀ a b, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) fun _ y => absDef_294 y := by
  obtain ⟨π, hc, core_arithmetic_eq_lem_15176⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (core_arithmetic_eq_lem_5392 (combinatorics_graph_eq_lem_6276 E.e₁ E.e₂ E.e₃ hk h hc)
    fun z q => IsSumLtPred g M c (fun y => z (y, q.2.2)) q.2.1 q.1).congr (fun z => core_arithmetic_eq_lem_7614
      ⟨fun H y l => (core_arithmetic_eq_lem_15176 _).1 (fun a b m => H a b m l) y,
        fun H a b m l => (core_arithmetic_eq_lem_15176 _).2 (fun y => H y l) a b m⟩)
    fun z k => (sum_eq_lem_2200 E g M c z _).trans ?_
  simp only [combinatorics_graph_le_lem_2304, CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem]

theorem combinatorics_graph_le_lem_1094 (z y) (H : E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * absDef_294 y b := by
  obtain ⟨π, hc, -⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y₀, rfl, H₀⟩ := combinatorics_graph_exists_lem_104 E g M H
  rw [combinatorics_graph_le_lem_2304]
  simp only [combinatorics_graph_eq_lem_1086]
  exact combinatorics_graph_le_lem_1170 E.e₁ E.e₂ E.e₃ hk h.mask hc H₀ b

theorem combinatorics_graph_eq_lem_6336 : ∃ ρ : J × Bool × Bool → F, ∀ z y,
    E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, hc, -⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := combinatorics_graph_ne_zero_lem_32 E.e₁ E.e₂ E.e₃ hk h.mask hc
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y₀, rfl, H₀⟩ := combinatorics_graph_exists_lem_104 E g M H
  obtain ⟨j, s, b⟩ := r
  rw [combinatorics_graph_eq_lem_1086]
  exact hρ _ _ H₀ _ _ _

theorem sum_eq_lem_2454 (h_det_ne_zero_hyp_26 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeight (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (mvpoly_poly_eq_lem_10 g M E.e₄ E.e₅ c (combinatoricsGraphDef_88 g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) *
        (E.PolynomialRingsNs2010 g M A (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) := by
  obtain ⟨π, hc, -⟩ := hμ.combinatoricsGraphDef_24 (g := g) (D := M) E.e₄ E.e₅ hn
  have e1 : wt (α ∘ E.combinatoricsGraphDef_556 J) = wt α := Finset.card_equiv (E.combinatoricsGraphDef_556 J) (by simp)
  refine (((sum_eq_lem_2316 E.e₁ E.e₂ E.e₃ hk h_det_ne_zero_hyp_26 h hc (α ∘ E.combinatoricsGraphDef_556 J)).core_arithmetic_prop_lem_12
    (fun z q => IsSumLtPred g M c (fun y => z (y, q.2.2)) q.2.1 q.1) ?_).congr
    fun z => (sum_eq_lem_2200 E g M c z _).trans ?_).mono (by rw [e1]; simp [CoreArithmeticNs1872.combinatoricsGraphDef_556, E.flag])
  · rintro ⟨j, _ | _, l⟩ x y H
    · simp only [combinatorics_graph_eq_lem_1722]; split_ifs with hs; exacts [H _ (by simp [(combinatorics_graph_eq_lem_5996 hs).2]), rfl]
    simp only [combinatorics_graph_iff_lem_508]; split_ifs with ht
    exacts [H _ (by simp [ht.2.2 rfl, (combinatorics_graph_iff_lem_356 E.e₄ E.e₅ _ j).2 (.inl ht)]), rfl]
  simp only [(E.combinatoricsGraphDef_556 J).surjective.forall, combinatorics_graph_eq_lem_536, Function.comp_apply, CoreArithmeticNs1872.matrix_linear_prop_of_matrix_lem]

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
