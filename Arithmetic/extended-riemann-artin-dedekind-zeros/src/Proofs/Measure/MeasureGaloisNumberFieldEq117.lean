module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberField7
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberFieldLe229
public import Proofs.Measure.MeasureGaloisNumberFieldEq62
public import Proofs.Measure.MeasureGaloisNumberFieldEq65
public import Proofs.Measure.MeasureGaloisNumberFieldLe3
public import Proofs.Measure.MeasureGaloisNumberFieldLe117
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero27
public import Proofs.Measure.MeasureGaloisNumberField76
public import Proofs.Measure.MeasureGaloisNumberField58

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs865

private theorem aux_eq_lem_14675 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by
  simp only [aux_sym_6129, dist_comm]
  ring

private theorem aux_ne_lem_104 {α : Type*} (A B : aux_sym_1797 → α) :
    aux_sym_297 (fun ω => A ω ≠ B ω) = aux_sym_297 (fun ω => B ω ≠ A ω) := by
  congr 1
  funext ω
  exact propext ne_comm

private theorem aux_le_lem_9212 {α : Type*} (A B C : aux_sym_1797 → α) :
    aux_sym_297 (fun ω => A ω ≠ C ω) ≤ aux_sym_297 (fun ω => A ω ≠ B ω) + aux_sym_297 (fun ω => B ω ≠ C ω) := by
  unfold aux_sym_297
  calc aux_sym_7730.real {ω | A ω ≠ C ω} ≤ aux_sym_7730.real ({ω | A ω ≠ B ω} ∪ {ω | B ω ≠ C ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra h'
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h'
        exact hω (h'.1.trans h'.2)
    _ ≤ _ := measureReal_union_le _ _

private theorem sum_le_of_matrix_lem_31 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' : ι → ℕ} (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)) (i : ι) :
    aux_sym_297 (fun ω => E.matrixSumDef_18 G r X i ω ≠ E.matrixSumDef_18 G r X' i ω) ≤
      ∑ l, aux_sym_297 (fun ω => E.aux_sym_81 r (X l) ω ≠ E.aux_sym_81 r (X' l) ω) := by
  unfold aux_sym_297
  calc aux_sym_7730.real {ω | E.matrixSumDef_18 G r X i ω ≠ E.matrixSumDef_18 G r X' i ω} ≤
        aux_sym_7730.real (⋃ l ∈ (Finset.univ : Finset ι), {ω | E.aux_sym_81 r (X l) ω ≠ E.aux_sym_81 r (X' l) ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_prop, true_and]
        by_contra h'
        push_neg at h'
        apply hω
        simp only [AuxNs3964.matrixSumDef_18]
        exact Finset.sum_congr rfl fun l _ => by rw [h' l]
    _ ≤ _ := measureReal_biUnion_finset_le _ _


theorem matrix_det_eq_zero_lem_15 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)) (W' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2627 m s (q i)) → (∀ i, E.AuxNs2627 m (c i) (q' i)) →
      (∀ i, E.AuxNs2627 m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (a i)) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, E.AuxNs421 m r (q' i)) → (∀ i, E.AuxNs421 m r (q'' i)) →
      E.auxDef_4480 X → E.auxDef_4480 W → E.auxDef_4480 W' →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W' i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q'' W')) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := AuxNs4475.aux_sym_244 (L := L)
  obtain ⟨cF, hF⟩ := AuxNs4475.aux_le_lem_1625 (L := L)
  obtain ⟨h_step_34311, h_step_34781⟩ := AuxNs4475.aux_lem_31689 (L := L) κ
  obtain ⟨aux_sym_5822, aux_sym_10311, hA⟩ := AuxNs4475.card_le_lem_146 (L := L) κ (k + 4)
  obtain ⟨h_step_450, h_step_54327⟩ := AuxNs4475.dist_card_le_lem_7 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨aux_sym_1123, hK⟩ := AuxNs4475.matrix_det_eq_zero_lem_8 (L := L) κ (k + 4)
  obtain ⟨h_step_31108, hSt⟩ := AuxNs4475.matrix_det_eq_zero_lem (L := L) κ (k + 4)
  obtain ⟨aux_sym_1691, aux_sym_10075, hT⟩ := AuxNs4475.transfer (L := L) κ (k + 4)
  obtain ⟨aux_sym_5336, c1, hR1⟩ := dist_card_le_lem_8 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨aux_sym_5555, c2, h_step_2433⟩ := dist_card_le_lem_8 (L := L) κ (k + 5 + κ + 1)
  obtain ⟨aux_sym_3657, aux_sym_10146, h_step_49090⟩ := dist_card_le_lem_8 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cN, hN⟩ := card_le_lem_311 (L := L) κ
  refine ⟨aux_sym_5822 + aux_sym_1691 + aux_sym_5336 + aux_sym_5555 + aux_sym_3657, cS + cF + h_step_34311 + aux_sym_10311 + h_step_450 + aux_sym_1123 + h_step_31108 + aux_sym_10075 + c1 + c2 + aux_sym_10146 + cN, ?_⟩
  intro E hE ι _ _ m r a c s G q q' q'' _ _ _ X W W' hcard hr h_step_20221 h_step_23295 hFa hFs hFc h_step_1648 hle h_step_30107 hRs h_step_44942
    h_step_36126 h_step_51257 h_step_26479 hX hW hW' h_step_50407 h_step_12544
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have hτ : 0 < E.sc.τ := E.sc.aux_sym_3445
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : E.finsetDef_88 a q X = E.finsetDef_88 (fun _ => s) q X := by
      unfold AuxNs3964.finsetDef_88
      congr 1
      funext i
      exact isEmptyElim i
    have e2 : E.finsetDef_88 c q' W = E.finsetDef_88 c q'' W' := by
      unfold AuxNs3964.finsetDef_88
      congr 1
      funext i
      exact isEmptyElim i
    rw [e1, e2]
    have : (0 : ℝ) < (E.Z ^ k)⁻¹ := by positivity
    linarith
  have h_step_39188 : E.AuxNs149 cS := hE.mono (by omega)
  have hEF : E.AuxNs149 cF := hE.mono (by omega)
  have h_step_12944 : E.AuxNs149 h_step_34311 := hE.mono (by omega)
  have h_step_7257 : E.AuxNs149 aux_sym_10311 := hE.mono (by omega)
  have h_step_23089 : E.AuxNs149 h_step_450 := hE.mono (by omega)
  have h_step_8498 : E.AuxNs149 aux_sym_1123 := hE.mono (by omega)
  have h_step_38755 : E.AuxNs149 h_step_31108 := hE.mono (by omega)
  have h_step_25955 : E.AuxNs149 aux_sym_10075 := hE.mono (by omega)
  have aux_sym_4735 : E.AuxNs149 c1 := hE.mono (by omega)
  have aux_sym_2947 : E.AuxNs149 c2 := hE.mono (by omega)
  have aux_sym_3652 : E.AuxNs149 aux_sym_10146 := hE.mono (by omega)
  have h_step_29946 : E.AuxNs149 cN := hE.mono (by omega)
  have aux_sym_3555 : ∀ {b : aux_sym_4209 L} (j : ℕ), j ≤ aux_sym_5822 + aux_sym_1691 + aux_sym_5336 + aux_sym_5555 + aux_sym_3657 →
      E.AuxNs2658 m r (E.Z ^ (aux_sym_5822 + aux_sym_1691 + aux_sym_5336 + aux_sym_5555 + aux_sym_3657))⁻¹ b → E.AuxNs2658 m r (E.Z ^ j)⁻¹ b := fun j hj h =>
    AuxNs2658.mono le_rfl le_rfl (inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 hj)) h
  have aux_sym_5406 : ∀ j : ℕ, E.Z ^ (κ + 1) * (E.Z ^ (j + κ + 1))⁻¹ = (E.Z ^ j)⁻¹ := by
    intro j
    rw [show j + κ + 1 = (κ + 1) + j by ring, pow_add E.Z (κ + 1) j, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_step_1054.ne'), one_mul]
  have h_step_38147 : (m : ℝ) ≤ E.Z := (hFa i₀).2.2.1
  obtain ⟨hS2, aux_sym_6639, hST, aux_sym_5488, h_step_56180, -, h32, h_step_44630, h_step_31538, h_step_43518, h_step_32667⟩ := hS E h_step_39188 m r h_step_38147 hr
  obtain ⟨aux_sym_1849, D, H, h_step_22194, h_step_7332, hD, h_step_20024, h_step_44809, h_step_19379, h_step_23585⟩ :=
    h_step_34781 E h_step_12944 r q q' X W hcard hr (fun i => (h_step_36126 i).2.1) hX hW
  have h_step_24215 : ∀ i, E.AuxNs2627 m (a i) (AuxNs4475.auxDef_13921 E 2) := fun i => hF E hEF m r (q i) _ (a i) (hFa i) hS2 h_step_31538
  have h_step_22388 : ∀ i, E.AuxNs2627 m s (AuxNs4475.auxDef_13921 E 3) := fun i => hF E hEF m r (q i) _ s (hFs i) aux_sym_6639 h_step_43518
  have h_step_51962 : ∀ i, E.AuxNs2627 m (c i) E.top := fun i => hF E hEF m r (q' i) _ (c i) (hFc i) hST le_rfl
  obtain ⟨h_step_13705, h_step_2295, -, -⟩ := AuxNs4475.of_matrix_det_lem_18 E G r aux_sym_1849 D H h_step_32667 (fun _ => h_step_56180) h_step_23295 h_step_19379
  have h_step_48380 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S)]
    exact hN E h_step_29946 m c q' W hcard hFc (MeasureGaloisNs205.aux_lem_20924 hW)
  have h_step_42654 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S)]
    exact hN E h_step_29946 m (fun _ => s) q X hcard hFs (MeasureGaloisNs205.aux_lem_20924 hX)
  have hnα : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂
      E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) ≤ 2 * E.Z ^ (κ + 1) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S)]
    refine (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_le_lem_1798 (h := E.w.toAuxStruct6) _ _).trans ?_
    have h1 := hN E h_step_29946 m a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) hcard h_step_24215 h_step_13705
    have h2 := hN E h_step_29946 m (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D hcard h_step_22388 (MeasureGaloisNs205.aux_lem_20924 hD)
    linarith
  have h_step_23304 : ∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (X i) ω ≠ E.aux_sym_81 r (aux_sym_1849 i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := fun i => by
    rw [aux_ne_lem_104]
    exact h_step_7332 i
  have h_step_10123 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ aux_sym_1266
  have hsum : ∀ i, aux_sym_297 (fun ω => E.matrixSumDef_18 G r X i ω ≠ E.matrixSumDef_18 G r aux_sym_1849 i ω) ≤ E.sc.τ / 32 := fun i => by
    refine (sum_le_of_matrix_lem_31 E G r X aux_sym_1849 i).trans ?_
    calc ∑ l, aux_sym_297 (fun ω => E.aux_sym_81 r (X l) ω ≠ E.aux_sym_81 r (aux_sym_1849 l) ω) ≤ ∑ _l : ι, E.sc.τ / (32 * E.Z ^ κ) :=
          Finset.sum_le_sum fun l _ => h_step_23304 l
      _ = (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ E.Z ^ κ * (E.sc.τ / (32 * E.Z ^ κ)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le (by positivity))
      _ = E.sc.τ / 32 := by field_simp
  have h_step_23831 : E.sc.τ / (32 * E.Z ^ κ) ≤ E.sc.τ / 8 :=
    div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have d0 := hR1 E aux_sym_4735 m r a q (fun _ => AuxNs4475.auxDef_13921 E 2) X aux_sym_1849 hcard hFa h_step_24215 (fun i => aux_sym_3555 aux_sym_5336 (by omega) (h_step_30107 i))
    h_step_36126 (fun _ => hS2) hX h_step_22194 (fun i => (h_step_23304 i).trans h_step_23831)
  have aux_sym_7350 : aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) aux_sym_1849)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := aux_le_lem_3977 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) (E.S.aux_sym_27 (E.finsetDef_88 a q X))
      (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) aux_sym_1849))
    rw [aux_eq_lem_14675 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)), aux_eq_lem_14675 (E.S.aux_sym_27 (E.finsetDef_88 c q' W))] at h
    have hb : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) * dist (E.S.aux_sym_27 (E.finsetDef_88 a q X))
        (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) aux_sym_1849)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← aux_sym_5406 (k + 4)]
      exact mul_le_mul h_step_48380 d0 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have aux_sym_8671 := hA E h_step_7257 m r a c s (fun _ => AuxNs4475.auxDef_13921 E 2) q' (fun _ => AuxNs4475.auxDef_13921 E 3) aux_sym_1849 W D hcard hr h_step_24215
    hFc h_step_22388 (aux_sym_3555 aux_sym_5822 (by omega) hRs) (fun i => aux_sym_3555 aux_sym_5822 (by omega) (h_step_44942 i)) (fun _ => aux_sym_6639) h_step_51257 h_step_22194 hW hD h_step_20024 h_step_23585
  have d2 := h_step_54327 E h_step_23089 m a s (fun _ => AuxNs4475.auxDef_13921 E 2) (fun _ => AuxNs4475.auxDef_13921 E 3) aux_sym_1849 D hcard h_step_24215 h_step_22388 hle
    (fun _ => h32) h_step_20024
  have aux_sym_10340 : aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) aux_sym_1849 ⊞₂
        E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂
        E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := aux_le_lem_3977 (E.S.aux_sym_27 (E.finsetDef_88 c q' W))
      (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) aux_sym_1849 ⊞₂ E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D))
      (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂
        E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D))
    rw [aux_eq_lem_14675 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)), aux_eq_lem_14675 (E.S.aux_sym_27 (E.finsetDef_88 c q' W))] at h
    have hb : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) * dist
        (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) aux_sym_1849 ⊞₂ E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D))
        (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂
          E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← aux_sym_5406 (k + 4), dist_comm]
      exact mul_le_mul h_step_48380 d2 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h_step_1545 : ∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.aux_sym_81 r ((AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H) (fun l => AuxNs4475.aux_sym_840 (aux_sym_1849 l) (D l))) i) ω) ≤ E.sc.τ / 8 := fun i => by
    rw [AuxNs4475.eq_of_matrix_lem_927 E G r aux_sym_1849 D H h_step_32667 (fun _ => aux_sym_5488) (fun _ => h_step_56180) i]
    have h := aux_le_lem_9212 (E.aux_sym_81 r (W i)) (E.matrixSumDef_18 G r X i) (E.matrixSumDef_18 G r aux_sym_1849 i)
    linarith [h_step_50407 i, hsum i]
  have d3 := h_step_2433 E aux_sym_2947 m r c q' (fun _ => E.top) W (AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H) (fun l => AuxNs4475.aux_sym_840 (aux_sym_1849 l) (D l))) hcard hFc h_step_51962 (fun i => aux_sym_3555 aux_sym_5555 (by omega) (h_step_44942 i))
    h_step_51257 (fun _ => hST) hW h_step_2295 h_step_1545
  have aux_sym_7506 : aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤ aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H) (fun l => AuxNs4475.aux_sym_840 (aux_sym_1849 l) (D l))))) + (E.Z ^ (k + 4))⁻¹ := by
    have h := aux_le_lem_3977 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H) (fun l => AuxNs4475.aux_sym_840 (aux_sym_1849 l) (D l)))))
    have hb : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => AuxNs4475.auxDef_13921 E 2) (fun i => AuxNs4475.aux_sym_840 (aux_sym_1849 i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) (fun _ => AuxNs4475.auxDef_13921 E 3) D)) * dist (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H) (fun l => AuxNs4475.aux_sym_840 (aux_sym_1849 l) (D l))))) ≤ (E.Z ^ (k + 4))⁻¹ := by
      have h5 : E.Z ^ (κ + 1) * (E.Z ^ (k + 5 + κ + 1))⁻¹ = (E.Z ^ (k + 5))⁻¹ := aux_sym_5406 (k + 5)
      have h_step_37546 : 2 * (E.Z ^ (k + 5))⁻¹ ≤ (E.Z ^ (k + 4))⁻¹ := by
        rw [pow_succ, mul_inv]
        have : 0 < (E.Z ^ (k + 4))⁻¹ := by positivity
        have : 2 * E.Z⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one h_step_1054]
          linarith [E.aux_sym_5516]
        nlinarith
      calc _ ≤ (2 * E.Z ^ (κ + 1)) * (E.Z ^ (k + 5 + κ + 1))⁻¹ :=
            mul_le_mul hnα d3 dist_nonneg (by positivity)
        _ = 2 * (E.Z ^ (k + 5))⁻¹ := by rw [mul_assoc, h5]
        _ ≤ _ := h_step_37546
    linarith [(abs_le.mp h).2]
  have h_step_16371 := hK E h_step_8498 m r a c s G (fun _ => AuxNs4475.auxDef_13921 E 2) (fun _ => AuxNs4475.auxDef_13921 E 3) aux_sym_1849 D H hcard hr h_step_20221
    h_step_23295 h_step_24215 h_step_22388 h_step_51962 (fun _ => aux_sym_5488) (fun _ => h_step_56180) (fun _ => h32) (fun _ => h_step_44630) h_step_19379
  have h_step_2588 := hSt E h_step_38755 m r a c s G (fun _ => AuxNs4475.auxDef_13921 E 2) (fun _ => AuxNs4475.auxDef_13921 E 3) aux_sym_1849 D H hcard hr h_step_20221
    h_step_23295 h_step_24215 h_step_22388 h_step_51962 (fun _ => aux_sym_5488) (fun _ => h_step_56180) (fun _ => h32) (fun _ => h_step_44630) h_step_19379
  have aux_sym_2306 := hT E h_step_25955 m r c s G q q' (fun _ => AuxNs4475.auxDef_13921 E 3) X W D H hcard hr h_step_20221 h_step_23295 hFs h_step_22388 hFc h_step_51962
    (aux_sym_3555 aux_sym_1691 (by omega) hRs) (fun i => aux_sym_3555 aux_sym_1691 (by omega) (h_step_44942 i)) h_step_36126 h_step_51257 (fun _ => aux_sym_6639) (fun _ => h_step_56180) hX hW h_step_44809 h_step_50407
  have h_step_30282 : ∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.aux_sym_81 r (W' i) ω) ≤ E.sc.τ / 8 := fun i => by
    have h := aux_le_lem_9212 (E.aux_sym_81 r (W i)) (E.matrixSumDef_18 G r X i) (E.aux_sym_81 r (W' i))
    rw [aux_ne_lem_104 (E.matrixSumDef_18 G r X i)] at h
    linarith [h_step_50407 i, h_step_12544 i]
  have h_step_52562 := h_step_49090 E aux_sym_3652 m r c q' q'' W W' hcard hFc h_step_1648 (fun i => aux_sym_3555 aux_sym_3657 (by omega) (h_step_44942 i)) h_step_51257 h_step_26479 hW hW'
    h_step_30282
  have aux_sym_3060 : aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤ aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q'' W')) + (E.Z ^ (k + 4))⁻¹ := by
    have h := aux_le_lem_3977 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) (E.S.aux_sym_27 (E.finsetDef_88 c q'' W'))
    have hb : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) * dist (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) (E.S.aux_sym_27 (E.finsetDef_88 c q'' W')) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← aux_sym_5406 (k + 4)]
      exact mul_le_mul h_step_42654 h_step_52562 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h_step_21241 : 8 * (E.Z ^ (k + 4))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have aux_sym_6142 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h_step_35297 : (8 : ℝ) ≤ E.Z ^ 4 :=
      le_trans (by norm_num) (le_trans E.aux_sym_5516 (by simpa using pow_le_pow_right₀ aux_sym_1266 (show 1 ≤ 4 by norm_num)))
    have h4 : (E.Z ^ 4)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_step_35297
    rw [pow_add, mul_inv]
    nlinarith
  linarith [aux_sym_7350, aux_sym_8671, aux_sym_10340, aux_sym_7506, h_step_16371, h_step_2588, aux_sym_2306, aux_sym_3060]

end AuxNs865

end aux_sym_10207.AuxNs3964

end
