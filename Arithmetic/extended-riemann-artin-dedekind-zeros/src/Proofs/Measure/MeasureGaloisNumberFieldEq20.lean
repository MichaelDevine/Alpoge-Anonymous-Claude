module

public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero12
public import Proofs.Measure.MeasureGaloisNumberFieldEq29
public import Proofs.Measure.MeasureGaloisNumberFieldLe241
public import Proofs.Measure.MeasureGaloisNumberFieldLe155
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem det_eq_lem_40 (μ : Type) [Fintype μ] [DecidableEq μ] : (matrixOptionDef_8 μ).det = 1 := by
  let e : Option μ ≃ μ ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit μ
  rw [← Matrix.det_reindex_self e]
  have h : Matrix.reindex e e (matrixOptionDef_8 μ) = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, e, matrixOptionDef_8, Matrix.one_apply, Matrix.fromBlocks,
        Matrix.of_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem matrix_card_le_lem_8 (hH : AuxNs305.expNnrealDef_4 L) (h_step_6597 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : AuxNs2220 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
        (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
        (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.algHomDef_125 f f' →
        ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, aux_sym_7570 E.w E.sc m (q i)) →
        (∀ i, E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') (q i)) → E.auxDef_4480 X →
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f') q X)) ≤
          (E.Z ^ k)⁻¹) :
    ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : AuxNs2220 L) (a c : Option μ → aux_sym_4209 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), G = 1 ∨ G = matrixOptionDef_8 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.algHomDef_125 f f' →
      ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.aux_sym_205 f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.aux_sym_205 f' τ j μ') →
      (∀ i, E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') (q i)) → (∀ i, E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') (q' i)) →
      E.auxDef_4480 X → E.auxDef_4480 W →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 (E.aux_sym_134 f + E.aux_sym_134 f') (W i) ω ≠
        E.matrixSumDef_18 G (E.aux_sym_134 f + E.aux_sym_134 f') X i ω) ≤ E.sc.τ / 16) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤ (E.Z ^ k)⁻¹  := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := aux_lem_196 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := aux_le_lem_7278 (L := L) κ (k + κ + 2)
  obtain ⟨k₃, c₃, h₃⟩ := aux_le_lem_4202 (L := L) k₁
  obtain ⟨c₄, h₄⟩ := h_step_6597 κ (k + 1)
  obtain ⟨h_step_17870, h₅⟩ := aux_le_lem_10346 hH (max (max k₁ k₂) k₃)
  obtain ⟨c₆, h₆⟩ := card_le_lem_311 (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆, ?_⟩
  intro E hE μ _ _ m f f' a c G q q' _ _ X W hG hcard hm1 h_step_38147 hmn hf hf' h_step_8167 h_step_25190 hFa hFc hac hcc h_step_36126 h_step_51257 hX hW
    hres
  have h_step_1921 : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆ → E.AuxNs149 c' := fun c' h => hE.mono h
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have hinv : ∀ i j : ℕ, i ≤ j → (E.Z ^ j)⁻¹ ≤ (E.Z ^ i)⁻¹ := fun i j h =>
    inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 h)
  have aux_sym_6640 : k₁ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have aux_sym_969 : k₂ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have aux_sym_9068 : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
  have h_step_19033 : ∀ g : AuxNs2220 L, (∀ τ j, g τ j ≤ m) → ∀ q₀ : ℕ, aux_sym_7570 E.w E.sc m q₀ → E.AuxNs2627 m (E.aux_sym_205 g) q₀ :=
    fun g hg q₀ hq => ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E hg, hq⟩
  have h_step_30671 : ∀ g : AuxNs2220 L, (∀ τ j, g τ j ≤ m) → E.aux_sym_134 g ≤ E.aux_sym_134 f + E.aux_sym_134 f' →
      E.AuxNs2658 m (E.aux_sym_134 f + E.aux_sym_134 f') (E.Z ^ max (max k₁ k₂) k₃)⁻¹ (E.aux_sym_205 g) := by
    intro g hg hgt
    obtain ⟨F, h_step_41370, h_step_47360⟩ := aux_lem_292 E m g hg
    have h_step_33970 : (E.aux_sym_134 g : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by exact_mod_cast hgt : (E.aux_sym_134 g : ℝ) ≤ ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ)) h_step_25190
    have hR := h₅ E (h_step_1921 h_step_17870 (by omega)) m (E.aux_sym_134 g) (F (E.aux_sym_134 g)) hm1 h_step_38147 hmn h_step_33970 ⟨F, h_step_41370, rfl⟩
    rw [aux_eq_lem_16480 E h_step_47360] at hR
    exact AuxNs2658.mono le_rfl hgt le_rfl hR
  have h_step_50592 := h_step_30671 f hf (Nat.le_add_right _ _)
  have h_step_33264 := h_step_30671 f' hf' (Nat.le_add_left _ _)
  have h_step_30107 : ∀ i, E.AuxNs2658 m (E.aux_sym_134 f + E.aux_sym_134 f') (E.Z ^ k₁)⁻¹ (a i) := fun i =>
    h₃ E (h_step_1921 c₃ (by omega)) m _ (a i) (E.aux_sym_205 f) hm1 h_step_38147 hmn (hFa i).2.2.2.1 (AuxNs3630.aux_sym_7704 E hf) h_step_25190 (hac i)
      (AuxNs2658.mono le_rfl le_rfl (hinv _ _ aux_sym_9068) h_step_50592)
  have h_step_44942 : ∀ i, E.AuxNs2658 m (E.aux_sym_134 f + E.aux_sym_134 f') (E.Z ^ k₁)⁻¹ (c i) := fun i =>
    h₃ E (h_step_1921 c₃ (by omega)) m _ (c i) (E.aux_sym_205 f') hm1 h_step_38147 hmn (hFc i).2.2.2.1 (AuxNs3630.aux_sym_7704 E hf') h_step_25190
      (hcc i) (AuxNs2658.mono le_rfl le_rfl (hinv _ _ aux_sym_9068) h_step_33264)
  have h_step_15829 := AuxNs2658.mono le_rfl le_rfl (hinv _ _ aux_sym_6640) h_step_50592
  have h_step_9013 := AuxNs2658.mono le_rfl le_rfl (hinv _ _ aux_sym_6640) h_step_33264
  have h_step_20712 : ∀ i j, G i j = 0 ∨ G i j = 1 := by
    rcases hG with rfl | rfl <;> intro i j
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · unfold matrixOptionDef_8; split_ifs <;> simp
  have h_step_23295 : G.det = 1 := by
    rcases hG with rfl | rfl
    · exact Matrix.det_one
    · exact det_eq_lem_40 μ
  have h_step_55968 : ∀ i j, (1 : Matrix (Option μ) (Option μ) ℤ) i j = 0 ∨ (1 : Matrix (Option μ) (Option μ) ℤ) i j = 1 :=
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h_step_48273 : ∀ i, aux_sym_297 (fun ω => E.aux_sym_81 (E.aux_sym_134 f + E.aux_sym_134 f') (W i) ω ≠
      E.matrixSumDef_18 1 (E.aux_sym_134 f + E.aux_sym_134 f') W i ω) ≤ E.sc.τ / 16 := by
    intro i
    have h1 : ∀ ω, E.matrixSumDef_18 1 (E.aux_sym_134 f + E.aux_sym_134 f') W i ω = E.aux_sym_81 (E.aux_sym_134 f + E.aux_sym_134 f') (W i) ω := by
      intro ω
      simp [matrixSumDef_18, Matrix.one_apply]
    simp only [h1, ne_eq, not_true_eq_false]
    simp only [aux_sym_297, Set.setOf_false, measureReal_empty]
    exact div_nonneg E.sc.aux_sym_3445.le (by norm_num)
  have s1 := h₁ E (h_step_1921 c₁ (by omega)) m (E.aux_sym_134 f + E.aux_sym_134 f') a c (E.aux_sym_205 f) G q q' q' X W W hcard h_step_25190 h_step_20712
    h_step_23295 hFa (fun i => h_step_19033 f hf (q i) (hFa i).2.2.2.2) hFc hFc hac h_step_30107 h_step_15829 h_step_44942 h_step_36126 h_step_51257 h_step_51257 hX hW hW hres hres
  have s2 := h₂ E (h_step_1921 c₂ (by omega)) m (E.aux_sym_134 f + E.aux_sym_134 f') (E.aux_sym_205 f) G q q' X W hG hcard h_step_25190
    (fun i => h_step_19033 f hf (q i) (hFa i).2.2.2.2) (fun i => h_step_19033 f hf (q' i) (hFc i).2.2.2.2)
    (AuxNs2658.mono le_rfl le_rfl (hinv _ _ aux_sym_969) h_step_50592) h_step_36126 h_step_51257 hX hW hres
  have h_step_40982 := h₆ E (h_step_1921 c₆ (by omega)) m c q' W hcard hFc
    (fun i => (aux_iff_lem_1763.mp (show AuxNs2909 (fun o i => W i o) from hW)).1 i)
  have aux_sym_10309 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S)]
    exact h_step_40982
  have e2 : E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (k + 1) + (κ + 1) by omega, pow_add E.Z (k + 1) (κ + 1), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ h_step_1054.ne'), mul_one]
  have hmid : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) *
      dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q' W)) ≤
        (E.Z ^ (k + 1))⁻¹ := by
    rw [← e2]
    exact mul_le_mul aux_sym_10309 (by rw [dist_comm]; exact s2) dist_nonneg (by positivity)
  have s2' := aux_sym_4249.aux_sym_10020.dist_le_lem_5 (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q X))
    (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q' W))
  have aux_sym_7098 := h₁ E (h_step_1921 c₁ (by omega)) m (E.aux_sym_134 f + E.aux_sym_134 f') c (fun _ => E.aux_sym_205 f) (E.aux_sym_205 f') 1 q' q' q' W W W
    hcard h_step_25190 h_step_55968 Matrix.det_one hFc (fun i => h_step_19033 f' hf' (q' i) (hFc i).2.2.2.2)
    (fun i => h_step_19033 f hf (q' i) (hFc i).2.2.2.2) (fun i => h_step_19033 f hf (q' i) (hFc i).2.2.2.2) hcc h_step_44942 h_step_9013
    (fun _ => h_step_15829) h_step_51257 h_step_51257 h_step_51257 hW hW hW h_step_48273 h_step_48273
  have aux_sym_9858 := h₄ E (h_step_1921 c₄ (by omega)) m f f' q' W hcard hm1 h_step_38147 hmn hf hf' h_step_8167 h_step_25190 (fun i => (hFc i).2.2.2.2)
    h_step_51257 hW
  have c1 := aux_sym_876 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W))
  have c2 := aux_sym_876 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f') q' W)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q' W))
  have hε : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_step_12450 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_step_1054]
      linarith [E.aux_sym_5516]
    calc 4 * (E.Z ^ (k + 1))⁻¹ = (4 * E.Z⁻¹) * (E.Z ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_step_12450 (by positivity)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6805

end
