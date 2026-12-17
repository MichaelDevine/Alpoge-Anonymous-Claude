import Proofs.Metric.ZmodDistCard
import Proofs.Measure.MeasureZmodPrime53
import Proofs.Measure.MeasureIntegralFilterEq
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureIntegralMatrix9

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

section h_step_43421

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {S : AuxNs2854 d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem le_of_zmod_dist_lem_11 {P : Nat.Primes} (hP : P ∈ S.aux_sym_5528)
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hU : AuxNs2909 fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.auxDef_6224 P y) (S.aux_sym_5969 P E a) ≤ e) : |y.aux_sym_181| ≤ e := by
  have h := aux_sym_6440.dist_le_lem_339 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.auxDef_6224 P y)
    (S.aux_sym_5969 P E a)
  rw [aux_sym_279.aux_eq_lem_3563, (S.fld_76 P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem zmod_dist_le_of_nnreal_lem_9 {Z : σ → auxDef_3536} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : AuxNs4748 S Z a y e p m)
    (h' : AuxNs4748 S Z b y' e' p m') (hy : S.AuxNs4488 y) (hy' : S.AuxNs4488 y')
    (hF : aux_decl_738 S Z p m'') (hlt : m + m' + m'' + S.auxDef_1307 < S.aux_sym_5528.card) :
    ∃ P ∈ S.aux_sym_5528, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun ω α => E α ω) ∧
      dist (A.auxDef_6224 P y) (S.aux_sym_5969 P E a) ≤ e ∧ dist (A.auxDef_6224 P y') (S.aux_sym_5969 P E b) ≤ e' ∧
      dist y y' ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') + S.auxDef_9810 ∧
      aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ aux_sym_6129 y y' + S.auxDef_9810 ^ 2 / 2 := by
  have hM := aux_lem_5786 S _ _ _ _ (aux_lem_5786 S _ _ _ _ (aux_lem_5786 S _ _ _ _ h h') hF)
    (aux_lem_21663 S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := aux_lem_20892 S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end h_step_43421

def nnrealDef_205 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    AuxNs4748 S Z a y e p m → AuxNs4748 S Z b y' e' p m' → S.AuxNs4488 y → S.AuxNs4488 y' →
    AuxNs4748 S Z (a + b) (y ⊞₂ y') (e + e' + S.auxDef_9810) p (m + m' + S.auxDef_1307)

theorem aux_lem_27552 : nnrealDef_205 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := aux_lem_12975 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  change dist (A.auxDef_6224 P (y ⊞₂ y')) (S.aux_sym_5969 P E (a + b)) ≤ _
  rw [(S.fld_76 P hP).add E a b hE.1]
  exact hT P hP h_step_55255 E hE

def distNnrealCardDef : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    AuxNs4748 S Z a y e p m → AuxNs4748 S Z b y' e' p m' → S.AuxNs4488 y → S.AuxNs4488 y' →
        aux_decl_738 S Z p m'' →
    m + m' + m'' + S.auxDef_1307 < S.aux_sym_5528.card →
    |dist y y' - nnrealDef_119 S a b| ≤ e + e' + S.auxDef_9810 ∧
      |aux_sym_6129 y y' - sumDef_16 S (fun x => (a x : ℝ)) fun x =>
               (b x : ℝ)| ≤ e * nnrealDef_119 S b 0 + e' * aux_sym_2804 y + S.auxDef_9810 ^ 2 / 2

theorem aux_lem_8545 : distNnrealCardDef := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := zmod_dist_le_of_nnreal_lem_9 h h' hy hy' hF hlt
  obtain ⟨hdist, -, h_step_8739⟩ := aux_lem_17417 S P E a b hP hU
  have hnb := (aux_lem_17417 S P E b a hP hU).2.1
  have hlip : dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ dist y y' := by
    simpa using (aux_sym_279.aux_lem_20003 P).dist_le_mul y y'
  have h_step_45571 := aux_sym_279.aux_le_lem_2150 P y y'
  constructor
  · have q := dist_dist_dist_le (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.aux_sym_5969 P E a) (S.aux_sym_5969 P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (aux_le_lem_3977 (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.aux_sym_5969 P E b))
    have i₂ := abs_le.1 (aux_le_lem_3977 (S.aux_sym_5969 P E b) (A.auxDef_6224 P y) (S.aux_sym_5969 P E a))
    rw [aux_sym_876 (S.aux_sym_5969 P E b), aux_sym_876 (S.aux_sym_5969 P E b), hnb] at i₂
    rw [aux_sym_279.aux_eq_lem_7953] at i₁
    have m₁ : aux_sym_2804 y * dist (A.auxDef_6224 P y') (S.aux_sym_5969 P E b) ≤ e' * aux_sym_2804 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (aux_sym_6881 _)
    have m₂ : nnrealDef_119 S b 0 * dist (A.auxDef_6224 P y) (S.aux_sym_5969 P E a) ≤ e * nnrealDef_119 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← h_step_8739, abs_le]
    generalize S.auxDef_9810 ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def nnrealCardDef_2 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    AuxNs4748 S Z a y e p m → aux_decl_738 S Z p m'' → m + m'' < S.aux_sym_5528.card →
    |aux_sym_2804 y - nnrealDef_119 S a 0| ≤ e ∧ |aux_sym_2804 y.aux_sym_2728 - nnrealDef_119 S a 0| ≤ e ∧ |y.aux_sym_181| ≤ e

theorem aux_lem_28505 : nnrealCardDef_2 := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := aux_lem_20892 S _ _ (aux_lem_5786 S _ _ _ _ h hF) hlt
  have hd : dist (A.auxDef_6224 P y) (S.aux_sym_5969 P E a) ≤ e := hT E hE
  have hn := (aux_lem_17417 S P E a a hP hE.1).2.1
  have hm : (S.aux_sym_5969 P E a).aux_sym_181 = 0 := (S.fld_76 P hP).mean E a hE.1
  have hyc : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
    rw [show y.aux_sym_2728 = y.aux_sym_366 (-y.aux_sym_181) from rfl, aux_sym_279.aux_eq_lem_16622, ← aux_sym_279.aux_eq_lem_3563 P y]
    rfl
  have h_step_42071 : (S.aux_sym_5969 P E a).aux_sym_2728 = S.aux_sym_5969 P E a := by
    rw [show (S.aux_sym_5969 P E a).aux_sym_2728 = (S.aux_sym_5969 P E a).aux_sym_366 (-(S.aux_sym_5969 P E a).aux_sym_181) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, le_of_zmod_dist_lem_11 hP hE.1 hd⟩
  · rw [← aux_sym_279.aux_eq_lem_7953 P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← aux_sym_279.aux_eq_lem_7953 P y.aux_sym_2728, hyc, ← hn, ← h_step_42071]
    exact (abs_dist_sub_le _ _ 0).trans
      ((aux_sym_6440.dist_le_lem_184 (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def nnrealCardDef_3 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    AuxNs4748 S Z a y e p m → AuxNs4748 S Z b y' e' p m' → S.AuxNs4488 y → S.AuxNs4488 y' →
        aux_decl_738 S Z p m'' →
    m + m' + m'' + S.auxDef_1307 < S.aux_sym_5528.card →
    |aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 - sumDef_16 S (fun x => (a x : ℝ)) fun x =>
             (b x : ℝ)| ≤ e * nnrealDef_119 S b 0 + e' * aux_sym_2804 y + S.auxDef_9810 ^ 2 / 2 + e * e'

theorem aux_lem_15799 : nnrealCardDef_3 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (aux_lem_8545 S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := zmod_dist_le_of_nnreal_lem_9 h h' hy hy' hF hlt
  have h_step_50446 := le_of_zmod_dist_lem_11 hP hU d₁
  have aux_sym_8200 := abs_le.1 <| (abs_mul y.aux_sym_181 y'.aux_sym_181).trans_le <|
    mul_le_mul h_step_50446 (le_of_zmod_dist_lem_11 hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans h_step_50446)
  rw [aux_sym_6440.aux_eq_lem_6867 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.auxDef_9810 ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, aux_sym_8200.1, aux_sym_8200.2]

end aux_sym_4781.AuxNs6801
