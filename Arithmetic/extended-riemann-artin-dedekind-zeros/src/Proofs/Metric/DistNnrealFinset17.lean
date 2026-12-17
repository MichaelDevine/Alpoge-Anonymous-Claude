module

public import Proofs.General.AuxModule149
public import Proofs.Metric.DistSubset
public import Proofs.General.AuxLeLemmas185

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256
open scoped NNReal

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]

def aux_sym_688 (Y : Finset (aux_sym_6440 𝔏)) (P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏)) (r : ℝ) : Prop :=
  (∀ y ∈ Y, auxDef_1821 y ∧ aux_sym_2804 y ≤ r) ∧ ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ auxDef_9217 p.2

def finsetDef_281 (Y : Finset (aux_sym_6440 𝔏)) (r' κ : ℝ) (aux_sym_7570 : Set (aux_sym_6440 𝔏)) : Prop :=
  ∀ z ∈ aux_sym_7570, auxDef_1821 z ∧ auxDef_9217 z ∧ aux_sym_2804 z ≤ r' ∧ ∀ y ∈ Y, |aux_sym_6129 y z| ≤ κ

namespace AuxNs6320

structure AuxNs99 (S : AuxNs6320 𝔏 X) (aux_sym_7570 : Set (aux_sym_6440 𝔏)) (Y : Finset (aux_sym_6440 𝔏))
    (P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏)) (e ε : ℝ) (Λ : X) : Prop where
  aux_sym_2026 : ∀ μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2, ∀ y ∈ Y, S.aux_sym_5421 Λ y μ ≤ e
  fld_1146 : ∀ μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2, ∀ p ∈ P, |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε

namespace Choice

open aux_sym_10207.AuxNs1824.AuxNs6320.DistNs3

variable (S : AuxNs6320 𝔏 X)

variable {Y : Finset (aux_sym_6440 𝔏)} {P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏)} {aux_sym_7570 : Set (aux_sym_6440 𝔏)} {r r' κ : ℝ}

theorem aux_le_lem_2445 (hA : finsetDef_281 Y r' κ aux_sym_7570) {n : X} (hn : n ∈ S.AuxStruct50) {y : aux_sym_6440 𝔏} (hy : y ∈ Y)
    (hyc : auxDef_1821 y) {z : aux_sym_6440 𝔏} (hz : z ∈ aux_sym_7570) : -κ ≤ S.aux_sym_5421 n y (S.R n z) := by
  obtain ⟨aux_sym_1439, -, -, h_step_54131⟩ := hA z hz
  have h1 := S.fld_824 n hn y z hyc aux_sym_1439
  have h2 := (abs_le.mp (h_step_54131 y hy)).1
  simp only [aux_sym_5421]
  linarith

theorem aux_le_lem_8052 (hL : aux_sym_688 Y P r) (hA : finsetDef_281 Y r' κ aux_sym_7570) (hκ : 0 ≤ κ) {Λ : X}
    (hΛ : Λ ∈ S.AuxStruct50) {μ : X} (hμ : μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2) {y : aux_sym_6440 𝔏} (hy : y ∈ Y) :
    -(2 * κ) ≤ S.aux_sym_5421 Λ y μ := by
  have hyc := (hL.1 y hy).1
  rcases aux_sym_10336 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · simp only [aux_sym_5421, sub_self]
    linarith
  · linarith [aux_le_lem_2445 S hA hΛ hy hyc hz]
  · obtain ⟨aux_sym_1439, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.AuxStruct50 := S.fld_2907 Λ hΛ z aux_sym_1439 a ha
    have h1 := aux_le_lem_2445 S hA hΛ hy hyc hz
    have h2 := aux_le_lem_2445 S hA hn1 hy hyc hw
    simp only [aux_sym_5421] at h1 h2 ⊢
    linarith

theorem dist_le_lem_154 (hA : finsetDef_281 Y r' κ aux_sym_7570) (hr' : 0 ≤ r') {Λ : X} (hΛ : Λ ∈ S.AuxStruct50)
    {μ : X} (hμ : μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2) : dist μ Λ ≤ 2 * r' := by
  rcases aux_sym_10336 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · rw [dist_self]
    linarith
  · obtain ⟨aux_sym_1439, -, hzr, -⟩ := hA z hz
    rw [S.dist_fld_6 Λ hΛ z aux_sym_1439]
    linarith
  · obtain ⟨aux_sym_1439, ⟨a, ha⟩, hzr, -⟩ := hA z hz
    obtain ⟨hwc, -, hwr, -⟩ := hA w hw
    have hn1 : S.R Λ z ∈ S.AuxStruct50 := S.fld_2907 Λ hΛ z aux_sym_1439 a ha
    have h := dist_triangle (S.R (S.R Λ z) w) (S.R Λ z) Λ
    rw [S.dist_fld_6 _ hn1 w hwc, S.dist_fld_6 Λ hΛ z aux_sym_1439] at h
    linarith

theorem aux_le_lem_7184 (hL : aux_sym_688 Y P r) (hA : finsetDef_281 Y r' κ aux_sym_7570) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {Λ : X} (hΛ : Λ ∈ S.AuxStruct50) {μ : X} (hμ : μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2) {p : aux_sym_6440 𝔏 × aux_sym_6440 𝔏} (hp : p ∈ P) :
    |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ r * (2 * r') := by
  have h_step_12497 : ∀ z ∈ aux_sym_7570, auxDef_1821 z ∧ auxDef_9217 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have hμB := S.aux_subset_lem_29 h_step_12497 hΛ 2 hμ
  obtain ⟨hy, hu, -⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  have hl := dist_le_lem_43 S (S.fld_336 μ hμB _ huc) (S.fld_336 Λ hΛ _ huc) hyc
  have hd := (S.dist_fld_10 μ hμB Λ hΛ _ huc).trans (dist_le_lem_154 S hA hr' hΛ hμ)
  exact hl.trans (mul_le_mul hyr hd dist_nonneg hr)

theorem aux_le_lem_3948 (hL : aux_sym_688 Y P r) (hA : finsetDef_281 Y r' κ aux_sym_7570) (hr' : 1 ≤ r') {n : X}
    (hn : n ∈ S.AuxStruct50) {p : aux_sym_6440 𝔏 × aux_sym_6440 𝔏} (hp : p ∈ P) {z : aux_sym_6440 𝔏} (hz : z ∈ aux_sym_7570) {e' : ℝ}
    (aux_sym_7719 : S.aux_sym_5421 n p.2 (S.R n z) ≤ e') (h_step_34591 : e' + κ ≤ 1) :
    S.b p.1 (S.R n p.2) - (κ + r * (5 * √r' * (e' + κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R n z) p.2) := by
  obtain ⟨hy, hu, aux_sym_1520⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  obtain ⟨aux_sym_1439, hzb, hzr, h_step_54131⟩ := hA z hz
  have hnz : S.R n z ∈ S.AuxStruct50 := by
    obtain ⟨a, ha⟩ := hzb
    exact S.fld_2907 n hn z aux_sym_1439 a ha
  have h_step_13830 : S.R n p.2 ∈ S.AuxStruct50 := by
    obtain ⟨a, ha⟩ := aux_sym_1520
    exact S.fld_2907 n hn _ huc a ha
  have hd := S.dist_le_lem_56 hn huc aux_sym_1439 aux_sym_1520 hzb (h_step_54131 _ hu) aux_sym_7719 h_step_34591 hzr hr'
  have hl := dist_le_lem_43 S (S.fld_336 _ hnz _ huc) (S.fld_336 _ h_step_13830 _ aux_sym_1439) hyc
  have h_step_25814 := S.fld_824 _ h_step_13830 p.1 z hyc aux_sym_1439
  have hip := (abs_le.mp (h_step_54131 _ hy)).1
  have hr0 : 0 ≤ r := (dist_nonneg : (0 : ℝ) ≤ dist p.1 0).trans hyr
  have hm := mul_le_mul hyr hd dist_nonneg hr0
  have hl' := (abs_le.mp hl).1
  linarith

theorem aux_le_lem_133 (hL : aux_sym_688 Y P r) (hA : finsetDef_281 Y r' κ aux_sym_7570) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) {e : ℝ} (he : 0 ≤ e) (h_step_22917 : e + 2 * κ ≤ 1) {Λ : X} (hΛ : Λ ∈ S.AuxStruct50)
    (hS1 : ∀ μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2, ∀ y ∈ Y, S.aux_sym_5421 Λ y μ ≤ e) {μ : X} (hμ : μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2)
    {p : aux_sym_6440 𝔏 × aux_sym_6440 𝔏} (hp : p ∈ P) :
    S.b p.1 (S.R Λ p.2) - 2 * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R μ p.2) := by
  have hu : p.2 ∈ Y := (hL.2 p hp).2.1
  have huc := (hL.1 _ hu).1
  have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hw0))
  have hmono : r * (5 * √r' * (e + κ) ^ (1 / 4 : ℝ)) ≤ r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hr
  have aux_sym_3753 : ∀ z ∈ aux_sym_7570, S.b p.1 (S.R Λ p.2) - (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R Λ z) p.2) := by
    intro z hz
    have hmem : S.R Λ z ∈ S.aux_sym_427 aux_sym_7570 Λ 2 := Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)
    have h := aux_le_lem_3948 S hL hA hr' hΛ hp hz (hS1 _ hmem _ hu) (by linarith)
    linarith
  rcases aux_sym_10336 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · linarith
  · linarith [aux_sym_3753 z hz]
  · obtain ⟨aux_sym_1439, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.AuxStruct50 := S.fld_2907 Λ hΛ z aux_sym_1439 a ha
    have h1 := hS1 _ hμ _ hu
    have h2 := aux_le_lem_2445 S hA hΛ hu huc hz
    have hg : S.aux_sym_5421 (S.R Λ z) p.2 (S.R (S.R Λ z) w) ≤ e + κ := by
      simp only [aux_sym_5421] at h1 h2 ⊢
      linarith
    have h3 := aux_le_lem_3948 S hL hA hr' hn1 hp hw hg (by linarith)
    rw [show e + κ + κ = e + 2 * κ by ring] at h3
    linarith [aux_sym_3753 z hz]

def aux_sym_1459 (Y : Finset (aux_sym_6440 𝔏)) (P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏)) (a : ℝ) (n : X) : ℝ :=
  a * ∑ y ∈ Y, S.b y n + ∑ p ∈ P, S.b p.1 (S.R n p.2)

theorem le_of_card_lem_9 (hL : aux_sym_688 Y P r) {N H a : ℝ} (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hr : 0 ≤ r) {n : X} (hn : n ∈ S.AuxStruct50) (hb : ∀ y ∈ Y, S.b y n ≤ H) :
    aux_sym_1459 S Y P a n ≤ a * (N * H) + N * (H + r * r) := by
  have h1 : ∑ y ∈ Y, S.b y n ≤ N * H := by
    calc ∑ y ∈ Y, S.b y n ≤ ∑ _y ∈ Y, H := Finset.sum_le_sum hb
      _ = Y.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * H := mul_le_mul_of_nonneg_right hY hH
  have h2 : ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ N * (H + r * r) := by
    calc ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ ∑ _p ∈ P, (H + r * r) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hy, hu, -⟩ := hL.2 p hp
          obtain ⟨hyc, hyr⟩ := hL.1 _ hy
          obtain ⟨huc, aux_sym_9599⟩ := hL.1 _ hu
          have hl := dist_le_lem_43 S (S.fld_336 n hn _ huc) (S.fld_853 hn) hyc
          rw [S.dist_fld_6 n hn _ huc] at hl
          have hm := mul_le_mul hyr aux_sym_9599 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
          have aux_sym_9715 := hb _ hy
          have hl' := (abs_le.mp hl).2
          linarith
      _ = P.card * (H + r * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (H + r * r) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  simp only [aux_sym_1459]
  linarith

theorem le_of_card_lem_24 (hL : aux_sym_688 Y P r) {N a : ℝ} (hP : (P.card : ℝ) ≤ N) (hr : 0 ≤ r) {o : X}
    (ho : o ∈ S.AuxStruct50) (aux_sym_989 : ∀ y ∈ Y, S.b y o = 0) : -(N * (r * r)) ≤ aux_sym_1459 S Y P a o := by
  have h1 : ∑ y ∈ Y, S.b y o = 0 := Finset.sum_eq_zero aux_sym_989
  have h2 : ∑ _p ∈ P, (-(r * r)) ≤ ∑ p ∈ P, S.b p.1 (S.R o p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hy, hu, -⟩ := hL.2 p hp
    obtain ⟨hyc, hyr⟩ := hL.1 _ hy
    obtain ⟨huc, aux_sym_9599⟩ := hL.1 _ hu
    have hl := dist_le_lem_43 S (S.fld_336 o ho _ huc) (S.fld_853 ho) hyc
    rw [S.dist_fld_6 o ho _ huc, aux_sym_989 _ hy] at hl
    have hm := mul_le_mul hyr aux_sym_9599 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
    have hl' := (abs_le.mp hl).1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hP (mul_self_nonneg r)
  simp only [aux_sym_1459]
  rw [h1, mul_zero, zero_add]
  linarith

theorem le_of_card_lem_4 (hL : aux_sym_688 Y P r) (hA : finsetDef_281 Y r' κ aux_sym_7570) {N a e ε : ℝ}
    (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N) (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (ha : 0 ≤ a) (h_step_22917 : e + 2 * κ ≤ 1)
    (h1 : 2 * N * r * r' + ε / 2 + 2 * κ * N * a ≤ a * e)
    (h2 : 2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * a ≤ ε / 2)
    {Λ : X} (hΛ : Λ ∈ S.AuxStruct50) (hns : ¬ S.AuxNs99 aux_sym_7570 Y P e ε Λ) :
    ∃ μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2, aux_sym_1459 S Y P a Λ + ε / 2 ≤ aux_sym_1459 S Y P a μ := by
  have hdiff : ∀ μ, aux_sym_1459 S Y P a μ - aux_sym_1459 S Y P a Λ =
      a * ∑ y ∈ Y, S.aux_sym_5421 Λ y μ + ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) := by
    intro μ
    simp only [aux_sym_1459, aux_sym_5421, Finset.sum_sub_distrib]
    ring
  have h_step_12062 := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ 2 * κ)
  have h_step_44580 : 0 ≤ 2 * κ * N * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  by_cases hS1 : ∀ μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2, ∀ y ∈ Y, S.aux_sym_5421 Λ y μ ≤ e
  · have hS2 : ¬ ∀ μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2, ∀ p ∈ P,
        |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε := fun h => hns ⟨hS1, h⟩
    push_neg at hS2
    obtain ⟨μ, hμ, p0, hp0, hlt⟩ := hS2
    have aux_sym_8976 := fun p (hp : p ∈ P) => aux_le_lem_133 S hL hA hr hr' hκ he h_step_22917 hΛ hS1 hμ hp
    set c := κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) with hc
    have hc0 : 0 ≤ c := by
      have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) hw0))
    have h_step_7475 : 2 * c ≤ 2 * N * c := by nlinarith
    have h_step_34892 : ε < S.b p0.1 (S.R μ p0.2) - S.b p0.1 (S.R Λ p0.2) := by
      rcases lt_abs.mp hlt with h | h
      · exact h
      · have := aux_sym_8976 p0 hp0
        linarith
    have hs := Finset.single_le_sum
      (f := fun p => S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2) + 2 * c)
      (fun p hp => by have := aux_sym_8976 p hp; linarith) hp0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hPc := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * c)
    have h_step_5591 : ∑ _y ∈ Y, (-(2 * κ)) ≤ ∑ y ∈ Y, S.aux_sym_5421 Λ y μ :=
      Finset.sum_le_sum fun y hy => aux_le_lem_8052 S hL hA hκ hΛ hμ hy
    rw [Finset.sum_const, nsmul_eq_mul] at h_step_5591
    have h_step_30175 := mul_le_mul_of_nonneg_left h_step_5591 ha
    have h_step_39699 := mul_le_mul_of_nonneg_left h_step_12062 ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith
  · push_neg at hS1
    obtain ⟨μ, hμ, aux_sym_3129, hy0, hlt⟩ := hS1
    have hs := Finset.single_le_sum (f := fun y => S.aux_sym_5421 Λ y μ + 2 * κ)
      (fun y hy => by have := aux_le_lem_8052 S hL hA hκ hΛ hμ hy; linarith) hy0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsP : ∑ _p ∈ P, (-(r * (2 * r'))) ≤
        ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (aux_le_lem_7184 S hL hA hr (by linarith) hΛ hμ hp)).1
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsP
    have h_step_50477 := mul_le_mul_of_nonneg_right hP (mul_nonneg hr (by linarith) : (0 : ℝ) ≤ r * (2 * r'))
    have hgs : e - 2 * κ * N ≤ ∑ y ∈ Y, S.aux_sym_5421 Λ y μ := by linarith
    have h_step_30175 := mul_le_mul_of_nonneg_left hgs ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith

end Choice

theorem mem_of_finset_card_lem_2 (S : AuxNs6320 𝔏 X) (o : X) (Y : Finset (aux_sym_6440 𝔏)) (P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏))
    (aux_sym_7570 : Set (aux_sym_6440 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ)
    (ho : o ∈ S.AuxStruct50) (hL : aux_sym_688 Y P r) (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hA : finsetDef_281 Y r' κ aux_sym_7570) (hH : ∀ n ∈ S.aux_sym_427 aux_sym_7570 o (2 * K), ∀ y ∈ Y, S.b y n ≤ H)
    (aux_sym_989 : ∀ y ∈ Y, S.b y o = 0) (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r') (h_step_8519 : 0 ≤ H)
    (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) (he : 0 < e) (h_step_41769 : e ≤ (ε / (40 * N * r * r')) ^ 4) (hκ : 0 ≤ κ)
    (hK1 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    ∃ Λ ∈ S.aux_sym_427 aux_sym_7570 o (2 * K), S.AuxNs99 aux_sym_7570 Y P e ε Λ := by
  obtain ⟨h_step_22917, h1, h2, h_step_34892⟩ := AuxNs2463.aux_le_lem_2874 hN hr hr' h_step_8519 hε aux_sym_3785 he h_step_41769 hκ hK1 hK2
  have h_step_12497 : ∀ z ∈ aux_sym_7570, auxDef_1821 z ∧ auxDef_9217 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have ha0 : 0 ≤ 8 * N * r * r' / e :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) he.le
  have hr0 : 0 ≤ r := by linarith
  have aux_sym_10209 : ∀ k ≤ K, (∃ Λ ∈ S.aux_sym_427 aux_sym_7570 o (2 * K), S.AuxNs99 aux_sym_7570 Y P e ε Λ) ∨
      ∃ Λ ∈ S.aux_sym_427 aux_sym_7570 o (2 * k), Choice.aux_sym_1459 S Y P (8 * N * r * r' / e) o + k * (ε / 2) ≤
        Choice.aux_sym_1459 S Y P (8 * N * r * r' / e) Λ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr ⟨o, Set.mem_singleton o, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨Λ, hΛ, hΨ⟩
      · exact Or.inl h
      · by_cases hst : S.AuxNs99 aux_sym_7570 Y P e ε Λ
        · exact Or.inl ⟨Λ, DistNs3.aux_lem_29300 S aux_sym_7570 o (by omega) hΛ, hst⟩
        · obtain ⟨μ, hμ, h_step_19467⟩ := Choice.le_of_card_lem_4 S hL hA hY hP hN hr0 hr' hκ he.le
            ha0 h_step_22917 h1 h2 (S.aux_subset_lem_29 h_step_12497 ho _ hΛ) hst
          refine Or.inr ⟨μ, ?_, ?_⟩
          · have h := DistNs3.aux_subset_lem_122 S aux_sym_7570 hΛ 2 hμ
            rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
          · push_cast
            linarith
  rcases aux_sym_10209 K le_rfl with h | ⟨Λ, hΛ, hΨ⟩
  · exact h
  · exfalso
    have aux_sym_10764 := Choice.le_of_card_lem_9 S hL hY hP h_step_8519 ha0 hr0 (S.aux_subset_lem_29 h_step_12497 ho _ hΛ) (hH Λ hΛ)
    have aux_sym_8976 := Choice.le_of_card_lem_24 S hL (a := 8 * N * r * r' / e) hP hr0 ho aux_sym_989
    linarith

theorem aux_lem_33086 : ∃ C : ℝ, 0 < C ∧
    ∀ (S : AuxNs6320 𝔏 X) (o : X) (Y : Finset (aux_sym_6440 𝔏)) (P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏))
      (aux_sym_7570 : Set (aux_sym_6440 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ),
      o ∈ S.AuxStruct50 →
      aux_sym_688 Y P r → (Y.card : ℝ) ≤ N → (P.card : ℝ) ≤ N → finsetDef_281 Y r' κ aux_sym_7570 →
      (∀ n ∈ S.aux_sym_427 aux_sym_7570 o (2 * K), ∀ y ∈ Y, S.b y n ≤ H) →
      (∀ y ∈ Y, S.b y o = 0) →
      1 ≤ N → 1 ≤ r → 1 ≤ r' → 0 ≤ H → 0 < ε → ε ≤ 1 → 0 < e →
      e ≤ (ε / (40 * N * r * r')) ^ 4 → 0 ≤ κ →
      C * (N * (H + 1) * r * r' / e) ^ C * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 →
      C * (N * (H + 1) * r * r' / e) ^ C ≤ K →
      ∃ Λ ∈ S.aux_sym_427 aux_sym_7570 o (2 * K), S.AuxNs99 aux_sym_7570 Y P e ε Λ :=
  ⟨152, by norm_num, fun S o Y P aux_sym_7570 N r r' H ε e κ K ho hL hY hP hA hH aux_sym_989 hN hr hr' h_step_8519 hε aux_sym_3785 he
    h_step_41769 hκ hK1 hK2 => mem_of_finset_card_lem_2 S o Y P aux_sym_7570 N r r' H ε e κ K ho hL hY hP hA hH aux_sym_989 hN hr hr' h_step_8519
    hε aux_sym_3785 he h_step_41769 hκ hK1 hK2⟩


end AuxNs6320

end aux_sym_10207.AuxNs1824

