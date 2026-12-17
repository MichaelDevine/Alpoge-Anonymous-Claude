module

public import Proofs.Metric.DistNnrealFinset17

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256
open scoped NNReal

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]

namespace AuxNs6320

variable (S : AuxNs6320 𝔏 X) {aux_sym_7570 : Set (aux_sym_6440 𝔏)} {Y : Finset (aux_sym_6440 𝔏)} {P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem aux_lem_6252 {y z : aux_sym_6440 𝔏} (hy : auxDef_1821 y) (hz : auxDef_1821 z) : auxDef_1821 (y ⊞₂ z) := by
  unfold auxDef_1821 at *
  rw [aux_sym_6440.aux_eq_lem_2289, hy, hz, add_zero]

theorem aux_lem_27649 : auxDef_1821 (0 : aux_sym_6440 𝔏) := by
  unfold auxDef_1821
  have h : (0 : aux_sym_6440 𝔏) = (0 : ℝ≥0) • (0 : aux_sym_6440 𝔏) := (aux_sym_10020.nnreal_eq_zero_lem_2 _).symm
  rw [h, aux_sym_6440.aux_sym_1080, NNReal.coe_zero, zero_mul]

theorem dist_eq_lem_45 (y : aux_sym_6440 𝔏) : dist 0 y = aux_sym_2804 y := by
  have h := aux_sym_10020.dist_eq_lem_127 (0 : aux_sym_6440 𝔏) y
  rwa [aux_sym_10020.aux_sym_3680] at h

theorem aux_le_lem_3176 (y z : aux_sym_6440 𝔏) : aux_sym_2804 (y ⊞₂ z) ≤ aux_sym_2804 y + aux_sym_2804 z := by
  calc aux_sym_2804 (y ⊞₂ z) = dist 0 (y ⊞₂ z) := (dist_eq_lem_45 _).symm
    _ ≤ dist 0 y + dist y (y ⊞₂ z) := dist_triangle _ _ _
    _ = aux_sym_2804 y + aux_sym_2804 z := by rw [dist_eq_lem_45, aux_sym_10020.dist_eq_lem_127]

theorem dist_le_lem_43 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : aux_sym_6440 𝔏} (hy : auxDef_1821 y) :
    |S.b y m - S.b y m'| ≤ aux_sym_2804 y * dist m m' := by
  have h := S.aux_sym_2541 m hm m' hm' y 0 hy aux_lem_27649
  rwa [S.aux_sym_4556 m hm, S.aux_sym_4556 m' hm', sub_zero, sub_zero, dist_comm,
    dist_eq_lem_45] at h

theorem aux_mem_lem_1314 {z : aux_sym_6440 𝔏} (hz : z ∈ aux_sym_7570) : S.R Λ z ∈ S.aux_sym_427 aux_sym_7570 Λ 2 :=
  Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)

theorem aux_mem_lem_1599 {w z : aux_sym_6440 𝔏} (hw : w ∈ aux_sym_7570) (hz : z ∈ aux_sym_7570) :
    S.R (S.R Λ w) z ∈ S.aux_sym_427 aux_sym_7570 Λ 2 :=
  Or.inr ⟨S.R Λ w, Or.inr ⟨Λ, Set.mem_singleton Λ, w, hw, rfl⟩, z, hz, rfl⟩

theorem AuxNs99.dist_le_of_nnreal_lem_31 (hΛ : Λ ∈ S.AuxStruct50) (hst : S.AuxNs99 aux_sym_7570 Y P e ε Λ) (hL : aux_sym_688 Y P r)
    (aux_sym_1012 : finsetDef_281 Y r' κ aux_sym_7570) {A : ℝ≥0} {y u w : aux_sym_6440 𝔏} (hp : (y, A • u) ∈ P)
    (h_step_4910 : A • w ∈ aux_sym_7570) :
    dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
  have h_step_7708 : A • u ∈ Y := (hL.2 _ hp).2.1
  have h_step_37886 : auxDef_1821 (A • u) := (hL.1 _ h_step_7708).1
  obtain ⟨h_step_27351, h_step_3040, -, hip⟩ := aux_sym_1012 _ h_step_4910
  have h1 : S.aux_sym_5421 Λ (A • u) (S.R Λ (A • w)) ≤ e := hst.aux_sym_2026 _ (S.aux_mem_lem_1314 h_step_4910) _ h_step_7708
  have h2 := hip _ h_step_7708
  have h3 := neg_abs_le (aux_sym_6129 (A • u) (A • w))
  have hd : S.aux_sym_3781 Λ (A • u) (A • w) ≤ e + κ := by
    unfold aux_sym_3781
    linarith
  have h4 := S.dist_le_lem_348 hΛ h_step_37886 h_step_27351 h_step_3040
  rw [aux_sym_10020.aux_sym_7451]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem AuxNs99.aux_decl_213 (hΛ : Λ ∈ S.AuxStruct50) (hst : S.AuxNs99 aux_sym_7570 Y P e ε Λ) (hL : aux_sym_688 Y P r)
    (aux_sym_1012 : finsetDef_281 Y r' κ aux_sym_7570) {y z : aux_sym_6440 𝔏} (hy : y ∈ Y) (hz : auxDef_1821 z) (hzb : auxDef_9217 z)
    {t : ℝ≥0} (ht : 0 < t) (h_step_16013 : t • z ∈ aux_sym_7570) {m : X} (hm : m ∈ S.Z) :
    S.aux_sym_5421 Λ y m + S.aux_sym_5421 Λ z m - dist Λ m ^ 2 / (2 * t) - (e + κ) ≤ S.aux_sym_5421 Λ (y ⊞₂ z) m := by
  have hyc : auxDef_1821 y := (hL.1 y hy).1
  obtain ⟨-, -, -, hip⟩ := aux_sym_1012 _ h_step_16013
  have h := S.dist_le_of_nnreal_lem_7 hΛ hyc hz hzb hm ht
  have hg : S.aux_sym_5421 Λ y (S.R Λ (t • z)) ≤ e := hst.aux_sym_2026 _ (S.aux_mem_lem_1314 h_step_16013) y hy
  have hi := neg_abs_le (aux_sym_6129 y (t • z))
  have aux_sym_3241 := hip y hy
  have h_step_45035 : S.aux_sym_3781 Λ y (t • z) ≤ e + κ := by
    unfold aux_sym_3781
    linarith
  linarith

theorem AuxNs99.aux_sym_4038 (hΛ : Λ ∈ S.AuxStruct50) (hst : S.AuxNs99 aux_sym_7570 Y P e ε Λ) (hL : aux_sym_688 Y P r)
    (aux_sym_1012 : finsetDef_281 Y r' κ aux_sym_7570) {A : ℝ≥0} {y u w : aux_sym_6440 𝔏} (hp : (y, A • u) ∈ P) (hu : auxDef_1821 u)
    (hw : auxDef_1821 w) (h_step_4910 : A • w ∈ aux_sym_7570) (hκ : 0 ≤ κ) :
    |S.aux_sym_5421 Λ y (S.R Λ (A • (u ⊞₂ w))) - S.aux_sym_5421 Λ y (S.R Λ (A • u))| ≤
      r * √(2 * (e + κ)) + ε := by
  have h_step_17675 : y ∈ Y := (hL.2 _ hp).1
  have h_step_7708 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨hyc, hyr⟩ := hL.1 _ h_step_17675
  have h_step_37886 : auxDef_1821 (A • u) := (hL.1 _ h_step_7708).1
  obtain ⟨h_step_27351, ⟨a, ha⟩, -, -⟩ := aux_sym_1012 _ h_step_4910
  have hμ : S.R Λ (A • w) ∈ S.AuxStruct50 := S.fld_2907 Λ hΛ _ h_step_27351 a ha
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.fld_336 Λ hΛ _ (of_nnreal_lem_359 (aux_lem_6252 hu hw) A)
  have h_step_3850 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.fld_336 _ hμ _ h_step_37886
  have hd := hst.dist_le_of_nnreal_lem_31 S hΛ hL aux_sym_1012 hp h_step_4910
  have hlip := S.dist_le_lem_43 hn h_step_3850 hyc
  have hr : 0 ≤ r := (aux_sym_10020.aux_sym_6881 _).trans hyr
  have hm : aux_sym_2804 y * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      r * √(2 * (e + κ)) := mul_le_mul hyr hd dist_nonneg hr
  have hS2 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.fld_1146 _ (S.aux_mem_lem_1314 h_step_4910) _ hp
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp hS2
  unfold aux_sym_5421
  rw [abs_le]
  constructor <;> linarith

theorem AuxNs99.aux_sym_60 (hΛ : Λ ∈ S.AuxStruct50) (hst : S.AuxNs99 aux_sym_7570 Y P e ε Λ) (hL : aux_sym_688 Y P r)
    (aux_sym_1012 : finsetDef_281 Y r' κ aux_sym_7570) {A : ℝ≥0} {ρ : ℝ} {y u z w : aux_sym_6440 𝔏} (hp : (y, A • u) ∈ P)
    (hu : auxDef_1821 u) (hz : auxDef_1821 z) (hzb : auxDef_9217 z) (hzρ : aux_sym_2804 z ≤ ρ) (hw : auxDef_1821 w)
    (h_step_23058 : aux_sym_2804 w ≤ ρ) (h_step_4910 : A • w ∈ aux_sym_7570) {t : ℝ≥0} (ht : 0 < t) (h_step_16013 : t • z ∈ aux_sym_7570)
    (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    S.aux_sym_5421 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.aux_sym_5421 Λ y (S.R Λ (A • u)) + S.aux_sym_5421 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        ((A * ρ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
          (r + 2 * ρ) * √(2 * (e + κ))) := by
  have h_step_17675 : y ∈ Y := (hL.2 _ hp).1
  have h_step_7708 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨a', ha'⟩ : auxDef_9217 (A • u) := (hL.2 _ hp).2.2
  obtain ⟨hyc, hyr⟩ := hL.1 _ h_step_17675
  obtain ⟨h_step_37886, h_step_27201⟩ := hL.1 _ h_step_7708
  obtain ⟨h_step_27351, ⟨a, ha⟩, -, h_step_3921⟩ := aux_sym_1012 _ h_step_4910
  obtain ⟨h_step_5686, ⟨c, hc⟩, h_step_42843, h_step_37355⟩ := aux_sym_1012 _ h_step_16013
  have hμ : S.R Λ (A • w) ∈ S.AuxStruct50 := S.fld_2907 Λ hΛ _ h_step_27351 a ha
  have h_step_46660 : S.R (S.R Λ (A • w)) (A • u) ∈ S.AuxStruct50 := S.fld_2907 _ hμ _ h_step_37886 a' ha'
  have hμ₂ : S.R (S.R Λ (A • w)) (t • z) ∈ S.AuxStruct50 := S.fld_2907 _ hμ _ h_step_5686 c hc
  have h_step_48838 : Λ ∈ S.Z := S.fld_853 hΛ
  have h_step_610 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.fld_853 h_step_46660
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.fld_336 Λ hΛ _ (of_nnreal_lem_359 (aux_lem_6252 hu hw) A)
  have hq₁ : S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u) ∈ S.Z := S.fld_336 _ hμ₂ _ h_step_37886
  have hq₂ : S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z) ∈ S.Z := S.fld_336 _ h_step_46660 _ h_step_5686
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hst.fld_1146 _ (S.aux_mem_lem_1314 h_step_4910) _ hp)
  have hr : 0 ≤ r := (aux_sym_10020.aux_sym_6881 _).trans hyr
  have hr' : 0 ≤ r' := (aux_sym_10020.aux_sym_6881 _).trans h_step_42843
  have hρ : 0 ≤ ρ := (aux_sym_10020.aux_sym_6881 _).trans hzρ
  have h1 := S.dist_le_of_nnreal_lem_7 h_step_46660 hyc hz hzb h_step_48838 ht
  have h2 : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ≤ A * ρ + r := by
    calc dist (S.R (S.R Λ (A • w)) (A • u)) Λ
        ≤ dist (S.R (S.R Λ (A • w)) (A • u)) (S.R Λ (A • w)) + dist (S.R Λ (A • w)) Λ :=
          dist_triangle _ _ _
      _ = aux_sym_2804 (A • u) + A * aux_sym_2804 w := by
          rw [S.dist_fld_6 _ hμ _ h_step_37886, S.dist_fld_6 Λ hΛ _ h_step_27351, aux_sym_10020.aux_eq_lem_14871 A w]
      _ ≤ r + A * ρ := add_le_add h_step_27201 (mul_le_mul_of_nonneg_left h_step_23058 A.2)
      _ = A * ρ + r := add_comm _ _
  have h2' : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ^ 2 / (2 * t) ≤ (A * ρ + r) ^ 2 / (2 * t) := by
    gcongr
  have h_step_16997 : S.aux_sym_5421 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e + κ := by
    have g1 : S.aux_sym_5421 Λ (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e :=
      hst.aux_sym_2026 _ (S.aux_mem_lem_1599 h_step_4910 h_step_16013) _ h_step_7708
    have g2 := S.fld_824 Λ hΛ (A • u) (A • w) h_step_37886 h_step_27351
    have aux_sym_8244 := h_step_3921 _ h_step_7708
    have aux_sym_10718 := neg_abs_le (aux_sym_6129 (A • u) (A • w))
    unfold aux_sym_5421 at g1 ⊢
    linarith
  have h_step_12413 := S.dist_le_lem_56 hμ h_step_37886 h_step_5686 ⟨a', ha'⟩ ⟨c, hc⟩ (κ := κ) (e := e + κ)
    (ρ := r' + 1) (h_step_37355 _ h_step_7708) h_step_16997 (by linarith) (by linarith) (by linarith)
  rw [show e + κ + κ = e + 2 * κ by ring] at h_step_12413
  have h_step_45035 : S.aux_sym_3781 (S.R (S.R Λ (A • w)) (A • u)) y (t • z) ≤
      2 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ := by
    have l1 := abs_le.mp (S.dist_le_lem_43 hq₂ hq₁ hyc)
    have aux_sym_1247 : aux_sym_2804 y * dist (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
        (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) ≤
        5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by
      rw [dist_comm]
      calc aux_sym_2804 y * dist (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u))
            (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
          ≤ r * (5 * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ)) := mul_le_mul hyr h_step_12413 dist_nonneg hr
        _ = 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by ring
    have aux_sym_2187 : |S.b y (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.fld_1146 _ (S.aux_mem_lem_1599 h_step_4910 h_step_16013) _ hp
    have aux_sym_3490 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.fld_1146 _ (S.aux_mem_lem_1314 h_step_4910) _ hp
    have aux_sym_10256 := neg_abs_le (aux_sym_6129 y (t • z))
    have aux_sym_6523 := h_step_37355 _ h_step_17675
    have h_step_8740 := abs_le.mp aux_sym_2187
    have h_step_34419 := abs_le.mp aux_sym_3490
    unfold aux_sym_3781 aux_sym_5421
    linarith
  have hd := hst.dist_le_of_nnreal_lem_31 S hΛ hL aux_sym_1012 hp h_step_4910
  have m1 := abs_le.mp (S.dist_le_lem_43 hn h_step_610 (aux_lem_6252 hyc hz))
  have aux_sym_1112 := abs_le.mp (S.dist_le_lem_43 hn h_step_610 hz)
  have aux_sym_9946 : aux_sym_2804 (y ⊞₂ z) * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      (r + ρ) * √(2 * (e + κ)) :=
    mul_le_mul ((aux_le_lem_3176 y z).trans (add_le_add hyr hzρ)) hd dist_nonneg (by linarith)
  have aux_sym_3185 : aux_sym_2804 z * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      ρ * √(2 * (e + κ)) := mul_le_mul hzρ hd dist_nonneg hρ
  have aux_sym_8362 : (r + ρ) * √(2 * (e + κ)) + ρ * √(2 * (e + κ)) = (r + 2 * ρ) * √(2 * (e + κ)) := by
    ring
  have aux_sym_3490 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.fld_1146 _ (S.aux_mem_lem_1314 h_step_4910) _ hp
  have h_step_34419 := abs_le.mp aux_sym_3490
  unfold aux_sym_5421 at h1 ⊢
  linarith

end AuxNs6320

end aux_sym_10207.AuxNs1824
