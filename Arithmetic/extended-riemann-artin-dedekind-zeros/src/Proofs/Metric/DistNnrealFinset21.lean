module

public import Proofs.Metric.DistNnrealFinset15

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256
open scoped NNReal

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]

namespace AuxNs6320

variable (S : AuxNs6320 𝔏 X) {aux_sym_7570 : Set (aux_sym_6440 𝔏)} {Y : Finset (aux_sym_6440 𝔏)} {P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem AuxNs99.drop (hΛ : Λ ∈ S.AuxStruct50) (hst : S.AuxNs99 aux_sym_7570 Y P e ε Λ) (hL : aux_sym_688 Y P r)
    (aux_sym_1012 : finsetDef_281 Y r' κ aux_sym_7570) {A : ℝ≥0} {u z w : aux_sym_6440 𝔏} (h_step_1139 : A • u ∈ Y) (hu : auxDef_1821 u)
    (hz : z ∈ aux_sym_7570) (hw : auxDef_1821 w) (h_step_4910 : A • w ∈ aux_sym_7570) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.aux_sym_5421 Λ z (S.R Λ (A • (u ⊞₂ w))) - S.aux_sym_5421 Λ z (S.R Λ (A • w))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) := by
  have hcb : ∀ p q : aux_sym_6440 𝔏, auxDef_1821 p → auxDef_1821 q → auxDef_1821 (p ⊞₂ q) := by
    intro p q hp hq
    have h1 := aux_sym_10020.aux_lem_27896 (aux_sym_6440.const (1 : ℝ) : aux_sym_6440 𝔏) p q
    have h2 := aux_sym_10020.aux_lem_27896 (aux_sym_6440.const (-1 : ℝ) : aux_sym_6440 𝔏) p q
    simp only [aux_sym_6440.aux_eq_lem_2372] at h1 h2
    unfold auxDef_1821 at hp hq ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨h_step_43800, -⟩ := hL
  obtain ⟨h_step_37886, -⟩ := h_step_43800 _ h_step_1139
  obtain ⟨aux_sym_1439, -, hzr, h_step_8591⟩ := aux_sym_1012 z hz
  obtain ⟨h_step_27351, h_step_3040, -, h_step_5158⟩ := aux_sym_1012 _ h_step_4910
  have hr' : 0 ≤ r' := (aux_sym_10020.aux_sym_6881 z).trans hzr
  have hn1 : S.R Λ (A • w) ∈ S.aux_sym_427 aux_sym_7570 Λ 1 := Or.inr ⟨Λ, Set.mem_singleton _, A • w, h_step_4910, rfl⟩
  have hn2 : S.R Λ (A • w) ∈ S.aux_sym_427 aux_sym_7570 Λ 2 := Or.inl hn1
  have h_step_15333 : S.R (S.R Λ (A • w)) z ∈ S.aux_sym_427 aux_sym_7570 Λ 2 :=
    Or.inr ⟨S.R Λ (A • w), hn1, z, hz, rfl⟩
  obtain ⟨a, ha⟩ := h_step_3040
  have hnB : S.R Λ (A • w) ∈ S.AuxStruct50 := S.fld_2907 Λ hΛ _ h_step_27351 a ha
  have h_step_33727 := (abs_le.mp (h_step_5158 _ h_step_1139)).1
  have h_step_26570 : |aux_sym_6129 (A • u) z| ≤ κ := h_step_8591 _ h_step_1139
  have hg1 : S.aux_sym_5421 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) z) ≤ e + κ := by
    have h1 := hst.aux_sym_2026 _ h_step_15333 _ h_step_1139
    have h2 := S.fld_824 Λ hΛ (A • u) (A • w) h_step_37886 h_step_27351
    unfold aux_sym_5421 at h1 ⊢
    linarith
  have hswap := S.aux_le_lem_952 hnB h_step_37886 aux_sym_1439 h_step_26570 hg1 (by linarith)
    (by linarith : aux_sym_2804 z ≤ r' + 1) (by linarith : (1 : ℝ) ≤ r' + 1)
  have h_step_44514 : e + κ + κ = e + 2 * κ := by ring
  rw [h_step_44514] at hswap
  have aux_sym_8976 := S.fld_824 _ hnB z (A • u) aux_sym_1439 h_step_37886
  have h_step_49182 : -κ ≤ aux_sym_6129 z (A • u) := by
    rw [aux_sym_10020.aux_sym_876]
    exact (abs_le.mp h_step_26570).1
  have aux_sym_903 : A • (u ⊞₂ w) = A • u ⊞₂ A • w := aux_sym_10020.aux_sym_7451 A u w
  have h_step_45035 : S.aux_sym_3781 Λ (A • u) (A • w) ≤ e + κ := by
    have h1 := hst.aux_sym_2026 _ hn2 _ h_step_1139
    unfold aux_sym_3781
    linarith
  have aux_sym_5488 := S.dist_le_lem_348 hΛ h_step_37886 h_step_27351 ⟨a, ha⟩
  rw [← aux_sym_903] at aux_sym_5488
  have hd : dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
    calc _ = √(dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(2 * (e + κ)) := Real.sqrt_le_sqrt (by linarith)
  have hm1 : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := by
    apply S.fld_336 Λ hΛ
    rw [aux_sym_903]
    exact hcb _ _ h_step_37886 h_step_27351
  have aux_sym_3668 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.fld_336 _ hnB _ h_step_37886
  have hlip := S.aux_sym_2541 _ hm1 _ aux_sym_3668 z 0 aux_sym_1439 aux_sym_6440.aux_sym_8397
  rw [S.aux_sym_4556 _ hm1, S.aux_sym_4556 _ aux_sym_3668, sub_zero, sub_zero] at hlip
  have aux_sym_7560 : |S.b z (S.R Λ (A • (u ⊞₂ w))) - S.b z (S.R (S.R Λ (A • w)) (A • u))| ≤
      r' * √(2 * (e + κ)) :=
    hlip.trans (mul_le_mul hzr hd dist_nonneg hr')
  have hpos : 0 ≤ 2 * (r' + 1) * √(e + 2 * κ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ r' * √(2 * (e + κ)) := mul_nonneg hr' (Real.sqrt_nonneg _)
  unfold aux_sym_5421 at hswap ⊢
  rw [abs_le] at aux_sym_7560 ⊢
  constructor <;> linarith [aux_sym_7560.1, aux_sym_7560.2]

end AuxNs6320

end aux_sym_10207.AuxNs1824
