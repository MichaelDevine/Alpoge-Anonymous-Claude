module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureZmodDistLe52
public import Proofs.Measure.MeasureNnrealFinsetLe
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureMatrixRingHom4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem nnreal_le_lem_76 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : aux_sym_1797 → Box N, AuxNs2909 Z →
        |aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ^ 2 - nnrealSumDef_5 sc.n st| ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨aux_sym_3044, hb⟩ := dist_nnreal_lem_3 hS (c₁ + 2)
  refine ⟨max aux_sym_3044 (c₁ + 4), ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z aux_sym_5944
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.aux_sym_1729
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have aux_sym_9449 : 0 < t := by positivity
  have hee : sc.e * sc.T ^ 4 ≤ t := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ (c₁ + 4) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ (c₁ + 4))⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 = t := by rw [ht, pow_add]; field_simp
    calc sc.e * sc.T ^ 4 ≤ (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = t := h5
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_55692 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', h_step_10233⟩ := aux_lem_9289 (Box Q) aux_sym_5944.1
  have hP : AuxNs2909 (aux_sym_352 B' Z) := aux_sym_3104.2 ⟨hB', aux_sym_5944, h_step_10233⟩
  have hd := hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP
  set h := (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) with hh
  set cc := (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z with hcc
  set F := aux_sym_9505 w.A.toAuxStruct53 B' with hF
  have hV : AuxNs2909 (fun o => zmodDef_292 (B' o) (Z o)) :=
    AuxNs207.aux_lem_24513 aux_lem_29417 (aux_sym_352 B' Z) hP
  have h_step_24901 := MeasureNnrealNs2.card_le_of_nnreal_lem_17 e J u _ hV
  have hcF : aux_sym_6129 cc F = 0 := (aux_eq_zero_lem_205 h_step_10233.symm ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).fix Z aux_sym_5944)).2
  have aux_sym_514 : aux_sym_2804 (cc ⊞₂ F) ^ 2 = aux_sym_2804 cc ^ 2 + aux_sym_2804 F ^ 2 := by rw [aux_eq_lem_15214, hcF]; ring
  have h_step_269 : aux_sym_2804 (h ⊞₂ F) ^ 2 = aux_sym_2804 h ^ 2 + aux_sym_2804 F ^ 2 + 2 * aux_sym_6129 h F := aux_eq_lem_15214 h F
  have h_step_54448 : aux_sym_6129 F (cc ⊞₂ F) = aux_sym_2804 F ^ 2 := by
    have h1 := dist_lem F (cc ⊞₂ F)
    have h2 : dist F (cc ⊞₂ F) = aux_sym_2804 cc := by rw [aux_sym_7494]; exact dist_eq_lem_127 F cc
    rw [h2, aux_sym_514] at h1; linarith
  have h_step_30526 : aux_sym_6129 F (h ⊞₂ F) = aux_sym_2804 F ^ 2 + aux_sym_6129 h F := by
    have h1 := dist_lem F (h ⊞₂ F)
    have h2 : dist F (h ⊞₂ F) = aux_sym_2804 h := by rw [aux_sym_7494]; exact dist_eq_lem_127 F h
    rw [h2, h_step_269] at h1; linarith
  have aux_sym_4641 : aux_sym_2804 F ^ 2 ≤ sc.T ^ 2 := by
    rw [hF, aux_eq_lem_12804 hB'.1, AuxNs2909.H hB', Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := by gcongr
      _ ≤ sc.T ^ 2 := by nlinarith
  have aux_sym_706 : 0 ≤ aux_sym_2804 F := aux_sym_6881 F
  have h_step_48527 : aux_sym_2804 F ≤ sc.T := by nlinarith
  have h_step_8739 : ∀ α, integralNnrealFinsetDef sc.n (st α) (st α) ≤ 5 * sc.T := by
    intro α
    obtain ⟨E, hE, -⟩ := aux_lem_9289 (ZMod (Q α)) aux_sym_5944.1
    have h1 := (J α).le_of_nnreal_lem_24 w hE
    have h2 := (J α).aux_sym_9458 w hE
    have h3 : aux_sym_2804 ((J α).Y E) ^ 2 ≤ 4 * sc.T := by
      have h5 := pow_le_pow_left₀ (aux_sym_6881 _) h2 2
      rw [mul_pow, Real.sq_sqrt aux_sym_4786.le] at h5
      linarith
    have h4 : 100 * sc.e * sc.T ≤ sc.T := by
      have : sc.e * sc.T ^ 4 ≤ 1 := hee.trans (by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572))
      have aux_sym_2708 : 100 ≤ sc.T ^ 4 := le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num))
      have h_step_40367 : 100 * sc.e ≤ 1 := by nlinarith
      nlinarith
    have := (abs_le.1 h1).1
    linarith
  have hS : nnrealSumDef_5 sc.n st ≤ 5 * sc.T ^ 2 := by
    unfold nnrealSumDef_5
    calc ∑ α, integralNnrealFinsetDef sc.n (st α) (st α) ≤ ∑ _α : σ, 5 * sc.T := Finset.sum_le_sum fun α _ => h_step_8739 α
      _ = Fintype.card σ * (5 * sc.T) := by simp
      _ ≤ sc.T * (5 * sc.T) := by gcongr
      _ = 5 * sc.T ^ 2 := by ring
  have aux_sym_4735 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ t / 100 := by
    have h1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ sc.T * (100 * sc.e * sc.T) := by gcongr
    have h2 : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 ≤ 100 * t := by
      have : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
      rw [this]; linarith
    have h3 : 100 * 100 ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hT hT (by norm_num) (by linarith)
    have h0 : 0 ≤ sc.T * (100 * sc.e * sc.T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with ho
  have h_step_52891 : o * sc.T ^ 2 = t := by
    rw [ho, ht, pow_add]; field_simp
  have h_step_6475 : 0 ≤ o := by positivity
  have hip : |aux_sym_6129 h F| ≤ aux_sym_2804 F * o := by
    have h1 := aux_le_lem_3977 F (h ⊞₂ F) (cc ⊞₂ F)
    rw [h_step_30526, h_step_54448] at h1
    have h2 : aux_sym_2804 F * dist (h ⊞₂ F) (cc ⊞₂ F) ≤ aux_sym_2804 F * o := mul_le_mul_of_nonneg_left hd aux_sym_706
    simp only [add_sub_cancel_left] at h1
    exact h1.trans h2
  have hab : |aux_sym_2804 (h ⊞₂ F) - aux_sym_2804 (cc ⊞₂ F)| ≤ o :=
    (abs_dist_sub_le (h ⊞₂ F) (cc ⊞₂ F) 0).trans hd
  have hy := abs_le.1 h_step_24901
  have h_step_26879 := abs_le.1 hip
  have aux_sym_989 : 0 ≤ aux_sym_2804 (h ⊞₂ F) := aux_sym_6881 _
  have ha0 : 0 ≤ aux_sym_2804 (cc ⊞₂ F) := aux_sym_6881 _
  have h_step_6791 : o ≤ 1 := by rw [ho]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have h_step_52102 : aux_sym_2804 (h ⊞₂ F) ≤ 3 * sc.T := by
    have aux_sym_799 : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
    have hpo : aux_sym_2804 F * o ≤ sc.T := by
      have := mul_le_mul h_step_48527 h_step_6791 h_step_6475 (by linarith)
      linarith
    have h_step_23329 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have : aux_sym_2804 (h ⊞₂ F) ^ 2 ≤ (3 * sc.T) ^ 2 := by
      rw [h_step_269]
      have : (3 * sc.T) ^ 2 = 9 * sc.T ^ 2 := by ring
      rw [this]
      linarith [hy.2, h_step_26879.2]
    exact (sq_le_sq₀ aux_sym_989 (by positivity)).1 this
  have h_step_19037 := abs_le.1 hab
  have hsq : |aux_sym_2804 (cc ⊞₂ F) ^ 2 - aux_sym_2804 (h ⊞₂ F) ^ 2| ≤ o * (7 * sc.T) := by
    rw [show aux_sym_2804 (cc ⊞₂ F) ^ 2 - aux_sym_2804 (h ⊞₂ F) ^ 2 =
      (aux_sym_2804 (cc ⊞₂ F) - aux_sym_2804 (h ⊞₂ F)) * (aux_sym_2804 (cc ⊞₂ F) + aux_sym_2804 (h ⊞₂ F)) by ring, abs_mul]
    have h1 : |aux_sym_2804 (cc ⊞₂ F) - aux_sym_2804 (h ⊞₂ F)| ≤ o := by rw [abs_sub_comm]; exact hab
    have h2 : |aux_sym_2804 (cc ⊞₂ F) + aux_sym_2804 (h ⊞₂ F)| ≤ 7 * sc.T := by
      rw [abs_of_nonneg (by positivity)]; linarith [h_step_19037.2, h_step_52102, h_step_6791]
    exact mul_le_mul h1 h2 (abs_nonneg _) h_step_6475
  have h_step_39035 := abs_le.1 hsq
  have h_step_2030 : aux_sym_2804 cc ^ 2 - nnrealSumDef_5 sc.n st =
      (aux_sym_2804 (cc ⊞₂ F) ^ 2 - aux_sym_2804 (h ⊞₂ F) ^ 2) + 2 * aux_sym_6129 h F + (aux_sym_2804 h ^ 2 - nnrealSumDef_5 sc.n st) := by
    rw [aux_sym_514, h_step_269]; ring
  have h_step_1649 : o * (9 * sc.T) ≤ t * 9 / 100 := by
    have h1 : o * sc.T * 100 ≤ o * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : o * sc.T * sc.T = t := by rw [← h_step_52891]; ring
    have h3 : o * (9 * sc.T) = 9 * (o * sc.T) := by ring
    linarith
  have hpo : aux_sym_2804 F * o ≤ sc.T * o := mul_le_mul_of_nonneg_right h_step_48527 h_step_6475
  rw [abs_le, h_step_2030]
  constructor <;> linarith [h_step_39035.1, h_step_39035.2, h_step_26879.1, h_step_26879.2, hy.1, hy.2]

end aux_sym_10207.AuxNs124.AuxNs5405
