module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodPrimeLe44
public import Proofs.General.LogLe44
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Metric.DistSqrtNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs54

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530
open aux_sym_10207.AuxNs124.AuxNs2782

open Classical in
theorem zmod_prime_le_lem_4 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ B : aux_sym_1797 → Box Q, AuxNs2909 B →
      w.aux_sym_49 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y B) (sc.G ^ 2) (sc.G ^ 4) (sc.T ^ c₁)⁻¹ ∧
      sc.ω.AuxNs6603 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => B o α) →
          dist (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y B))
            ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
              (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ (sc.T ^ c₁)⁻¹ := by
  refine ⟨4 * (c₁ + 3), ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.aux_sym_1729
  have h_step_14050 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
  have h_step_3134 : (0 : ℝ) < sc.T ^ c := by positivity
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hR.2.2.2.1
  have h_step_45884 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_12396 : sc.T ^ c ≤ sc.G := (pow_le_pow_left₀ aux_sym_4786.le h_step_45884 c).trans hG
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcard0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨aux_sym_3759, h_step_5311⟩ : ∃ aux_sym_3759 : ℕ, aux_sym_3759 = Fintype.card σ + 1 := ⟨_, rfl⟩
  have h_step_24301 : (aux_sym_3759 : ℝ) = Fintype.card σ + 1 := by rw [h_step_5311]; push_cast; ring
  have h_step_48798 : (1 : ℝ) ≤ aux_sym_3759 := by rw [h_step_24301]; linarith
  have h_step_1784 : (aux_sym_3759 : ℝ) ≤ 2 * sc.T := by rw [h_step_24301]; linarith
  have h_step_16401 : sc.T ^ (c₁ + 8) ≤ sc.G := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_12396
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := log_le_lem_225 c₁ hT h_step_16401 h_step_48798 h_step_1784
  have h_step_33907 : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
    h_step_14050.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_47883 : (0 : ℝ) < (sc.T ^ (c₁ + 3))⁻¹ := by positivity
  have h_step_14258 : (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have aux_sym_4939 : 1 ≤ sc.G := by linarith [sc.aux_sym_10381]
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; exact aux_sym_9572)
  have h_step_23409 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) he0 he1
  have hΛ := aux_sym_1186.trans ((pow_le_pow_left₀ (by linarith) h_step_23409 20).trans sc.fld_1990)
  have hsum := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := aux_sym_3759) (by rw [Finset.card_univ, h_step_5311]; omega)
    (by rw [h_step_5311]; omega)
    (fun α => (J α).Y fun o => e.aux_sym_4519 u (B o) α) (fun _ => (1 : ℝ≥0)) sc.ω
    (R₀ := sc.G) (B₀ := sc.G) (e₀ := (sc.T ^ (c₁ + 3))⁻¹) (e₁ := (sc.T ^ (c₁ + 3))⁻¹)
    (S := (aux_sym_3759 : ℝ) * (sc.G + 2))
    (fun α _ => (J α).mean _ (aux_lem_13764 e u hB α))
    (fun α _ => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (aux_lem_13764 e u hB α)
      exact ⟨y, hy, hd.trans h_step_33907⟩)
    (fun _ _ => le_rfl) aux_sym_4939 (by linarith) h_step_47883 h_step_14258 h_step_47883 rfl hΛ
  simp only [one_smul] at hsum
  have hY : (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y B =
      aux_sym_4518 Finset.univ fun α => (J α).Y fun o => e.aux_sym_4519 u (B o) α := rfl
  refine ⟨?_, ?_⟩
  · rw [hY]
    refine AuxNs1686.aux_sym_49.mono w hsum.1 n1 aux_sym_6544 ?_
    have : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
    linarith
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℝ, M = sc.T ^ (c₁ + 2) := ⟨_, rfl⟩
  have hM1 : sc.T ≤ M := by rw [h_step_20107]; exact le_self_pow₀ aux_sym_9572 (by omega)
  have aux_sym_7333 : 0 < M := by linarith
  have h_step_22929 : M ^ 4 ≤ sc.T ^ c := by
    rw [h_step_20107, ← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_29685 : sc.e ≤ (M ^ 4)⁻¹ := h_step_14050.trans (inv_anti₀ (by positivity) h_step_22929)
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ aux_sym_4786 (by norm_num)]; norm_num; linarith
  have h_step_26114 : M⁻¹ ≤ sc.T⁻¹ := inv_anti₀ aux_sym_4786 hM1
  have h_step_35330 : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ aux_sym_7333 (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨τ', h_step_6619⟩ : ∃ τ' : ℝ, τ' = 3 * (M ^ 4)⁻¹ := ⟨_, rfl⟩
  have h_step_1097 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le aux_sym_9572
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]; linarith [sc.aux_sym_2272, (div_le_one aux_sym_4786).mpr (show (1:ℝ) ≤ sc.T from aux_sym_9572)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.fld_2523]
  have hK : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
  have hKM : ((g.β * sc.T) ^ c)⁻¹ ≤ (M ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (h_step_22929.trans (pow_le_pow_left₀ aux_sym_4786.le h_step_45884 c))
  have h_step_45830 : 2 * sc.τ + ((g.β * sc.T) ^ c)⁻¹ ≤ τ' := by rw [h_step_6619]; linarith
  have hττ' : sc.τ ≤ τ' := by linarith [sc.aux_sym_3445, inv_nonneg.2 hK.le]
  have hτ2 : 2 * τ' ≤ 1 := by rw [h_step_6619]; linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_step_43370 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.aux_sym_7862 P hP).2 _
  have hq : ∀ (Q' : ℕ) [NeZero Q'], 10 * sc.Y ^ sc.n ≤ sc.τ * Q' →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q' ≤ sc.τ := by
    intro Q' _ hQ' P hP
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q'))]
    linarith [h_step_43370 P hP, pow_nonneg (hP0 P hP).le sc.n]
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.aux_sym_7862 P hP).2
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_fld_46
  have hW : ∀ α, ∃ J' : w.AuxStruct96 sc.ω (Q α) sc.n (st α) sc.G sc.G (sc.e + 4 * aux_sym_406 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    AuxNs1686.AuxStruct96.aux_sym_1710 w (J α).toAuxStruct96 (J α).aux_sym_3831 (J α).le_one hττ' hτ2 (hq _ (J α).hat) hh
  choose h_step_222 h_step_34225 using hW
  obtain ⟨κ, h_step_27772⟩ : ∃ κ : ℝ, κ = sc.e + 4 * aux_sym_406 (2 * τ') sc.T := ⟨_, rfl⟩
  obtain ⟨aux_sym_2117, h_step_22423⟩ : ∃ aux_sym_2117 : σ → Nat.Primes → Prop, aux_sym_2117 = fun (α : σ) (P : Nat.Primes) => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      AuxNs2068 τ' E (aux_sym_1850 fun o => e.aux_sym_4519 u (B o) α) →
        dist (w.A.auxDef_6224 P ((J α).Y fun o => e.aux_sym_4519 u (B o) α)) (w.aux_decl_194 P sc.n (st α) E) ≤ κ := ⟨_, rfl⟩
  have h_step_10881 : ∀ α ∈ (Finset.univ : Finset σ), sc.ω.AuxNs6603 sc.e (aux_sym_2117 α) := by
    intro α _
    have h := (h_step_222 α).names _ (aux_lem_13764 e u hB α)
    rw [h_step_34225 α] at h
    rw [h_step_22423, h_step_27772]
    exact h
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => sc.e) aux_sym_2117 h_step_10881) hsum.2
  have h_step_29987 : (∑ _α ∈ (Finset.univ : Finset σ), sc.e) + (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : sc.e ≤ 3 * (sc.T ^ (c₁ + 2))⁻¹ := by
      have : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := h_step_14050.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
      have : (0 : ℝ) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by positivity
      linarith
    have h2 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) :=
      mul_le_mul hcard h1 he0.le aux_sym_4786.le
    have h3 := aux_le_lem_2116 c₁ hT
    have h4 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ / 2 := by positivity
    linarith
  refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 (le_trans le_rfl h_step_29987) ?_
  rintro P - ⟨hnm, aux_sym_7610⟩ h_step_7542 _ E hE
  have aux_sym_3898 : ∀ π, H * (g.β * sc.T) ^ c * Q (e.lo π) ≤ Q (e.up π) := fun π => by
    have := hC.fld_2502 π
    rwa [mul_one] at this
  obtain ⟨h_step_2323, h_step_25703⟩ := of_zmod_lem_191 (m := (P : ℕ) ^ sc.n) e hK sc.aux_sym_3445.le hu aux_sym_3898 hB hE
  obtain ⟨E', h_step_42058⟩ : ∃ E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      E' = fun α o => e.aux_sym_4519 (q := fun _ => (P : ℕ) ^ sc.n) u (fun β => E β o) α := ⟨_, rfl⟩
  have h_step_23922 : AuxNs2909 fun o α => E' α o := by rw [h_step_42058]; exact h_step_2323
  have aux_sym_1538 : ∀ α, dist (w.A.auxDef_6224 P ((J α).Y fun o => e.aux_sym_4519 u (B o) α))
      (w.aux_decl_194 P sc.n (st α) (E' α)) ≤ κ := by
    intro α
    have h := hnm α (Finset.mem_univ α)
    simp only [h_step_22423] at h
    refine h (E' α) ⟨of_zmod_lem_37 h_step_23922 α, ?_⟩
    rw [h_step_42058]
    exact (h_step_25703 α).trans h_step_45830
  have hc : ∀ α, w.aux_decl_194 P sc.n (st α) (E' α) =
      (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st α) (E' α)) := by
    intro α
    simp [AuxNs1686.aux_decl_194, h_step_7542]
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := (w.sys P h_step_7542).eq_zero_of_zmod_lem_25 h_step_23922
  have h_step_54953 : ∀ α, zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st α) (E' α) ∈ ℒ := fun α =>
    hmem α _ (Cone.aux_sym_6999 _ (J α).aux_sym_3831)
  have aux_sym_10764 : ∀ π, E' (e.up π) =
      fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω := by
    intro π
    rw [h_step_42058]
    funext ω
    exact zmod_eq_lem_220 e u _ π
  have hlo : ∀ π, E' (e.lo π) = E (e.lo π) := by
    intro π
    rw [h_step_42058]
    funext ω
    exact e.aux_eq_lem_869 u _ _ (aux_lem_27214 e π)
  have aux_sym_8526 : ∀ i, E' (e (Sum.inr i)) = E (e (Sum.inr i)) := by
    intro i
    rw [h_step_42058]
    funext ω
    exact e.aux_eq_lem_869 u _ _ (aux_lem_20190 e i)
  have h_step_12015 : (w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.up π))
            (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
          zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.lo π)) (E (e.lo π)))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) =
      aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (st α) (E' α) := by
    simp only [hc]
    rw [← eq_of_finset_lem_235, finset_lem_69 h_step_50765 e _ h_step_54953]
    simp only [aux_sym_10764, hlo, aux_sym_8526]
  rw [h_step_12015, hY]
  have h2 : dist (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y fun o => e.aux_sym_4519 u (B o) α))
      (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (st α) (E' α)) ≤ ∑ _α ∈ (Finset.univ : Finset σ), κ :=
    (dist_le_lem_145 _ _ _).trans (Finset.sum_le_sum fun α _ => aux_sym_1538 α)
  have hk := aux_le_lem_6904 hT hM1
  have aux_sym_6142 : 0 ≤ aux_sym_406 (2 * τ') sc.T := Real.sqrt_nonneg _
  have h_step_18868 : 0 ≤ κ := by rw [h_step_27772]; linarith
  have hκ : κ ≤ 3 * M⁻¹ := by
    have : aux_sym_406 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [h_step_6619]; exact hk
    rw [h_step_27772]
    linarith
  have h3 : ∑ _α ∈ (Finset.univ : Finset σ), κ ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_20107]
    exact mul_le_mul hcard hκ h_step_18868 aux_sym_4786.le
  have h4 := aux_le_lem_2116 c₁ hT
  have h_step_35581 := dist_triangle (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => e.aux_sym_4519 u (B o) α))
    (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y fun o => e.aux_sym_4519 u (B o) α))
    (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (st α) (E' α))
  linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs54
