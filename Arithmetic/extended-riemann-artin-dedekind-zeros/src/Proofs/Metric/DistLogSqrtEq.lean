module

public import Proofs.ZMod.ZmodNnreal5
public import Proofs.Metric.ZmodDistNnrealEq2
public import Proofs.General.LogNnrealCardLe2
public import Proofs.Measure.MeasureZmodDistLe16

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodNnrealNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

namespace DistLogNs2

theorem aux_eq_lem_4669 {A : aux_sym_279} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := aux_sym_2792 (0 : ℝ≥0) 1 x
  rwa [aux_sym_10020.zero_smul', one_smul, zero_add, one_smul] at h

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ)

def auxDef_799 (a : ℕ) (q : σ → ℕ) (S : Finset Pl) (c : Pl → Fin 3) : Pl → ℤ := fun π =>
  if π ∈ S then -((a : ℤ) * q (e.up π) * auxDef_12617 (c π)) else 0

theorem aux_eq_zero_lem_1120 (a : ℕ) (q : σ → ℕ) (c : Pl → Fin 3) : auxDef_799 e a q ∅ c = 0 := by
  funext π
  simp [auxDef_799]

theorem aux_injective_lem_230 : Function.Injective e.up := by
  intro π π' h
  simpa [aux_sym_6449.up] using h

end DistLogNs2

theorem aux_lem_359 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2)
    (hT : aux_sym_7357.auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn) (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J)
    (h_step_26816 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) :
    Le (fun b c => auxDef_2243 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.auxDef_13210 a wi c π)) b)
      (aux_sym_7421 e h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302))
      (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_256 : AuxStruct302 w (Box (e.aux_sym_4055 a q))))
      (aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ)) := by
  refine ⟨fun d => aux_bijective_lem_17 e _, fun A X h_step_34477 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_step_18699⟩ := aux_sym_3104.mp h_step_34477
  set β : aux_sym_1797 → Pl → Fin 3 := fun o => e.aux_sym_9978 a wi (X o) with h_step_38061
  have h_step_9079 : auxDef_10189 β X := fun ω ω' h => by simp only [h_step_38061, h]
  have h_step_11027 : Loc β := hX.1.aux_decl_1006 h_step_9079
  set aux_sym_2504 := aux_sym_7421 e h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302) with h_step_34781
  set c0 : ℝ := 50 * sc.e + 20 * aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T with hc0
  have hy : (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_256 : AuxStruct302 w (Box (e.aux_sym_4055 a q)))).Y X = aux_sym_9505 w.A.toAuxStruct53 β := by
    show (0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 β = aux_sym_9505 w.A.toAuxStruct53 β
    rw [one_smul, DistLogNs2.aux_eq_lem_4669]
  set B : Finset Pl → aux_sym_1797 → Box (e.aux_sym_4055 a Q) :=
    fun S o => auxDef_2243 e 0 (DistLogNs2.auxDef_799 e a q S (β o)) (A o) with h_step_14542
  have hact : (fun o => auxDef_2243 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.auxDef_13210 a wi (X o) π)) (A o)) =
      B Finset.univ := by
    funext o
    simp only [h_step_14542]
    congr 1
    funext π
    simp only [DistLogNs2.auxDef_799, Finset.mem_univ, if_true, h_step_38061]
    rw [aux_eq_lem_2268 e ha.1 aux_sym_2090 hw hwH h_step_38948 aux_sym_3898 aux_sym_5952 (X o) π]
  rw [hy, hact]
  have h_step_53770 : ∀ S, AuxNs2909 (B S) ∧ Indep β (B S) := by
    intro S
    have h := Indep.aux_sym_4519 hA h_step_18699 (fun x : Box (e.aux_sym_4055 a q) =>
      Equiv.ofBijective _ (aux_bijective_lem_17 e (Q' := e.aux_sym_4055 a Q) (DistLogNs2.auxDef_799 e a q S (e.aux_sym_9978 a wi x))))
    exact ⟨h.1, (h.2.mono (fun _ _ h => h) h_step_9079).symm⟩
  have h_step_24581 : Fintype.card Pl ≤ Fintype.card σ := Fintype.card_le_of_injective _ (DistLogNs2.aux_injective_lem_230 e)
  have hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by exact_mod_cast h_step_24581) hσ
  have hH : H β ≤ sc.G := le_of_card_lem_26 h_step_11027 sc hT hPl
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.aux_sym_5686 10)
  have h_step_13602 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) aux_sym_2708
    simpa [one_div] using h1
  have hκ : ∀ (π₀ : Pl) (c : Pl → Fin 3), |(((-((a : ℤ) * q (e.up π₀) * auxDef_12617 (c π₀))) : ℤ) : ℝ)| ≤
      (sc.T ^ 10)⁻¹ * (e.aux_sym_4055 a Q (e.up π₀) : ℝ) := by
    intro π₀ c
    have hd : |((auxDef_12617 (c π₀) : ℤ) : ℝ)| ≤ 1 := by
      generalize c π₀ = i
      fin_cases i <;> simp [auxDef_12617]
    have hq : (q (e.up π₀) : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q (e.up π₀) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hQ (e.up π₀)]
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have aux_sym_2439 : (0 : ℝ) ≤ q (e.up π₀) := by positivity
    rw [aux_sym_8636 e a Q π₀]
    push_cast
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg aux_sym_2439]
    calc (a : ℝ) * q (e.up π₀) * |((auxDef_12617 (c π₀) : ℤ) : ℝ)| ≤ a * q (e.up π₀) * 1 := by gcongr
      _ ≤ a * ((sc.T ^ 10)⁻¹ * Q (e.up π₀)) := by rw [mul_one]; gcongr
      _ = (sc.T ^ 10)⁻¹ * (a * Q (e.up π₀)) := by ring
  have aux_sym_5024 : ∀ (S : Finset Pl) (π₀ : Pl), π₀ ∉ S →
      dist (aux_sym_2504.Y (B S) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) (aux_sym_2504.Y (B (insert π₀ S)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) ≤ c0 := by
    intro S π₀ hπ₀
    set k : (Pl → Fin 3) → ℤ := fun c => -((a : ℤ) * q (e.up π₀) * auxDef_12617 (c π₀)) with aux_sym_5302
    have hk : ∀ c, (a : ℤ) ∣ k c := fun c => by
      simp only [aux_sym_5302]
      exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _).neg_right
    have hB' : B (insert π₀ S) = fun o => auxDef_2243 e 0 (fun π => if π = π₀ then k (β o) else 0) (B S o) := by
      funext o
      simp only [h_step_14542]
      rw [aux_eq_lem_7698]
      congr 1
      funext π
      simp only [aux_sym_5302, Pi.add_apply, DistLogNs2.auxDef_799, Finset.mem_insert]
      by_cases hπ : π = π₀
      · rw [hπ]
        simp [hπ₀]
      · simp [hπ]
    refine (dist_le_of_zmod_lem_10 h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302) h_step_11027
      (h_step_53770 S).1 (h_step_53770 _).1 (h_step_53770 S).2 (h_step_53770 _).2 π₀ k hk hB').trans ?_
    have hU : AuxNs2909 (fun o => B S o (e.up π₀)) := AuxNs2909.comp (h_step_53770 S).1 (aux_lem_12811 (Q := e.aux_sym_4055 a Q) (e.up π₀))
    have h_step_49695 : Indep (fun o => B S o (e.up π₀)) β :=
      (h_step_53770 S).2.symm.mono (fun ω ω' h => congrFun h _) (fun _ _ h => h)
    exact AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 w (J' (e.up π₀)) hU h_step_11027 h_step_49695 hH k h_step_13602 (hκ π₀)
  have hchain : ∀ S : Finset Pl,
      dist (aux_sym_2504.Y A ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) (aux_sym_2504.Y (B S) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) ≤ S.card * c0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : B ∅ = A := by
        funext o
        simp only [h_step_14542, DistLogNs2.aux_eq_zero_lem_1120, aux_eq_lem_6382]
      rw [h0, dist_self]
      simp
    · intro π₀ S hπ₀ ih
      calc dist (aux_sym_2504.Y A ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) (aux_sym_2504.Y (B (insert π₀ S)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β)
          ≤ dist (aux_sym_2504.Y A ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) (aux_sym_2504.Y (B S) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) +
            dist (aux_sym_2504.Y (B S) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) (aux_sym_2504.Y (B (insert π₀ S)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 β) :=
            dist_triangle _ _ _
        _ ≤ S.card * c0 + c0 := add_le_add ih (aux_sym_5024 S π₀ hπ₀)
        _ = (insert π₀ S).card * c0 := by
            rw [Finset.card_insert_of_notMem hπ₀]
            push_cast
            ring
  refine (hchain Finset.univ).trans ?_
  rw [Finset.card_univ]
  exact aux_le_lem_4966 sc hT h_step_24581 Fintype.card_pos hσ

end aux_sym_10207.aux_sym_5838.AuxNs6233
