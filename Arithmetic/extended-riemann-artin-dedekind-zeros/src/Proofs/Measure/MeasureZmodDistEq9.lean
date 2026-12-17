module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodLogLe2
public import Proofs.Measure.MeasurePrimeExpDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs107

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem log_sum_eq_lem_31 {σ : Type} [Fintype σ] [DecidableEq σ] {M : σ → ℕ} [∀ α, NeZero (M α)] {X : aux_sym_1797 → aux_sym_10207.aux_sym_5838.Box M}
    (hX : AuxNs2909 X) : H X = ∑ α, Real.log (M α) := by
  rw [hX.H]
  simp only [aux_sym_10207.aux_sym_5838.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  exact Real.log_prod fun α _ => by exact_mod_cast NeZero.ne (M α)

theorem card_le_lem_69 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Pl h_step_43816 σ : Type} [Fintype σ] {e : aux_sym_6449 Pl h_step_43816 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H₀ : ℝ} (hC : AuxNs5511 c sc g e st m l L q₀ N Q H₀) :
    (Fintype.card σ : ℝ) ≤ sc.T := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  refine hC.card_le.trans ?_
  calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem le_of_nnreal_lem_130 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ]
    {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] {H₀ : ℝ} (hC : AuxNs5511 c sc g e st m l L q₀ N Q H₀) {Z : aux_sym_1797 → aux_sym_10207.aux_sym_5838.Box N} (aux_sym_5944 : AuxNs2909 Z)
    {X : aux_sym_1797 → aux_sym_10207.aux_sym_5838.Box Q} (hX : AuxNs2909 X) : H Z + H X ≤ sc.T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_13241 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_3798 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := fun α => by
    have aux_sym_6804 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h1 := hC.fld_374 α
    have h2 : (N α : ℝ) * 1 ≤ N α * sc.T ^ c := mul_le_mul_of_nonneg_left h_step_13241 aux_sym_6804.le
    exact Real.log_le_log aux_sym_6804 (by linarith)
  have hQ : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : ∑ α, Real.log (N α) ≤ ∑ α, Real.log (Q α) := Finset.sum_le_sum fun α _ => h_step_3798 α
  have hc := card_le_lem_69 hC
  have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : sc.T * (sc.T / 100) * 2 ≤ sc.T ^ 2 := by nlinarith
  rw [log_sum_eq_lem_31 aux_sym_5944, log_sum_eq_lem_31 hX]
  linarith

theorem card_sum_le_of_dist_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) (st : σ → ℕ → ℝ → ℝ≥0) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ) (Z : aux_sym_1797 → aux_sym_10207.aux_sym_5838.Box N) (aux_sym_5944 : AuxNs2909 Z) (B : aux_sym_788) (h_step_10233 : B.Is Z) {o : ℝ}
    (h_step_43014 : ∀ B' : aux_sym_1797 → aux_sym_10207.aux_sym_5838.Box Q, AuxNs2909 (aux_sym_352 B' Z) →
      dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 B')
        ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤ o)
    (htop : ∀ B' : aux_sym_1797 → aux_sym_10207.aux_sym_5838.Box Q, AuxNs2909 B' → H Z + H B' ≤ sc.T ^ 2) :
    -(∑ α, integralNnrealFinsetDef_3 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) - sc.T * o ≤
      aux_sym_6129 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) (B.aux_sym_191 w.A.toAuxStruct53) := by
  have h_step_53083 : Setoid.ker Z = B.aux_sym_353 := h_step_10233
  obtain ⟨E, I', hd, hE, h_step_36807⟩ := aux_lem_31689 (aux_sym_10207.aux_sym_5838.Box Q) B.I
  have h_step_11954 : AuxNs2909 (aux_decl_574 B.g E) := hE.aux_decl_574 B.g
  have aux_sym_4104 : (⟨B.g, I'⟩ : aux_sym_788).Is (aux_decl_574 B.g E) := by
    have := aux_lem_25213 h_step_36807 B.g
    simpa [aux_sym_788.move, aux_sym_788.aux_decl_51] using this
  have h_step_50471 : Setoid.ker (aux_decl_574 B.g E) = (⟨B.g, I'⟩ : aux_sym_788).aux_sym_353 := aux_sym_4104
  have h_step_5775 : (aux_sym_788.aux_decl_51 B.I).Is (aux_decl_574 B.g⁻¹ Z) := by
    have := aux_lem_25213 h_step_10233 B.g⁻¹
    rwa [aux_eq_lem_16123] at this
  have hind : Indep (aux_decl_574 B.g E) Z := by
    have h1 := (of_finset_lem_76 (aux_sym_10659 h_step_36807) (aux_sym_10659 h_step_5775) hd.symm).aux_decl_574 B.g
    rwa [aux_eq_lem_2021] at h1
  have hP : AuxNs2909 (aux_sym_352 (aux_decl_574 B.g E) Z) := aux_sym_3104.2 ⟨h_step_11954, aux_sym_5944, hind⟩
  have hsplit : (aux_sym_788.mk B.g (B.I ∪ I')).AuxStruct11 B ⟨B.g, I'⟩ := AuxNs2796.of_finset_lem_311 B.g hd
  set B' := aux_decl_574 B.g E with hB'
  set W := w.A.toAuxStruct53 with hW
  set B₀ : aux_sym_788 := aux_sym_788.mk B.g (B.I ∪ I') with hB₀
  set B₂ : aux_sym_788 := ⟨B.g, I'⟩ with hB₂
  set F := aux_sym_9505 W B' with hF
  set x := (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z with hx
  set y := (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) with hy
  have h_step_13132 := hsplit.aux_sym_1207 (W := W)
  have h_step_18962 : B.top W = aux_sym_9505 W Z := by
    show W.F (aux_sym_1917.F B.aux_sym_353) = W.F (aux_sym_1917.F (Setoid.ker Z))
    rw [h_step_53083]
  have h_step_47489 : B₂.top W = F := by
    show W.F (aux_sym_1917.F B₂.aux_sym_353) = W.F (aux_sym_1917.F (Setoid.ker B'))
    rw [h_step_50471]
  have h_step_17641 : B.aux_sym_191 W = F ⊞₂ B₀.aux_sym_191 W := by rw [h_step_13132.2.2, h_step_47489]
  have h_step_16059 : B₀.top W = aux_sym_9505 W (aux_sym_352 B' Z) := by rw [h_step_13132.1, h_step_18962, h_step_47489, aux_sym_7494, (aux_sym_9780 hind).1]
  have h_step_41734 : aux_sym_2804 (B₀.top W) ^ 2 ≤ sc.T ^ 2 := by
    rw [h_step_16059, aux_eq_lem_12804 hP.1]
    have h1 := aux_le_lem_268 h_step_11954.1 aux_sym_5944.1
    have h2 := htop B' h_step_11954
    linarith
  have h_step_53012 : aux_sym_34 Z x := (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).fix Z aux_sym_5944
  have hxB : B.aux_sym_7508 x := aux_sym_34.on h_step_53012 (Eq.symm h_step_53083).le
  have hx0 : B₀.aux_sym_7508 x := hsplit.on hxB
  have aux_sym_4641 : B₂.aux_sym_7508 F := by
    have := (aux_sym_788.aux_lem_7423 (W := W) B₂).1
    rwa [h_step_47489] at this
  have hF0 : B₀.aux_sym_7508 F := hsplit.symm.on aux_sym_4641
  have h_step_19063 : B₀.aux_sym_191 W ⊞₂ B₀.top W = 0 := AuxNs2796.aux_eq_zero_lem_9 B₀
  have aux_sym_1264 : aux_sym_6129 (B₀.aux_sym_191 W) (x ⊞₂ F) = aux_sym_6129 (B₀.aux_sym_191 W) x + aux_sym_6129 (B₀.aux_sym_191 W) F :=
    aux_sym_5591.aux_eq_lem_12972 h_step_19063 (AuxNs2796.aux_lem_2025 hx0).symm (AuxNs2796.aux_lem_2025 hF0).symm
  have h_step_14260 : aux_sym_2804 (B₀.aux_sym_191 W) ≤ sc.T := by
    have h1 := (dist_eq_lem_16 h_step_19063).1
    have h2 := aux_sym_6881 (B₀.aux_sym_191 W)
    have hT : (0 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
    rw [h1] at h_step_41734
    nlinarith
  have hxF : aux_sym_6129 x F = 0 := by
    rw [aux_sym_876]
    have := AuxNs2796.aux_eq_lem_7479 hind (aux_lem_13361 h_step_11954.1) (aux_sym_9660 h_step_11954.1) (aux_lem_5172 Z).1.zero h_step_53012
    simpa using this
  have h1 : aux_sym_6129 x F + aux_sym_6129 x (B₀.aux_sym_191 W) ≤ aux_sym_6129 x (B.aux_sym_191 W) := by
    rw [h_step_17641]
    exact aux_lem_27896 x F _
  have hd' := h_step_43014 B' hP
  have hlip := aux_le_lem_3977 (B₀.aux_sym_191 W) (y ⊞₂ F) (x ⊞₂ F)
  have hnd : aux_sym_2804 (B₀.aux_sym_191 W) * dist (y ⊞₂ F) (x ⊞₂ F) ≤ sc.T * o :=
    mul_le_mul h_step_14260 hd' dist_nonneg (by linarith [sc.aux_sym_5686])
  have h2 : aux_sym_6129 (B₀.aux_sym_191 W) y + aux_sym_6129 (B₀.aux_sym_191 W) F ≤ aux_sym_6129 (B₀.aux_sym_191 W) (y ⊞₂ F) := aux_lem_27896 _ _ _
  have hV : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := AuxNs207.aux_lem_24513 aux_lem_29417 _ hP
  have hS : AuxNs2909 fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) :=
    AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) _ hV
  have aux_sym_8282 : ∀ α, AuxNs2909 fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) α :=
    ((aux_iff_lem_1763 (E := fun α o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) α)).1 hS).1
  set f : σ → w.A.M.F := fun α => (J α).toAuxStruct96.toAuxStruct302.Y fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) α with hf
  have hyf : y = aux_sym_4518 Finset.univ f := rfl
  have h4 : ∑ α, aux_sym_6129 (B₀.aux_sym_191 W) (f α) ≤ aux_sym_6129 (B₀.aux_sym_191 W) y := by
    rw [hyf]
    exact sum_lem_175 _ Finset.univ f
  have h5 : ∀ α, -integralNnrealFinsetDef_3 sc.n (st α) - 100 * sc.e * sc.T ^ 2 ≤ aux_sym_6129 (B₀.aux_sym_191 W) (f α) := fun α => by
    rw [aux_sym_876]
    exact AuxNs1686.AuxNs3805.aux_le_lem_4232 w (J α) (aux_sym_8282 α) B₀ h_step_41734
  have aux_sym_10106 : ∑ α, (-integralNnrealFinsetDef_3 sc.n (st α) - 100 * sc.e * sc.T ^ 2) ≤ ∑ α, aux_sym_6129 (B₀.aux_sym_191 W) (f α) :=
    Finset.sum_le_sum fun α _ => h5 α
  have h7 : ∑ α, (-integralNnrealFinsetDef_3 sc.n (st α) - 100 * sc.e * sc.T ^ 2) =
      -(∑ α, integralNnrealFinsetDef_3 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_21241 : aux_sym_6129 x (B₀.aux_sym_191 W) = aux_sym_6129 (B₀.aux_sym_191 W) x := aux_sym_876 _ _
  have h_step_256 := (abs_le.1 hlip).2
  linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs107
