import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem AuxNs2081.aux_lem_768 (hR : AuxNs2081 K dep τ) :
    AuxNs163 (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) fun β => (Sum.inr (β, true) : aux_sym_6119 K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.aux_sym_11033 h), fun β β' => ?_⟩
  show aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) ≠ _
  exact hR.fld_2405 β β' _

theorem AuxNs2081.of_nnreal_lem_347 (hR : AuxNs2081 K dep τ) (ω : ι → ℝ≥0) (β : aux_sym_788 dep)
    (h : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)) :
    (fun j => (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (aux_sym_363 K dep τ (β, false), j)) =
      fun j => (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ (β, false), j) = 0 := (hR.fld_2426 ω).1 (β, false) j
  show aux_decl_275 K dep τ (aux_sym_363 K dep τ (β, false), j) + nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ (β, false), j) =
    0 + aux_sym_5344 K dep τ ω ((β, true), j)
  rw [h₁, hR.fld_22 β j]
  simp [aux_sym_5344, h]

theorem aux_lem_4517 : auxDef_8020 := by
  intro _ aux_sym_9492 aux_sym_9045 aux_sym_7849 aux_sym_4745 aux_sym_7700
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := aux_sym_9492 K dep τ hK hS
  have L := aux_sym_9045 K hK (aux_sym_6119 K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.fld_374 (Nat.le_self_pow (by norm_num) _))
  have aux_sym_10106 : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.fld_374 (Nat.le_self_pow (by norm_num) _))
  have h_step_15613 : K.aux_sym_8586 R.Z (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω) (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.fld_1797 (R.fld_2411 ω) h2
  have aux_sym_5923 := L.mv _ _ _ _ _ _ g R.aux_sym_662.1 h_step_15613
  have aux_sym_4713 := L.off _ (aux_sym_387 (aux_sym_7287 K dep τ z) R.Z) _ _ _ 99 _ hoff aux_sym_5923
  have aux_sym_8374 : K.aux_sym_8586 R.Z (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω)) (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1) 99 (1 + 1 + 1) := by
    refine (aux_sym_7700 K (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) (fun β => (Sum.inr (β, true) : aux_sym_6119 K dep))
      (fun β => z (G.aux_sym_788.aux_sym_73 β)) R.Z _ _ _ 99 _ hR.aux_lem_768 fun β => ?_).1 aux_sym_4713
    by_cases h : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => aux_sym_5807 f l) (hR.of_nnreal_lem_347 ω β h)
    · exact Or.inl (hz _ h)
  have aux_sym_425 := (aux_sym_7849 K hK R.Z R.Z (aux_decl_53 K dep) g R.aux_sym_662 (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (aux_sym_4745 K hK R.Z _ _ _ _ _ _ 99 100 _ _ aux_sym_425 aux_sym_8374 h_step_15613 (by norm_num) (by norm_num) aux_sym_10106)
  have one_le := hK.aux_le_lem_8983 (i := 60) (by norm_num)
  have h_step_54001 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.aux_sym_5656 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.aux_sym_8456 q m ω) (R.aux_sym_8456 q m ω) ≤ m * (7 * K.aux_sym_5656 60) := by
    unfold AuxNs62.aux_sym_8456
    rw [← (A.aux_eq_lem_8588 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 AuxNs423.o).1]
    refine ((A.pl q).dist_le_lem_381 _ _).trans ?_
    rw [AuxStruct53.eq_of_nnreal_lem_290, ← AuxStruct53.aux_eq_lem_22, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left h_step_54001 (Nat.cast_nonneg m)
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_step_49257 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.aux_sym_9445.1)
  have hfin : K.L * (7 * K.aux_sym_5656 60) ≤ K.aux_sym_5656 10 * K.J := by
    have e₁ := hK.aux_le_lem_760 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.aux_lt_lem_457 73
    have e₃ := aux_sym_190.AuxNs2514.aux_eq_lem_15160 (K := K) 60
    have aux_sym_5952 := hK.aux_lt_lem_956
    calc K.L * (7 * K.aux_sym_5656 60) = 7 * (K.aux_sym_5656 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.aux_sym_5656 73 * K.J := by nlinarith
      _ ≤ K.aux_sym_5656 10 * K.J := mul_le_mul_of_nonneg_right e₁ aux_sym_5952.le
  calc Real.log (q : ℕ) * dist (g • R.aux_sym_8456 q m ω) (R.aux_sym_8456 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.aux_sym_5656 60)) := mul_le_mul_of_nonneg_left hν aux_sym_5417
    _ = (m * Real.log (q : ℕ)) * (7 * K.aux_sym_5656 60) := by ring
    _ ≤ K.L * (7 * K.aux_sym_5656 60) := mul_le_mul_of_nonneg_right h_step_49257 (by linarith)
    _ ≤ K.aux_sym_5656 10 * K.J := hfin

end aux_sym_5167.E.AuxStruct286
