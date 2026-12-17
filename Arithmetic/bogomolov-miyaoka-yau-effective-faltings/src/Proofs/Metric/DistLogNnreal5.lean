import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163 aux_sym_6278)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem aux_lem_768 (hR : AuxNs2081 K dep τ) :
    AuxNs163 (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) fun β => (Sum.inr (β, true) : aux_sym_6119 K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.aux_sym_11033 h), fun β β' => ?_⟩
  exact hR.fld_2405 β β' _

omit [DecidableEq ι] in
private theorem of_nnreal_lem_347 (hR : AuxNs2081 K dep τ) (ω : ι → ℝ≥0) (β : aux_sym_788 dep)
    (h : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)) (h' : top K τ (G.aux_sym_788.aux_sym_73 β) = aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) :
    (fun j => (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (aux_sym_363 K dep τ (β, false), j)) =
      fun j => (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ (β, false), j) = 0 := (hR.fld_2426 ω).1 (β, false) j
  change aux_decl_275 K dep τ (aux_sym_363 K dep τ (β, false), j) + nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ (β, false), j) =
    0 + aux_sym_5344 K dep τ ω ((β, true), j)
  rw [h₁, hR.fld_22 β j]
  simp [aux_sym_5344, h, h']

theorem aux_lem_4517 : auxDef_8020 := by
  intro aux_sym_9492 aux_sym_9045 aux_sym_9893 aux_sym_7655 aux_sym_4745 A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := aux_sym_9492 K dep τ hK hS
  have L := aux_sym_9045 K hK R.Z (K.aux_sym_6674 (aux_sym_6119 K dep))
  have aux_sym_10077 := (aux_sym_9893 K).1 (aux_sym_6119 K dep)
  have hloc := R.aux_sym_662.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.fld_374 (Nat.le_self_pow (by norm_num) _))
  have aux_sym_10106 : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.fld_374 (Nat.le_self_pow (by norm_num) _))
  set top : aux_sym_788 dep → aux_sym_6119 K dep := fun β => aux_sym_363 K dep τ (β, false)
  set bot : aux_sym_788 dep → aux_sym_6119 K dep := fun β => Sum.inr (β, true)
  have hsep : AuxNs163 top bot := aux_lem_768 hR
  have h_step_45076 : ∀ β, AuxNs75.int (top β) = false ∧ AuxNs75.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have h_step_15613 : K.aux_sym_8586 R.Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.fld_1797 (R.fld_2411 ω) h2
  have h_step_6113 : K.aux_sym_8586 R.Z (auxDef_653 top bot (fun _ => (0 : A.AuxStruct4)) (K.aux_sym_6674 _)) (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.aux_sym_4519 top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 h_step_15613
  have aux_sym_3375 := (aux_sym_10077.aux_sym_4519 top bot (fun β => z (G.aux_sym_788.aux_sym_73 β)) hsep).2.2 h_step_45076 fun _ => 0
  have h_step_18213 : aux_sym_10349 (auxDef_1178 g R.Z) (aux_sym_387 (aux_sym_7287 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := aux_sym_9045 K hK R.Z (auxDef_653 top bot (fun _ => (0 : A.AuxStruct4)) (K.aux_sym_6674 (aux_sym_6119 K dep)))
  have aux_sym_4713 := L₀.carry R.Z (aux_sym_7287 K dep τ z) _ g _ _ _ 99 1 _ hloc h_step_18213 aux_sym_3375 h_step_6113
  have aux_sym_8374 : K.aux_sym_8586 R.Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.aux_sym_4519 top bot _ _ _ _ _ _ hsep fun β => ?_).1 aux_sym_4713
    by_cases h : z (G.aux_sym_788.aux_sym_73 β) = 0
    · exact Or.inl (by simp [h, aux_sym_190.val])
    · have h' := not_or.1 (mt (hz _) h)
      exact Or.inr fun l => (congrArg (aux_sym_5807 · l) (of_nnreal_lem_347 hR ω β (not_not.1 h'.1) (not_not.1 h'.2))).le
  have aux_sym_425 : K.S.AuxStruct302 R.Z ((10 : ℕ) * K.π) :=
    ((aux_sym_7655 K hK).2 R.Z (aux_decl_53 K dep τ) R.aux_sym_662 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := aux_sym_4745 K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ aux_sym_425 aux_sym_8374 h_step_15613 (by norm_num) (by norm_num) aux_sym_10106
  have one_le := hK.aux_le_lem_8983 (i := 60) (by norm_num)
  have h_step_54001 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.aux_sym_5656 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.aux_sym_8456 q m ω) (R.aux_sym_8456 q m ω) ≤ m * (7 * K.aux_sym_5656 60) := by
    unfold AuxNs62.aux_sym_8456
    rw [← (A.aux_eq_lem_8588 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 AuxNs423.o).1]
    refine ((A.aux_sym_68 q).dist_le_lem_381 _ _).trans ?_
    rw [AuxStruct53.eq_of_nnreal_lem_290, ← AuxStruct53.aux_eq_lem_22, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left h_step_54001 (Nat.cast_nonneg m)
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_step_49257 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.aux_sym_9445.1])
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

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
