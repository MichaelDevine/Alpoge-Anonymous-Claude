import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas511

section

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
  change aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) ≠ _
  exact hR.fld_2405 β β' _

omit [DecidableEq ι] in
private theorem of_nnreal_lem_347 (hR : AuxNs2081 K dep τ) (ω : ι → ℝ≥0) (β : aux_sym_788 dep)
    (h : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)) :
    (fun j => (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (aux_sym_363 K dep τ (β, false), j)) =
      fun j => (aux_decl_275 K dep τ + nnrealDef_177 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ (β, false), j) = 0 := (hR.fld_2426 ω).1 (β, false) j
  change aux_decl_275 K dep τ (aux_sym_363 K dep τ (β, false), j) + nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ (β, false), j) =
    0 + aux_sym_5344 K dep τ ω ((β, true), j)
  rw [h₁, hR.fld_22 β j]
  simp [aux_sym_5344, h]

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
    by_cases h : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => aux_sym_5807 f l) (of_nnreal_lem_347 hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, aux_sym_190.val]
  have aux_sym_425 : K.S.AuxStruct302 R.Z ((10 : ℕ) * K.π) :=
    ((aux_sym_7655 K hK).2 R.Z (aux_decl_53 K dep) R.aux_sym_662 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem log_le_lem_655 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) (hR : AuxNs2081 K dep τ)
    {R : AuxNs62 K dep τ} {q : Nat.Primes} {m : ℕ} (hg : aux_sym_8606 R q m) (l : ι) :
    τ l * K.J ≤ (m * aux_sym_74 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * aux_sym_74 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.aux_sym_9259 l
  have hcast : ((m * aux_sym_74 K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (aux_sym_74 K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_step_37400 := hN.aux_sym_9445.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.aux_le_lem_2126 (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.aux_eq_lem_1769
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.aux_lem_21413 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.aux_le_lem_17 hN.aux_lt_lem_956.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.aux_lt_lem_956.le (hN.aux_lt_lem_883 60).le
  have h_step_14704 : 0 ≤ K.L := hN.aux_sym_9473.le
  have aux_sym_9449 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have aux_sym_799 : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have h_step_53053 : (0 : ℝ) ≤ aux_sym_74 K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (aux_sym_74 K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have aux_sym_989 : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have h_step_20551 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo h_step_53053, mul_le_mul_of_nonneg_right h3 h_step_20551,
      mul_le_of_le_one_left aux_sym_989 aux_sym_799]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) aux_sym_799
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL h_step_53053,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) h_step_14704,
      mul_le_mul_of_nonneg_right hp h_step_14704]

omit [DecidableEq ι] in
private theorem aux_lem_27655 (hR : AuxNs2081 K dep τ) :
    AuxNs163 (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) fun β => (Sum.inr (β, true) : aux_sym_6119 K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.aux_sym_11033 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.aux_sym_11033
    (show aux_sym_363 K dep τ (β, false) = aux_sym_363 K dep τ (β', true) from h))).2

private theorem exp_le_lem_96 (hN : K.AuxNs2514) (hR : AuxNs2081 K dep τ) {R : AuxNs62 K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : aux_sym_8606 R q m) {z : ι → K.C → ℤ}
    (hz : expDef_79 K q (fun l => m * aux_sym_74 K τ l) 2 z) (β : aux_sym_788 dep) (I : K.C) :
    |(z (G.aux_sym_788.aux_sym_73 β) I : ℝ)| * Real.exp (aux_decl_53 K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.aux_sym_10236) ≤
      Real.exp (aux_decl_53 K dep (aux_sym_363 K dep τ (β, false))) := by
  have hX : aux_decl_53 K dep (Sum.inr (β, true)) = K.aux_sym_10236 := rfl
  have hW : aux_decl_53 K dep (aux_sym_363 K dep τ (β, false)) = K.aux_sym_1296 + (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L :=
    hR.fld_2521 β _ (hR.aux_sym_9259 _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_step_37400 := hN.aux_sym_9445.1
  have hzs := hN.aux_sym_9445.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) := Nat.cast_nonneg _
  have aux_sym_5406 : ((q : ℕ) : ℝ) ^ (m * aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) ≤
      Real.exp ((aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.aux_sym_788.aux_sym_73 β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.aux_sym_788.aux_sym_73 β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.aux_sym_10236 := by linarith [Real.add_one_le_exp K.aux_sym_10236]
  calc |(z (G.aux_sym_788.aux_sym_73 β) I : ℝ)| * Real.exp (K.aux_sym_10236 + 2 * K.x * K.r + K.aux_sym_10236)
      ≤ Real.exp K.aux_sym_10236 * (Real.exp ((aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.aux_sym_10236 + 2 * K.x * K.r + K.aux_sym_10236) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right aux_sym_5406 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.aux_sym_10236 + (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.aux_sym_10236 + 2 * K.x * K.r + K.aux_sym_10236)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.aux_sym_1296 + (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem aux_lem_3261 (hN : K.AuxNs2514) (Z : aux_sym_6119 K dep × K.C → auxDef_263) :
    aux_sym_10349 (auxDef_1178 1 Z) (aux_sym_387 (aux_sym_7287 K dep τ 0) Z) K.π := by
  have e1 : auxDef_1178 1 Z = Z := rfl
  have e2 : aux_sym_387 (aux_sym_7287 K dep τ 0) Z = Z := by
    funext x ω
    simp [aux_sym_387, aux_sym_7287, finsetSumDef_120]
  rw [e1, e2]
  simp [aux_sym_10349, aux_sym_4249.aux_sym_1256.aux_sym_297, hN.aux_sym_10912.1.le]

private theorem aux_lem_29180 (h_step_54327 : AuxStruct157 K dep τ) {R : AuxNs62 K dep τ} {g : aux_sym_4202}
    {z : ι → K.C → ℤ} {p : ℝ} (h : aux_sym_10349 (auxDef_1178 g R.Z) (aux_sym_387 (aux_sym_7287 K dep τ z) R.Z) p) :
    aux_sym_10349 (auxDef_1178 g R.F) (aux_sym_387 (auxDef_1630 K dep z) R.F) p := by
  have aux_sym_5060 := aux_sym_5167.E.aux_lem_24737.2.2.2.2.1 _ _ _ h
    (fun (α : AuxStruct196 dep × K.C) v => v (Prod.map (aux_sym_363 K dep τ) id α))
  have e : aux_sym_387 (auxDef_1630 K dep z) R.F =
      fun α ω => aux_sym_387 (aux_sym_7287 K dep τ z) R.Z (Prod.map (aux_sym_363 K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (h_step_54327.fld_2201 z fun x => R.Z x ω) α).symm
  rw [e]
  exact aux_sym_5060

theorem aux_lem_7821 : auxDef_865 := by
  intro h_step_47733 h_step_2522 h_step_18645 A n ι _ _ K dep τ hN hS R q m hg
  have hR := h_step_47733 K dep τ hN hS
  have h_step_54327 := h_step_2522 K dep τ hN hS
  refine ⟨fun l => log_le_lem_655 hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : aux_sym_4202, expDef_79 K q (fun l => m * aux_sym_74 K τ l) 2 z →
      aux_sym_10349 (auxDef_1178 g R.Z) (aux_sym_387 (aux_sym_7287 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : expDef_79 K q (fun l => m * aux_sym_74 K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((h_step_18645 K hN).2 R.Z (aux_decl_53 K dep) R.aux_sym_662 hR.card.1).2.2
        (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.aux_sym_788.aux_sym_73 β)) (aux_lem_27655 hR) (exp_le_lem_96 hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold aux_sym_10349 at hg' ⊢
      exact hg'.trans (by linarith [hN.aux_sym_10912.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : aux_sym_10349 (auxDef_1178 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (aux_sym_387 (aux_sym_7287 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact aux_lem_3261 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, aux_lem_29180 h_step_54327 key⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

theorem aux_lem_23982 : auxDef_4610 := by
  intro aux_sym_2202 aux_sym_10077 A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := aux_sym_2202 K.S P (auxDef_5215 K dep z) E hP (((aux_sym_10077 K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.aux_sym_81 P).act.hom h).app Unit ((K.S.aux_sym_283 (auxDef_5215 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.aux_sym_283 (auxDef_5215 K dep z) (G.wt dep s t) P E).step b
    rw [← AuxStruct53.aux_sym_4406, ← AuxStruct53.aux_eq_lem_22, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.aux_sym_81 P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [AuxStruct26.Hom.aux_sym_1511, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.aux_sym_81 P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [AuxStruct26.Hom.aux_eq_lem_2067, ihx, ihy]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_lem_27846 : auxDef_3273 := by
  intro aux_sym_6500 aux_sym_9492 aux_sym_5956 aux_sym_2777 _ aux_sym_7655 aux_sym_4745 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have h_step_9445 := a.aux_sym_5421 N s t y hN hst hrp
  have hmid : K.aux_sym_7899 y := (aux_sym_2777 K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_step_17052 := (aux_sym_6500 K.S a.F).rep _ _ y _ _ _ hrp.2
  have h_step_46043 : K.S.auxDef_12039 a.F y (N * K.aux_sym_5656 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_step_17052
    exact h_step_17052
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_5952 := hK.aux_lt_lem_956
  have aux_sym_6910 := hK.aux_le_lem_6335
  have aux_sym_10327 := hK.aux_lt_lem_457 10
  have h_step_55551 := hK.aux_lt_lem_457 40
  have h_step_48083 := hK.aux_lt_lem_457 50
  have he0 : 0 ≤ (N : ℝ) * K.aux_sym_5656 50 := mul_nonneg (Nat.cast_nonneg N) h_step_48083.le
  have htop := a.top y (N * K.aux_sym_5656 50) hmid he0 h_step_46043
  unfold AuxStruct6.logDef_120 at htop
  have aux_sym_9871 := ((aux_sym_7655 K hK).2 a.F a.aux_sym_10777 a.aux_sym_662 (aux_sym_9492 K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.aux_le_lem_7539 (show 10 <        59 by norm_num)
  have h_step_14260 := (aux_sym_4745 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) aux_sym_9871 hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : aux_sym_2804 y.aux_sym_2728 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.aux_sym_5656 50 := by
    have hw := ((aux_sym_5956 K dep τ hK hS).nnreal_fld_5 N s t hst).1
    have := (abs_le.1 h_step_14260).2
    linarith
  have hQe : (K.Q : ℝ) * K.aux_sym_5656 10 = K.aux_sym_5656 9 := hK.aux_eq_lem_13852 9
  have h_step_41027 : (K.Q : ℝ) ^ 11 * K.aux_sym_5656 50 = K.aux_sym_5656 39 := hK.aux_eq_lem_9808 (by norm_num)
  have h_step_28278 : K.aux_sym_5656 50 ≤ K.lam := by
    have := hK.aux_le_lem_9100 (show 0 ≤ 50 by norm_num)
    rwa [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at this
  have aux_sym_6475 := hK.aux_le_lem_760 (show 9 < 10 by norm_num)
  have h_step_43622 := hK.aux_le_lem_760 (show 9 < 39 by norm_num)
  have h_step_44269 := hK.aux_le_lem_760 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) aux_sym_5952.le) (zero_le_one.trans aux_sym_6910)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 aux_sym_6910
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 aux_sym_5952.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.aux_sym_5656 10 * K.J * aux_sym_2804 y.aux_sym_2728 ≤
      K.aux_sym_5656 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.aux_sym_5656 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg aux_sym_10327.le aux_sym_5952.le)
  have a2 : K.aux_sym_5656 10 * K.J * (N * K.aux_sym_5656 50) ≤ K.aux_sym_5656 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.aux_sym_5656 10 * K.J * (N * K.aux_sym_5656 50) = (K.aux_sym_5656 10 * K.J * N) * K.aux_sym_5656 50 := by ring
      _ ≤ (K.aux_sym_5656 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left h_step_28278 (mul_nonneg (mul_nonneg aux_sym_10327.le aux_sym_5952.le) (Nat.cast_nonneg N))
      _ = K.aux_sym_5656 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.aux_sym_5656 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.aux_sym_5656 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have aux_sym_6438 : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.aux_sym_5656 50) =
      K.aux_sym_5656 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← h_step_41027]; ring
  have aux_sym_6135 : K.aux_sym_5656 40 * K.J ≤ K.aux_sym_5656 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 h_step_55551.le
  have h_step_54903 := mul_le_mul_of_nonneg_right aux_sym_6475 hP0
  have h_step_35596 := mul_le_mul_of_nonneg_right h_step_43622 hP0
  have h_step_39169 := mul_le_mul_of_nonneg_right h_step_44269 hP0
  have aux_sym_1136 := mul_nonneg (hK.aux_lt_lem_457 9).le hP0
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_lem_6372 : auxDef_2028 := by
  intro aux_sym_1785 aux_sym_798 aux_sym_5381 A n ι _ _ K dep τ a hK _ w x b hx h_step_14260 hD
  have aux_sym_9774 := aux_sym_798 K hK
  have aux_sym_10087 := aux_sym_5381 K hK a.F (K.aux_sym_6674 (AuxStruct196 dep))
  have SL := aux_sym_1785 K.S a.F
  obtain ⟨h_step_36575, hL2, h_step_25146, h_step_4030⟩ := hK.aux_le_lem_3465
  set L : ℕ := ⌈K.aux_sym_5656 4⌉₊
  have hx1 : K.AuxNs1457 1 x := hx.1
  obtain ⟨hfin, aux_sym_9320, h_step_14152⟩ := hx1
  obtain ⟨⟨hrf, h_step_32379, h_step_16192⟩, hrn, -, c, hc1, aux_sym_514, h_step_26491⟩ :=
    K.S.aux_sym_8186.twist.aux_sym_6851 a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.aux_sym_10069 hfin aux_sym_9320 h_step_25146
  set r := AuxNs1028.AuxNs6111.aux_sym_5108 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have aux_sym_4352 : K.AuxNs1457 2 r := by
    unfold aux_sym_190.AuxNs1457
    refine ⟨hrf, h_step_32379.mono (by omega), ?_⟩
    have h0 := hK.aux_lt_lem_780
    push_cast at h_step_14152 ⊢
    linarith
  have h_step_15018 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.fld_374.trans (Nat.le_self_pow (by norm_num) _))
  have h_step_8966 : K.aux_sym_7899 r := aux_sym_9774.mid 2 r aux_sym_4352 h_step_15018
  have h_step_6162 := aux_sym_10087.aux_sym_1785 w x (K.aux_sym_5656 60) 100 1 hx
  have h_step_15399 := SL.comp x (K.aux_sym_5656 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (AuxNs6111.nnrealDef_176 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (AuxNs6111.of_nnreal_lem_246 _ _) (AuxNs6111.of_nnreal_lem_459 _ _) h_step_6162
  have hπ := hK.aux_sym_10912.1
  have hμ := hK.aux_le_lem_9047
  have h_step_33051 := hK.aux_le_lem_73 10
  have h_step_47814 : K.S.auxDef_12039 a.F r (K.aux_sym_5656 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ h_step_15399 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.aux_sym_5656 60) h_step_8966 (hK.aux_lt_lem_457 60).le h_step_47814
  have aux_sym_5952 := hK.aux_lt_lem_956
  have aux_sym_6910 := hK.aux_le_lem_6335
  have h_step_17263 : 0 ≤ K.lam * K.J := by positivity
  have aux_sym_1340 : (K.Q : ℝ) * K.aux_sym_5656 10 = K.aux_sym_5656 9 := hK.aux_eq_lem_13852 9
  have h_step_48599 : (K.Q : ℝ) ^ 11 * K.aux_sym_5656 60 = K.aux_sym_5656 49 := hK.aux_eq_lem_9808 (a := 11) (i := 49) (j := 60) rfl
  have aux_sym_8291 : K.aux_sym_5656 4 * K.aux_sym_5656 4 = K.aux_sym_5656 8 * K.lam := aux_sym_190.AuxNs2514.aux_eq_lem_7133 (K := K) 4 4
  have aux_sym_5592 := hK.aux_le_lem_760 (i := 9) (j := 40) (by norm_num)
  have h_step_46207 := hK.aux_le_lem_760 (i := 9) (j := 49) (by norm_num)
  have aux_sym_5558 := hK.aux_le_lem_760 (i := 8) (j := 9) (by norm_num)
  have aux_sym_2364 := hK.aux_lt_lem_457 4
  have h_step_6081 := hK.aux_lt_lem_457 10
  have h_step_21628 := hK.aux_lt_lem_457 40
  have t1 : K.aux_sym_5656 10 * K.J * aux_sym_2804 r.aux_sym_2728 ≤ K.aux_sym_5656 9 * (K.lam * K.J) := by
    calc K.aux_sym_5656 10 * K.J * aux_sym_2804 r.aux_sym_2728 ≤ K.aux_sym_5656 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_step_14260) (by positivity)
      _ = (K.Q * K.aux_sym_5656 10) * (K.lam * K.J) := by ring
      _ = K.aux_sym_5656 9 * (K.lam * K.J) := by rw [aux_sym_1340]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.aux_sym_5656 60 = K.aux_sym_5656 49 * (K.lam * K.J) := by
    rw [← h_step_48599]; ring
  have aux_sym_9222 : K.aux_sym_5656 40 * K.J ≤ K.aux_sym_5656 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left aux_sym_6910 (mul_nonneg h_step_21628.le aux_sym_5952.le)
    nlinarith
  have aux_sym_8421 : K.aux_sym_5656 49 * (K.lam * K.J) + K.aux_sym_5656 40 * (K.lam * K.J) ≤ K.aux_sym_5656 9 * (K.lam * K.J) := by
    nlinarith
  have aux_sym_9739 : 4 * (K.aux_sym_5656 9 * (K.lam * K.J)) ≤ K.aux_sym_5656 8 * (K.lam * K.J) := by nlinarith
  have aux_sym_6355 : -A.logDef_120 a.q a.Λ r + A.logDef_120 a.q a.Λ x ≤ K.aux_sym_5656 8 * (K.lam * K.J) := by
    have hD' : A.logDef_120 a.q a.Λ x ≤ 2 * (K.aux_sym_5656 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast aux_sym_514
    linarith [Int.floor_le b]
  · by_contra! hlt
    have h_step_22485 : (0 : ℝ) < L := by exact_mod_cast h_step_25146
    have h1 : (L : ℝ) * A.AuxNs3026 a.q a.Λ (x.step c) < (L : ℝ) * (-(K.aux_sym_5656 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt h_step_22485
    have h2 : (L : ℝ) * (-(K.aux_sym_5656 4 * K.J)) ≤ K.aux_sym_5656 4 * (-(K.aux_sym_5656 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_step_36575 (by nlinarith)
    have h3 : K.aux_sym_5656 4 * (-(K.aux_sym_5656 4 * K.J)) = -(K.aux_sym_5656 8 * (K.lam * K.J)) := by
      rw [show K.aux_sym_5656 4 * (-(K.aux_sym_5656 4 * K.J)) = -((K.aux_sym_5656 4 * K.aux_sym_5656 4) * K.J) by ring, aux_sym_8291]; ring
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
