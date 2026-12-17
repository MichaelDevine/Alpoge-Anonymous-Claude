import Proofs.General.ExpLogNnrealLe5
import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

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
    |(z (G.aux_sym_788.aux_sym_73 β) I : ℝ)| * Real.exp (aux_decl_53 K dep τ (Sum.inr (β, true)) + K.aux_sym_10236) ≤
      Real.exp (aux_decl_53 K dep τ (aux_sym_363 K dep τ (β, false)) - K.aux_sym_90 I) := by
  have hX : aux_decl_53 K dep τ (Sum.inr (β, true)) = K.aux_sym_10236 := rfl
  have hW : aux_decl_53 K dep τ (aux_sym_363 K dep τ (β, false)) = K.aux_sym_1296 + (top K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L :=
    hR.fld_2521 β _ le_rfl
  have htop := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hR.top_mem (G.aux_sym_788.aux_sym_73 β)).1) hN.aux_sym_9473.le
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
      2 * (((q : ℕ) : ℝ) ^ (m * aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I)) :=
    (hz (G.aux_sym_788.aux_sym_73 β) I).trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hN.aux_le_lem_5242 _ I)) (by positivity)) (by positivity) (by norm_num))
  have h2 : (2 : ℝ) ≤ Real.exp K.aux_sym_10236 := by linarith [Real.add_one_le_exp K.aux_sym_10236]
  calc |(z (G.aux_sym_788.aux_sym_73 β) I : ℝ)| * Real.exp (K.aux_sym_10236 + K.aux_sym_10236)
      ≤ Real.exp K.aux_sym_10236 * (Real.exp ((aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I)) * Real.exp (K.aux_sym_10236 + K.aux_sym_10236) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right aux_sym_5406 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.aux_sym_10236 + (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) * K.L + (K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I) +
          (K.aux_sym_10236 + K.aux_sym_10236)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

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
    · obtain ⟨g, hg'⟩ := ((h_step_18645 K hN).2 R.Z (aux_decl_53 K dep τ) R.aux_sym_662 hR.card.1).2.2
        (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.aux_sym_788.aux_sym_73 β)) (aux_lem_27655 hR) (fun _ => le_rfl) (exp_le_lem_96 hN hR hg hz)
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
  refine ⟨fun l hl => funext fun I => hN.eq_zero_of_exp_lem_2 (c := (2 : ℕ)) (I := I) (log_lt_of_nnreal_lem_2 hN hR hg hl)
    (by norm_num) ?_, key, aux_lem_29180 h_step_54327 key⟩
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]
  exact hz l I

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
