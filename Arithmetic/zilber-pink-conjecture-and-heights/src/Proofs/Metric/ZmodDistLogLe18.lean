module
public import Proofs.Finset.ExpLogNnreal12
public import Proofs.Measure.MeasureDistLogLe22
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs1641

theorem dist_le_lem_220 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) (y : aux_sym_6440 𝔏) {n n' : v.T.toAuxStruct262.X}
    (hn : v.aux_sym_10069 n = 0) (hn' : v.aux_sym_10069 n' = 0) : |v.b y n - v.b y n'| ≤ aux_sym_2804 y.aux_sym_2728 * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.aux_sym_1544 0 0 y m
    simpa [aux_sym_10020.nnreal_eq_zero_lem_2] using this
  have h := (v.dist_nnreal_eq_zero_lem y 0).2.2.2.2 n n' hn hn'
  simpa [h0, aux_sym_6440.aux_eq_zero_lem_1335, aux_sym_10020.aux_sym_2804] using h

theorem dist_le_lem_108 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) (y y' : aux_sym_6440 𝔏) {n : v.T.toAuxStruct262.X}
    (hn : v.aux_sym_10069 n = 0) : |v.b y n - v.b y' n| ≤ dist y.aux_sym_2728 y'.aux_sym_2728 * dist n AuxNs423.o := by
  have h := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o hn v.aux_eq_zero_lem_1065
  simpa [v.aux_eq_zero_lem_492] using h

theorem log_card_le_lem_107 {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := log_card_le_lem_33 aux_sym_5944 c₀
  have hp0 : 0 ≤ aux_sym_297 (fun ω => Z ω ≠ c₀) := by unfold aux_sym_297; positivity
  have hp1 := aux_sym_1069.aux_sym_607 (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := aux_sym_297 fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end AuxNs1641

theorem le_of_dist_log_lem_2 (w : AuxNs1686) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : aux_sym_1797 → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : auxDef_4947) (pB aux_sym_861 J₀ : w.A.M.F) (β : ℝ≥0) {T τ h_step_22525 h_step_17793 K : ℝ}
    (hτ : aux_sym_297 (fun ω => aux_decl_574 γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (aux_sym_5952 : (β : ℝ) * aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 V) J₀ - K ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 V) (β • pB))
    (h_step_34892 : dist ((w.A.pl ℓ).aux_sym_344 (β • pB)) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) ≤ h_step_22525)
    (hshift : dist ((w.A.pl ℓ).aux_sym_344 (β • (γ • aux_sym_861))) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) ≤ h_step_17793) :
    (β : ℝ) * aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 V) J₀ - (K + √T * (h_step_22525 + h_step_17793) + 2 * aux_sym_2300 τ T * (β * aux_sym_2804 aux_sym_861)) ≤
      (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 Y') ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_47938 : ∀ {Z : aux_sym_1797 → Γ}, Loc Z → (aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_181 = 0 := fun aux_sym_5944 => (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have h_step_14260 : ∀ {Z : aux_sym_1797 → Γ}, Loc Z → aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_2728 ≤ √T := by
    intro Z aux_sym_5944
    have h1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_2728 ^ 2 = H Z := by rw [aux_sym_6440.aux_eq_lem_10909 hm, h_step_47938 aux_sym_5944, aux_eq_lem_12804 aux_sym_5944]; ring
    have h2 := AuxNs1641.log_card_le_lem_107 aux_sym_5944
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (aux_sym_6881 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ h_step_22525 := le_trans dist_nonneg h_step_34892
  have hS : 0 ≤ h_step_17793 := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).aux_sym_10069 ((w.A.pl ℓ).aux_sym_344 (β • pB)) = 0 := ((w.A.pl ℓ).dist_nnreal_eq_zero_lem (β • pB) 0).2.1
  have aux_sym_3543 : (w.A.pl ℓ).aux_sym_10069 ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) = 0 := ((w.A.pl ℓ).dist_nnreal_eq_zero_lem (β • aux_sym_861) 0).2.1
  have h_step_38136 : (w.A.pl ℓ).aux_sym_10069 ((w.A.pl ℓ).aux_sym_344 (β • (γ • aux_sym_861))) = 0 := ((w.A.pl ℓ).dist_nnreal_eq_zero_lem (β • (γ • aux_sym_861)) 0).2.1
  have s2 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 V) (β • pB) ≤ (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • pB)) := by
    have h := ((w.A.pl ℓ).dist_eq_zero_lem_4 (aux_sym_9505 w.A.toAuxStruct53 V) (β • pB)).1
    rw [aux_sym_6440.aux_eq_lem_6867 hm, h_step_47938 hV, zero_mul, sub_zero] at h
    exact h
  have aux_sym_7098 : (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • pB)) ≤ (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) + √T * h_step_22525 := by
    have h := AuxNs1641.dist_le_lem_220 (w.A.pl ℓ) (aux_sym_9505 w.A.toAuxStruct53 V) hv1 aux_sym_3543
    have h' : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V).aux_sym_2728 * dist ((w.A.pl ℓ).aux_sym_344 (β • pB)) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) ≤ √T * h_step_22525 :=
      mul_le_mul (h_step_14260 hV) h_step_34892 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • pB)) - (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)))]
  have aux_sym_9858 : (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) = (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) ((w.A.pl ℓ).aux_sym_344 (β • (γ • aux_sym_861))) := by
    have e1 := (w.A.aux_eq_lem_8588 ℓ γ (β • aux_sym_861) (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861))).2
    have e2 : w.A.toAuxStruct53.aux_sym_192 γ (aux_sym_9505 w.A.toAuxStruct53 V) = aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V) := by rw [← w.A.toAuxStruct53.aux_eq_lem_22]; exact aux_sym_7913 γ hV
    have aux_sym_7858 : γ • ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) = (w.A.pl ℓ).aux_sym_344 (β • (γ • aux_sym_861)) := by
      rw [← (w.A.aux_eq_lem_8588 ℓ γ (β • aux_sym_861) (aux_sym_9505 w.A.toAuxStruct53 V) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861))).1, w.A.toAuxStruct53.eq_of_nnreal_lem_290, ← w.A.toAuxStruct53.aux_eq_lem_22]
    rw [← e1, e2, aux_sym_7858]
  have aux_sym_4813 : (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) ((w.A.pl ℓ).aux_sym_344 (β • (γ • aux_sym_861))) ≤ (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) + √T * h_step_17793 := by
    have h := AuxNs1641.dist_le_lem_220 (w.A.pl ℓ) (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) h_step_38136 aux_sym_3543
    have h' : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)).aux_sym_2728 * dist ((w.A.pl ℓ).aux_sym_344 (β • (γ • aux_sym_861))) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) ≤ √T * h_step_17793 :=
      mul_le_mul (h_step_14260 (hV.aux_decl_574 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) ((w.A.pl ℓ).aux_sym_344 (β • (γ • aux_sym_861))) - (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)))]
  have aux_sym_2697 : (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) ≤ (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 Y') ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) + 2 * aux_sym_2300 τ T * (β * aux_sym_2804 aux_sym_861) := by
    have h := AuxNs1641.dist_le_lem_108 (w.A.pl ℓ) (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) (aux_sym_9505 w.A.toAuxStruct53 Y') aux_sym_3543
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)).aux_sym_2728 (aux_sym_9505 w.A.toAuxStruct53 Y').aux_sym_2728 ≤ 2 * aux_sym_2300 τ T :=
      le_trans (aux_sym_6440.dist_le_lem_184 hm _ _) (dist_le_of_log_card_lem_3 w.A.toAuxStruct53 (hV.aux_decl_574 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) AuxNs423.o ≤ β * aux_sym_2804 aux_sym_861 := by
      rw [(w.A.pl ℓ).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871]
      have h1 := aux_sym_6440.aux_eq_lem_10909 hm aux_sym_861
      have h2 : aux_sym_2804 aux_sym_861.aux_sym_2728 ≤ aux_sym_2804 aux_sym_861 :=
        (sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [h1]; nlinarith [sq_nonneg aux_sym_861.aux_sym_181])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * aux_sym_2300 τ T := by unfold aux_sym_2300; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (aux_decl_574 γ V)) ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)) - (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 Y') ((w.A.pl ℓ).aux_sym_344 (β • aux_sym_861)))]
  linarith

namespace AuxNs1641

theorem aux_lem_29160 (L : AuxNs1641) (aux_sym_1930 : 0 < L.n) (j : ℕ) :
    auxDef_10189 (L.auxDef_10203 j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.aux_sym_491 i ω, L.aux_sym_1100 i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have aux_sym_5944 : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [auxDef_10203, aux_sym_1850, aux_sym_5944]
  | succ j ih => simp only [auxDef_10203, aux_sym_1850, hX (L.n - (j + 1)) (by omega), ih]

theorem aux_le_lem_5222 (L : AuxNs1641) (aux_sym_1930 : 0 < L.n) (x : aux_sym_1797) : 0 ≤ L.aux_sym_7269 0 x ∧ L.aux_sym_7269 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.aux_sym_7269 0 x = ((((aux_sym_1850 (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.auxDef_10203 m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.auxDef_10203 (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem aux_eq_lem_919 (L : AuxNs1641) (aux_sym_1930 : 0 < L.n) (x : aux_sym_1797) :
    ((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) x).val : ℤ) = L.aux_sym_7269 0 x := by
  obtain ⟨h0, h1⟩ := L.aux_le_lem_5222 aux_sym_1930 x
  unfold aux_sym_4713
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end AuxNs1641

namespace AuxNs1641

theorem le_of_dist_log_lem (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) {Lp : ℕ} (t : AuxStruct14 g Lp) (L : AuxNs1641)
    {G₀ e₀ ε₀ : ℝ} (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (aux_sym_5531 : ∀ r k, w.AuxStruct96 sc.ω (L.M k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (aux_sym_1930 : 0 < L.n) (gc : ℕ → auxDef_4947)
    (aux_sym_5372 : ℕ → aux_sym_1797 → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (h_step_43800 : ∀ j < L.N, aux_sym_297 (fun ω => aux_decl_574 (gc j) (fun ω => L.aux_sym_7269 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ aux_sym_1850 (aux_sym_5372 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (h_step_36842 : ∀ j < L.N, Loc (aux_sym_5372 j))
    {h_step_22525 h_step_17793 κ : ℝ} (hκ : 0 ≤ κ)
    (h_step_34892 : dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.finsetDef_81 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_5531))
      ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) ≤ h_step_22525)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • (gc j • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)))
        ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) ≤ h_step_17793)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
      (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((aux_sym_5531 (L.n - k) k).Y (aux_sym_4713 (L.M k) (L.aux_sym_7269 k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
          (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((aux_sym_5531 L.n 0).Y (aux_sym_4713 (L.M 0) (L.aux_sym_7269 0))) -
        (g.β * (L.n * κ) + √sc.T * (h_step_22525 + h_step_17793) +
          2 * aux_sym_2300 (((L.n : ℝ) + 2) / L.u) sc.T * g.β * aux_sym_2804 (L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) ≤
      (w.A.pl L.q₀).b (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
          (((aux_sym_5372 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.fld_2271.le
  have aux_sym_2439 : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.aux_sym_7269 0) := Loc.aux_decl_1006 L.aux_sym_4795.1 (L.aux_lem_29160 aux_sym_1930 (L.n - 0))
  have hV : Loc (fun ω => (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((aux_sym_5372 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (h_step_36842 j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : aux_sym_297 (fun ω => aux_decl_574 (gc j) (fun ω => (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((aux_sym_5372 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (AuxNs325.aux_le_lem_3747 ?_) (h_step_43800 j hj)
    intro ω aux_sym_8036 heq
    apply aux_sym_8036
    simp only [aux_decl_574, Function.comp, aux_sym_1850] at heq ⊢
    have ha := L.aux_eq_lem_919 aux_sym_1930 ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (aux_sym_5372 j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have h_step_48054 : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast aux_sym_2439)
    have h_step_49658 : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have aux_sym_5952 : ((g.β.toNNReal : ℝ≥0) : ℝ) * aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
      (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((aux_sym_5531 L.n 0).Y (aux_sym_4713 (L.M 0) (L.aux_sym_7269 0))) - g.β * (L.n * κ) ≤
      aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
      (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.finsetDef_81 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_5531) := by
    rw [aux_sym_10020.eq_of_nnreal_lem_359, hβ]
    have hsum := sum_lem_175 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
      (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (aux_sym_5531 (L.n - k) k).Y (aux_sym_4713 (L.M k) (L.aux_sym_7269 k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 aux_sym_1930)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
        (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((aux_sym_5531 (L.n - k) k).Y (aux_sym_4713 (L.M k) (L.aux_sym_7269 k)))) (-κ) (fun k hk => by
        obtain ⟨aux_sym_6142, aux_sym_11025⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero aux_sym_6142) (Finset.mem_range.1 aux_sym_11025))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have h_step_12352 : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have h_step_7688 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
        (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((aux_sym_5531 L.n 0).Y (aux_sym_4713 (L.M 0) (L.aux_sym_7269 0))) - L.n * κ ≤
        aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
        (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.finsetDef_81 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_5531) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left h_step_7688 g.fld_2271.le
    linarith
  have key := le_of_dist_log_lem_2 w L.q₀ hV hY (gc j) (L.finsetDef_81 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_5531)
    (L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957) ((aux_sym_5531 L.n 0).Y (aux_sym_4713 (L.M 0) (L.aux_sym_7269 0))) g.β.toNNReal hτ hu
    h_step_48054 aux_sym_5952 h_step_34892 (hshift j hj)
  rw [hβ] at key
  linarith

end AuxNs1641
end aux_sym_9833
