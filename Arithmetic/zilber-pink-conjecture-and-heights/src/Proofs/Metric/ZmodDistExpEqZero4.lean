module
public import Proofs.Metric.ZmodDistLogLe18
public import Proofs.Metric.DistExpLogLe5
public import Proofs.Metric.DistNnrealFinsetLe14
public import Proofs.Measure.MeasureZmodFinsetLe3
public import Proofs.Finset.NnrealFinsetLe2
public import Proofs.ZMod.ZmodNnreal14
public import Proofs.General.LogLe64
public import Proofs.General.LogLe78
public import Proofs.ZMod.ZmodFinsetCard35
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem eq_zero_of_finset_lem_48 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (s : Finset σ) :
    aux_sym_4518 s (fun _ => (0 : X)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, aux_sym_10020.aux_sym_4274]

namespace AuxNs1641

theorem log_le_lem_582 (hR : zmodDistExpDef) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc sc' : AuxStruct286) (g : aux_sym_6503) (Lp : ℕ)
    (t : AuxStruct14 g Lp) (L : AuxNs1641) (G₀ e₀ ε₀ : ℝ), L.AuxNs1035 c sc' g t G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (L.N : ℝ) → (L.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β → sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < L.n →
    Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T →
    ∀ (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc'.ω (L.aux_sym_10933 k) sc'.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀)
      (aux_sym_5531 : ∀ r k, w.AuxStruct96 sc'.ω (L.M k) sc'.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k (X : aux_sym_1797 → ZMod (L.aux_sym_10933 k)), AuxNs2909 X → aux_sym_2804 ((aux_sym_6957 r k).Y X) ≤ 2 * √sc.T) →
    ∀ (n' : ℕ), L.n ≤ n' → n' ≤ 2 * L.b * L.n + L.b₀ → ∀ κ : ℝ, 0 ≤ κ → 16 * (L.n : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < L.n → -κ ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
          (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((aux_sym_5531 (L.n - k) k).Y (aux_sym_4713 (L.M k) (L.aux_sym_7269 k)))) →
    aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω =>
          (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ((aux_sym_5531 L.n 0).Y (aux_sym_4713 (L.M 0) (L.aux_sym_7269 0))) ≤ 1 / (2 * sc.T) := by
  obtain ⟨c₁, h_step_34892⟩ := dist_le_lem_331 hR
  obtain ⟨c₂, h_step_45126⟩ := dist_le_lem_109 hR
  refine ⟨max (max c₁ c₂) 3, ?_⟩
  intro w sc sc' g Lp t L G₀ e₀ ε₀ hF hT' hN1 hN2 hβ aux_sym_7719 aux_sym_1930 hT aux_sym_6957 aux_sym_5531 aux_sym_5952 n' hn hk κ hκ h_step_30688 hpos
  have hF₁ : L.AuxNs1035 c₁ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hF₂ : L.AuxNs1035 c₂ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_step_9912 : L.AuxNs1035 3 sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_51409 : (100 : ℝ) ≤ sc'.T := sc'.aux_sym_5686
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_45916 : 0 ≤ g.β := le_trans (by positivity) hβ
  have aux_sym_1386 : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  obtain ⟨gc, aux_sym_5372, aux_sym_8786, h_step_21911, h_step_43800⟩ := L.aux_lem_8330
  have hB := h_step_34892 w sc' g Lp t L G₀ e₀ ε₀ hF₁ aux_sym_6957 aux_sym_5531
  have hS : ∀ j < L.N, dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • (gc j • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)))
      ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) ≤
      2 * L.n * g.β / sc'.T + 20 * L.n * sc'.e * g.β := fun j hj =>
    h_step_45126 w sc' g Lp t (L.aux_decl_709 j hj) G₀ e₀ ε₀ (hF₂.aux_decl_709 j hj) aux_sym_6957 (gc j) (fun k hk => (aux_sym_8786 j hj).1 k hk)
  have hu3 : sc'.T ^ 3 ≤ (L.u : ℝ) := h_step_9912.fld_2973
  have h_step_4220 : (0 : ℝ) < L.u := lt_of_lt_of_le (by positivity) hu3
  have hx0 : 0 ≤ ((L.n : ℝ) + 2) / L.u := by positivity
  have h_step_14262 : ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := by
    rw [div_le_iff₀ h_step_4220]
    have h3 : (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 = sc'.T := by field_simp
    calc ((L.n : ℝ) + 2) ≤ sc'.T := hF.card_le
      _ = (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 := h3.symm
      _ ≤ (sc'.T ^ 2)⁻¹ * L.u := mul_le_mul_of_nonneg_left hu3 (by positivity)
  have hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2 := by
    refine le_trans h_step_14262 ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have h_step_29166 : 24 * (L.n : ℝ) ≤ sc.T := by
    have h_step_43530 : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      have h0 := (Real.exp_pos 1).le
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 100 := by norm_num
    have h_step_12595 : (4 : ℝ) ≤ L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (L.u : ℝ) := le_trans (by nlinarith) hu3
      have h2 : Real.log (L.u : ℝ) = L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
        simp [AuxNs1641.u, Real.log_pow]
      rw [← h2]
      exact le_trans h_step_43530 (Real.log_le_log (by norm_num) h1)
    have aux_sym_989 : 6 * L.b * L.n ≤ 2 * L.b * L.n + L.b₀ := by nlinarith [L.fld_2715, L.fld_437]
    have hlq : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_nonneg aux_sym_1386
    have h1 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) =
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_pow _ _
    have h2 : ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) ≤
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_989) hlq
    have h3 : 24 * (L.n : ℝ) ≤ ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left h_step_12595 (by positivity : (0 : ℝ) ≤ 6 * L.n)
      nlinarith
    linarith
  have h_step_35489 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc'.T := le_trans hT hTT'
  have hcop := le_of_dist_log_lem w sc' g t L aux_sym_6957 aux_sym_5531 hn hk aux_sym_1930 gc aux_sym_5372 h_step_43800
    (fun j hj => h_step_21911.1.comp fun x => x ⟨j, hj⟩) hκ hB hS hpos h_step_35489 hu
  have hq : (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n) =
      (L.q₀ : ℕ) ^ (n' - L.n) * (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n') := by
    rw [← pow_add]; congr 1; omega
  have hY' : AuxNs2909 fun ω (j : Fin L.N) => ((((aux_sym_5372 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) :=
    h_step_21911.comp (aux_lem_5835 fun _ => zmod_lem_10 hq)
  have h_step_31006 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
    rw [ZMod.card]
    refine le_trans ?_ hT
    push_cast
    exact Real.log_le_log (pow_pos (by linarith) _) (pow_le_pow_right₀ aux_sym_1386 (by omega))
  have hvol : (w.A.pl L.q₀).aux_sym_10069 ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) = 0 :=
    ((w.A.pl L.q₀).dist_nnreal_eq_zero_lem _ 0).2.1
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have aux_sym_3785 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have hsum := dist_log_le_of_card_lem w _ hvol (fun (j : Fin L.N) ω => ((((aux_sym_5372 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) hY' (by positivity) h_step_31006 hε aux_sym_3785
    (fun j => hcop j j.2)
  have hX : aux_sym_2804 (L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957) ≤ L.n * (2 * √sc.T) := by
    unfold AuxNs1641.aux_sym_6969
    have h0 := eq_zero_of_finset_lem_48 (X := w.A.M.F) (Finset.range L.n)
    calc aux_sym_2804 (aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (L.X k))
        = dist (aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (L.X k))
            (aux_sym_4518 (Finset.range L.n) fun _ => (0 : w.A.M.F)) := by rw [h0]; rfl
      _ ≤ ∑ k ∈ Finset.range L.n, dist ((aux_sym_6957 (L.n - k) k).Y (L.X k)) 0 := dist_sum_le_of_finset_lem_2 _ _ _
      _ ≤ ∑ _k ∈ Finset.range L.n, 2 * √sc.T :=
          Finset.sum_le_sum fun k hk => aux_sym_5952 _ _ _ (L.aux_lem_1620 (Finset.mem_range.1 hk))
      _ = L.n * (2 * √sc.T) := by simp
  have hD : dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) AuxNs423.o ≤
      g.β * aux_sym_2804 (L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957) := by
    rw [(w.A.pl L.q₀).dist_eq_lem_21]
    calc aux_sym_2804 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957).aux_sym_2728
        ≤ aux_sym_2804 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957) := aux_sym_6440.aux_le_lem_2853 (w.A.pl L.q₀).aux_sym_1852 _
      _ = g.β * aux_sym_2804 (L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957) := by
          rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ h_step_45916]
  have h_step_54068 : aux_sym_2300 (((L.n : ℝ) + 2) / L.u) sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have h_step_12536 : sc.T ^ 12 ≤ sc'.T ^ 2 := by
      rw [hT', ← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    apply aux_le_lem_1205 hx0 (by positivity) hu
    · calc ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := h_step_14262
        _ ≤ (sc.T ^ 12)⁻¹ := inv_anti₀ (by positivity) h_step_12536
        _ ≤ 2 * ((sc.T ^ 3)⁻¹) ^ 4 := by
            rw [inv_pow, ← pow_mul]
            have : (0 : ℝ) ≤ (sc.T ^ 12)⁻¹ := by positivity
            linarith
    · apply aux_le_lem_844 hx0 (by positivity)
      have := mul_le_mul_of_nonneg_right h_step_14262 (sq_nonneg sc'.T)
      rwa [inv_mul_cancel₀ (by positivity)] at this
  have hF0 : 0 ≤ aux_sym_2300 (((L.n : ℝ) + 2) / L.u) sc'.T := Real.sqrt_nonneg _
  exact le_of_log_lem_29 h_step_49552 hT' hN1 hN2 hβ aux_sym_7719 (Nat.cast_nonneg _) h_step_29166 h_step_30688 hF0 h_step_54068 dist_nonneg hX dist_nonneg hD
    le_rfl le_rfl hsum

end AuxNs1641
end aux_sym_9833
