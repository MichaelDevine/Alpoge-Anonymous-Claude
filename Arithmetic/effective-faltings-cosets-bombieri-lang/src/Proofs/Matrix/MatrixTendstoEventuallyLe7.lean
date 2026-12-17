module

public import Proofs.Measure.MeasureMatrixDetDefs
public import Proofs.Topology.TendstoEventuallyNhdsLe5
import Proofs.Measure.MeasurePolyMatrixLe5
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegralDefs
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Topology.TendstoEventuallyNhds11

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
namespace AuxNs2304

theorem aux_lem_24844 {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} (hG : d.logNnrealFinsetDef C) {k : ℕ} (hk : 2 ≤ k) (E : aux_sym_279.AuxNs3693 A k)
    (off : E.aux_sym_10349 (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.aux_sym_10349 (aux_sym_154 (ℓ, 1)) → A.AuxNs1526 z' → aux_sym_10033.AuxNs2652 z' ρ →
      aux_sym_10020.aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_2728 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1))) * aux_sym_10020.aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_2728 - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.aux_sym_347 (aux_sym_154 (ℓ, 1))) ((A.pl ℓ).aux_sym_344 z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ h_step_28048 fin int => ?_⟩
  simp only [aux_sym_154, Int.cast_zero, Int.cast_one] at h_step_28048 ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) h_step_28048 fin int
  have aux_sym_1771 := aux_sym_10033.aux_sym_1771 A.mass E.toAuxStruct29 hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := aux_sym_6440.dist_le_lem_184 (A.pl ℓ).aux_sym_1852 z' ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (0, 1))
  rw [aux_sym_6440.eq_of_nnreal_lem_268] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at aux_sym_1771
  linarith [mul_le_mul_of_nonneg_right short (aux_sym_10020.aux_sym_6881 (E.aux_sym_347 (0, 1)).aux_sym_2728)]

variable {R : AuxNs6363} {S : AuxStruct10 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.AuxNs4071 Z α γ w k N a)

theorem aux_lem_4366 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).aux_sym_10349 (aux_sym_154 (s, 1)) := by
  refine ⟨fun e => by simpa [aux_sym_154] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).aux_sym_378 v (aux_sym_154 (s, 1)) = (s - N v : ℤ) := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, (F.E i).cast, F.aux_sym_9587, aux_sym_9362, aux_sym_154, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem eventually_filter_le_lem_52 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).aux_sym_5734 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).aux_sym_5734) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto AuxNs6363.tendsto_filter_lem_9).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((filter_lem_3 F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.aux_eq_lem_5493 _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).aux_sym_5734 : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := AuxNs2793.filter_lem_6 (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((AuxNs2793.filter_lem_14 S).const_mul_left _) 0
    refine .of_bound' ((aux_le_lem_46 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).aux_sym_5734)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).aux_sym_5734 : ℝ) = (2 * F.H * (F.E i).aux_sym_5734 : ℕ) := by norm_cast
    rw [F.aux_sym_7207, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine eventually_filter_le_lem_5 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem eventually_filter_le_lem_103 (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.aux_sym_96 y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).aux_sym_347 (aux_sym_154 (0, 1))) : R.AuxNs4317 fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.aux_sym_96 y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (P i, 1))) →
      aux_sym_2804 x₀ ^ 2 / k - dist (S.aux_decl_133 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * aux_sym_2804 x₀ ≤
        (S.aux_sym_195 (.fin P)).aux_sym_5047 x ((S.aux_sym_195 (.fin P)).ν (S.aux_decl_133 a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    aux_lem_24844 S.hA.aux_sym_2126 hk (F.E i) (by simpa [aux_sym_154] using aux_lem_4366 F (fun v => (hN v).ne') i)
  have small := R.eventually_le_of_filter_log_lem τ₀ (.of_forall nonneg) ((eventually_filter_le_lem_52 F).mono fun i hi s => (sum i s).trans hi)
  refine ((AuxNs6363.eventually_filter_eq_lem_15 small).aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, aux_sym_3679, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (aux_sym_2804 x₀)) := hy₀.tendsto_nhds_lem_254.2.1
  have aux_sym_10411 := (AuxStruct10.aux_sym_96.tendsto_nhds_lem_155 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (AuxNs2793.aux_sym_9372 S))
  have left := (((norm.pow 2).div_const k).sub (aux_sym_10411.mul norm)).sub (tendsto_nhds_lem_193 S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_nhds_of_eventually_lem_13 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, aux_le_lem_46 hρ, AuxNs2793.aux_le_lem_4201 R] with i ⟨eq, hτ⟩ e e₀ h₁ aux_sym_5952
  have main := law i (ℓ i) (F.aux_sym_9820 i) (ρ i) (aux_lem_4366 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ aux_sym_5952 two_ne_zero
  have aux_sym_9805 := mul_le_mul_of_nonneg_right ((dist_triangle (F.aux_sym_9820 i) (y' i) _).trans (add_le_add le_rfl (aux_sym_3679 i)))
    (aux_sym_10020.aux_sym_6881 (y₀ i).aux_sym_2728)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := aux_sym_10020.aux_sym_2804 (y₀ i).aux_sym_2728 ^ 2 / k -
    (dist (F.aux_sym_9820 i) (y' i) + 2) * aux_sym_10020.aux_sym_2804 (y₀ i).aux_sym_2728 - 2) (by linarith) (by positivity))
  ring

end AuxNs2304
end aux_sym_4249.AuxNs1028
