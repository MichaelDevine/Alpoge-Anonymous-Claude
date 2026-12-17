module
public import Proofs.Measure.MeasureMatrixDetDefs7
public import Proofs.Topology.PrimeTendstoEventuallyLe4
import Proofs.Measure.MeasurePolyMatrixLe10
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Topology.TendstoEventuallyNhds25

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1028.AuxNs2304
theorem aux_lem_24844 {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} (hG : d.logNnrealFinsetDef C) {k : ℕ} (hk : 2 ≤ k)
    (E : aux_sym_279.AuxNs3693 A k) (off : E.aux_sym_10349 (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.aux_sym_10349 (aux_sym_154 (ℓ, 1)) → A.AuxNs1526 z' → aux_sym_10033.AuxNs2652 z' ρ →
      aux_sym_10020.aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_2728 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1))) * aux_sym_10020.aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_2728 -
        2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.aux_sym_347 (aux_sym_154 (ℓ, 1))) ((A.pl ℓ).aux_sym_344 z') := by
  obtain ⟨τ₀, hτ, hsum, hb⟩ := hG E off; refine ⟨τ₀, hτ, hsum, fun ℓ z' ρ hoff hz hρ => ?_⟩
  have key := hb ℓ ℓ z' ρ (by exact_mod_cast ℓ.prop.ne_zero) (by simpa [aux_sym_154] using hoff) hz hρ
  have hct := aux_sym_10033.aux_sym_1771 A.mass E.toAuxStruct29 hk 1 (by simp) (by simpa [aux_sym_154] using off) k
    (by rw [NNReal.coe_natCast]; linarith) (by exact_mod_cast (by omega : k ≠ 0)) z' ρ hρ
  have hd := aux_sym_6440.dist_le_lem_184 (L := A.M.Sub Unit) A.mass z' ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1)))
  rw [aux_sym_6440.eq_of_nnreal_lem_268] at hd
  simp only [padicValInt_self, aux_sym_154, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    one_smul, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    neg_zero, NNReal.coe_natCast] at key hct hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd (aux_sym_10020.aux_sym_6881 (E.aux_sym_347 (0, 1)).aux_sym_2728)]

variable {R : AuxNs6363} {S : AuxStruct10 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683}
  {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.AuxNs4071 Z α γ w k N a)

theorem aux_lem_4366 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).aux_sym_10349 (aux_sym_154 (s, 1)) := by
  refine ⟨by simp [aux_sym_154], fun v h => hs v ?_⟩
  simp [aux_sym_10033.AuxStruct29.aux_sym_378, (F.E i).cast, F.aux_sym_9587, aux_sym_154, aux_sym_9362] at h
  exact_mod_cast (by linarith : (s : ℚ) = N v)

theorem eventually_filter_le_lem_52 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).aux_sym_5734 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).aux_sym_5734) ≤ R.J i ^ 4 := by
  have aux_sym_5952 := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO.comp_tendsto
    (AuxNs6363.tendsto_filter_lem_9 (R := R))
  have rr := aux_le_lem_46 (((AuxNs2793.filter_lem_6 (fun _ => by positivity)
    ((AuxNs2793.filter_lem_14 S).const_mul_left ((2 * a : ℝ≥0) : ℝ)) 0).const_mul_left k))
  refine eventually_filter_le_lem_5 ((IsBigO.fun_sum fun v _ => (filter_lem_3 ?_).trans aux_sym_5952).add
    (.of_bound (|S.c₀| * (2 * F.H)) ?_))
  · simpa only [F.z] using (F.rep.aux_sym_192 (F.g v)).1.1
  filter_upwards [rr, AuxNs2793.aux_le_lem_4201 R] with i hr aux_sym_5952
  have e : ((F.E i).aux_sym_5734 : ℝ) ≤ R.J i := by simpa [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range] using hr
  have aux_sym_7933 := Real.log_natCast_nonneg (2 * (F.E i).H * (F.E i).aux_sym_5734); push_cast at aux_sym_7933
  have l1 : Real.log (2 * (F.E i).H * (F.E i).aux_sym_5734) ≤ 2 * F.H * R.J i := by
    rw [F.aux_sym_7207]; exact (Real.log_le_self (by positivity)).trans (by gcongr)
  rw [Function.comp_apply, norm_mul, norm_mul, Real.norm_of_nonneg aux_sym_7933, norm_pow, Real.norm_natCast,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e 2)
    (abs_nonneg S.c₀)) l1 aux_sym_7933 (by positivity)]

theorem eventually_filter_le_lem_103 (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F}
    (hy₀ : S.aux_sym_96 y₀ x₀.1) (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).aux_sym_347 (aux_sym_154 (0, 1))) :
    R.AuxNs4317 fun P => ∀ (x : S.X) (y : ℕ → S.A.M.F), S.aux_sym_96 y x.1 →
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (P i, 1))) →
      aux_sym_2804 x₀ ^ 2 / k - dist (S.aux_decl_133 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * aux_sym_2804 x₀ ≤
        (S.aux_sym_195 (.fin P)).aux_sym_5047 x ((S.aux_sym_195 (.fin P)).ν (S.aux_decl_133 a (S.K Z w))) := by
  choose τ h_step_31128 h_step_52148 h_step_47604 using fun i => aux_lem_24844 S.hA.aux_sym_2126 hk (F.E i)
    (by simpa [aux_sym_154] using aux_lem_4366 F (fun v => (hN v).ne') i)
  have small := R.eventually_le_of_filter_log_lem τ (.of_forall h_step_31128) (by
    filter_upwards [eventually_filter_le_lem_52 F] with i hi s using (h_step_52148 i s).trans hi)
  obtain ⟨ρ, hint, hρ⟩ := F.rep.1.range; obtain ⟨y', hy', -, aux_sym_3679, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have aux_sym_8270 := hy₀.tendsto_nhds_lem_254.2.1
  have aux_sym_9322 : Tendsto (fun i => dist (F.aux_sym_9820 i) ((k : ℝ≥0)⁻¹ • y₀ i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist (S.aux_decl_133 a (S.K Z w)).1 ((k : ℝ≥0)⁻¹ • x₀.1))) :=
    (F.rep.tendsto_nhds_lem_268 hy').congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((dist_dist_dist_le_right _ _ _).trans (aux_sym_3679 i)) (by simp))
    (tendsto_const_nhds.div_atTop (AuxNs2793.aux_sym_9372 S) :
      Tendsto (fun i => (2 : ℝ) / S.lam i) _ _))
  refine ((AuxNs6363.eventually_filter_eq_lem_15 small).aux_decl_400 AuxNs6363.aux_lem_22127).mono
    fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy h_step_49800 => ?_
  have err : Tendsto (fun i => 2 * ρ i * τ i (ℓ i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by have := h_step_31128 i (ℓ i); positivity) ?_
      (tendsto_nhds_lem_193 S 2)
    filter_upwards [hℓ, aux_le_lem_46 hρ, AuxNs2793.aux_le_lem_4201 R] with i hi h_step_16697 aux_sym_5952
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : R.J i * (1 / R.J i ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    nlinarith [h_step_31128 i (ℓ i), mul_le_mul h_step_16697 hi.2 (h_step_31128 i (ℓ i)) (by linarith)]
  have left := (((aux_sym_8270.pow 2).div_const (k : ℝ)).sub (aux_sym_9322.mul aux_sym_8270)).sub err; rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_nhds_of_eventually_lem_13 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, h_step_49800, e₀] with i hi hyi he
  have := h_step_47604 i (ℓ i) (F.aux_sym_9820 i) (ρ i)
    (aux_lem_4366 F (fun v => by have := hN v; omega) i) (F.rep.1.fin i) (hint i)
  rw [← he] at this; rw [hyi, hi.1]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)); ring

end aux_sym_4249.AuxNs1028.AuxNs2304
