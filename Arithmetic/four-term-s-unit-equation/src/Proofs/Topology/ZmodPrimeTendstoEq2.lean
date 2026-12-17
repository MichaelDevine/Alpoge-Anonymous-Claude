module
public import Proofs.Measure.MeasureTendstoEventuallyDefs2
import Proofs.Measure.MeasureDetPrimeNe
import Proofs.Metric.AlgHomZmodPrimeInjective
import Proofs.Measure.MeasureZmodTendsto3

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs3623
open AuxNs1028 aux_sym_10020

theorem aux_sym_10508 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : AuxNs1028.aux_sym_127 n κ a = AuxNs1028.aux_sym_127 n 1 a * κ := by
  simp only [AuxNs1028.aux_sym_127, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_eq_lem_14774 {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    aux_sym_2804 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ n 1 x y * a y) * κ := by
  rw [← aux_sym_2604, h.gram E a a hE]
  simp only [Finset.sum_mul, AuxNs647.aux_lem_5700 σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem of_zmod_dist_lem_5 {ζ ζ' : AuxNs5297 W n} {κ κ' e δ r : ℝ} {α γ : σ} (aux_sym_8036 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (aux_sym_3679 : ∀ E : σ → aux_sym_1797 → ZMod (p ^ n), (AuxNs2909 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → aux_sym_1797 → ZMod (p ^ n), (AuxNs2909 fun ω α => E α ω) → aux_sym_2804 (ζ E a) ≤ r)
    (h : aux_sym_2011 ζ κ α γ a k e) :
    aux_sym_2011 ζ' κ' α γ a k (e + (AuxNs1028.aux_sym_127 n 1 (fun j => a (α, j)) - AuxNs1028.aux_sym_127 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, AuxNs2909 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using AuxNs4032.aux_lem_15142 hE aux_sym_8036 isUnit_one (N v)
  have test := AuxNs4032.aux_lem_15142 hE aux_sym_8036 hβ χ
  have inj : Function.Injective fun v => algHomZmodDef_7 (zmodDef_112 (N v)) := AuxNs4032.aux_injective_lem_13.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (aux_sym_3679 E hE)
  have hr : 0 ≤ r := (aux_sym_6881 _).trans (size E hE)
  have aux_sym_6024 : ∀ E : σ → aux_sym_1797 → ZMod (p ^ n), (AuxNs2909 fun ω α => E α ω) → aux_sym_2804 (ζ' E a) ≤ aux_sym_2804 (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [aux_sym_3679 E hE, show dist (ζ E a) 0 = aux_sym_2804 (ζ E a) from rfl])
  obtain ⟨aux_sym_10973, bound⟩ := dist_sum_le_lem_23 W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algHomZmodDef_7 s)
  have h_step_39376 := aux_sym_10973.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (aux_sym_3679 _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_step_39376 bound'
  set h := aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algHomZmodDef_7 s)
  set h' := aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algHomZmodDef_7 s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : aux_sym_6129 h w - aux_sym_6129 h w' ≤ k * r * δ := (dist_le_lem_5 h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ aux_sym_3679 _ test) dist_nonneg (by positivity))
  have second : aux_sym_6129 w' h - aux_sym_6129 w' h' ≤ (r + δ) * (k * δ) := (dist_le_lem_5 w' h h').trans
    (mul_le_mul ((aux_sym_6024 _ test).trans (by linarith [size _ test])) h_step_39376 dist_nonneg (by positivity))
  have square : aux_sym_2804 (ζ' E a) ^ 2 ≤ aux_sym_2804 (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (aux_sym_6881 _) (aux_sym_6024 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [aux_sym_876 w' h, aux_sym_876 w' h'] at second
  rw [aux_sym_10508 n κ, aux_sym_10508 n κ] at main
  rw [aux_sym_10508 n κ', aux_sym_10508 n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : AuxNs6363} (S : AuxStruct10 R) {ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (S.A.res p.2) R.n}

abbrev zmodEventuallyDistDef (ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterComapDef, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), AuxNs2909 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem zmod_eventually_le_of_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterComapDef,
    ∀ E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n), (AuxNs2909 fun ω α => E α ω) → aux_sym_2804 (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3).const_mul g).eventually_le_const (lt_add_one _), S.aux_sym_9699,
    AuxNs647.aux_sym_9855 (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← aux_eq_lem_14774 hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem eventually_of_tendsto_nhds_lem_2 {aux_sym_4428 : ℕ → ℝ} (lim : Tendsto (fun i => aux_sym_4428 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (aux_sym_3679 : zmodEventuallyDistDef S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (aux_sym_8036 : α ≠ γ) (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterComapDef, aux_sym_2011 (ζ p) (aux_sym_4428 p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := zmod_eventually_le_of_nnreal_lem S a
  set t := ∑ q, (a q : ℝ)
  set m := AuxNs1028.aux_sym_127 R.n 1 (fun j => a (α, j)) - AuxNs1028.aux_sym_127 R.n 1 fun j => a (γ, j)
  have aux_sym_4326 : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const aux_sym_4326).and self_mem_nhdsWithin).exists
  have aux_sym_7170 := ((S.tendsto_nhds_fld_2.sub lim).const_mul m).comp R.tendsto_filter_lem_3
  rw [sub_self, mul_zero] at aux_sym_7170
  filter_upwards [S.aux_sym_3671 α γ a k _ aux_sym_8036 ha aux_sym_4326, aux_sym_3679 x hx, size, aux_sym_7170.eventually_le_const aux_sym_4326, AuxNs647.aux_sym_9855 (S := S)]
    with p aux_sym_6542 aux_sym_3679 size aux_sym_7170 pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (of_zmod_dist_lem_5 aux_sym_8036 (fun E => aux_sym_3679 E a) size aux_sym_6542 E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at aux_sym_7170
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem dist_of_zmod_eventually_lem_2 (aux_sym_3679 : zmodEventuallyDistDef S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [aux_sym_3679 ε hε, hE] with p aux_sym_3679 hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (aux_sym_3679 (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem dist_of_zmod_eventually_lem (aux_sym_3679 : zmodEventuallyDistDef S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (dist_of_zmod_eventually_lem_2 aux_sym_3679 hE j))

end aux_sym_4249.AuxNs4096.AuxNs3623
