module
public import Proofs.Measure.MeasureTendstoEventuallyDefs2
import Proofs.Measure.MeasureDetPrimeNe2
import Proofs.Metric.AlgHomZmodPrimeInjective2
import Proofs.Measure.MeasureZmodTendsto7

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs3623
open AuxNs1028 aux_sym_10020

theorem aux_sym_10508 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : AuxNs1028.aux_sym_127 n κ a = AuxNs1028.aux_sym_127 n 1 a * κ := by
  simp [AuxNs1028.aux_sym_127, Finset.sum_mul]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_eq_lem_14774 {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    aux_sym_2804 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ n 1 x y * a y) * κ := by
  rw [← aux_sym_10020.aux_sym_2604, h.gram E a a hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [aux_decl_156]
  split_ifs <;> ring

theorem of_zmod_dist_lem_5 {ζ ζ' : AuxNs5297 W n} {κ κ' e δ r : ℝ} {α γ : σ} (aux_sym_8036 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (aux_sym_3679 : ∀ E : σ → aux_sym_1797 → ZMod (p ^ n), (AuxNs2909 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → aux_sym_1797 → ZMod (p ^ n), (AuxNs2909 fun ω α => E α ω) → aux_sym_2804 (ζ E a) ≤ r)
    (h : aux_sym_2011 ζ κ α γ a k e) :
    aux_sym_2011 ζ' κ' α γ a k (e + (AuxNs1028.aux_sym_127 n 1 (fun j => a (α, j)) - AuxNs1028.aux_sym_127 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have key := h E N β χ s hE hN hβ hs
  beta_reduce at key ⊢
  have h_step_54047 : ∀ v, AuxNs2909 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using AuxNs4032.aux_lem_15142 hE aux_sym_8036 isUnit_one (N v)
  have h_step_47734 := AuxNs4032.aux_lem_15142 hE aux_sym_8036 hβ χ
  have hinj : Function.Injective fun v => algHomZmodDef_7 (zmodDef_112 (N v)) := fun v w hvw => hN (by
    simpa [algHomZmodDef_7, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.eq_iff] using hvw)
  set z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set z' := fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set y := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set y' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have hδ : 0 ≤ δ := dist_nonneg.trans (aux_sym_3679 E hE)
  have aux_sym_9458 : ∀ {x x' : W.M.F}, dist x' x ≤ δ → aux_sym_10020.aux_sym_2804 x ≤ r → aux_sym_10020.aux_sym_2804 x' ≤ r + δ := fun {x x'} hd hx =>
    show dist x' 0 ≤ r + δ from ((dist_triangle x' x 0).trans (add_le_add hd hx)).trans_eq (add_comm _ _)
  obtain ⟨hd, -⟩ := dist_sum_le_lem_23 W.mass p hinj z z' (algHomZmodDef_7 s)
  obtain ⟨-, hn⟩ := dist_sum_le_lem_23 W.mass p hinj z' z (algHomZmodDef_7 s)
  have hd' : dist (aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) z (algHomZmodDef_7 s)) (aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) z' (algHomZmodDef_7 s)) ≤ k * δ :=
    hd.trans ((Finset.sum_le_sum fun v _ => (dist_comm (z v) (z' v)).le.trans (aux_sym_3679 _ (h_step_54047 v))).trans_eq (by simp))
  have hn' : aux_sym_10020.aux_sym_2804 (aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) z' (algHomZmodDef_7 s)) ≤ k * (r + δ) :=
    hn.trans ((Finset.sum_le_sum fun v _ => aux_sym_9458 (aux_sym_3679 _ (h_step_54047 v)) (size _ (h_step_54047 v))).trans_eq (by simp [mul_add]))
  have q₁ := aux_sym_10020.dist_le_lem_38 (aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) z (algHomZmodDef_7 s)) (aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) z' (algHomZmodDef_7 s)) y 0
  have q₂ := aux_sym_10020.dist_le_lem_38 (aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v))) z' (algHomZmodDef_7 s)) 0 y y'
  simp only [aux_sym_10020.aux_eq_zero_lem_235, aux_sym_10020.aux_eq_zero_lem_1076, sub_zero, add_zero] at q₁ q₂
  change _ ≤ _ * aux_sym_10020.aux_sym_2804 y at q₁
  change _ ≤ aux_sym_10020.aux_sym_2804 _ * _ at q₂
  have hy : aux_sym_10020.aux_sym_2804 y ≤ r := size _ h_step_47734
  have h_step_17688 : dist y y' ≤ δ := (dist_comm y y').le.trans (aux_sym_3679 _ h_step_47734)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hr : 0 ≤ r := (aux_sym_10020.aux_sym_6881 _).trans hy
  have m₁ := mul_le_mul hd' hy (aux_sym_10020.aux_sym_6881 _) (mul_nonneg hk hδ)
  have m₂ := mul_le_mul hn' h_step_17688 dist_nonneg (mul_nonneg hk (by linarith))
  have u := size E hE
  have u' := aux_sym_9458 (aux_sym_3679 E hE) u
  have aux_sym_10153 : |aux_sym_10020.aux_sym_2804 (ζ' E a) - aux_sym_10020.aux_sym_2804 (ζ E a)| ≤ δ := (abs_dist_sub_le _ _ 0).trans (aux_sym_3679 E hE)
  rw [abs_le] at aux_sym_10153
  have sq : aux_sym_10020.aux_sym_2804 (ζ' E a) ^ 2 - aux_sym_10020.aux_sym_2804 (ζ E a) ^ 2 ≤ δ * (2 * r + δ) := by
    nlinarith [aux_sym_10020.aux_sym_6881 (ζ E a), aux_sym_10020.aux_sym_6881 (ζ' E a)]
  have h_step_38306 := mul_le_mul_of_nonneg_left sq hk
  rw [aux_sym_10508 n κ, aux_sym_10508 n κ] at key
  rw [aux_sym_10508 n κ', aux_sym_10508 n κ']
  linarith

private theorem of_nnreal_lem_137 {ζ : AuxNs5297 W n} {κ : ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0} {k : ℕ} {e e' : ℝ}
    (h : aux_sym_2011 ζ κ α γ a k e) (he : e ≤ e') : aux_sym_2011 ζ κ α γ a k e' :=
  fun E N β χ s h₁ h₂ h₃ h₄ => le_trans (by linarith) (h E N β χ s h₁ h₂ h₃ h₄)
end Prime

variable {R : AuxNs6363} (S : AuxStruct10 R) {ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (S.A.res p.2) R.n}

abbrev zmodEventuallyDistDef (ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterComapDef, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), AuxNs2909 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem zmod_eventually_le_of_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterComapDef,
    ∀ E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n), (AuxNs2909 fun ω α => E α ω) → aux_sym_2804 (S.ζ p E a) ≤ c * S.lam p.1 := by
  have hk : ∀ᶠ p in R.filterComapDef, 0 < S.aux_sym_4428 p.1 ∧ S.aux_sym_4428 p.1 ≤ (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    filter_upwards [(S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3).eventually (Ioo_mem_nhds S.fld_2002 (lt_add_one S.κ)),
      AuxNs647.aux_sym_9855 (S := S)] with p hp hl
    have e : S.aux_sym_4428 p.1 = S.aux_sym_4428 p.1 / (S.lam p.1 : ℝ) ^ 2 * (S.lam p.1 : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    rw [e]
    exact ⟨mul_pos hp.1 (by positivity), mul_le_mul_of_nonneg_right hp.2.le (by positivity)⟩
  obtain ⟨G, hG⟩ : ∃ G, ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n 1 x y * a y = G := ⟨_, rfl⟩
  refine ⟨√(max G 0 * (S.κ + 1)), ?_⟩
  filter_upwards [S.aux_sym_9699, hk, AuxNs647.aux_sym_9855 (S := S)] with p hz hkp hl E hE
  have hsq : aux_sym_10020.aux_sym_2804 (S.ζ p E a) ^ 2 ≤ max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    rw [aux_eq_lem_14774 hz hE a, hG, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left G 0) hkp.1.le).trans
      (mul_le_mul_of_nonneg_left hkp.2 (le_max_right G 0))
  calc aux_sym_10020.aux_sym_2804 (S.ζ p E a) = √(aux_sym_10020.aux_sym_2804 (S.ζ p E a) ^ 2) := (Real.sqrt_sq (aux_sym_10020.aux_sym_6881 _)).symm
    _ ≤ √(max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hl.le]

variable {S}

theorem eventually_of_tendsto_nhds_lem_2 {aux_sym_4428 : ℕ → ℝ} (lim : Tendsto (fun i => aux_sym_4428 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (aux_sym_3679 : zmodEventuallyDistDef S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (aux_sym_8036 : α ≠ γ) (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterComapDef, aux_sym_2011 (ζ p) (aux_sym_4428 p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := zmod_eventually_le_of_nnreal_lem S a
  obtain ⟨aux_sym_6198, hsa⟩ : ∃ aux_sym_6198, ∑ q, (a q : ℝ) = aux_sym_6198 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (AuxNs1028.aux_sym_127 R.n 1 fun j => a (α, j)) - AuxNs1028.aux_sym_127 R.n 1 (fun j => a (γ, j)) = D :=
    ⟨_, rfl⟩
  have h_step_2888 : 0 ≤ aux_sym_6198 := hsa ▸ Finset.sum_nonneg fun q _ => (a q).2
  obtain ⟨M, hM⟩ : ∃ M, 2 * k * aux_sym_6198 * (2 * |c| + aux_sym_6198) + 1 = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, min 1 (ε / (4 * M)) = η := ⟨_, rfl⟩
  have aux_sym_5940 : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have h_step_17050 : η ≤ 1 := hη ▸ min_le_left _ _
  have h_step_49361 : η * M ≤ ε / 4 := by
    have h := hη ▸ min_le_right 1 (ε / (4 * M))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hdiff := (((S.tendsto_nhds_fld_2.sub lim).const_mul D).comp R.tendsto_filter_lem_3).eventually
    (gt_mem_nhds (show D * (S.κ - S.κ) < ε / 4 by rw [sub_self, mul_zero]; positivity))
  filter_upwards [S.aux_sym_3671 α γ a k (ε / 2) aux_sym_8036 ha (by positivity), aux_sym_3679 η aux_sym_5940, hc, AuxNs647.aux_sym_9855 (S := S),
    hdiff] with p hcb h_step_42453 hcp hl hs
  have size : ∀ E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n), (AuxNs2909 fun ω α => E α ω) →
      aux_sym_10020.aux_sym_2804 (S.ζ p E a) ≤ |c| * S.lam p.1 :=
    fun E hE => (hcp E hE).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hl.le)
  refine of_nnreal_lem_137 (of_zmod_dist_lem_5 aux_sym_8036 (fun E hE => h_step_42453 E a hE) size hcb) ?_
  rw [hsa, hD]
  set l : ℝ := (S.lam p.1 : ℝ)
  have e₁ : D * (S.aux_sym_4428 p.1 - aux_sym_4428 p.1) = D * (S.aux_sym_4428 p.1 / l ^ 2 - aux_sym_4428 p.1 / l ^ 2) * l ^ 2 := by
    field_simp
  have m₁ : D * (S.aux_sym_4428 p.1 - aux_sym_4428 p.1) ≤ ε / 4 * l ^ 2 := e₁ ▸ mul_le_mul_of_nonneg_right hs.le (by positivity)
  have aux_sym_5270 : (0 : ℝ) ≤ k := k.cast_nonneg
  have m₂ : 2 * k * aux_sym_6198 * (2 * |c| + η * aux_sym_6198) ≤ M := by
    have : η * aux_sym_6198 ≤ aux_sym_6198 := mul_le_of_le_one_left h_step_2888 h_step_17050
    have : 0 ≤ 2 * k * aux_sym_6198 := by positivity
    nlinarith
  have m₃ : 2 * k * (η * aux_sym_6198 * l * (2 * (|c| * l) + η * aux_sym_6198 * l)) ≤ ε / 4 * l ^ 2 :=
    calc _ = η * (2 * k * aux_sym_6198 * (2 * |c| + η * aux_sym_6198)) * l ^ 2 := by ring
      _ ≤ η * M * l ^ 2 := by gcongr
      _ ≤ ε / 4 * l ^ 2 := by gcongr
  linarith

theorem dist_of_zmod_eventually_lem_2 (aux_sym_3679 : zmodEventuallyDistDef S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef]
      fun p => (S.lam p.1 : ℝ) := by
  refine IsLittleO.of_bound fun ⦃c⦄ hc => ?_
  filter_upwards [aux_sym_3679 c hc, hE] with p hp h_step_36968
  have h := hp (E p) (Pi.single ((), j) 1) h_step_36968
  have one : ∑ q, ((Pi.single (M := fun _ => ℝ≥0) ((), j) 1 q : ℝ≥0) : ℝ) = 1 := by
    simp [Pi.single_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ))]
  rw [one, mul_one] at h
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem dist_of_zmod_eventually_lem (aux_sym_3679 : zmodEventuallyDistDef S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans_isLittleO (red.add (dist_of_zmod_eventually_lem_2 aux_sym_3679 hE j))
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle_right _ _ _

end aux_sym_4249.AuxNs4096.AuxNs3623
