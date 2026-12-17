import Mathlib
import Proofs.Scheme.SchemeMvpolyFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs667.MvpolyFinrankNs4

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.AuxNs667

theorem eventually_le_lem_60 : ∀ᶠ m in aux_sym_10496, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem aux_mem_lem_1790 {α : Type} {T : ℕ → ℝ} (hT : aux_sym_2662.GL.aux_sym_4230 T) {S : finsetDef_114 α} (hB : aux_sym_6058 T S)
    {P : ℕ → α → Prop} (hP : aux_sym_7508 S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, aux_sym_3668⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, aux_sym_3668 x hx⟩

theorem mvpoly_complex_le_lem_6 {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem mvpoly_complex_le_lem_9 {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem aux_lem_30223 : aux_sym_2662.AuxNs667.mvpolyComplexDef_7 := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [aux_sym_8754, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mvpoly_complex_le_lem_6 _ _) (mvpoly_complex_le_lem_9 _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mvpoly_complex_le_lem_6 _ _) (mvpoly_complex_le_lem_9 _))
  · simp only [aux_sym_8754, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (mvpoly_complex_le_lem_9 _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem aux_lem_27029 : aux_sym_2662.AuxNs667.mvpolyComplexFinsetDef_14 := by
  intro n k c c' pr aux_sym_4881 a d ζ h l
  obtain ⟨-, -, h_step_16059, aux_sym_8385⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := h_step_16059 e
    simp only [aux_sym_3303] at hm
    simp only [aux_sym_8754, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [aux_sym_8754, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination aux_sym_8385 l

theorem aux_lem_17131 : aux_sym_2662.AuxNs667.complexDef_23 := by
  intro n k c c' pr aux_sym_4881 T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, aux_sym_8919, aux_sym_6739⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, aux_sym_8919, aux_sym_6739⟩
  · have h1 := hr (Sum.inl e)
    simp only [aux_sym_8754, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [aux_sym_3303]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [aux_sym_8754, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem of_mvpoly_complex_lem_60 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : auxDef_11160 c c' → ℤ} {ζ : AuxNs3910 n k → ℂ} (h : mvpolyComplexNormDef_3 pr aux_sym_4881 T a d ζ) : mvpolyComplexNormDef_3 pr aux_sym_4881 T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def aux_sym_7116 {n k : ℕ} (z : AuxNs3910 n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem eq_of_complex_lem_963 {n k : ℕ} (z : AuxNs3910 n k → ℂ) : aux_sym_4636 (aux_sym_7116 z) = z := by
  funext v
  simp [aux_sym_4636, aux_sym_7116]

theorem aux_eq_lem_1500 {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : aux_sym_4636 x = aux_sym_4636 y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [aux_sym_4636] using h1

theorem of_mvpoly_complex_lem_11 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : complexDef_275 (complex_aux_7 pr aux_sym_4881 T a) m p) : mvpolyComplexAnalyticDef_2 pr aux_sym_4881 (a m) (aux_sym_4636 p) := by
  obtain ⟨d, ζ, hd, hζ, h0, aux_sym_8036, hR, hH⟩ := h
  refine ⟨d, fun s => aux_sym_4636 (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show aux_sym_4636 (ζ 0) = aux_sym_4636 p
    rw [h0]
  · intro aux_sym_398
    apply aux_sym_8036
    filter_upwards [aux_sym_398] with s hs
    exact aux_eq_lem_1500 hs

theorem aux_lem_8657 : aux_sym_2662.AuxNs667.mvpolyComplexFinsetDef_4 := by
  intro H n k c c' pr aux_sym_4881 ε hε
  classical
  by_contra aux_sym_8036
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (aux_sym_4990 : Finset (AuxNs3910 n k → ℂ)),
      (∀ ζ ∈ aux_sym_4990, ∃ d : auxDef_11160 c c' → ℤ, mvpolyComplexNormDef_3 pr aux_sym_4881 T a d ζ) ∧ c0 * T ^ ε < (aux_sym_4990.card : ℝ) ∧
      ∀ p ∈ aux_sym_4990, ¬ mvpolyComplexAnalyticDef_2 pr aux_sym_4881 a p := by
    intro c0
    by_contra h'
    apply aux_sym_8036
    refine ⟨c0, fun T hT a aux_sym_4990 h_step_52683 hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, aux_sym_4990, h_step_52683, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T aux_sym_9572 a aux_sym_4990 h_step_52683 hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using h_step_52683
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : AuxNs274 (n + k) 0 := fun m => (aux_sym_4990 m).image (fun z => (aux_sym_7116 z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → auxDef_11160 c c' → ℤ :=
    fun m x => if h : aux_sym_4636 x.1 ∈ aux_sym_4990 m then G m (aux_sym_4636 x.1) h else 0
  refine H n k c c' pr aux_sym_4881 T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (aux_sym_9572 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) aux_sym_10496 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : aux_sym_4636 x.1 ∈ aux_sym_4990 m := by
      rw [← hzx, eq_of_complex_lem_963]
      exact hz
    have hg : g m x = G m (aux_sym_4636 x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show mvpolyComplexNormDef_3 pr aux_sym_4881 (T' m) (a m) (g m x) (aux_sym_4636 x.1)
      rw [hg]
      exact of_mvpoly_complex_lem_60 (le_max_left _ _) (hG m _ hx1)
    · intro h_step_35866
      exact hA m _ hx1 (of_mvpoly_complex_lem_11 h_step_35866)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [eventually_le_lem_60] with m hm
    have hcard : (S m).card = (aux_sym_4990 m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => aux_sym_4636 x.1) hzw
      simpa [eq_of_complex_lem_963] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_step_39840 : 1 ≤ T m ^ ε := Real.one_le_rpow (aux_sym_9572 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_step_39840
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (aux_sym_9572 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem log_le_lem_650 (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have aux_sym_600 : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def auxDef_10535 {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if aux_sym_5128 T m < (x.1 j).im then 0 else if (x.1 j).im < -aux_sym_5128 T m then 1 else 2

theorem aux_le_lem_2127 (T : ℕ → ℝ) (m : ℕ) : 0 ≤ aux_sym_5128 T m := by
  unfold aux_sym_5128
  positivity

theorem aux_lem_15927 : aux_sym_2662.AuxNs667.mvpolyComplexFinsetDef_22 := by
  intro hP n k c c' pr aux_sym_4881 T a S g hT h_step_46734 aux_sym_9862 hMax
  classical
  let F : (Fin (n + k) → Fin 3) → AuxNs274 (n + k) 0 :=
    fun P m => (S m).filter (fun x => auxDef_10535 T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F aux_sym_9862
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, auxDef_10535 T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, h_step_33415⟩ := aux_mem_lem_1790 hT hb (aux_lem_25635 h_step_46734 hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := h_step_33415.1.2.2.2.2 i
      simpa [aux_sym_4636] using h1
    have hp1 : auxDef_10535 T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold auxDef_10535 at hp1
    have hL := aux_le_lem_2127 T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have h_step_49023 : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ aux_sym_2662.GL.eventuallySumDef T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : auxDef_10535 T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold auxDef_10535 at hy2
      have hb2 : |(y.1 j).im| ≤ aux_sym_5128 T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (log_le_lem_650 η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : auxDef_10535 T m x j = P j := congrFun (hpat m x hx) j
    unfold auxDef_10535 at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show aux_sym_5128 T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show aux_sym_5128 T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (h_step_49023 hpj.symm).elim

section AuxNs2883

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ}

theorem of_complex_lem_268 {f g : ℕ → X N ℓ → ℂ} (h : complexDef_440 T S f) (e : f = g) : complexDef_440 T S g := e ▸ h

theorem complex_of_tendsto_filter_lem (h_step_17385 : tendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) : complexDef_440 T S (fun _ _ => (1 : ℂ)) :=
  (h_step_17385 N ℓ T hT S).1

theorem of_tendsto_filter_lem_3 (h_step_17385 : tendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) (i : Fin N) :
    complexDef_440 T S (fun _ x => x.1 i) :=
  (h_step_17385 N ℓ T hT S).2 i

theorem of_complex_tendsto_lem (h_step_52498 : complexTendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : complexDef_440 T S f) : complexDef_440 T S (fun m x => a m * f m x) := h_step_52498 N ℓ T hT S a f hf

theorem of_complex_tendsto_lem_2 (h_step_52498 : complexTendstoFilterDef_2) (h_step_17385 : tendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) (a : ℕ → ℂ) :
    complexDef_440 T S (fun m _ => a m) :=
  of_complex_lem_268 (of_complex_tendsto_lem h_step_52498 hT a (complex_of_tendsto_filter_lem h_step_17385 hT)) (by funext m x; simp)

theorem of_complex_tendsto_lem_8 (h_step_55372 : auxDef_5500) (hT : Tendsto T aux_sym_10496 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : complexDef_440 T S f)
    (hg : complexDef_440 T S g) : complexDef_440 T S (fun m x => f m x + g m x) := h_step_55372 N ℓ T hT S f g hf hg

theorem of_complex_tendsto_lem_6 (h1b : auxDef_3733) (hT : Tendsto T aux_sym_10496 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : complexDef_440 T S f)
    (hg : complexDef_440 T S g) : complexDef_440 T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem of_complex_tendsto_lem_3 (h_step_55372 : auxDef_5500) (h_step_52498 : complexTendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : complexDef_440 T S f) (hg : complexDef_440 T S g) : complexDef_440 T S (fun m x => f m x - g m x) :=
  of_complex_lem_268 (of_complex_tendsto_lem_8 h_step_55372 hT hf (of_complex_tendsto_lem h_step_52498 hT (fun _ => -1) hg)) (by funext m x; ring)

theorem sum_mem_of_complex_tendsto_lem (h_step_55372 : auxDef_5500) (h_step_52498 : complexTendstoFilterDef_2) (h_step_17385 : tendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, complexDef_440 T S (f i)) :
    complexDef_440 T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact of_complex_lem_268 (of_complex_tendsto_lem_2 h_step_52498 h_step_17385 hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact of_complex_lem_268 (of_complex_tendsto_lem_8 h_step_55372 hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem prod_mem_of_complex_tendsto_lem (h1b : auxDef_3733) (h_step_17385 : tendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, complexDef_440 T S (f i)) :
    complexDef_440 T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact of_complex_lem_268 (complex_of_tendsto_filter_lem h_step_17385 hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact of_complex_lem_268 (of_complex_tendsto_lem_6 h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem of_complex_tendsto_lem_4 (h1b : auxDef_3733) (h_step_17385 : tendstoFilterDef_2) (hT : Tendsto T aux_sym_10496 atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : complexDef_440 T S f) (k : ℕ) : complexDef_440 T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact of_complex_lem_268 (complex_of_tendsto_filter_lem h_step_17385 hT) (by funext m x; simp)
  | succ k ih => exact of_complex_lem_268 (of_complex_tendsto_lem_6 h1b hT ih hf) (by funext m x; ring)

theorem mvpoly_eval_of_complex_lem_13 (h_step_55372 : auxDef_5500) (h1b : auxDef_3733) (h_step_52498 : complexTendstoFilterDef_2) (h_step_17385 : tendstoFilterDef_2)
    (hT : Tendsto T aux_sym_10496 atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, complexDef_440 T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    complexDef_440 T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine sum_mem_of_complex_tendsto_lem h_step_55372 h_step_52498 h_step_17385 hT A _ fun d _ => ?_
  exact of_complex_tendsto_lem h_step_52498 hT (fun m => (Q m).coeff d)
    (prod_mem_of_complex_tendsto_lem h1b h_step_17385 hT Finset.univ _ fun k _ => of_complex_tendsto_lem_4 h1b h_step_17385 hT (ha k) (d k))

theorem of_linear_map_complex_lem_21 (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : complexDef_440 T S (fun m x => A m * aux_sym_2758 (L x.1)) := by
  let π : aux_sym_5591 ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    aux_sym_5045 := fun _ j => Fin.elim0 j
    aux_sym_4491 := tendsto_const_nhds }
  refine ⟨π, fun w => aux_sym_2758 (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.aux_sym_344 m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.aux_sym_344 m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => aux_sym_2758 (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end AuxNs2883

def complexDef_268 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def complexDef_139 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem complex_dist_lem_2 : AnalyticOnNhd ℂ complexDef_268 (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem complex_dist_lem : AnalyticOnNhd ℂ complexDef_139 (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem eq_of_complex_lem_1110 (w : ℂ) : Function.Periodic.qParam 1 w = aux_sym_2758 w := by
  simp [Function.Periodic.qParam, aux_sym_2758]

theorem aux_eq_lem_3127 (τ : UpperHalfPlane) : complexDef_268 (aux_sym_2758 τ) = ModularForm.E₄ τ := by
  rw [← eq_of_complex_lem_1110]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem aux_eq_lem_16275 (τ : UpperHalfPlane) : complexDef_139 (aux_sym_2758 τ) = ModularForm.discriminant τ := by
  rw [← eq_of_complex_lem_1110]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem norm_exp_eq_of_complex_lem_3 (w : ℂ) : ‖aux_sym_2758 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [aux_sym_2758, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_le_of_complex_lem_139 (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖aux_sym_2758 w‖ ≤ 1 / 2 := by
  rw [norm_exp_eq_of_complex_lem_3]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem eq_of_complex_lem_692 (a b : ℂ) : aux_sym_2758 (a + b) = aux_sym_2758 a * aux_sym_2758 b := by
  unfold aux_sym_2758
  rw [mul_add, Complex.exp_add]

theorem ne_zero_of_complex_lem_47 (w : ℂ) : aux_sym_2758 w ≠ 0 := Complex.exp_ne_zero _

section h_step_47727

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem sum_eq_lem_930
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (h_step_31253 j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem complex_sum_lem_11
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [sum_eq_lem_930 μ μ' κ κ' h_step_31253 j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem sum_eq_lem_642
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [sum_eq_lem_930 μ μ' κ κ' h_step_31253]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem sum_eq_zero_of_submodule_lin_indep_lem (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (aux_sym_2720 : Submodule.span ℚ (Set.range μ) = Λ)
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have aux_sym_6589 := sum_eq_lem_642 μ μ' κ κ' h_step_31253 (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := aux_sym_6589
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← aux_sym_2720]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have h_step_23733 : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, h_step_23733⟩
  have h_step_37854 : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [h_step_23733]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := aux_sym_6589
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A h_step_37854 k

end h_step_47727

theorem mvpoly_le_of_complex_lem_5 {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem complex_sum_lem_7 {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem complex_norm_eq_lem_19 (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem complex_norm_le_lem_115 {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, complex_norm_eq_lem_19]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem sum_le_lem_406 {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev auxDef_3503 (c c' s' ℓ : ℕ) : Type := auxDef_11160 c c' ⊕ Fin s' ⊕ Fin ℓ

def complexSumDef_14 {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → auxDef_11160 c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    auxDef_3503 c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev mvpolyComplexFinsetDef_16 {n k : ℕ} (c c' : ℕ) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)) : Type :=
  auxDef_11160 c c' ⊕ {F // F ∈ aux_sym_4881} ⊕ Fin c ⊕ Fin c'

structure AuxStruct245 (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → auxDef_11160 c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : auxDef_11160 c c' → ℕ → MvPolynomial (auxDef_11160 c c') ℂ

namespace AuxStruct245

variable {n k c c' : ℕ} (cd : AuxStruct245 n k c c')

def aux_sym_4937 : ℕ := Fintype.card (auxDef_3503 c c' cd.s' cd.ℓ)

def aux_sym_10903 : auxDef_3503 c c' cd.s' cd.ℓ ≃ Fin cd.aux_sym_4937 := Fintype.equivFin _

def aux_sym_4184 : auxDef_3503 c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := complexSumDef_14 cd.T cd.g cd.μ cd.μ'

def aux_sym_6077 (y : X cd.aux_sym_4937 cd.ℓ) (p : auxDef_3503 c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.aux_sym_10903 p)

def complexDef_551 (m : ℕ) (x : X (n + k) 0) (p : auxDef_3503 c c' cd.s' cd.ℓ) : ℂ :=
  cd.aux_sym_4184 p m x - cd.aux_sym_4184 p m (cd.x0 m)

def aux_sym_3322 (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def aux_sym_240 (m : ℕ) (x : X (n + k) 0) : X cd.aux_sym_4937 cd.ℓ :=
  (fun q => cd.complexDef_551 m x (cd.aux_sym_10903.symm q), cd.aux_sym_3322 x)

def aux_sym_6713 (m : ℕ) (e : auxDef_11160 c c') : ℤ := cd.g m (cd.x0 m) e

def complexDef_185 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (e : auxDef_11160 c c') : ℂ :=
  ((cd.aux_sym_6713 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.aux_sym_6077 y (Sum.inl e)

def aux_decl_63 (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def aux_decl_227 (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.aux_decl_63 m j

def aux_sym_5432 (m : ℕ) : Fin cd.ℓ → ℂ := cd.aux_sym_3322 (cd.x0 m)

def complexDef_311 (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.aux_decl_227 m i

def linearMapRingHomComplexDef_3 (j : Fin (n + k)) : (Fin cd.aux_sym_4937 → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.aux_sym_10903 (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def aux_sym_10578 (j : Fin (n + k)) : X cd.aux_sym_4937 cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.linearMapRingHomComplexDef_3 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.complexDef_311 m j + cd.aux_sym_10578 j y

def aux_sym_10856 : X cd.aux_sym_4937 cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.aux_sym_10578 j

def complexDef_25 (m : ℕ) (t : Fin cd.aux_sym_4937 → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.complexDef_311 m j + cd.linearMapRingHomComplexDef_3 j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.aux_sym_5432 m i + ((cd.T m : ℝ) : ℂ) * t (cd.aux_sym_10903 (Sum.inr (Sum.inr i))))

def aux_sym_8385 (m : ℕ) : X cd.aux_sym_4937 cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def aux_sym_6386 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (i : Fin n) : ℂ := aux_sym_2758 (cd.zeta m y (Fin.castAdd k i))

def aux_sym_5747 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (j : Fin k) : ℂ :=
  aux_sym_2758 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def aux_sym_111 (D : ℕ) (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) : AuxNs3910 n k → ℕ → ℂ
  | Sum.inl i, e => (complexDef_268 (cd.aux_sym_6386 m y i) ^ 3) ^ e * complexDef_139 (cd.aux_sym_6386 m y i) ^ (D - e)
  | Sum.inr j, e => cd.aux_sym_5747 m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def aux_sym_199 (D : ℕ) (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) : AuxNs3910 n k → ℂ
  | Sum.inl i => complexDef_139 (cd.aux_sym_6386 m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.aux_sym_5747 m y j ^ D

def mvpolyComplexCoeffDef_11 (F : MvPolynomial (AuxNs3910 n k) ℂ) (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.aux_sym_111 F.totalDegree m y v (d v)

def aux_sym_6904 : mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881 → ℕ → X cd.aux_sym_4937 cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.complexDef_185 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.mvpolyComplexCoeffDef_11 F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.complexDef_185 m y (Sum.inl (e, 0, 0)) * cd.complexDef_25 m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.complexDef_185 m y (Sum.inl (e, 0, 1)) - cd.complexDef_25 m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.complexDef_185 m y (Sum.inl (e, 1, 0)) * cd.complexDef_25 m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.complexDef_185 m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.complexDef_25 m y.1 (Fin.natAdd n j) - cd.complexDef_185 m y (Sum.inr l)

def aux_sym_2504 : AuxNs223 (complex_aux_7 cd.pr cd.aux_sym_4881 cd.T cd.a) where
  aux_sym_4937 := cd.aux_sym_4937
  ℓ := cd.ℓ
  aux_sym_4054 := cd.ℓ
  aux_sym_2268 := Fintype.card (mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881)
  emb := cd.aux_sym_240
  aux_sym_3966 := cd.complexDef_185
  zeta := cd.zeta
  f := fun q => cd.aux_sym_6904 ((Fintype.equivFin (mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881)).symm q)
  h := cd.aux_sym_8385
  eg := fun e => cd.aux_sym_10903 (Sum.inl e)
  aux_sym_6713 := cd.aux_sym_6713
  aux_sym_3340 := cd.μ'

theorem aux_eq_lem_8279 (m : ℕ) (x : X (n + k) 0) (p : auxDef_3503 c c' cd.s' cd.ℓ) :
    cd.aux_sym_6077 (cd.aux_sym_240 m x) p = cd.complexDef_551 m x p := by
  simp [aux_sym_6077, aux_sym_240]

theorem complex_ne_zero_lem_79 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem aux_eq_lem_11658 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.complexDef_185 m (cd.aux_sym_240 m x) = aux_sym_6010 (cd.g m x) := by
  funext e
  have aux_sym_4786 := cd.complex_ne_zero_lem_79 hT m
  simp only [complexDef_185, aux_eq_lem_8279, complexDef_551, aux_sym_4184, complexSumDef_14, aux_sym_6713, aux_sym_6010]
  field_simp
  ring

theorem complex_sum_eq_lem_40 (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.aux_decl_227 m i + cd.aux_sym_6077 (cd.aux_sym_240 m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [aux_eq_lem_8279]
  simp only [complexDef_551, aux_sym_4184, complexSumDef_14, aux_decl_227, aux_decl_63]
  ring

theorem complex_eq_lem_176 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.aux_sym_5432 m l + ((cd.T m : ℝ) : ℂ) * cd.aux_sym_6077 (cd.aux_sym_240 m x) (Sum.inr (Sum.inr l)) = cd.aux_sym_3322 x l := by
  have aux_sym_4786 := cd.complex_ne_zero_lem_79 hT m
  rw [aux_eq_lem_8279]
  simp only [complexDef_551, aux_sym_4184, complexSumDef_14, aux_sym_5432, aux_sym_3322]
  field_simp
  ring

theorem complex_sum_eq_lem_43 (j : Fin (n + k)) (y : X cd.aux_sym_4937 cd.ℓ) :
    cd.aux_sym_10578 j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.aux_sym_6077 y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem complex_sum_eq_lem_5 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.complexDef_311 m j + cd.linearMapRingHomComplexDef_3 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, aux_sym_10578, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem complex_sum_eq_lem_27 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.aux_decl_227 m i + cd.aux_sym_6077 y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, complex_sum_eq_lem_43, complexDef_311]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem aux_eq_lem_11053 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) : cd.zeta m y = cd.complexDef_311 m + cd.aux_sym_10856 y := by
  funext j
  simp [zeta, aux_sym_10856]

theorem aux_eq_lem_9331
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.aux_sym_240 m x) = x.1 := by
  funext j
  rw [complex_sum_eq_lem_27]
  simp_rw [cd.complex_sum_eq_lem_40 m x]
  exact complex_sum_lem_11 cd.μ cd.μ' cd.κ cd.κ' h_step_31253 x.1 j

theorem aux_eq_lem_991 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.aux_sym_8385 m (cd.aux_sym_240 m x) = cd.aux_sym_5432 m := by
  funext l
  have h1 := cd.complex_eq_lem_176 hT m x l
  simp only [aux_sym_6077] at h1
  show cd.aux_sym_3322 x l - ((cd.T m : ℝ) : ℂ) * (cd.aux_sym_240 m x).1 (cd.aux_sym_10903 (Sum.inr (Sum.inr l))) = cd.aux_sym_5432 m l
  linear_combination -h1

theorem aux_eq_lem_8670 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (hh : cd.aux_sym_8385 m y = cd.aux_sym_5432 m) :
    cd.complexDef_25 m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.aux_sym_5432 m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr i))) = cd.aux_sym_5432 m i at h1
    linear_combination h1
  rw [complex_sum_eq_lem_5]
  simp only [complexDef_25, e]

theorem eq_of_complex_lem_785 (x : Fin (n + k) → ℂ) (i : Fin n) : aux_sym_4636 x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [aux_sym_4636]

theorem eq_of_complex_lem_198 (x : Fin (n + k) → ℂ) (j : Fin k) : aux_sym_4636 x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [aux_sym_4636]

theorem mvpoly_eval_eq_of_complex_lem (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (AuxNs3910 n k) ℂ)
    (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.mvpolyComplexCoeffDef_11 F m y = MvPolynomial.eval (aux_decl_215 (aux_sym_4636 (cd.zeta m y))) F *
      ∏ v, cd.aux_sym_199 F.totalDegree m y v := by
  rw [mvpolyComplexCoeffDef_11, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := mvpoly_le_of_complex_lem_5 hd v
  rcases v with i | j
  · simp only [aux_sym_111, aux_sym_199, aux_decl_215, Sum.elim_inl, eq_of_complex_lem_785, aux_sym_6386]
    have e1 : complexDef_268 (aux_sym_2758 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      aux_eq_lem_3127 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : complexDef_139 (aux_sym_2758 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      aux_eq_lem_16275 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have aux_sym_8036 := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, aux_sym_2662.aux_sym_5590, dif_pos (h i), aux_sym_1422.aux_sym_8934]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_8036)]
  · simp only [aux_sym_111, aux_sym_199, aux_decl_215, Sum.elim_inr, eq_of_complex_lem_198, aux_sym_5747]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : aux_sym_2758 (cd.zeta m y (Fin.natAdd n j)) *
          aux_sym_2758 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← eq_of_complex_lem_692]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [aux_sym_2758]
      generalize aux_sym_2758 (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize aux_sym_2758 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem aux_ne_zero_lem_994 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : AuxNs3910 n k) : cd.aux_sym_199 D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [aux_sym_199, aux_sym_6386]
    rw [aux_eq_lem_16275 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [aux_sym_199]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (ne_zero_of_complex_lem_47 _)

end AuxStruct245

namespace AuxStruct245

variable {n k c c' : ℕ} (cd : AuxStruct245 n k c c')

def mvpolyEvalDef_28 (m : ℕ) (x : X (n + k) 0) : Prop :=
  mvpolyComplexNormDef_3 cd.pr cd.aux_sym_4881 (cd.T m) (cd.a m) (cd.g m x) (aux_sym_4636 x.1) ∧
    ∀ e, MvPolynomial.eval (aux_sym_6010 (cd.g m x)) (cd.Pm e m) = 0

def aux_sym_3628 (S' : AuxNs274 (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.mvpolyEvalDef_28 m x

theorem aux_iff_lem_1218 {S' : AuxNs274 (n + k) 0} {m : ℕ} {y : X cd.aux_sym_4937 cd.ℓ} :
    y ∈ cd.aux_sym_2504.aux_sym_8053 S' m ↔ ∃ x ∈ S' m, cd.aux_sym_240 m x = y := by
  simp only [AuxNs223.aux_sym_8053, aux_sym_2504]
  exact Finset.mem_image

theorem aux_lem_22950 {S' : AuxNs274 (n + k) 0} {P : ℕ → X cd.aux_sym_4937 cd.ℓ → Prop}
    (h : aux_sym_7508 S' (fun m x => P m (cd.aux_sym_240 m x))) : aux_sym_7508 (cd.aux_sym_2504.aux_sym_8053 S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.aux_iff_lem_1218.1 hy
    exact hm x hx

theorem aux_eq_lem_12935 (hT : ∀ m, 1 ≤ cd.T m)
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.complexDef_25 m (cd.aux_sym_240 m x).1 = x.1 := by
  rw [cd.aux_eq_lem_8670 m _ (cd.aux_eq_lem_991 hT m x), cd.aux_eq_lem_9331 h_step_31253]

theorem eq_zero_of_eventually_sum_lem (hT : ∀ m, 1 ≤ cd.T m)
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : AuxNs274 (n + k) 0)
    (aux_sym_2202 : ∀ᶠ m in aux_sym_10496, cd.aux_sym_3628 S' m) (G : mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881) :
    aux_sym_7508 S' (fun m x => cd.aux_sym_6904 G m (cd.aux_sym_240 m x) = 0) := by
  filter_upwards [aux_sym_2202] with m hm x hx
  obtain ⟨aux_sym_5944, hP⟩ := hm.2 x hx
  obtain ⟨⟨h_step_22058, hIm, h_step_16059, aux_sym_8385⟩, -, -, -, -⟩ := aux_sym_5944
  rcases G with e | F | e | l
  · simp only [aux_sym_6904]
    rw [cd.aux_eq_lem_11658 hT]
    exact hP e
  · simp only [aux_sym_6904]
    have aux_sym_6739 : ∀ i, 0 < (cd.zeta m (cd.aux_sym_240 m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.aux_eq_lem_9331 h_step_31253]
      have := hIm i
      rwa [eq_of_complex_lem_785] at this
    rw [cd.mvpoly_eval_eq_of_complex_lem hsq F.1 m _ aux_sym_6739, cd.aux_eq_lem_9331 h_step_31253, h_step_22058 F.1 F.2, zero_mul]
  · simp only [aux_sym_6904]
    rw [cd.aux_eq_lem_12935 hT h_step_31253, cd.aux_eq_lem_11658 hT]
    have hM := (h_step_16059 e).2.1
    simp only [aux_sym_3303, eq_of_complex_lem_785] at hM
    linear_combination hM
  · simp only [aux_sym_6904]
    rw [cd.aux_eq_lem_12935 hT h_step_31253, cd.aux_eq_lem_11658 hT]
    have hL := aux_sym_8385 l
    simp only [eq_of_complex_lem_198] at hL
    linear_combination hL

theorem complex_sum_eq_lem_86 (m : ℕ) (y : X cd.aux_sym_4937 cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.complexDef_311 m j +
      (((cd.sq j : ℚ) : ℂ) • cd.linearMapRingHomComplexDef_3 j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [complex_sum_eq_lem_5, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem of_mvpoly_complex_lem_67 (h_step_55372 : auxDef_5500) (h1b : auxDef_3733) (h_step_52498 : complexTendstoFilterDef_2) (h_step_17385 : tendstoFilterDef_2) (h_step_23329 : aux_sym_2662.GL.aux_sym_4230 cd.T)
    (hq : aux_sym_2662.GL.linearMapComplexEventuallyDef) (S'' : AuxNs274 cd.aux_sym_4937 cd.ℓ) (hbase : Base cd.T S'')
    (h_step_2659 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in aux_sym_10496, ‖aux_sym_2758 (cd.complexDef_311 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      aux_sym_7508 S'' (fun m y => aux_sym_5128 cd.T m < (cd.complexDef_311 m (Fin.castAdd k i) + cd.linearMapRingHomComplexDef_3 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (h_step_1752 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      aux_sym_7508 S'' (fun m y => aux_sym_5128 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (aux_sym_8921 : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881) :
    complexDef_440 cd.T S'' (cd.aux_sym_6904 G) := by
  have hT := h_step_23329.1
  have h_step_18917 : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (h_step_23329.2 m)
  have aux_sym_6784 : ∀ p, complexDef_440 cd.T S'' (fun _ y => cd.aux_sym_6077 y p) := fun p => of_tendsto_filter_lem_3 h_step_17385 hT (cd.aux_sym_10903 p)
  have aG : ∀ e, complexDef_440 cd.T S'' (fun m y => cd.complexDef_185 m y e) := fun e =>
    of_complex_tendsto_lem_8 h_step_55372 hT (of_complex_tendsto_lem_2 h_step_52498 h_step_17385 hT _) (of_complex_tendsto_lem h_step_52498 hT _ (aux_sym_6784 _))
  have aux_sym_10696 : ∀ j, complexDef_440 cd.T S'' (fun _ y => cd.linearMapRingHomComplexDef_3 j y.1) := fun j =>
    of_complex_lem_268 (sum_mem_of_complex_tendsto_lem h_step_55372 h_step_52498 h_step_17385 hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.aux_sym_6077 y (Sum.inr (Sum.inl i)))
      fun i _ => of_complex_tendsto_lem h_step_52498 hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (aux_sym_6784 _)) (by funext m y; rfl)
  have aux_sym_7132 : ∀ j, complexDef_440 cd.T S'' (fun m y => cd.complexDef_25 m y.1 j) := by
    intro j
    refine of_complex_lem_268 (of_complex_tendsto_lem_8 h_step_55372 hT (of_complex_tendsto_lem_8 h_step_55372 hT (of_complex_tendsto_lem_2 h_step_52498 h_step_17385 hT
      (fun m => cd.complexDef_311 m j)) (aux_sym_10696 j)) (sum_mem_of_complex_tendsto_lem h_step_55372 h_step_52498 h_step_17385 hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.aux_sym_5432 m i + ((cd.T m : ℝ) : ℂ) *
          cd.aux_sym_6077 y (Sum.inr (Sum.inr i))))
        fun i _ => of_complex_tendsto_lem h_step_52498 hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (of_complex_tendsto_lem_8 h_step_55372 hT (of_complex_tendsto_lem_2 h_step_52498 h_step_17385 hT (fun m => cd.aux_sym_5432 m i))
            (of_complex_tendsto_lem h_step_52498 hT (fun m => ((cd.T m : ℝ) : ℂ)) (aux_sym_6784 _))))) ?_
    funext m y
    rfl
  have aux_sym_8030 : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      complexDef_440 cd.T S'' (fun m y => φ (cd.aux_sym_6386 m y i)) := by
    intro φ hφ i
    refine of_complex_lem_268 (hq cd.aux_sym_4937 cd.ℓ cd.T h_step_23329 S'' hbase (fun m => cd.complexDef_311 m (Fin.castAdd k i))
      (cd.linearMapRingHomComplexDef_3 (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (h_step_2659 i)) ?_
    funext m y
    rw [aux_sym_6386, complex_sum_eq_lem_5]
  have aux_sym_10625 : ∀ j, complexDef_440 cd.T S'' (fun m y => cd.aux_sym_5747 m y j) := by
    intro j
    rcases h_step_1752 j with h0 | h1
    · refine of_complex_lem_268 (of_linear_map_complex_lem_21 h_step_18917 (fun m => aux_sym_2758 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.complexDef_311 m (Fin.natAdd n j))) (fun m => ne_zero_of_complex_lem_47 _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.linearMapRingHomComplexDef_3 (Fin.natAdd n j))) ?_
      funext m y
      rw [aux_sym_5747, cd.complex_sum_eq_lem_86, ← eq_of_complex_lem_692]
      congr 1
      simp [h0]
    · have h_step_28198 : aux_sym_7508 S'' (fun m y => aux_sym_5128 cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.complexDef_311 m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.linearMapRingHomComplexDef_3 (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : aux_sym_5128 cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.complex_sum_eq_lem_86] at h2
        exact h2
      refine of_complex_lem_268 (hq cd.aux_sym_4937 cd.ℓ cd.T h_step_23329 S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.complexDef_311 m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.linearMapRingHomComplexDef_3 (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr h_step_28198)) ?_
      funext m y
      rw [aux_sym_5747, cd.complex_sum_eq_lem_86]
      rfl
  rcases G with e | F | e | l
  · exact of_complex_lem_268 (mvpoly_eval_of_complex_lem_13 h_step_55372 h1b h_step_52498 h_step_17385 hT (fun e' m y => cd.complexDef_185 m y e') aG
      (fun m => cd.Pm e m) δ (fun m => aux_sym_8921 e m)) (by funext m y; rfl)
  · refine sum_mem_of_complex_tendsto_lem h_step_55372 h_step_52498 h_step_17385 hT _ _ fun d _ => of_complex_tendsto_lem h_step_52498 hT _ ?_
    refine prod_mem_of_complex_tendsto_lem h1b h_step_17385 hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact of_complex_lem_268 (of_complex_tendsto_lem_6 h1b hT (of_complex_tendsto_lem_4 h1b h_step_17385 hT
        (of_complex_tendsto_lem_4 h1b h_step_17385 hT (aux_sym_8030 complexDef_268 complex_dist_lem_2 i) 3) _) (of_complex_tendsto_lem_4 h1b h_step_17385 hT (aux_sym_8030 complexDef_139 complex_dist_lem i) _))
        (by funext m y; rfl)
    · exact of_complex_lem_268 (of_complex_tendsto_lem_4 h1b h_step_17385 hT (aux_sym_10625 j) _) (by funext m y; rfl)
  · exact of_complex_lem_268 (of_complex_tendsto_lem_3 h_step_55372 h_step_52498 hT (of_complex_tendsto_lem_8 h_step_55372 hT
      (of_complex_tendsto_lem_6 h1b hT (aG _) (aux_sym_7132 _)) (aG _))
      (of_complex_tendsto_lem_6 h1b hT (aux_sym_7132 _) (of_complex_tendsto_lem_8 h_step_55372 hT (of_complex_tendsto_lem_6 h1b hT (aG _) (aux_sym_7132 _)) (aG _))))
      (by funext m y; rfl)
  · exact of_complex_lem_268 (of_complex_tendsto_lem_3 h_step_55372 h_step_52498 hT (sum_mem_of_complex_tendsto_lem h_step_55372 h_step_52498 h_step_17385 hT Finset.univ _
      fun j _ => of_complex_tendsto_lem h_step_52498 hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (aux_sym_7132 _)) (aG _))
      (by funext m y; rfl)

end AuxStruct245

namespace AuxStruct245

variable {n k c c' : ℕ} (cd : AuxStruct245 n k c c')

def aux_sym_5781 : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def sumDef_45 : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem aux_le_lem_9975 : 0 ≤ cd.aux_sym_5781 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem aux_le_lem_227 : 0 ≤ cd.sumDef_45 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_le_of_complex_lem_159 (j : Fin (n + k)) (t : Fin cd.aux_sym_4937 → ℂ) : ‖cd.linearMapRingHomComplexDef_3 j t‖ ≤ cd.aux_sym_5781 * ‖t‖ := by
  have h1 : ‖cd.linearMapRingHomComplexDef_3 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.aux_sym_10903 (Sum.inr (Sum.inl i)))‖ := complex_norm_le_lem_115 (cd.κ j) _
  have h2 : ‖fun i => t (cd.aux_sym_10903 (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.linearMapRingHomComplexDef_3 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.aux_sym_5781 * ‖t‖ := mul_le_mul_of_nonneg_right (sum_le_lem_406 cd.κ j) (norm_nonneg _)

theorem norm_le_lem_100 (j : Fin (n + k)) (y : X cd.aux_sym_4937 cd.ℓ) : ‖cd.aux_sym_10578 j y‖ ≤ (cd.aux_sym_5781 + cd.sumDef_45) * ‖y‖ := by
  have e : cd.aux_sym_10578 j y = cd.linearMapRingHomComplexDef_3 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.norm_le_of_complex_lem_159 j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.sumDef_45 * ‖y.2‖ :=
    (complex_norm_le_lem_115 (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (sum_le_lem_406 cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.linearMapRingHomComplexDef_3 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.linearMapRingHomComplexDef_3 j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.aux_sym_5781 * ‖y.1‖ + cd.sumDef_45 * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.aux_sym_5781 * ‖y‖ + cd.sumDef_45 * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.aux_le_lem_9975)
        (mul_le_mul_of_nonneg_left h4 cd.aux_le_lem_227)
    _ = (cd.aux_sym_5781 + cd.sumDef_45) * ‖y‖ := by ring

theorem norm_le_lem_238 (y : X cd.aux_sym_4937 cd.ℓ) : ‖cd.aux_sym_10856 y‖ ≤ (cd.aux_sym_5781 + cd.sumDef_45) * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.aux_le_lem_9975 cd.aux_le_lem_227)
    (norm_nonneg _))).2 fun j => cd.norm_le_lem_100 j y

theorem linear_map_complex_le_of_tendsto_lem (h_step_23726 : Tendsto cd.T aux_sym_10496 atTop) :
    ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ (h_step_3633 : Fin (n + k) → ℂ) (aux_sym_1056 : X cd.aux_sym_4937 cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = h_step_3633 + aux_sym_1056 x) ∧ ∀ x, ‖aux_sym_1056 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [h_step_23726.eventually_ge_atTop (cd.aux_sym_5781 + cd.sumDef_45)] with m hm
  refine ⟨cd.complexDef_311 m, cd.aux_sym_10856, fun x => cd.aux_eq_lem_11053 m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.norm_le_lem_238 x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem of_sum_lem_8
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.aux_sym_240 m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.aux_eq_lem_9331 h_step_31253 m x, ← cd.aux_eq_lem_9331 h_step_31253 m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem complex_sum_eq_of_submodule_lem_5 (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (aux_sym_2720 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.aux_sym_4937 cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [complex_sum_eq_lem_27]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.aux_decl_227 m k + cd.aux_sym_6077 y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.aux_decl_227 m k + cd.aux_sym_6077 y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [complex_sum_lem_7 (fun j => cd.μ' i j) cd.κ (fun k => cd.aux_decl_227 m k + cd.aux_sym_6077 y (Sum.inr (Sum.inl k))),
    complex_sum_lem_7 (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := sum_eq_zero_of_submodule_lin_indep_lem cd.μ cd.μ' cd.κ cd.κ' Λ hli aux_sym_2720 h_step_31253 hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem continuous_lem_190 (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.aux_sym_4937 cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.aux_sym_4937 cd.ℓ => cd.zeta m y j) = fun y => cd.complexDef_311 m j + cd.aux_sym_10578 j y := rfl
  rw [this]
  exact continuous_const.add (cd.aux_sym_10578 j).continuous_of_finiteDimensional

theorem continuous_lem_13 (m : ℕ) (e : auxDef_11160 c c') :
    Continuous fun y : X cd.aux_sym_4937 cd.ℓ => cd.complexDef_185 m y e := by
  have : (fun y : X cd.aux_sym_4937 cd.ℓ => cd.complexDef_185 m y e) =
      fun y => ((cd.aux_sym_6713 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.aux_sym_10903 (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem eventually_eq_lem_29 (hT : ∀ m, 1 ≤ cd.T m) (S' : AuxNs274 (n + k) 0) :
    ∀ᶠ m in aux_sym_10496, ∀ x ∈ cd.aux_sym_2504.aux_sym_8053 S' m, ∀ x' ∈ cd.aux_sym_2504.aux_sym_8053 S' m, cd.aux_sym_2504.h m x = cd.aux_sym_2504.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.aux_iff_lem_1218.1 hy
  obtain ⟨x', -, rfl⟩ := cd.aux_iff_lem_1218.1 hy'
  show cd.aux_sym_8385 m (cd.aux_sym_240 m x) = cd.aux_sym_8385 m (cd.aux_sym_240 m x')
  rw [cd.aux_eq_lem_991 hT, cd.aux_eq_lem_991 hT]

theorem eventually_norm_le_lem (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∀ x x' : X cd.aux_sym_4937 cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.aux_sym_8385 m x - cd.aux_sym_8385 m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have aux_sym_9572 := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have aux_sym_5848 : y.2 - y'.2 = w.2 := rfl
  have h_step_16362 : cd.aux_sym_8385 m y - cd.aux_sym_8385 m y' = cd.aux_sym_8385 m w := by rw [hw, map_sub]
  rw [hw1, aux_sym_5848, h_step_16362]
  have h_step_29166 : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.aux_sym_8385 m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.aux_sym_8385 m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.aux_sym_8385 m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.aux_sym_8385 m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.aux_sym_8385 m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, h_step_29166]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have aux_sym_6589 : ‖w.2‖ ≤ ‖cd.aux_sym_8385 m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.aux_sym_8385 m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_9572 ha]

theorem aux_eq_zero_lem_993 {m : ℕ} {y : X cd.aux_sym_4937 cd.ℓ} (hf : ∀ i, cd.aux_sym_2504.f i m y = 0) (G : mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881) :
    cd.aux_sym_6904 G m y = 0 := by
  have := hf (Fintype.equivFin (mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881) G)
  simpa [aux_sym_2504] using this

end AuxStruct245

namespace AuxStruct245

variable {n k c c' : ℕ} (cd : AuxStruct245 n k c c')

theorem eventually_nhds_eq_zero_of_sum_lem (hT : ∀ m, 1 ≤ cd.T m)
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : AuxNs274 (n + k) 0)
    (aux_sym_2202 : ∀ᶠ m in aux_sym_10496, cd.aux_sym_3628 S' m) :
    ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ cd.aux_sym_2504.aux_sym_8053 S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.aux_sym_2504.f i m x = 0) →
      cd.aux_sym_2504.h m x = cd.aux_sym_2504.h m x₀ →
        (complex_aux_7 cd.pr cd.aux_sym_4881 cd.T cd.a).aux_sym_3505 m (cd.aux_sym_2504.aux_sym_3966 m x) (cd.aux_sym_2504.zeta m x) := by
  filter_upwards [aux_sym_2202] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.aux_iff_lem_1218.1 hy₀
  obtain ⟨aux_sym_5944, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, h_step_16059, -⟩, -, -, -, -⟩ := aux_sym_5944
  have h_step_18726 := cd.aux_eq_lem_9331 h_step_31253 m x
  have hg0 := cd.aux_eq_lem_11658 hT m x
  have h_step_11280 : ∀ᶠ y in 𝓝 (cd.aux_sym_240 m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.aux_sym_240 m x) (Fin.castAdd k i)).im := by
      rw [h_step_18726]
      have := hIm i
      rwa [eq_of_complex_lem_785] at this
    exact ((Complex.continuous_im.comp (cd.continuous_lem_190 m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.aux_sym_240 m x), ∀ e : Fin c,
      cd.complexDef_185 m y (Sum.inl (e, 0, 0)) * cd.complexDef_185 m y (Sum.inl (e, 1, 1)) -
        cd.complexDef_185 m y (Sum.inl (e, 0, 1)) * cd.complexDef_185 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.complexDef_185 m y (Sum.inl (e, 0, 0)) * cd.complexDef_185 m y (Sum.inl (e, 1, 1)) -
        cd.complexDef_185 m y (Sum.inl (e, 0, 1)) * cd.complexDef_185 m y (Sum.inl (e, 1, 0)) :=
      ((cd.continuous_lem_13 m _).mul (cd.continuous_lem_13 m _)).sub
        ((cd.continuous_lem_13 m _).mul (cd.continuous_lem_13 m _))
    have h0 : cd.complexDef_185 m (cd.aux_sym_240 m x) (Sum.inl (e, 0, 0)) * cd.complexDef_185 m (cd.aux_sym_240 m x) (Sum.inl (e, 1, 1)) -
        cd.complexDef_185 m (cd.aux_sym_240 m x) (Sum.inl (e, 0, 1)) * cd.complexDef_185 m (cd.aux_sym_240 m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (h_step_16059 e).1
    exact hc.continuousAt.eventually_ne h0
  have h_step_31208 : ∀ᶠ y in 𝓝 (cd.aux_sym_240 m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.complexDef_185 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.complexDef_185 m (cd.aux_sym_240 m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (h_step_16059 e).2.2 he
      exact ((cd.continuous_lem_13 m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [h_step_11280, h_det, h_step_31208] with y aux_sym_6739 aux_sym_6395 aux_sym_7610 hf hh
  have hfG := cd.aux_eq_zero_lem_993 hf
  change cd.aux_sym_8385 m y = cd.aux_sym_8385 m (cd.aux_sym_240 m x) at hh
  have hzf : cd.complexDef_25 m y.1 = cd.zeta m y := cd.aux_eq_lem_8670 m y (hh.trans (cd.aux_eq_lem_991 hT m x))
  show mvpolyComplexFinsetDef_21 cd.pr cd.aux_sym_4881 (cd.a m) (cd.complexDef_185 m y) (aux_sym_4636 (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨aux_sym_6395 e, ?_, aux_sym_7610 e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [aux_sym_6904] at h1
    rw [cd.mvpoly_eval_eq_of_complex_lem hsq F m y aux_sym_6739] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.aux_ne_zero_lem_994 m y aux_sym_6739 _ v)
  · rw [eq_of_complex_lem_785]
    exact aux_sym_6739 i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [aux_sym_6904] at h2
    rw [hzf] at h2
    simp only [aux_sym_3303, eq_of_complex_lem_785]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [aux_sym_6904] at h3
    rw [hzf] at h3
    simp only [eq_of_complex_lem_198]
    linear_combination h3

theorem eventually_nhds_eq_zero_of_submodule_lem_2 (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (aux_sym_2720 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_step_31253 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun h_step_10445 : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + h_step_10445.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * h_step_10445.2 i)
    (S' : AuxNs274 (n + k) 0) :
    ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ cd.aux_sym_2504.aux_sym_8053 S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.aux_sym_2504.f i m x = 0) →
      cd.aux_sym_2504.h m x = cd.aux_sym_2504.h m x₀ → cd.aux_sym_2504.aux_sym_3966 m x = cd.aux_sym_2504.aux_sym_3966 m x₀ →
        cd.aux_sym_2504.zeta m x = cd.aux_sym_2504.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.aux_sym_8385 m y = cd.aux_sym_8385 m y₀ at hh
  change cd.complexDef_185 m y = cd.complexDef_185 m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have aux_sym_4786 := cd.complex_ne_zero_lem_79 hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.complex_sum_eq_of_submodule_lem_5 Λ hli aux_sym_2720 h_step_31253 hcomp m y, cd.complex_sum_eq_of_submodule_lem_5 Λ hli aux_sym_2720 h_step_31253 hcomp m y₀, hz]
  have hτ : (fun i => cd.aux_sym_6077 y (Sum.inr (Sum.inl i))) = fun i => cd.aux_sym_6077 y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.aux_decl_227 m) (fun i => cd.aux_sym_6077 y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.aux_sym_6077 y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.complex_sum_eq_lem_27 m y j
        have e2 := cd.complex_sum_eq_lem_27 m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.aux_sym_10903.surjective q
    change cd.aux_sym_6077 y p = cd.aux_sym_6077 y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [complexDef_185] at this
      exact mul_left_cancel₀ aux_sym_4786 (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.aux_sym_10903 (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ aux_sym_4786 (sub_right_injective this)
  exact Prod.ext h1 h2

end AuxStruct245

theorem norm_le_of_mvpoly_complex_lem_6 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : auxDef_11160 c c' → ℤ} {y : Fin (n + k) → ℂ} (h : mvpolyComplexNormDef_3 pr aux_sym_4881 T a d (aux_sym_4636 y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [aux_sym_4636, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem complex_eventually_le_of_mvpoly_lem_3 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : AuxNs274 (n + k) 0} {g : ℕ → X (n + k) 0 → auxDef_11160 c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (aux_sym_9572 : ∀ m, 1 ≤ T m) (h_step_43943 : aux_sym_7508 S (fun m x => mvpolyComplexNormDef_3 pr aux_sym_4881 (T m) (a m) (g m x) (aux_sym_4636 x.1)))
    (hμ : ∀ i, μ i ∈ aux_sym_2662.GL.Loc T S) (p : auxDef_3503 c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖complexSumDef_14 T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have h_step_1213 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (aux_sym_9572 m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [h_step_43943] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have h_step_18917 : 0 < T m := by linarith [aux_sym_9572 m]
    simp only [complexSumDef_14, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_step_18917]
    exact ((div_le_one h_step_18917).2 hb).trans (h_step_1213 m)
  · have hL : μ i ∈ aux_sym_2662.GL.eventuallySumDef T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, h_step_43943] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have aux_sym_5944 := hr x hx
    simp only [complexSumDef_14]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have aux_sym_8919 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have aux_sym_6739 : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (norm_le_of_mvpoly_complex_lem_6 aux_sym_5944 j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [h_step_1213 m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [aux_sym_8919, aux_sym_6739]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := h_step_1213 m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [h_step_43943] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have h_step_18917 : 0 < T m := by linarith [aux_sym_9572 m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg h_step_18917.le).2 fun j => (norm_le_of_mvpoly_complex_lem_6 (hm x hx) j).1
    simp only [complexSumDef_14, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_step_18917, div_le_iff₀ h_step_18917]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          complex_norm_le_lem_115 _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (h_step_1213 m)) h_step_18917.le

theorem aux_lem_26702 : aux_sym_2662.AuxNs667.auxDef_8449 := by
  intro hcell hq aux_sym_2060 h_step_55372 h1b h_step_52498 h_step_17385 h_step_45510 pf pc n k c c' pr aux_sym_4881 T a S g σ h_step_23329 h_step_46734 aux_sym_9862 hσ h_step_22632
    h_step_48459 Pm δ aux_sym_8921 h_step_1237
  obtain ⟨s', ℓ, μ, μ', κ, κ', aux_sym_8119, hli, aux_sym_2720, h_step_31253, h_step_29808, hcomp, h_step_20685⟩ :=
    aux_sym_2060 (n + k) (aux_sym_2662.GL.Loc T S)
  have aux_sym_9572 : ∀ m, 1 ≤ T m := h_step_23329.2
  have h_step_23726 : Tendsto T aux_sym_10496 atTop := h_step_23329.1
  have hμ : ∀ i, μ i ∈ aux_sym_2662.GL.Loc T S := fun i => aux_sym_2720 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_43943 : aux_sym_7508 S (fun m x => mvpolyComplexNormDef_3 pr aux_sym_4881 (T m) (a m) (g m x) (aux_sym_4636 x.1)) :=
    aux_lem_8854 h_step_46734 (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, h_step_29876, aux_sym_600, hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T h_step_23329 S
    (Fintype.card (auxDef_3503 c c' s' ℓ))
    (fun q => complexSumDef_14 T g μ μ' ((Fintype.equivFin (auxDef_3503 c c' s' ℓ)).symm q))
    (fun q => complex_eventually_le_of_mvpoly_lem_3 μ μ' aux_sym_9572 h_step_43943 hμ _) aux_sym_9862
  let cd : AuxStruct245 n k c c' :=
    ⟨pr, aux_sym_4881, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have h_step_30460 : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have aux_sym_2202 : ∀ᶠ m in aux_sym_10496, cd.aux_sym_3628 S' m := by
    filter_upwards [hx0, h_step_43943, Filter.eventually_all.2 h_step_1237] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.aux_sym_2504.aux_sym_8053 S') := by
    refine ⟨η', aux_sym_600, cd.aux_lem_22950 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [aux_sym_9572 m]) _)).2
      fun q => hm q x hx
  have h_step_2659 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in aux_sym_10496, ‖aux_sym_2758 (cd.complexDef_311 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      aux_sym_7508 (cd.aux_sym_2504.aux_sym_8053 S') (fun m y => aux_sym_5128 cd.T m < (cd.complexDef_311 m (Fin.castAdd k i) +
        cd.linearMapRingHomComplexDef_3 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ aux_sym_2662.GL.Loc T S
    · left
      have hk := (h_step_29808 _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, h_step_43943] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.complexDef_311 m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := complex_sum_lem_11 μ μ' κ κ' h_step_31253 (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have aux_sym_6739 := hz.2.2.2.2 i
      rw [AuxStruct245.eq_of_complex_lem_785] at aux_sym_6739
      exact norm_le_of_complex_lem_139 _ aux_sym_6739
    · right
      refine cd.aux_lem_22950 ?_
      filter_upwards [aux_lem_25635 (h_step_48459 _ hj) hsub] with m hm x hx
      have h1 : aux_sym_5128 T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [h_step_22632 i, one_mul] at h1
      show aux_sym_5128 T m < (cd.complexDef_311 m (Fin.castAdd k i) + cd.linearMapRingHomComplexDef_3 (Fin.castAdd k i) (cd.aux_sym_240 m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.aux_sym_240 m x).2 l).im
      rw [← cd.complex_sum_eq_lem_5 m (cd.aux_sym_240 m x) _, cd.aux_eq_lem_9331 h_step_31253 m x]
      exact h1
  have h_step_1752 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      aux_sym_7508 (cd.aux_sym_2504.aux_sym_8053 S') (fun m y => aux_sym_5128 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ aux_sym_2662.GL.Loc T S
    · exact Or.inl ((h_step_29808 _).1 hj)
    · right
      refine cd.aux_lem_22950 ?_
      filter_upwards [aux_lem_25635 (h_step_48459 _ hj) hsub] with m hm x hx
      have h1 : aux_sym_5128 T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show aux_sym_5128 T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.aux_sym_240 m x) (Fin.natAdd n j)).im
      rw [cd.aux_eq_lem_9331 h_step_31253 m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, h_step_30460]
      exact h1
  refine ⟨S', cd.aux_sym_2504, hsub, h_step_29876, ?_, ?_⟩
  · exact {
      inj := fun m => cd.of_sum_lem_8 h_step_31253 m _
      base := hbase
      fld_811 := fun q => cd.of_mvpoly_complex_lem_67 h_step_55372 h1b h_step_52498 h_step_17385 h_step_23329 hq _ hbase h_step_2659 h_step_1752 δ aux_sym_8921 _
      fld_662 := fun q => cd.aux_lem_22950 (cd.eq_zero_of_eventually_sum_lem aux_sym_9572 h_step_31253 hsq S' aux_sym_2202 _)
      mvpoly_eval_fld_2 := fun e => ⟨Fintype.equivFin (mvpolyComplexFinsetDef_16 c c' aux_sym_4881) (Sum.inl e), fun m x => by
        show cd.aux_sym_6904 ((Fintype.equivFin (mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881)).symm
          (Fintype.equivFin (mvpolyComplexFinsetDef_16 c c' cd.aux_sym_4881) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      fld_887 := fun m x _ => cd.aux_eq_lem_11658 aux_sym_9572 m x
      fld_2360 := fun m x _ => cd.aux_eq_lem_9331 h_step_31253 m x
      fld_936 := fun e e' h => Sum.inl_injective (cd.aux_sym_10903.injective h)
      fld_787 := fun m x e => rfl
      linear_map_complex_fld := cd.linear_map_complex_le_of_tendsto_lem h_step_23726
      aux_sym_7816 := fun m x => cd.complex_sum_eq_of_submodule_lem_5 _ hli aux_sym_2720 h_step_31253 hcomp m x
      aux_sym_9886 := by
        show ℓ + Module.finrank ℚ (aux_sym_2662.GL.Loc T S) = n + k
        rw [← aux_sym_2720, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      sum_fld_8 := fun h_step_15108 hκ hm => hκ (hcomp h_step_15108 hm)
      fld_2504 := le_rfl
      eventually_fld_2 := cd.eventually_eq_lem_29 aux_sym_9572 S'
      h_bound := fun _ => cd.eventually_norm_le_lem aux_sym_9572
      encode := cd.eventually_nhds_eq_zero_of_sum_lem aux_sym_9572 h_step_31253 hsq S' aux_sym_2202
      aux_sym_2534 := cd.eventually_nhds_eq_zero_of_submodule_lem_2 aux_sym_9572 _ hli aux_sym_2720 h_step_31253 hcomp h_step_20685 S' }
  · unfold AuxNs223.aux_decl_878
    exact ⟨rfl, fun l => cd.aux_sym_10903 (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end aux_sym_2662.AuxNs667.MvpolyFinrankNs4
