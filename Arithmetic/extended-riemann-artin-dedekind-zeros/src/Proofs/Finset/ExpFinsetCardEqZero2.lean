module

public import Proofs.Finset.ExpFinsetCard6

@[expose] public section

open Finset

namespace aux_sym_4249

open AuxNs787

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : AuxNs5159}

omit [∀ v, Fintype (X v)] in
theorem AuxNs3436.aux_eq_zero_lem_13 {S : (∀ v, X v) → ℚ} (h : AuxNs3436 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hS
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, aux_sym_5944⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := aux_sym_5944 fun v _ => x v
  simp [aux_decl_897, aux_decl_727, aux_sym_9569] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hx))] at key
  have h1 : Real.exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
      (Real.exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ => x v) := by linarith
  have : (Z (fun v _ => x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

theorem exp_le_lem_124 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : AuxNs3436 O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.AuxNs5983 fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      AuxNs1291 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (aux_sym_9569 k S)
        (aux_sym_9569 k T) := by
  obtain ⟨r, hr, hA⟩ := h.approx
  refine ⟨r + aux_decl_269 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c / η := by positivity
  have hl := aux_le_lem_2975 T
  refine (AuxNs5159.AuxNs5983.aux_sym_226 (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
    hL)).mono fun C hC n ⟨_, hn⟩ k hk θ => ?_
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have aux_sym_6142 := Nat.cast_nonneg (α := ℝ) k
  by_cases aux_sym_11025 : (n : ℝ) ≤ (1 + c / η) * k
  · refine (hn k (by nlinarith) θ).mono (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_le_exp.2 (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_11025 (by positivity : 0 ≤ L * C)]
  · refine (card_lem_51 (aux_sym_9569 k S) hT h0 k θ).mono (Real.exp_pos _).le ?_
      ((exp_le_lem_70 hl k).trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [card_eq_lem_14, Nat.cast_pow]
    have e : c * k = η * (c / η * k) := by field_simp
    exact (exp_le_lem_70 (Nat.cast_nonneg _) k).trans (Real.exp_le_exp.2 (by nlinarith))

theorem AuxNs2807.aux_lem_9145 {S T R : (∀ v, X v) → ℚ} (hA : AuxNs2807 T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : AuxNs3436 O S T) : AuxNs3436 O (S + R) (T + R) := by
  obtain ⟨r, hr⟩ := exp_le_lem_124 hT h0 h
  refine AuxNs3436.of_exp_lem_14 hTR (r + aux_decl_269 R) fun η hη => ?_
  have hl := aux_le_lem_2975 R
  refine (((hr (η / 2) (by positivity) (2 + aux_decl_269 R) (by linarith)).aux_decl_400
    (O.aux_le_lem_8955 (2 * 2 / (η / 2) ^ 2))).aux_decl_400 (O.aux_le_lem_8955 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ => ?_
  have hb := AuxNs1291.aux_decl_5 (θ := θ) (S := aux_sym_9569 n (S + R)) (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x => by rw [sum_eq_lem_166, Rat.cast_sum, mul_sum]; simp)
    fun k => hA.exp_lem_45 hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)
  have aux_sym_1930 := Nat.cast_nonneg (α := ℝ) n
  refine hb.mono ?_ ?_ (le_of_eq (by rw [← Real.exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp n)
      (Real.exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) aux_sym_1930
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := exp_le_lem_256 (by positivity : 0 < η / 2) hn
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (η / 2 * n)
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

theorem sum_mem_of_finset_lem_75 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x => ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_of_option_lem_4 {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (aux_sym_6263 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (aux_sym_4469 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, AuxNs3436 O (S i) (T i)) :
    AuxNs3436 O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, AuxNs3436 O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs3436.aux_lem_24561 (sum_mem_of_finset_lem_75 _ hS) (AuxNs451.aux_sym_169 _)
  | insert j s hj ih =>
    have hE := sum_mem_of_finset_lem_75 univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    have hR := sum_mem_of_finset_lem_75 (univ.erase j) (hP s)
    refine AuxNs2807.aux_lem_9145 ⟨fun v a => μ v a = some j, aux_sym_4469 j, fun x hx v => ?_⟩ (hT j).1 (hT j).2 hR hE
      (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [aux_sym_4469 i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [aux_sym_6263 i x hx v]

def aux_sym_10226 {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem aux_lem_14938 (h : Integral S) : Integral (aux_sym_10226 o g S) := fun z => by
  unfold aux_sym_10226
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem aux_lem_26141 : AuxNs2818 (aux_sym_10226 o g S) S :=
  AuxNs2818.aux_sym_60 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp only [aux_sym_10226, apply_ite Int.cast, Int.cast_one, Int.cast_zero, Fintype.prod_boole]
    split_ifs <;> simp

theorem eq_of_option_lem_51 {z : ∀ v, Option ι × A v} (h : aux_sym_10226 o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra aux_sym_6589
  exact h (if_neg fun h' => aux_sym_6589 (h' v))

theorem aux_eq_lem_12026 (a : ∀ v, A v) : aux_sym_10226 o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  if_pos fun _ => rfl
end

theorem sum_lem_246 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, AuxNs3436 O (S i) (T i)) : AuxNs3436 O (∑ i, S i) (aux_sym_3244 T) := by
  have hD := Integral.aux_sym_3244 fun i => (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x => isEmptyElim x]
    exact AuxNs3436.aux_lem_24561 hD (aux_lem_7328 _).aux_sym_81
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i => Function.ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i => y i v
  have key := sum_of_option_lem_4 (fun v (z : Option ι × X v × ∀ i, W i v) => z.1)
    (S := fun i => aux_sym_10226 none (fun v a => a.1) (S i))
    (T := fun i => aux_sym_10226 (some i) (fun v a => a.2 i) (T i))
    (fun i => aux_lem_14938 (hS i))
    (fun i => ⟨aux_lem_14938 (hT i).1,
      Function.ne_iff.2 ⟨fun v => (some i, x₀ v, w₀ v), by rw [aux_eq_lem_12026]; exact hy i⟩⟩)
    (fun i x hx v => eq_of_option_lem_51 hx v) (fun i x hx v => eq_of_option_lem_51 hx v) fun i =>
      AuxNs3436.aux_lem_15440 (aux_lem_14938 (hT i).1) aux_lem_26141.aux_sym_81
        ((h i).aux_lem_18878 (aux_lem_14938 (hT i).1)
        (AuxNs451.sub' (fun v b => (some i, x₀ v, Function.update (w₀ v) i b)) fun z => by
          simp [aux_sym_10226]))
  exact AuxNs3436.aux_lem_15440 hD
    (AuxNs451.sub' (fun v x => (none, x, w₀ v)) fun x => by simp [Finset.sum_apply, aux_sym_10226])
    (key.aux_lem_18878 hD (AuxNs451.sum_lem_123 fun i => aux_lem_26141.aux_sym_81))

theorem sum_lem_162 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, AuxNs3436 O (S i) (T i)) :
    AuxNs3436 O (∑ i, S i) (aux_sym_3244 T) := by
  obtain ⟨q, hq, h_step_32101⟩ := aux_lem_3193 (aux_sym_8914 (Classical.arbitrary V) S)
  have := (sum_lem_246 (fun i x => by
    obtain ⟨m, hm⟩ := h_step_32101 fun v => (x v, i)
    exact ⟨m, by simpa [aux_sym_8914] using hm⟩) hT fun i => (h i).aux_lem_238 q).aux_lem_238 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this

theorem aux_lem_9145 {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : AuxNs3436 O S (aux_sym_6806 (finset_aux (A := Fin J) univ) T))
    (h' : AuxNs3436 O S' (aux_sym_6806 (finset_aux (A := Fin J') univ) T)) :
    AuxNs3436 O (S + S') (aux_sym_6806 (finset_aux (A := Fin (J + J')) univ) T) := by
  have aux_sym_5944 : ∀ {S : (∀ v, X v) → ℚ}, AuxNs3436 O S (aux_sym_6806 (finset_aux (A := Fin 0) univ) T) → S = 0 := fun h =>
    AuxNs3436.aux_eq_zero_lem_13 (by rwa [show aux_sym_6806 (finset_aux (A := Fin 0) univ) T = 0 from
      funext fun z =>    isEmptyElim (z (Classical.arbitrary V)).1] at h)
  rcases Nat.eq_zero_or_pos J with rfl | aux_sym_5952
  · rwa [aux_sym_5944 h, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · rwa [aux_sym_5944 h', add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have aux_sym_8036 : ∀ K, 0 < K → aux_sym_6806 (finset_aux (A := Fin K) univ) T ≠ 0 := fun K hK =>
    Function.ne_iff.2 ⟨fun v => (⟨0, hK⟩, y v), by simpa [aux_sym_6806, finset_aux] using hy⟩
  have hs := sum_lem_162 (S := fun b => cond b S S')
    (T := fun b => aux_sym_6806 (finset_aux (A := Fin (cond b J J')) univ) T)
    (fun b => ⟨(of_finset_lem_158 _).aux_sym_6806 hT, aux_sym_8036 _ (by cases b <;> assumption)⟩) fun b => by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, h_step_10338⟩ := sum_eq_lem_366 fun b => aux_sym_6806 (finset_aux (A := Fin (cond b J J')) univ) T
  choose R' hR' h_step_51452 using fun b => AuxNs2818.aux_lem_233 (h_step_10338 b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  have e : ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR' b
  refine hs.aux_lem_18878 ((of_finset_lem_158 _).aux_sym_6806 hT) ?_
  rw [hR, e]
  exact ((AuxNs2818.aux_sym_39 fun p : (Σ b, Fin (cond b J J')) => h_step_51452 p.1 p.2).trans
    ((of_finset_card_lem_8 univ (by simp [Fintype.card_sigma])).aux_sym_6806 (AuxNs2818.aux_sym_169 T))).aux_sym_81

end OrderDual

end aux_sym_4249
