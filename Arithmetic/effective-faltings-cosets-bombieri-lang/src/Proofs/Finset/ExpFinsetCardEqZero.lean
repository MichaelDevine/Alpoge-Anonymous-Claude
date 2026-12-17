module

public import Proofs.Finset.ExpFinsetCard

@[expose] public section

open Finset

namespace aux_sym_4249

open AuxNs787

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : AuxNs5159}

omit [∀ v, Fintype (X v)] in
theorem AuxNs3436.aux_eq_zero_lem_13 {S : (∀ v, X v) → ℚ} (h : AuxNs3436 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, aux_sym_5944⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have h_step_38512 : aux_sym_9569 (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [aux_sym_9569]
  have hz := aux_sym_5944 fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [h_step_38512] at hz
  simp only [aux_decl_897, aux_decl_727, mul_zero, aux_sym_9569, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem exp_le_lem_124 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : AuxNs3436 O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.AuxNs5983 fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      AuxNs1291 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (aux_sym_9569 k S) (aux_sym_9569 k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := aux_le_lem_2975 T
  refine ⟨r + aux_decl_269 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (AuxNs5159.AuxNs5983.aux_sym_226 (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have aux_sym_6142 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (card_lem_51 _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((exp_le_lem_70 ht k).trans (by gcongr; linarith))
    rw [card_eq_lem_14, Nat.cast_pow]
    refine (exp_le_lem_70 hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem AuxNs2807.aux_lem_9145 {S T R : (∀ v, X v) → ℚ} (hA : AuxNs2807 T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : AuxNs3436 O S T) : AuxNs3436 O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := exp_le_lem_124 hT h0 h
  have hρ := aux_le_lem_2975 R
  refine AuxNs3436.of_exp_lem_14 hTR (r + aux_decl_269 R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + aux_decl_269 R) (by linarith)).aux_decl_400
    ((O.aux_le_lem_8955 1).aux_decl_400 (O.aux_le_lem_8955 (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := AuxNs1291.aux_decl_5 (θ := θ) (acc := 0) (S := aux_sym_9569 n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => aux_sym_8131 n k S R)
    (c := fun _ => θ) (fun x => by simp [sum_eq_lem_166, mul_sum])
    fun k => hA.exp_lem_45 hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (exp_le_lem_256 (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem sum_mem_of_finset_lem_75 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_of_option_lem_4 {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (aux_sym_6263 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (aux_sym_4469 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, AuxNs3436 O (S i) (T i)) :
    AuxNs3436 O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, AuxNs3436 O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact AuxNs3436.aux_lem_24561 (sum_mem_of_finset_lem_75 _ (hint _)) (by simpa using AuxNs451.aux_sym_169 _)
    | insert j s hj ih =>
      refine ih.trans (sum_mem_of_finset_lem_75 _ (hint _)) ?_
      have h_step_12352 : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := sum_mem_of_finset_lem_75 univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_step_12352] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_step_12352,
        piecewise_eq_of_notMem _ _ _ hj]
      refine AuxNs2807.aux_lem_9145 ⟨fun v x => μ v x = some j, aux_sym_4469 j, fun x hx v aux_sym_6589 => ?_⟩ (hT j).1 (hT j).2
        (sum_mem_of_finset_lem_75 _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((aux_sym_4469 i x hx v).symm.trans aux_sym_6589))
      · exact Option.some_ne_none j (aux_sym_6589.symm.trans (aux_sym_6263 i x hx v))
  simpa using key univ

def aux_sym_10226 {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem aux_lem_26141 : AuxNs2818 (aux_sym_10226 o g S) S :=
  AuxNs2818.aux_sym_60 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [aux_sym_10226, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem eq_of_option_lem_51 {z : ∀ v, Option ι × A v} (h : aux_sym_10226 o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun aux_sym_6589 => h (ite_eq_right fun aux_sym_3246 => aux_sym_6589 (aux_sym_3246 v))

theorem aux_eq_lem_12026 (a : ∀ v, A v) : aux_sym_10226 o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem sum_lem_246 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, AuxNs3436 O (S i) (T i)) : AuxNs3436 O (∑ i, S i) (aux_sym_3244 T) := by
  have hD : Integral (aux_sym_3244 T) := Integral.aux_sym_3244 fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact AuxNs3436.aux_lem_24561 hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => aux_sym_10226 none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => aux_sym_10226 (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => aux_lem_26141.aux_decl_440 (hT i).1
  have back : ∀ i, AuxNs451 (T i) (T' i) := fun i =>
    AuxNs451.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', aux_eq_lem_12026, Function.update_self]
  have main : AuxNs3436 O (∑ i, S' i) (∑ i, T' i) :=
    sum_of_option_lem_4 (fun _ z => z.1) (fun i => aux_lem_26141.aux_decl_440 (hS i))
      (fun i => ⟨hT' i, (back i).aux_sym_356 (hT i).2⟩) (fun _ _ => eq_of_option_lem_51) (fun _ _ => eq_of_option_lem_51)
      fun i => ((h i).aux_lem_18878 (hT' i) (back i)).aux_lem_15440 (hT' i) aux_lem_26141.aux_sym_81
  refine (main.aux_lem_18878 hD (AuxNs451.sum_lem_123 fun i => aux_lem_26141.aux_sym_81)).aux_lem_15440 hD ?_
  refine AuxNs451.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', aux_eq_lem_12026]

theorem sum_lem_162 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, AuxNs3436 O (S i) (T i)) :
    AuxNs3436 O (∑ i, S i) (aux_sym_3244 T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := aux_lem_3193 (aux_sym_8914 u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (sum_lem_246 (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).aux_lem_238 q).aux_lem_238 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem aux_lem_9145 {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : AuxNs3436 O S (aux_sym_6806 (finset_aux (A := Fin J) univ) T)) (h' : AuxNs3436 O S' (aux_sym_6806 (finset_aux (A := Fin J') univ) T)) :
    AuxNs3436 O (S + S') (aux_sym_6806 (finset_aux (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, AuxNs3436 O R (aux_sym_6806 (finset_aux (A := Fin 0) univ) T) → R = 0 := fun hR =>
    AuxNs3436.aux_eq_zero_lem_13 (Subsingleton.elim (aux_sym_6806 (finset_aux (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := sum_lem_162 (S := fun b => cond b S S') (T := fun b => aux_sym_6806 (finset_aux (A := A b) univ) T)
    (fun b => ⟨(of_finset_lem_158 _).aux_sym_6806 hT, aux_ne_zero_lem_132 (ne_zero_of_finset_lem_31 _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.aux_lem_18878 ((of_finset_lem_158 _).aux_sym_6806 hT) (AuxNs2818.aux_sym_81 ?_)
  obtain ⟨D, hD, hres⟩ := sum_eq_lem_366 fun b => aux_sym_6806 (finset_aux (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).aux_lem_233
  have hsplit : aux_sym_3244 (fun b => aux_sym_6806 (finset_aux (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (AuxNs2818.aux_sym_39 fun p : Σ b, A b => hRT p.1 p.2).trans ((of_finset_card_lem_8 univ (by simp [A])).aux_sym_6806 (AuxNs2818.aux_sym_169 T))

end OrderDual

end aux_sym_4249
