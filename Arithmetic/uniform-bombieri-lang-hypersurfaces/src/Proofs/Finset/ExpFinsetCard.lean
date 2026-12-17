module

public import Proofs.Topology.FilterExpFinset2

@[expose] public section

open Finset

namespace aux_sym_4249.OrderDual

open AuxNs787

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem aux_lem_7328 [Nonempty V] (T : (∀ v, Y v) → ℚ) : AuxNs2818 (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [aux_decl_727]⟩

theorem sum_lem_178 {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ} {T : ι → (∀ v, Y v) → ℚ}
    (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i) (h : ∀ i, AuxNs2818 (S i) (T i)) :
    AuxNs2818 (∑ i, S i) (∑ i, T i) := by
  refine (AuxNs2818.sum_lem_123 (W := fun _ => Y) h).trans
    (AuxNs2818.aux_sym_60 (fun v z => if z.1 = μ v z.2 then 1 else 0) (fun _ z => z.2) fun z => ?_)
  rw [sum_eq_lem_596, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h_step_12338 : auxDef_2204 (W := fun _ => Y) T i z = if ∀ v, (z v).1 = i then T i fun v => (z v).2 else 0 := by
    unfold auxDef_2204
    split_ifs with hz
    · exact congrArg _ (funext fun v => eq_rec_constant ..)
    · rfl
  rw [h_step_12338]
  by_cases h0 : T i (fun v => (z v).2) = 0
  · simp [h0]
  · simp [hμ i _ h0, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem sum_lem_64 {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : AuxNs1291 θ acc J H S T) (φ : ι → (∀ v, X' v) → ∀ v, X v)
    (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i)) (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, AuxNs2818 Q T → AuxNs2818 (∑ i, fun x => Q (φ i x) * m i x) T') :
    AuxNs1291 θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, W, aux_sym_5952, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) (b : ℝ) (x : ∀ v, X' v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ i, f (φ i x) * m i x| ≤ b * M := fun f b x hb hf => by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) hb))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨κ, _, fun k => ∑ i, fun x => R k (φ i x) * m i x, c, fun x => ∑ i, W (φ i x) * w i x, aux_sym_5952,
    fun k => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq, h_step_370, aux_sym_5944⟩ := (hR k).1
    refine ⟨q, hq, h_step_370.trans (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans h_step_370) hM1), ?_⟩
    convert hres _ aux_sym_5944 using 1
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc]
  · simpa [Finset.sum_apply] using key _ H x (zero_le_one.trans (hR k).1.aux_sym_95) (hR k).2
  · convert key _ acc x ((abs_nonneg _).trans (h (φ (Classical.arbitrary ι) x))) h using 2
    simp only [Finset.sum_apply, hw, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    push_cast
    rw [sum_comm, mul_sum]
    simp only [mul_sum]

def aux_decl_1013 {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem finset_sum_eq_lem_127 (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    aux_sym_9569 n (S + R) = ∑ s : Finset (Fin n), fun x => aux_decl_1013 s S x * aux_decl_1013 sᶜ R x := by
  funext x
  simp only [aux_sym_9569, aux_decl_1013, Pi.add_apply, Finset.sum_apply]
  exact Fintype.prod_add _ _

theorem of_finset_lem_82 {n : ℕ} (s : Finset (Fin n)) {R : (∀ v, X v) → ℚ} (hR : Integral R) :
    Integral (aux_decl_1013 s R) := fun x => by
  choose r hr using hR
  exact ⟨∏ i ∈ s, r fun v => x v i, by simp [aux_decl_1013, hr]⟩

theorem exp_finset_le_lem_12 (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(aux_decl_1013 sᶜ R x : ℝ)| ≤ Real.exp (aux_decl_269 R * n) := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 : ℝ)) fun i => |(R fun v => x v i : ℝ)|
  simp only [prod_const_one, one_mul] at h
  simp only [aux_decl_1013, Rat.cast_prod, abs_prod]
  rw [← h, mul_comm, Real.exp_nat_mul, ← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  linarith [aux_le_lem_10656 R fun v => x v i, Real.add_one_le_exp (aux_decl_269 R)]

def AuxNs2807 (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem AuxNs2807.sum_of_finset_lem_8 {T R : (∀ v, X v) → ℚ} (h : AuxNs2807 T R) {n : ℕ} {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, AuxNs2818 (Q s) fun x => aux_decl_1013 s T x * aux_decl_1013 sᶜ R x) : AuxNs2818 (∑ s, Q s) (aux_sym_9569 n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [finset_sum_eq_lem_127]
  refine sum_lem_178 (fun v x => univ.filter fun i => μ v (x i)) (fun s x hx v => ?_) hQ
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hi => by_contra fun his => ?_, fun hi => ?_⟩
  · exact hR _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_compl.2 his)) v hi
  · exact hT _ (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i hi) v

theorem aux_eq_lem_14036 {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    aux_decl_1013 (univ.map a) S x = aux_sym_9569 k S fun v j => x v (a j) := prod_map ..

theorem aux_lem_940 {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : AuxNs2818 Q (aux_sym_9569 k T)) :
    AuxNs2818 (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * aux_decl_1013 (univ.map a)ᶜ R x)
      fun x => aux_decl_1013 (univ.map a) T x * aux_decl_1013 (univ.map a)ᶜ R x := by
  refine (AuxNs2818.sub' (T := aux_sym_6806 Q (aux_decl_1013 (univ.map a)ᶜ R)) (fun v x => (fun j => x (a j), x)) fun _ => rfl).trans
    ((hQ.aux_sym_6806 (AuxNs2818.aux_sym_169 _)).trans (AuxNs2818.sub' (fun v z => Function.extend a z.1 z.2) fun z => ?_))
  rw [aux_eq_lem_14036, aux_sym_6806]
  simp only [a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => congrArg R (funext fun v => (Function.extend_apply' _ _ _ ?_).symm)
  simpa using hi

def aux_sym_8131 (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => aux_decl_1013 s S x * if s.card = k then aux_decl_1013 sᶜ R x else 0

theorem sum_eq_lem_166 (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    aux_sym_9569 n (S + R) x = ∑ k : Fin (n + 1), aux_sym_8131 n k S R x := by
  simp only [finset_sum_eq_lem_127, aux_sym_8131, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.card < n + 1 := Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))
  rw [Fintype.sum_eq_single ⟨s.card, hs⟩ fun k hk => ?_, ite_eq_left rfl]
  rw [ite_eq_right fun e => hk (Fin.ext e.symm), mul_zero]

theorem AuxNs2807.exp_lem_45 [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : AuxNs2807 T R) (hR : Integral R) {n k : ℕ}
    (hk : k ≤ n) {θ acc J H : ℝ} (hA : AuxNs1291 θ acc J H (aux_sym_9569 k S) (aux_sym_9569 k T)) :
    AuxNs1291 θ (acc * Real.exp (aux_decl_269 R * n)) J (H * Real.exp (aux_decl_269 R * n)) (aux_sym_8131 n k S R) (aux_sym_9569 n (T + R)) := by
  have ha : ∀ s : Finset (Fin n), ∃ a : Fin k ↪ Fin n, s.card = k → univ.map a = s := fun s => by
    by_cases hs : s.card = k
    · exact ⟨(s.orderEmbOfFin hs).toEmbedding, fun _ => s.map_orderEmbOfFin_univ hs⟩
    · exact ⟨Fin.castLEEmb hk, fun e => absurd e hs⟩
  choose a ha using ha
  have key := sum_lem_64 (T' := aux_sym_9569 n (T + R)) hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j))
    (fun s x => if s.card = k then aux_decl_1013 sᶜ R x else 0) (fun s x => ?_)
    (Real.one_le_exp (mul_nonneg (aux_le_lem_2975 R) n.cast_nonneg))
    (fun x => le_trans (sum_le_sum fun s _ => ?_) (exp_finset_le_lem_12 n R x)) fun Q hQ => h.sum_of_finset_lem_8 fun s => ?_
  · convert key using 1
    refine sum_congr rfl fun s _ => funext fun x => ?_
    split_ifs with hs
    · rw [← aux_eq_lem_14036, ha s hs]
    · simp
  · split_ifs
    exacts [of_finset_lem_82 _ hR x, ⟨0, rfl⟩]
  · split_ifs <;> simp
  · by_cases hs : s.card = k
    · simpa only [ha s hs, hs, ite_true] using aux_lem_940 (a s) R hQ
    · simp only [hs, ite_false, mul_zero]
      exact aux_lem_7328 _

theorem card_lem_51 [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (k : ℕ) (θ : ℝ) : AuxNs1291 θ 0 (Fintype.card (∀ v, X v)) (aux_decl_269 T ^ k) S (aux_sym_9569 k T) := by
  classical
  have aux_sym_3753 : AuxNs3608 (aux_decl_269 T ^ k) (aux_sym_9569 0 T) (aux_sym_9569 k T) := AuxNs3608.aux_lem_14589 hT h0 (aux_le_lem_10656 T) k.zero_le
  refine ⟨∀ v, X v, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨AuxNs2818.aux_lem_7599 ?_ aux_sym_3753, fun x => ?_⟩, fun x => ?_⟩
  · refine AuxNs2818.aux_sym_60 (fun v x => if x = x₀ v then 1 else 0) (fun _ _ => Fin.elim0) fun x => ?_
    simp [aux_sym_9569, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole, funext_iff]
  · have := aux_sym_3753.aux_sym_95
    by_cases hx : x = x₀ <;> simp [hx, this, zero_le_one.trans this]
  · simp [apply_ite (Rat.cast : ℚ → ℝ)]

end aux_sym_4249.OrderDual
