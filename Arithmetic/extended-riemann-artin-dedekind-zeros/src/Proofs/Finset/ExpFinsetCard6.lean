module

public import Proofs.Topology.FilterExpFinset4

@[expose] public section

open Finset

namespace aux_sym_4249.OrderDual

open AuxNs787

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem aux_lem_7328 [Nonempty V] (T : (∀ v, Y v) → ℚ) : AuxNs2818 (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [aux_decl_727]⟩

theorem sum_lem_178 {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : ι → (∀ v, Y v) → ℚ} (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i)
    (h : ∀ i, AuxNs2818 (S i) (T i)) :
    AuxNs2818 (∑ i, S i) (∑ i, T i) := by
  refine (AuxNs2818.sum_lem_123 h).trans (AuxNs2818.aux_sym_60 (fun v z => if z.1 = μ v z.2 then 1 else 0)
    (fun _ z => z.2) fun z => ?_)
  simp only [sum_eq_lem_596, auxDef_2204, eq_rec_constant, Finset.sum_apply, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero, Fintype.prod_boole, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hT : T i (fun v => (z v).2) = 0
  · simp [hT]
  · simp [hμ i _ hT]

theorem sum_lem_64 {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : AuxNs1291 θ acc J H S T)
    (φ : ι → (∀ v, X' v) → ∀ v, X v) (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i))
    (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, AuxNs2818 Q T → AuxNs2818 (∑ i, fun x => Q (φ i x) * m i x) T') :
    AuxNs1291 θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, Z, hc, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) b, (∀ y, |f y| ≤ b) →
      ∀ x, |∑ i, f (φ i x) * (m i x : ℝ)| ≤ b * M :=
    fun f b hf x => (abs_sum_le_sum_abs _ _).trans <| by
      simp only [abs_mul, ← mul_sum]
      grw [sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf (φ i x)) (abs_nonneg _),
        ← mul_sum, hM]
      exact (abs_nonneg _).trans (hf (φ (Classical.arbitrary ι) x))
  refine ⟨κ, _, fun k x => ∑ i, R k (φ i x) * m i x, c, fun x => ∑ i, Z (φ i x) * w i x, hc,
    fun k => ?_, fun x => ?_⟩
  · obtain ⟨⟨q, hq, h_step_370, hz⟩, hb⟩ := hR k
    refine ⟨⟨q, hq, h_step_370.trans (le_mul_of_one_le_right (by linarith [(hR k).1.aux_sym_95]) hM1), ?_⟩,
      fun x => by push_cast; exact key _ _ hb x⟩
    convert hres _ hz using 1
    ext x; simp [Finset.sum_apply, mul_sum, mul_assoc]
  · convert key _ _ h x using 2
    simp only [Finset.sum_apply, hw]; push_cast
    simp only [sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]

def aux_decl_1013 {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem finset_sum_eq_lem_127 (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    aux_sym_9569 n (S + R) = ∑ s : Finset (Fin n), fun x => aux_decl_1013 s S x * aux_decl_1013 sᶜ R x := by
  ext x; simp [aux_sym_9569, aux_decl_1013, Finset.sum_apply, Fintype.prod_add]

theorem exp_finset_le_lem_12 (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(aux_decl_1013 sᶜ R x : ℝ)| ≤ Real.exp (aux_decl_269 R * n) := by
  simp only [aux_decl_1013, Rat.cast_prod, abs_prod]
  rw [mul_comm, Real.exp_nat_mul]
  calc _ = ∏ i, (1 + |(R fun v => x v i : ℝ)|) := by
        rw [Fintype.prod_add]; simp
    _ ≤ ∏ _i : Fin n, Real.exp (aux_decl_269 R) := by
        gcongr with i
        exact (add_comm _ _).trans_le <| (Real.add_one_le_exp _).trans <| Real.exp_le_exp.2 <|
          single_le_sum (f := fun y => |(R y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ _)
    _ = _ := by simp

def AuxNs2807 (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem AuxNs2807.sum_of_finset_lem_8 {T R : (∀ v, X v) → ℚ} (h : AuxNs2807 T R) {n : ℕ}
    {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, AuxNs2818 (Q s) fun x => aux_decl_1013 s T x * aux_decl_1013 sᶜ R x) :
    AuxNs2818 (∑ s, Q s) (aux_sym_9569 n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [finset_sum_eq_lem_127]
  refine sum_lem_178 (fun v y => univ.filter fun i => μ v (y i)) (fun s y hy v => ?_) hQ
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
  ext i; by_cases hi : i ∈ s
  · simp [hi, hT _ (prod_ne_zero_iff.1 h1 i hi) v]
  · simp [hi, hR _ (prod_ne_zero_iff.1 h2 i (by simpa)) v]

theorem aux_eq_lem_14036 {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    aux_decl_1013 (univ.map a) S x = aux_sym_9569 k S fun v j => x v (a j) := by
  simp [aux_decl_1013, aux_sym_9569, prod_map]

theorem aux_lem_940 {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : AuxNs2818 Q (aux_sym_9569 k T)) :
    AuxNs2818 (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * aux_decl_1013 (univ.map a)ᶜ R x)
      fun x => aux_decl_1013 (univ.map a) T x * aux_decl_1013 (univ.map a)ᶜ R x := by
  refine (AuxNs2818.sub' (fun v x => ((fun j => x (a j)), x)) fun _ => rfl).trans <|
    (hQ.aux_sym_6806 (AuxNs2818.aux_sym_169 _)).trans <| AuxNs2818.sub' (fun v p => Function.extend a p.1 p.2) fun p => ?_
  simp only [aux_sym_6806, aux_eq_lem_14036, a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  congr; ext v
  exact (Function.extend_apply' _ _ _ (by simpa using hi)).symm

def aux_sym_8131 (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => aux_decl_1013 s S x * if s.card = k then aux_decl_1013 sᶜ R x else 0

theorem sum_eq_lem_166 (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    aux_sym_9569 n (S + R) x = ∑ k : Fin (n + 1), aux_sym_8131 n k S R x := by
  rw [finset_sum_eq_lem_127]; simp only [aux_sym_8131, Finset.sum_apply]; rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single ⟨s.card, by simpa [Nat.lt_succ_iff] using card_le_univ s⟩] <;> simp +contextual
  exact fun b hb h => (hb (Fin.ext h).symm).elim

theorem AuxNs2807.exp_lem_45 [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : AuxNs2807 T R) (hR : Integral R)
    {n k : ℕ} (hk : k ≤ n) {θ acc J H : ℝ} (hA : AuxNs1291 θ acc J H (aux_sym_9569 k S) (aux_sym_9569 k T)) :
    AuxNs1291 θ (acc * Real.exp (aux_decl_269 R * n)) J (H * Real.exp (aux_decl_269 R * n)) (aux_sym_8131 n k S R)
      (aux_sym_9569 n (T + R)) := by
  let a : Finset (Fin n) → Fin k ↪ Fin n := fun s =>
    if hs : s.card = k then (s.orderEmbOfFin hs).toEmbedding else Fin.castLEEmb hk
  have ha : ∀ s : Finset (Fin n), s.card = k → univ.map (a s) = s := fun s hs => by
    simp only [a, hs, dite_true, map_orderEmbOfFin_univ]
  let m : Finset (Fin n) → (∀ v, Fin n → X v) → ℚ := fun s x =>
    if s.card = k then aux_decl_1013 sᶜ R x else 0
  choose f hf using hR
  have := sum_lem_64 hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j)) m
    (fun s x => ⟨if s.card = k then ∏ i ∈ sᶜ, f fun v => x v i else 0, by
      by_cases hs : s.card = k <;> simp [m, hs, aux_decl_1013, hf]⟩)
    (Real.one_le_exp (by unfold aux_decl_269; positivity))
    (fun x => (sum_le_sum fun s _ => by by_cases hs : s.card = k <;> simp [m, hs]).trans
      (exp_finset_le_lem_12 n R x))
    fun Q hQ => h.sum_of_finset_lem_8 fun s => ?_
  · convert this using 1
    ext x; simp only [aux_sym_8131, Finset.sum_apply]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.card = k
    · simp only [m, hs, if_true, ← aux_eq_lem_14036, ha s hs]
    · simp [m, hs]
  · by_cases hs : s.card = k
    · simpa [m, hs, ha s hs] using aux_lem_940 (a s) R hQ
    · convert aux_lem_7328 (X := fun v => Fin n → X v) (Y := fun v => Fin n → X v) _ using 1
      ext x; simp [m, hs]

theorem card_lem_51 [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (k : ℕ) (θ : ℝ) : AuxNs1291 θ 0 (Fintype.card (∀ v, X v)) (aux_decl_269 T ^ k) S (aux_sym_9569 k T) := by
  classical
  have hq : ∀ x₀ : ∀ v, X v, AuxNs3608 (aux_decl_269 T ^ k) (fun x => if x = x₀ then 1 else 0) (aux_sym_9569 k T) :=
    fun x₀ => AuxNs2818.aux_lem_7599 (AuxNs2818.aux_sym_60 (T := aux_sym_9569 0 T) (fun v y => if y = x₀ v then 1 else 0)
      (fun _ _ => Fin.elim0) fun x => by
      simp [apply_ite Int.cast, Fintype.prod_boole, aux_sym_9569, funext_iff])
      (by simpa [aux_decl_269] using AuxNs3608.aux_lem_14589 hT h0 (fun y => single_le_sum (f := fun y => |(T y : ℝ)|)
        (fun _ _ => abs_nonneg _) (mem_univ y)) k.zero_le)
  refine ⟨_, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨hq x₀, fun x => ?_⟩, fun x => by simp [apply_ite (Rat.cast (K := ℝ))]⟩
  by_cases hx : x = x₀ <;> simp [hx, (hq x₀).aux_sym_95, zero_le_one.trans (hq x₀).aux_sym_95]

end aux_sym_4249.OrderDual
