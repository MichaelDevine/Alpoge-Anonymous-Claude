module

public import Proofs.Topology.FilterExpFinset4

@[expose] public section

open Finset

namespace aux_sym_4249.AuxStruct2

open AuxNs787

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def AuxNs2797 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, AuxNs3608 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace AuxNs2797

theorem of_sum_lem {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (aux_sym_5952 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, AuxNs3608 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : AuxNs2797 J H S T := by
  exact ⟨_, R ∘ (Fintype.equivFin τ).symm, aux_sym_5952, hS.trans (Equiv.sum_comp _ R).symm, fun i => hR _⟩

theorem mono (h : AuxNs2797 J H S T) (aux_sym_5952 : J ≤ J') (hH : H ≤ H') : AuxNs2797 J' H' S T := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn.trans aux_sym_5952, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem aux_lem_7599 (h : AuxNs2797 J H S T) (h' : AuxNs3608 H' T U) : AuxNs2797 J (H * H') S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  refine ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ?_⟩⟩
  exact ((hR t).2 x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hR t).2 x)) h'.aux_sym_95)

theorem aux_lem_4719 (h : AuxNs2797 J H S T) (h' : AuxNs2818 T U) : AuxNs2797 J H S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn, hS, fun t => ⟨(hR t).1.aux_lem_4719 h', (hR t).2⟩⟩

theorem aux_sym_60 (h : AuxNs2797 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    AuxNs2797 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => by simp [hS, Finset.sum_apply],
    fun t => ⟨(AuxNs2818.sub' g fun _ => rfl).aux_lem_7599 (hR t).1, fun x => (hR t).2 _⟩⟩

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, AuxNs2797 (J i) (H i) (S i) (T i)) : AuxNs2797 (∏ i, J i) (∏ i, H i) (aux_decl_529 S) (aux_decl_529 T) := by
  choose n R hn hS hR using h
  refine of_sum_lem (τ := ∀ i, Fin (n i)) (fun f => aux_sym_4249.aux_decl_529 fun i => R i (f i)) ?_ ?_
    fun f => ⟨AuxNs3608.aux_decl_529 fun i => (hR i (f i)).1, fun z => ?_⟩
  · simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr
    exact hn _
  · funext z
    simp only [aux_sym_4249.aux_decl_529, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [aux_sym_4249.aux_decl_529, Rat.cast_prod, abs_prod]
    gcongr
    exact (hR _ _).2 _

protected theorem aux_sym_9569 (h : AuxNs2797 J H S T) (n : ℕ) : AuxNs2797 (J ^ n) (H ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  exact (AuxNs2797.aux_decl_529 (ι := Fin n) fun _ => h).mono (by simp) (by simp)

protected theorem aux_sym_6806 {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2797 J H S T) (h' : AuxNs2797 J' H' S' T') :
    AuxNs2797 (J * J') (H * H') (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine of_sum_lem (τ := Fin n × Fin n') (fun p => aux_sym_4249.aux_sym_6806 (R p.1) (R' p.2)) ?_ ?_
    fun p => ⟨(hR p.1).1.aux_sym_6806 (hR' p.2).1, fun z => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul hn hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)
  · funext z
    simp only [aux_sym_4249.aux_sym_6806, Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp only [aux_sym_4249.aux_sym_6806, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.aux_sym_95)

variable [Nonempty V]

theorem aux_lem_24561 {A : Type} [Fintype A] [DecidableEq A] (h : AuxNs451 S (aux_sym_6806 (finset_aux (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ AuxNs2797 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, h_step_370, hz⟩ := h.aux_exists_lem_72
  obtain ⟨R, hR, hRT⟩ := hz.aux_lem_233
  have aux_sym_2439 : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, aux_decl_269 (R a) := sum_nonneg fun a _ => aux_le_lem_2975 _
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨H + ∑ a, aux_decl_269 (R a), by linarith, of_sum_lem (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_
    fun a => ⟨⟨q, hq, by linarith, by rw [smul_inv_smul₀ aux_sym_2439]; exact hRT a⟩, fun x => ?_⟩⟩
  · rw [← Finset.smul_sum, ← hR, inv_smul_smul₀ aux_sym_2439]
  calc _ ≤ |(R a x : ℝ)| := by
        simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ aux_sym_1386)
    _ ≤ aux_decl_269 (R a) := single_le_sum (fun y _ => abs_nonneg ((R a y : ℚ) : ℝ)) (mem_univ x)
    _ ≤ ∑ b, aux_decl_269 (R b) := single_le_sum (fun b _ => aux_le_lem_2975 (R b)) (mem_univ a)
    _ ≤ _ := by linarith

theorem aux_decl_546 (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) :
    ∃ H, 1 ≤ H ∧ AuxNs2797 (Fintype.card (∀ v, X v)) H S T := by
  classical
  have h1 := AuxNs451.aux_lem_228 (X := fun _ => Unit) (fun _ _ => (1 : ℚ)) hT
  have h2 : AuxNs451 S (finset_aux (A := ∀ v, X v) univ) := AuxNs451.aux_sym_303 S id fun x _ => ⟨x, rfl⟩
  exact aux_lem_24561 ((AuxNs451.sub' (fun v x => (x, ())) fun x => by simp [aux_sym_6806]).trans (h2.aux_sym_6806 h1))

theorem aux_lem_542 (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (aux_sym_5952 : (J : ℝ) ≤ Real.exp (η * m))
    (h : AuxNs451 (aux_sym_9569 m S) (aux_sym_6806 (finset_aux (A := Fin J) univ) (aux_sym_9569 m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, AuxNs2797 (K * Real.exp (η * n)) (H ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  obtain ⟨H₀, h_step_265, h₀⟩ := aux_decl_546 S hT
  obtain ⟨H₁, hH₁, h₁⟩ := aux_lem_24561 h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H₀ * H₁, by positivity,
    one_le_mul_of_one_le_of_one_le h_step_265 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := aux_lem_32818 l m r S
  refine ((((h₀.aux_sym_9569 r).aux_sym_6806 (h₁.aux_sym_9569 l)).aux_sym_60 (fun v y => (g₀ v y, g₁ v y)) hg).aux_lem_4719
    (by rw [add_comm]; exact ((AuxNs2818.aux_sym_169 _).aux_sym_6806 (aux_sym_611 T l m).2).trans (aux_lem_19528 T r _).2)).mono ?_ ?_
  · rw [Fintype.card_fin]
    gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) aux_sym_5952 l).trans
        (by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
            nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) r)])
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end AuxNs2797

end aux_sym_4249.AuxStruct2
