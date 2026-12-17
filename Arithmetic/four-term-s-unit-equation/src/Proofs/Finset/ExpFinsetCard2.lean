module

public import Proofs.Topology.FilterExpFinset2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxStruct2

open AuxNs787

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def AuxNs2797 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, AuxNs3608 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace AuxNs2797

theorem of_sum_lem {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (aux_sym_5952 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, AuxNs3608 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : AuxNs2797 J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), aux_sym_5952, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : AuxNs2797 J H S T) (aux_sym_5952 : J ≤ J') (hH : H ≤ H') : AuxNs2797 J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans aux_sym_5952, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem aux_lem_7599 (h : AuxNs2797 J H S T) (h' : AuxNs3608 H' T U) : AuxNs2797 J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.aux_sym_95) h'.aux_sym_95)⟩⟩

theorem aux_lem_4719 (h : AuxNs2797 J H S T) (h' : AuxNs2818 T U) : AuxNs2797 J H S U := by
  simpa using h.aux_lem_7599 (h'.aux_lem_9591 le_rfl)

theorem aux_sym_60 (h : AuxNs2797 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    AuxNs2797 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(AuxNs2818.sub' g fun _ => rfl).aux_lem_7599 (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, AuxNs2797 (J i) (H i) (S i) (T i)) : AuxNs2797 (∏ i, J i) (∏ i, H i) (aux_decl_529 S) (aux_decl_529 T) := by
  choose n R hn hS hR using h
  refine of_sum_lem (fun t : ∀ i, Fin (n i) => aux_decl_529 fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨AuxNs3608.aux_decl_529 fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [aux_decl_529, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [aux_decl_529, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem aux_sym_9569 (h : AuxNs2797 J H S T) (n : ℕ) : AuxNs2797 (J ^ n) (H ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  simpa [aux_eq_lem_10077] using AuxNs2797.aux_decl_529 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem aux_sym_6806 {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2797 J H S T) (h' : AuxNs2797 J' H' S' T') :
    AuxNs2797 (J * J') (H * H') (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine of_sum_lem (fun t : Fin n × Fin n' => aux_sym_6806 (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.aux_sym_6806 (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [aux_sym_6806, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [aux_sym_6806, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.aux_sym_95)

variable [Nonempty V]

theorem aux_lem_24561 {A : Type} [Fintype A] [DecidableEq A] (h : AuxNs451 S (aux_sym_6806 (finset_aux (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ AuxNs2797 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.aux_exists_lem_72
  obtain ⟨R, hS, hR⟩ := h.aux_lem_233
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, aux_decl_269 ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => aux_le_lem_2975 _
  have h_step_6656 : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, aux_decl_269 ((q : ℚ)⁻¹ • R a), by linarith, of_sum_lem (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => aux_decl_269 ((q : ℚ)⁻¹ • R a)) (fun _ _ => aux_le_lem_2975 _) (mem_univ a)
    linarith [aux_le_lem_10656 ((q : ℚ)⁻¹ • R a) x]

theorem aux_decl_546 (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ AuxNs2797 (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine aux_lem_24561 ((AuxNs451.aux_sym_303 S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : AuxNs451 (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := AuxNs451.aux_lem_228 (fun _ _ => 1) hT
  exact AuxNs451.trans (AuxNs451.sub' (fun _ x => (x, ())) fun x => by simp [aux_sym_6806]) ((AuxNs451.aux_sym_169 _).aux_sym_6806 h1)

theorem aux_lem_542 (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (aux_sym_5952 : (J : ℝ) ≤ Real.exp (η * m))
    (h : AuxNs451 (aux_sym_9569 m S) (aux_sym_6806 (finset_aux (A := Fin J) univ) (aux_sym_9569 m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, AuxNs2797 (K * Real.exp (η * n)) (H ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := aux_lem_24561 h
  obtain ⟨H₀, h_step_265, h₀⟩ := aux_decl_546 S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le h_step_265 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := aux_lem_32818 l m r S
  have aux_sym_5944 : AuxNs2818 (aux_sym_6806 (aux_sym_9569 r T) (aux_sym_9569 l (aux_sym_9569 m T))) (aux_sym_9569 (l * m + r) T) :=
    ((aux_lem_21850 _ _).1.trans ((aux_sym_611 T l m).2.aux_sym_6806 (AuxNs2818.aux_sym_169 _))).trans (aux_lem_19528 T _ _).2
  refine ((((h₀.aux_sym_9569 r).aux_sym_6806 (h₁.aux_sym_9569 l)).aux_lem_4719 aux_sym_5944).aux_sym_60 (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg aux_sym_5952 l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end AuxNs2797

end aux_sym_4249.AuxStruct2
