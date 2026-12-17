import Proofs.Measure.MeasureMvpolyPoly23
import Proofs.MvPolynomial.MvpolyPolyRingHomLe12
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly140
import Proofs.MvPolynomial.MvpolyPolyComplexMem
import Proofs.Measure.MeasureGaloisIntermediateField4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.F
open MvPolynomial W W.AuxNs3346 A V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_6923 (e c : ℕ) (rel : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_3761 => h e) c) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun _ : True => aux_sym_216 e) c := by
  intro κ Λ _ _ ω j Y k k' a p h b l aux_sym_5270 kY hi hr hd aux_sym_6198 aux_sym_6682 aux_sym_3389 p0 hx H
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946⟩ := aux_lem_1645 (Δ := aux_decl_102 e (Fintype.card κ) Y) hi hd (by
    simpa only [eval_eq_lem_39, aux_decl_102, Nat.cast_id] using aux_sym_92 _ ω hr (wt := 1) (p := fun o => aux_sym_364 (b o)) fun o => mvpoly_le_lem_266 ((aux_sym_6682 o).1.trans (mul_one Y).ge)) aux_sym_3389 p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (aux_sym_8407 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [aux_sym_8407]
    simp only [Nat.cast_id]
    generalize (e + 1) * (aux_decl_102 e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (aux_sym_364 a) (aux_sym_4565 M fun i => aux_sym_364 (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (aux_sym_3994 v a) (aux_sym_4565 M fun i => aux_sym_3994 v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, aux_lem_29527, eval_eq_lem_39]
  have aux_sym_7125 : ∀ o, (q o).totalDegree ≤ Y * aux_sym_8840 k o := fun o => by
    cases o
    exacts [mvpoly_le_lem_266 (aux_sym_6198.1.trans (Nat.le_mul_of_pos_right Y aux_sym_5270)), mvpoly_le_of_complex_lem_8 M (fun i => mvpoly_le_lem_266 ((aux_sym_6682 i).1.trans (mul_one Y).ge)) _]
  have aux_sym_7635 := aux_sym_4779 ω (aux_sym_8840 k) q
  have aux_sym_4725 := aux_sym_92 _ ω hr aux_sym_7125
  rw [hq] at aux_sym_7635 aux_sym_4725
  obtain ⟨d, d0, d1, aux_sym_5663⟩ := rel _ _ (aux_sym_9593 ω) (aux_sym_3994 · a) (fun v => aux_sym_4565 M fun i => aux_sym_3994 v (b i)) k (aux_decl_102 e (Fintype.card κ) Y)
    ((aux_sym_8407 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (aux_sym_8744 e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨aux_sym_7635, aux_sym_4725, {v ∈ aux_sym_9593 ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ aux_sym_8744 e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, aux_sym_6544⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [aux_sym_3091.mono (aux_sym_6080 hd Y.cast_nonneg m n1 aux_sym_6544 aux_sym_6198) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          aux_sym_3091.aux_sym_378 _ _ _ (fun i _ => aux_sym_6080 hd Y.cast_nonneg m n1 aux_sym_6544 (aux_sym_6682 i)) (hM _)]⟩, fun J h_step_25173 P hP z => by
        simp only [← congrFun hq, ← aeval_eq_lem_122] at z ⊢
        exact aux_sym_4091 (aux_sym_1139 hi hd) (aux_sym_5270.trans_le kY) hr (mvpoly_aeval_le_lem_14 aux_sym_7125 hP) fun v m n n1 aux_sym_6544 => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h_step_25173.trans (by gcongr)))), aux_sym_6544⟩⟩ ⟨id, aux_sym_1112⟩ aux_sym_9946
  obtain ⟨d2, d3⟩ := of_complex_lem_918 aux_sym_5663 (aux_sym_8657 ω)
  clear aux_sym_5663 rel aux_sym_4725 m1
  rw [aux_sym_2926]
  generalize aux_sym_8407 e (Fintype.card κ) Y = aux_sym_10729 at *
  generalize aux_sym_8744 e (Fintype.card κ) c Y = G at *
  generalize aux_decl_102 e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, aux_sym_3091.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [aux_sym_4565, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ aux_sym_4565 M fun i => aux_sym_3994 ω (b i)‖ ≤ Real.exp aux_sym_10729 * ‖φ ∘ fun i => aux_sym_3994 ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, aux_lem_29527]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => aux_sym_3994 ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp aux_sym_10729.cast_nonneg
theorem aux_lem_5922 {e n c c' : ℕ} (core : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun _ : True => aux_sym_216 e) c) (hc : ∀ r ≤ n, aux_sym_4729.aux_sym_5247.aux_sym_5800 c' fun x => x * aux_sym_2926 e r c (x * (x * x + x * x))) :
    aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : mvpolyCardDef_18 => h e n) (2 * c') := by
  classical
  intro κ Λ _ _ ω j Q k k' B a a' p h b b' ln h_step_4615 h_step_35739 _ aux_sym_9577 hi hr aux_sym_6198 sa' a0 p0 aux_sym_6682 hx H
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le aux_sym_9577, Q.cast_nonneg (α := ℝ)]⟩
  have aux_sym_4378 : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ aux_sym_924 := fun o => o.elim a' b'
  let E (f : MvPolynomial κ aux_sym_924) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ aux_sym_924 := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => aux_sym_3994 v (b l) / aux_sym_3994 v (b' l)
  have aux_sym_4639 : ∀ f o, aux_sym_1601 B Q f → aux_sym_1601 (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => aux_sym_1601.mono (aux_sym_1601.aux_decl_100 (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (aux_sym_6682 _).2.1]) (by push_cast; gcongr; exact aux_sym_4378) (by gcongr; exacts [aux_sym_4378, by omega])
  have h_step_21638 : ∀ o, aux_sym_1601 B Q (ν o) := fun o => by cases o; exacts [sa', (aux_sym_6682 _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have aux_sym_801 : ∀ v f o, aux_sym_3994 v (m o) ≠ 0 → aux_sym_3994 v (E f o) = aux_sym_3994 v (E a' none) * (aux_sym_3994 v f / aux_sym_3994 v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, aux_sym_3994 v (E a' none * E a' none) ≠ 0 ↔ ∀ o, aux_sym_3994 v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have aux_sym_8738 : ∀ v, (∀ o, aux_sym_3994 v (m o) ≠ 0) → ∀ o, aux_sym_3994 v (E (ν o) o * E a' none) = aux_sym_3994 v (E a' none * E a' none) * β v o ∧
      aux_sym_3994 v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = aux_sym_3994 v (E a' none * E a' none) ^ (k + 1) * (aux_sym_3994 v a / aux_sym_3994 v a' * β v o) :=
    fun v q o => by
      have : aux_sym_3994 v (ν o) / aux_sym_3994 v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, aux_sym_801 v (ν o) o (q o), aux_sym_801 v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, aux_sym_3994 ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (aux_sym_6682 _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have aux_sym_7933 : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (aux_sym_4378.trans aux_sym_7933) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, aux_sym_1252, aux_sym_8663⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(aux_sym_1252 m).1.trans (by omega), (aux_sym_1252 m).2⟩, aux_sym_8663⟩)
    (fun o => let ⟨P, p1, p2, aux_sym_838⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (aux_sym_838 σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 aux_sym_7933), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (aux_sym_1601.mono (aux_sym_1601.mul (aux_sym_1601.mul (aux_sym_4639 _ _ aux_sym_6198) (aux_sym_4639 _ _ (h_step_21638 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using aux_sym_1601.aux_decl_100 (s := .range k) fun _ => aux_sym_1601.mul (aux_sym_4639 _ none sa') (aux_sym_4639 _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => aux_sym_1601.mono (aux_sym_1601.mul (aux_sym_4639 _ _ (h_step_21638 o)) (aux_sym_4639 _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', aux_sym_1323, aux_sym_1492⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (aux_sym_8738 ω mω _).1, (aux_sym_8738 ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero aux_sym_1323 (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ aux_sym_1492⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : aux_sym_3994 v (E a' none * E a' none) ≠ 0 := q
      have aux_sym_1323 := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (aux_sym_8738 v aux_sym_1323 l).1 ▸ r l
      have := H v mv (aux_sym_1323 none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨aux_sym_1323 (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(aux_sym_8738 v aux_sym_1323 o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(aux_sym_8738 ω mω _).1, (aux_sym_8738 ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (aux_sym_2926 e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_4378) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [aux_sym_2926, aux_sym_8744, aux_sym_8407, aux_decl_102])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, aux_sym_3091.mono (aux_sym_3091.aux_decl_100 _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (aux_decl_44 ((nz ω).2 mω) rfl d1 d2) this⟩
theorem aux_lem_23710 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e r c : ℕ} (_ : e ≤ aux_sym_6930) (_ : r ≤ aux_sym_6930) (_ : c ≤ aux_sym_4729.A 5 aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 40 aux_sym_6930) fun x => x * aux_sym_2926 e r c (x * (x * x + x * x)) := by
  simp only [aux_sym_2926, aux_sym_8744, aux_sym_8407, aux_decl_102]
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_›
theorem aux_le_lem_1614 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e n : ℕ} (a : e ≤ aux_sym_6930) (b : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 41 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : mvpolyCardDef_18 => h e n) c :=
  let ⟨c, l, h⟩ := aux_lem_18923 aux_sym_8675 a
  ⟨_, aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) le_rfl, aux_lem_5922 (aux_lem_6923 e c h) fun _ t => aux_lem_23710 aux_sym_8675 a (t.trans b) l⟩
end aux_sym_6671.aux_sym_7188.H.F
namespace aux_sym_6671.aux_sym_7188.H.F
open MvPolynomial W W.AuxNs3346 A V K
open aux_sym_9078.F (aux_sym_4014)
theorem aux_le_lem_6083 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_2103 : complexDef_243) {n : ℕ} (_ : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 5 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexOptionDef_14 => h n) c := ⟨1 + n ^ 2 + n + n * n + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun D r M w z Δ hn hM E A M' k a y aux_sym_4494 M0 d f v => by
  obtain ⟨β, hβ⟩ := (aux_sym_2103 D).1
  obtain ⟨cd, c⟩ := ex aux_sym_2103 hβ
  have S : aux_sym_9860 M' w z (aux_sym_8840 k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ aux_lem_14267 (E.aux_sym_4243 _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.aux_decl_78 E S (aux_sym_377 E M0 E.pos.2.2.2.1 S.aux_sym_4243 le_rfl) (mem_of_subalgebra_complex_lem E M0 S aux_sym_4494) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine aux_sym_8548 h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize aux_decl_190 D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩
end aux_sym_6671.aux_sym_7188.H.F
namespace aux_sym_6671.aux_sym_7188.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)
variable {e Q : ℕ} {κ : Type} [Fintype κ]
theorem aux_lem_7985 (e n c : ℕ) (fr : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : mvpolyCardDef_18 => h e (n + e)) c) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : mvpolyCardDef_18 => aux_sym_10738 h e n) c := by
  intro κ _ ω j o o' q Q w B hn h f r Y hX
  obtain ⟨m, m', aux_sym_5420⟩ := h.aux_sym_5950
  obtain ⟨aux_sym_9284, h_step_26348, aux_sym_9577⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) aux_sym_924 := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) aux_sym_924 := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (aux_sym_76 l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) aux_sym_924) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) aux_sym_924))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, aux_sym_3994 v a / aux_sym_3994 v a' = v (inl o) / v (inl o') * (∏ i, aux_sym_3994 (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, aux_sym_3994 (v ∘ ι) (q i) ≠ 0) → ∀ l, aux_sym_3994 v (b l) / aux_sym_3994 v (b' l) =
      aux_sym_3081 q Q (v ∘ ι) (fun i => aux_sym_3994 (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', aux_sym_3081, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, coeff_eval_eq_of_ring_hom_lem]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have aux_sym_1305 : ∀ i, f i ≠ 0 := fun i => ne_zero_of_eval_lem_3 ((coeff_eval_eq_of_ring_hom_lem (j := i) _ _).trans_ne (h.aux_sym_5331 i).2.1) ((eval_eq_of_ring_hom_complex_lem_2 _ _ _).trans (r i))
  have u0 : ∀ i, aux_sym_3994 (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.aux_sym_5331 i).2.1 (aux_sym_1305 i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.aux_sym_5331 i).2.1 ((h.aux_sym_5331 i).2.2 _ c (sub_eq_zero.1 z))
  have aux_sym_7858 : (fun i => aux_sym_3994 (ω ∘ j) (q i) / (aux_sym_3994 (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.aux_sym_5331 i).2.1
  have aux_sym_3389 : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) aux_sym_924} {B' Q'}, aux_sym_1601 B' Q' g → B' ≤ B + Q → Q' ≤ Q → aux_sym_1595 (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, aux_sym_1595 (B + Q) Q 1 (X i) := fun i => s0 (by simpa using mvpoly_lem_178 i 0) aux_sym_3389 aux_sym_9284
  have s2 : ∀ i, aux_sym_1595 (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.aux_sym_5331 i).1.aux_sym_9758 ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have aux_sym_6544 : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 aux_sym_6544 hX
  have aux_sym_1186 : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ aux_sym_9284, Nat.mul_le_mul_right _ (by omega)⟩
  have aux_sym_9071 : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have aux_sym_9878 := (Nat.le_mul_self Q).trans aux_sym_1186.2
  have aux_sym_7098 : ∀ l, aux_sym_1595 (B + Q) Q n₀ (b l) ∧ aux_sym_1595 (B + Q) Q n₀ (b' l) ∧ aux_sym_3994 (Sum.elim ω fun i => aux_sym_3994 (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.aux_sym_5331 i).1.aux_sym_76 _).aux_sym_9758 ι) le_rfl le_rfl).mul ((s2 i).pow _)).le aux_sym_3389 (by omega), ((s1 _).pow _).le aux_sym_3389 (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le aux_sym_3389 (by omega), ((s1 _).mul (s0 (mvpoly_lem_178 _ l) aux_sym_3389 aux_sym_9284)).le aux_sym_3389 (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have aux_sym_755 := e2 (Sum.elim ω fun i => aux_sym_3994 (ω ∘ j) (q i) / f i) fun i => (h.aux_sym_5331 i).2.1
  have aux_sym_6595 := e1 (Sum.elim ω fun i => aux_sym_3994 (ω ∘ j) (q i) / f i)
  replace aux_sym_755 := fun l => (aux_sym_755 l).trans (congrArg (aux_sym_3081 q Q (ω ∘ j) · l) aux_sym_7858)
  replace aux_sym_6595 := aux_sym_6595.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) aux_sym_7858)
  rw [hX, ← aux_sym_6595, ← funext aux_sym_755]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using aux_sym_6544.trans aux_sym_1186.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨aux_lem_13630 (h.alg o).1 aux_sym_9878,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) aux_sym_9878⟩) fun i => (of_complex_lem_634 (h.aux_sym_5331 i).1 (h.aux_sym_5331 i).2.1 (r i)).imp (aux_lem_13630 · aux_sym_1186.2)
        (·.le aux_sym_9071 aux_sym_9878)) (((s1 _).mul ((card_prod_mem_of_mvpoly_lem_5 _ s2).pow w)).le aux_sym_3389 (by simpa using n1.1))
    (((s1 _).mul ((card_prod_mem_of_mvpoly_lem_5 _ fun i => s1 _).pow w)).le aux_sym_3389 (by simpa using n1.1)) ?_ ?_ aux_sym_7098 (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (aux_sym_5420 N₀).imp fun N ⟨u, K, K0, aux_sym_5420⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v aux_sym_6589 v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.aux_sym_5331 i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.aux_sym_5331 i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [aux_sym_755, aux_sym_3081, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := aux_sym_5420 (v ∘ inl) (mvpoly_complex_iff_lem.2 fun R z => (aeval_rename _ _ R).symm.trans (mvpoly_complex_iff_lem.1 aux_sym_6589 _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have aux_sym_8244 : ‖∏ i, aux_sym_3994 (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (coeff_eval_eq_of_ring_hom_lem (j := i) _ _).trans_ne (t0 i)
      have c1 := (eval_eq_of_ring_hom_complex_lem_2 _ _ _).trans (g1 i)
      have := AuxNs6544.aux_sym_196 _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (aux_decl_442 c0 (Polynomial.natDegree_map_le.trans
          (aux_lem_31502.1.trans (h.aux_sym_5331 i).1.1)) c1 (aux_sym_3994 (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (ne_zero_of_eval_lem_3 c0 c1)), Finset.card_fin] at this
    have aux_sym_10718 : ∏ i, aux_sym_3994 (v ∘ ι) (q i) = (∏ i, aux_sym_3994 (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact aux_lem_21066 r1 K0 g2 aux_sym_8244 aux_sym_10718
end aux_sym_6671.aux_sym_7188.H
namespace aux_sym_6671.aux_sym_7188.H.Y
open MvPolynomial W K Filter
open MvpolyPolyNs67 (aux_sym_924)
theorem aux_lem_12824 {e n c c' : ℕ} (h1 : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : mvpolyCardDef_18 => aux_sym_10738 h e n) c) (h2 : aux_sym_4729.aux_sym_5247.aux_sym_5800 c' fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x) :
    aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_1208 => h e n) c' := by
  intro κ _ ω j o o' q Q w B hn h
  obtain ⟨aux_sym_9284, h_step_26348, aux_sym_9577⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have aux_sym_2679 : 0 ≤ X := hX ▸ by positivity
  have aux_sym_2926 : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right aux_sym_9577
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 h_step_26348).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.aux_sym_5331 i).2.1
  have n1 := fun i => (h.aux_sym_5331 i).1.1
  have aux_sym_6544 := fun i => (h.aux_sym_5331 i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have aux_sym_1186 : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (aux_sym_5862 q x i).roots := fun i c => (aux_lem_11139 (n0 i)).2 (aux_sym_6544 i _ c (by simp))
  let F := Fintype.piFinset fun i => (aux_sym_5862 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ aux_decl_474 q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (aux_lem_11139 (n0 i)))
  have hz : ∀ s ⊆ F, aux_sym_1830 ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (prod_of_complex_finset_lem s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (mvpoly_card_le_lem_24 i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have aux_sym_6568 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) aux_sym_2926)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (aux_sym_5862 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (aux_sym_1186 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (aux_sym_5862 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (mem_of_complex_lem_148 (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeff_mem_of_subring_complex_lem (O := O.toSubring) (aux_lem_9914 (n0 i)) (k i) _, (congrArg (· ∈ O) (aux_sym_6568 _ i l)).mpr (neg_mem (k i _ (aux_sym_1186 i l)))]
  · choose f m k using fun i => (aux_sym_5862 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (aux_sym_1186 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (aux_sym_5862 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 aux_sym_2926)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (aux_le_lem_3082 (aux_lem_9914 (n0 i)) ((mvpoly_poly_le_lem_16 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (aux_sym_6568 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (aux_sym_1186 i l)).trans t')]
theorem aux_lem_15012 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e c : ℕ} (_ : e ≤ aux_sym_6930) (_ : c ≤ aux_sym_4729.A 42 aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 60 aux_sym_6930) fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x := by
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_›
theorem aux_le_lem_4607 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e n : ℕ} (a : e ≤ aux_sym_6930) (b : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 60 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_1208 => h e n) c :=
  let ⟨c, l, h⟩ := F.aux_le_lem_1614 (aux_sym_4729.AuxNs4961.aux_sym_7269 (j := 1) aux_sym_8675) (aux_sym_4729.AuxNs4961.aux_sym_151 a) (aux_sym_4729.AuxNs4961.ad (j := 0) aux_sym_8675 b a)
  ⟨_, le_rfl, aux_lem_12824 (aux_lem_7985 e n c h) (aux_lem_15012 aux_sym_8675 a (l.trans_eq aux_sym_4729.AuxNs4961.aux_eq_lem_6854))⟩
end aux_sym_6671.aux_sym_7188.H.Y
namespace aux_sym_6671.aux_sym_7188.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_13083 {e c c₁ c₂ : ℕ} (ar : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_6554 => h e) c₁) (rk : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexDef_306 => h e) c₂) (hc : aux_sym_4729.aux_sym_5247.aux_sym_5800 c fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e) :
    AuxNs5672 e c := by
  classical
  intro n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd aux_sym_8265 aux_sym_3308 h₀ aux_sym_6360
  obtain ⟨E, _, m, l⟩ := aux_sym_1171 d E₀ hF hb fd aux_sym_8265 aux_sym_3308
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (aux_sym_76 j (q j)).map (aux_sym_3994 x) ≠ 0 := fun j y => (h j).2.1 ((coeff_eval_eq_of_ring_hom_lem _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have aux_sym_638 : ∀ j f, ((aux_sym_76 j (q j)).map (aux_sym_3994 x)).eval f = 0 → aux_sym_9152 Q x f := fun j f =>
    aux_lem_9572 (z j) (aux_lem_31502.1.trans (h j).1) fun n => (aux_lem_31502.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := aux_sym_6360.1 O
    obtain ⟨ε, -, y⟩ := aux_sym_9805 (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (aux_sym_302 d E l (fun j => m _ (h₀ j).1)
        (aux_sym_638 j _ ((eval_eq_of_ring_hom_complex_lem_2 _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, aux_decl_102]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((aux_sym_76 j (q j)).map (aux_sym_3994 x)).roots.toFinset
  refine (aux_sym_1167 (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (aux_lem_31502.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => aux_lem_13630 (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      aux_lem_13630 (aux_sym_638 j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := aux_sym_6360.2 φ
  obtain ⟨ε, e1, y⟩ := aux_sym_9805 (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((eval_eq_of_ring_hom_complex_lem_2 _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * aux_decl_102 δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * aux_decl_102 δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have aux_sym_1323 : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr
theorem aux_lem_8921 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e c₁ c₂ : ℕ} (_ : e ≤ aux_sym_6930) (_ : c₁ ≤ aux_sym_4729.A 3 aux_sym_6930) (_ : c₂ ≤ aux_sym_4729.A 3 aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 20 aux_sym_6930) fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e := by
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_›
theorem aux_le_lem_5254 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (tb : measureMvpolyComplexDef) {e : ℕ} (a : e ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 20 aux_sym_6930, AuxNs5672 e c :=
  let ⟨_, l, h⟩ := AuxNs517.aux_le_lem_1531 aux_sym_8675 tb a
  let ⟨_, l', h'⟩ := aux_sym_7376.aux_le_lem_9978 aux_sym_8675 a
  ⟨_, le_rfl, aux_lem_13083 h h' (aux_lem_8921 aux_sym_8675 a l l')⟩
end aux_sym_6671.aux_sym_7188.H.Y
