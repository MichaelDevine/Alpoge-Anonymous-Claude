import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation9
import Proofs.NumberField.NumberFieldMvpolyMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.aux_sym_1358
open Filter aux_sym_10583 AuxNs ENNReal Polynomial
noncomputable section

theorem aux_le_lem_8862 {ι : Type} [Fintype ι] (σ : AuxStruct286) (s : ι → σ.Q) (h : ∀ a ∈ aux_sym_138 s, σ.aux_sym_270 a) (h0 : ∀ i, s i ≠ 0)
    (i : ι) : σ.aux_sym_3999 {q | (σ.aux_sym_8300 q).valuation (s i) ≠ aux_sym_9734 (σ.aux_sym_8300 q) s} ≤ σ.aux_sym_9676 s := by
  have h1 := σ.aux_lem_29722 s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.aux_sym_3999 _), ← σ.aux_eq_zero_lem_120 (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.aux_le_lem_4911 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.aux_le_lem_4672 _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.aux_sym_8300 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.aux_sym_8300 q).valuation).2 (h0 j))
  have := (σ.aux_ne_zero_lem_992 q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.aux_sym_8300 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.aux_sym_8300 q).valuation (σ.aux_sym_835 q))] at this

theorem aux_eq_lem_5426 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : Ω) : aux_sym_9734 O ![1, a] = max 1 (O.valuation a) := by
  simp [aux_sym_9734, Finset.univ_fin2]

theorem aux_lem_52 : ∃ (σ : AuxStruct286) (T : σ.Q), σ.aux_sym_270 T ∧ σ.aux_sym_9676 ![1, T] = 1 ∧ Transcendental aux_sym_7787 T := by
  have hh : ∀ n : ℕ, aux_decl_372 ![1, ((n + 1 : ℕ) : aux_sym_7787)] = Real.log (n + 1 : ℕ) := fun n => by
    obtain ⟨K⟩ : Nonempty aux_sym_349 := ⟨aux_sym_349.gen fun _ : Unit => 1⟩
    have h1 := (aux_eq_lem_7967 K fun j => algebraMap ℚ K.F (![1, ((n + 1 : ℕ) : ℚ)] j)).trans (of_ring_hom_lem_126 (algebraMap ℚ K.F) _)
    rw [aux_sym_2211, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight,
      Rat.logHeight₁_natCast] at h1
    refine Eq.trans (congrArg aux_decl_372 (funext fun j => ?_)) h1
    fin_cases j <;> simp
  obtain ⟨σ, n, aux_sym_5952, hn⟩ : ∃ (σ : AuxStruct286) (n : σ.I → ℕ), (∀ i, Real.log (n i + 1 : ℕ) = σ.J i) ∧
      ∀ c, ∀ᶠ i in σ.U, c < n i := ⟨⟨ℕ, hyperfilter ℕ, fun n => Real.log (n + 1 : ℕ), (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left Nat.hyperfilter_le_atTop⟩, id,
    fun _ => rfl, fun c => Nat.hyperfilter_le_atTop (eventually_gt_atTop c)⟩
  obtain ⟨T, r⟩ : ∃ T : σ.Q, ∀ᶠ i in σ.U, σ.rep T i = ((n i + 1 : ℕ) : aux_sym_7787) :=
    ⟨_, σ.aux_eq_lem_16547 fun i => ((n i + 1 : ℕ) : aux_sym_7787)⟩
  have g : σ.aux_sym_9676 ![1, T] = 1 := (σ.eq_of_eventually_lem_4 ((r.and σ.aux_lem_21447).mono fun i h => Eq.trans (congrArg aux_decl_372
    (funext fun j => by fin_cases j; exacts [h.2, h.1])) ((hh (n i)).trans (aux_sym_5952 i)))).trans σ.aux_eq_lem_10624
  refine ⟨σ, T, ⟨⟨1, r.mono fun n h => ?_⟩, ?_, g.trans_ne one_ne_top⟩, g, fun h => ?_⟩
  · rw [h, ← map_natCast (algebraMap ℚ aux_sym_7787), minpoly.eq_X_sub_C, natDegree_X_sub_C]
  · obtain ⟨c, hc⟩ := le_of_intermediate_field_lem_3 ⊥
    have := σ.le_of_eventually_lem (f := fun i => auxDef_8983 (σ.rep T i)) (g := σ.J) (C := c) zero_le_one le_rfl (r.mono fun n h => by
      rw [h, one_mul, zero_mul, zero_add]; exact hc _ (natCast_mem _ _))
    rwa [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one aux_sym_7787 T
      (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787 (minpoly.irreducible h.isIntegral))
    have e := (r.and (σ.aux_lem_23897 c)).mono fun _ h => h.1.symm.trans h.2
    obtain ⟨i, h1⟩ := e.exists
    obtain ⟨i', h2, h3⟩ := (e.and (hn (n i))).exists
    exact h3.ne (Nat.succ_injective (Nat.cast_injective (h1.trans h2.symm)))

section
variable {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {O : ValuationSubring Ω} (hO : Over aux_sym_7787 O) {T : Ω}
include hO

theorem alg_hom_lem_109 {c : aux_sym_7787} (h : c ≠ 0) : O.valuation (algebraMap aux_sym_7787 Ω c) = 1 := hO.alg_hom_eq_lem_216 h

theorem aux_sym_2040 {a : aux_sym_7787[X]} {m : ℕ} (h : a.natDegree ≤ m) : O.valuation (aeval T a) ≤ max 1 (O.valuation T) ^ m := by
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO _⟩)).trans ((pow_le_pow_left' (le_max_right 1 _) i).trans
    (pow_le_pow_right' (le_max_left _ _) ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans h)))

theorem aeval_lt_lem_2 (P : aux_sym_7787) : O.valuation (aeval T (X - C P)) = max 1 (O.valuation T) ∨
    O.valuation (aeval T (X - C P)) < 1 ∧ max 1 (O.valuation T) = 1 := by
  rcases le_or_gt (O.valuation T) 1 with h | h
  · have := aux_sym_2040 hO (T := T) (natDegree_X_sub_C_le P)
    rw [pow_one, max_eq_left h] at this
    rw [max_eq_left h]
    exact this.eq_or_lt.imp_right fun h => ⟨h, rfl⟩
  · rw [max_eq_right h.le, map_sub, aeval_X, aeval_C]
    exact .inl (O.valuation.map_sub_eq_of_lt_left ((O.valuation_le_one ⟨_, hO P⟩).trans_lt h))

theorem aeval_eq_of_poly_eval_lem {P : aux_sym_7787} (h : O.valuation (aeval T (X - C P)) < 1) (h1 : max 1 (O.valuation T) = 1) {a : aux_sym_7787[X]}
    (h0 : a.eval P ≠ 0) : O.valuation (aeval T a) = 1 := by
  obtain ⟨b, e⟩ := X_sub_C_dvd_sub_C_eval (p := a) (a := P)
  have := aux_sym_2040 hO (T := T) (le_refl b.natDegree)
  rw [h1, one_pow] at this
  rw [eq_add_of_sub_eq' e, map_add, aeval_C, O.valuation.map_add_eq_of_lt_left, alg_hom_lem_109 hO h0]
  rw [alg_hom_lem_109 hO h0, map_mul, map_mul]
  exact (mul_le_of_le_one_right' this).trans_lt h

end

theorem aeval_le_of_poly_lem_5 {σ : AuxStruct286} {T : σ.Q} (g1 : σ.aux_sym_9676 ![1, T] = 1) {ι : Type} [Fintype ι] (a : ι → aux_sym_7787[X]) {d : ℕ}
    (hd : ∀ i, (a i).natDegree ≤ d) : σ.aux_sym_9676 (fun i => aeval T (a i)) ≤ d := by
  by_cases h : (fun i => aeval T (a i)) = 0
  · rw [h]; exact (σ.aux_eq_zero_lem_306 0).trans_le zero_le
  have := σ.aux_sym_2097 _ ![1, T] h 1 d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, aux_eq_lem_5426]
    exact Finset.sup_le fun i _ => aux_sym_2040 hO (hd i)
  rwa [Nat.cast_one, one_mul, g1, mul_one] at this

theorem aux_decl_297 {σ : AuxStruct286} {T : σ.Q} (hT : σ.aux_sym_270 T) (g1 : σ.aux_sym_9676 ![1, T] = 1) (tr : Transcendental aux_sym_7787 T)
    {B κ : Type} [Fintype B] [Fintype κ] {j : B → σ.Q} {u : B → κ → σ.Q} {m : ℕ} (hb : σ.eventuallyEnnrealNnrealDef j u m)
    {x : Fin 3 → aux_sym_7787[X]} (x0 : ∀ i, x i ≠ 0) (aux_sym_3501 : ∀ i, (x i).natDegree ≤ m) (β₀ : B) {c : aux_sym_7787} (c0 : c ≠ 0)
    (aux_sym_3336 : j β₀ * (aeval T (x 1) / aeval T (x 0) * (aeval T (x 2) / aeval T (x 0)) * algebraMap aux_sym_7787 σ.Q c) = 1)
    (u0 : ∀ k, (∃ i, u β₀ k = aeval T (x i) / aeval T (x 0)) ∨ ∃ c ≠ 0, u β₀ k = algebraMap aux_sym_7787 σ.Q c)
    (S : Finset aux_sym_7787) (h : ∀ P ∈ S, (∀ i, (x i).eval P ≠ 0) ∧ ∃ (β : B) (a b : aux_sym_7787[X]), a.eval P ≠ 0 ∧
      j β * aeval T ((X - C P) ^ 2 * b) = aeval T a) : S.card ≤ 4 * m := by
  classical
  have n0 : ∀ a : aux_sym_7787[X], a ≠ 0 → aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  obtain ⟨E, hE⟩ := σ.aux_lem_443
  have aux_sym_10448 : ∀ {ι : Type} (a : ι → aux_sym_7787[X]), ∀ y ∈ aux_sym_138 fun i => aeval T (a i), σ.aux_sym_270 y := by
    have : ∀ a : aux_sym_7787[X], aeval T a ∈ E := fun a => by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    rintro ι a _ ⟨i, k, rfl⟩
    exact (hE _).1 (div_mem (this _) (this _))
  have t0 : ![1, T] ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨ι', _, a', a1, a2, -⟩ := σ.eventually_ne_zero_lem_4 ![1, T] (S.card * 2)
  let l : S → Fin 2 → aux_sym_7787[X] := fun P => ![1, X - C P.1]
  have aux_sym_7933 : ∀ P i, l P i ≠ 0 := fun P i => by fin_cases i; exacts [one_ne_zero, X_sub_C_ne_zero _]
  have A : ∀ O : ValuationSubring σ.Q, (∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)) →
      O.valuation (j β₀ / (∏ P ∈ S, aeval T (X - C P)) ^ 2) * aux_sym_9734 O a' ≤ O.valuation (j β₀) ^ 1 * aux_sym_9734 O a' ^ 0 :=
    fun O h => by
    rw [a1, aux_eq_lem_5426, map_div₀, map_pow, map_prod, Finset.prod_congr rfl h, Finset.prod_const, ← pow_mul, pow_one,
      pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')]
  have m1 := σ.le_of_ennreal_nnreal_lem_11 a' (a2 t0) hb 1 0 0 (div_ne_zero (left_ne_zero_of_mul_eq_one aux_sym_3336) (pow_ne_zero 2
    (Finset.prod_ne_zero_iff.2 fun P (_ : P ∈ S) => n0 _ (X_sub_C_ne_zero P)))) ∅
    ({q | ∃ i, (σ.aux_sym_8300 q).valuation (aeval T (x i)) ≠ aux_sym_9734 (σ.aux_sym_8300 q) fun i => aeval T (x i)} ∪
      ⋃ P : S, {q | (σ.aux_sym_8300 q).valuation (aeval T (l P 1)) ≠ aux_sym_9734 (σ.aux_sym_8300 q) fun i => aeval T (l P i)})
    (fun O hO => ?_) (fun q hq => ⟨β₀, fun k => ?_, A _ fun P hP => (aeval_lt_lem_2 (σ.aux_lem_27858 q) P).resolve_right fun e => ?_⟩)
    fun _ h => h.elim
  · have aux_sym_1112 := σ.aux_sym_2097 ![1, T] a' t0 (S.card * 2) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
    have aux_sym_9946 := (σ.card_le_lem_102 _ (aux_sym_10448 x) fun i => n0 _ (x0 i)).trans (mul_le_mul' le_rfl (aeval_le_of_poly_lem_5 g1 x aux_sym_3501))
    have aux_sym_3185 := σ.card_i_union_le_of_ennreal_lem _ _ fun P : S => (aux_le_lem_8862 σ _ (aux_sym_10448 (l P)) (fun i => n0 _ (aux_sym_7933 P i)) 1).trans
      (aeval_le_of_poly_lem_5 g1 (l P) (d := 1) fun i => by
        fin_cases i; exacts [natDegree_one.trans_le zero_le_one, natDegree_X_sub_C_le _])
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,    mul_one, g1, Fintype.card_coe,
      Fintype.card_fin] at m1 aux_sym_1112 aux_sym_9946 aux_sym_3185
    have aux_sym_8362 := aux_sym_1112.trans (m1.trans (add_le_add le_rfl ((σ.aux_le_lem_4672 _ _).trans (add_le_add aux_sym_9946 aux_sym_3185))))
    have : S.card * 2 ≤ m + (3 * m + S.card) := by exact_mod_cast aux_sym_8362
    omega
  · by_cases e : ∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)
    · exact ⟨β₀, A O e⟩
    push Not at e
    obtain ⟨P, hP, e⟩ := e
    obtain ⟨e1, e2⟩ := (aeval_lt_lem_2 hO P).resolve_left e
    obtain ⟨h1, β, a, b, h2, h3⟩ := h P hP
    have aux_sym_5336 := congrArg O.valuation aux_sym_3336
    have aux_sym_5555 := congrArg O.valuation h3
    have aux_sym_3657 := aux_sym_2040 hO (T := T) (le_refl b.natDegree)
    simp only [map_mul, map_div₀, map_one, aeval_eq_of_poly_eval_lem hO e1 e2 (h1 _), alg_hom_lem_109 hO c0, div_one, mul_one] at aux_sym_5336
    rw [aeval_eq_of_poly_eval_lem hO e1 e2 h2, map_mul, map_mul, map_mul, map_pow, map_pow, ← mul_assoc] at aux_sym_5555
    rw [e2, one_pow] at aux_sym_3657
    refine ⟨β, ?_⟩
    rw [a1, aux_eq_lem_5426, e2, one_pow, one_pow, mul_one, mul_one, pow_one, map_div₀, aux_sym_5336, map_pow, map_prod,
      Finset.prod_eq_single_of_mem P hP fun P' _ n => aeval_eq_of_poly_eval_lem hO e1 e2 (by simpa [sub_eq_zero] using n.symm),
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((_root_.map_ne_zero _).2 (n0 _ (X_sub_C_ne_zero P)))))]
    exact aux_sym_5555.ge.trans (mul_le_of_le_one_right' aux_sym_3657)
  · rcases u0 k with ⟨i, e⟩ | ⟨c, c0, e⟩
    · have v : ∀ i, (σ.aux_sym_8300 q).valuation (aeval T (x i)) = _ := fun i => not_not.1 fun e => hq (.inl ⟨i, e⟩)
      rw [e, map_div₀, (v i).trans (v 0).symm, div_self ((_root_.map_ne_zero _).2 (n0 _ (x0 0)))]
    · rw [e, alg_hom_lem_109 (σ.aux_lem_27858 q) c0]
  · refine hq (.inr (Set.mem_iUnion.2 ⟨⟨P, hP⟩, (e.1.trans_le (le_trans (le_of_eq ?_) (Finset.le_sup
      (f := fun i => (σ.aux_sym_8300 q).valuation (aeval T (l ⟨P, hP⟩ i))) (Finset.mem_univ 0)))).ne⟩))
    simp [l]

end
end aux_sym_10004.aux_sym_1358
