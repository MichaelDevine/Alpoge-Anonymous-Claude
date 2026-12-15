import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisNs2378
import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs348
open Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal Polynomial
noncomputable section

theorem val_abs_ne_lem {ι : Type} [Fintype ι] (σ : CoreArithmeticNs3364) (s : ι → σ.Q) (h : ∀ a ∈ linear_recurrence_le_lem s, σ.ConvexMeasurePermNs a) (h0 : ∀ i, s i ≠ 0)
    (i : ι) : σ.IsArtinGaloisEventuallyPred10 {q | (σ.artinGaloisDef_1218 q).valuation (s i) ≠ valDef_34 (σ.artinGaloisDef_1218 q) s} ≤ σ.artinGaloisDef_1432 s := by
  have h1 := σ.convex_measure_eq_lem_6856 s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.IsArtinGaloisEventuallyPred10 _), ← σ.card_val_abs_exists_lem (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.artin_galois_le_lem_1688 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.abs_le_lem_1060 _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.artinGaloisDef_1218 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.artinGaloisDef_1218 q).valuation).2 (h0 j))
  have := (σ.val_ne_zero_lem_100 q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.artinGaloisDef_1218 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q))] at this

theorem val_exists_lem_78 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : Ω) : valDef_34 O ![1, a] = max 1 (O.valuation a) := by
  simp [valDef_34, Finset.univ_fin2]

theorem coprime_eq_lem : ∃ (σ : CoreArithmeticNs3364) (T : σ.Q), σ.ConvexMeasurePermNs T ∧ σ.artinGaloisDef_1432 ![1, T] = 1 ∧ Transcendental ArtinGaloisStruct462 T := by
  have hh : ∀ n : ℕ, affineHeight ![1, ((n + 1 : ℕ) : ArtinGaloisStruct462)] = Real.log (n + 1 : ℕ) := fun n => by
    obtain ⟨K⟩ : Nonempty WittSubspaceNs70 := ⟨WittSubspaceNs70.gen fun _ : Unit => 1⟩
    have h1 := (matrix_linear_exists_lem_724 K fun j => algebraMap ℚ K.F (![1, ((n + 1 : ℕ) : ℚ)] j)).trans (log_height_eq_zero_lem_26 (algebraMap ℚ K.F) _)
    rw [logHeightFinrankDef_2, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight,
      Rat.logHeight₁_natCast] at h1
    refine Eq.trans (congrArg affineHeight (funext fun j => ?_)) h1
    fin_cases j <;> simp
  obtain ⟨σ, n, matrix_eq_zero_lem_168, hn⟩ : ∃ (σ : CoreArithmeticNs3364) (n : σ.I → ℕ), (∀ i, Real.log (n i + 1 : ℕ) = σ.J i) ∧
      ∀ c, ∀ᶠ i in σ.U, c < n i := ⟨⟨ℕ, hyperfilter ℕ, fun n => Real.log (n + 1 : ℕ), (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left Nat.hyperfilter_le_atTop⟩, id,
    fun _ => rfl, fun c => Nat.hyperfilter_le_atTop (eventually_gt_atTop c)⟩
  obtain ⟨T, r⟩ : ∃ T : σ.Q, ∀ᶠ i in σ.U, σ.rep T i = ((n i + 1 : ℕ) : ArtinGaloisStruct462) :=
    ⟨_, σ.artin_galois_iff_lem_880 fun i => ((n i + 1 : ℕ) : ArtinGaloisStruct462)⟩
  have g : σ.artinGaloisDef_1432 ![1, T] = 1 := (σ.artin_galois_eventually_lem_74 ((r.and σ.artin_galois_eventually_lem_120).mono fun i h => Eq.trans (congrArg affineHeight
    (funext fun j => by fin_cases j; exacts [h.2, h.1])) ((hh (n i)).trans (matrix_eq_zero_lem_168 i)))).trans σ.artin_galois_eventually_lem_118
  refine ⟨σ, T, ⟨⟨1, r.mono fun n h => ?_⟩, ?_, g.trans_ne one_ne_top⟩, g, fun h => ?_⟩
  · rw [h, ← map_natCast (algebraMap ℚ ArtinGaloisStruct462), minpoly.eq_X_sub_C, natDegree_X_sub_C]
  · obtain ⟨c, hc⟩ := witt_subspace_exists_lem_32 ⊥
    have := σ.artin_galois_le_lem_10 (f := fun i => absDef_368 (σ.rep T i)) (g := σ.J) (C := c) zero_le_one le_rfl (r.mono fun n h => by
      rw [h, one_mul, zero_mul, zero_add]; exact hc _ (natCast_mem _ _))
    rwa [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one ArtinGaloisStruct462 T
      (IsAlgClosed.degree_eq_one_of_irreducible ArtinGaloisStruct462 (minpoly.irreducible h.isIntegral))
    have e := (r.and (σ.artin_galois_eventually_lem_128 c)).mono fun _ h => h.1.symm.trans h.2
    obtain ⟨i, h1⟩ := e.exists
    obtain ⟨i', h2, h3⟩ := (e.and (hn (n i))).exists
    exact h3.ne (Nat.succ_injective (Nat.cast_injective (h1.trans h2.symm)))

section
variable {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {O : ValuationSubring Ω} (hO : Over ArtinGaloisStruct462 O) {T : Ω}
include hO

theorem nat_deg_val_le_lem_2 {c : ArtinGaloisStruct462} (h : c ≠ 0) : O.valuation (algebraMap ArtinGaloisStruct462 Ω c) = 1 := hO.val_eq_lem_248 h

theorem polynomial_rings_le_of_poly_coeff_lem {a : ArtinGaloisStruct462[X]} {m : ℕ} (h : a.natDegree ≤ m) : O.valuation (aeval T a) ≤ max 1 (O.valuation T) ^ m := by
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO _⟩)).trans ((pow_le_pow_left' (le_max_right 1 _) i).trans
    (pow_le_pow_right' (le_max_left _ _) ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans h)))

theorem val_lt_lem_112 (P : ArtinGaloisStruct462) : O.valuation (aeval T (X - C P)) = max 1 (O.valuation T) ∨
    O.valuation (aeval T (X - C P)) < 1 ∧ max 1 (O.valuation T) = 1 := by
  rcases le_or_gt (O.valuation T) 1 with h | h
  · have := polynomial_rings_le_of_poly_coeff_lem hO (T := T) (natDegree_X_sub_C_le P)
    rw [pow_one, max_eq_left h] at this
    rw [max_eq_left h]
    exact this.eq_or_lt.imp_right fun h => ⟨h, rfl⟩
  · rw [max_eq_right h.le, map_sub, aeval_X, aeval_C]
    exact .inl (O.valuation.map_sub_eq_of_lt_left ((O.valuation_le_one ⟨_, hO P⟩).trans_lt h))

theorem val_eq_lem_264 {P : ArtinGaloisStruct462} (h : O.valuation (aeval T (X - C P)) < 1) (h1 : max 1 (O.valuation T) = 1) {a : ArtinGaloisStruct462[X]}
    (h0 : a.eval P ≠ 0) : O.valuation (aeval T a) = 1 := by
  obtain ⟨b, e⟩ := X_sub_C_dvd_sub_C_eval (p := a) (a := P)
  have := polynomial_rings_le_of_poly_coeff_lem hO (T := T) (le_refl b.natDegree)
  rw [h1, one_pow] at this
  rw [eq_add_of_sub_eq' e, map_add, aeval_C, O.valuation.map_add_eq_of_lt_left, nat_deg_val_le_lem_2 hO h0]
  rw [nat_deg_val_le_lem_2 hO h0, map_mul, map_mul]
  exact (mul_le_of_le_one_right' this).trans_lt h

end

theorem abelian_heights_le_of_nat_deg_lem_2 {σ : CoreArithmeticNs3364} {T : σ.Q} (g1 : σ.artinGaloisDef_1432 ![1, T] = 1) {ι : Type} [Fintype ι] (a : ι → ArtinGaloisStruct462[X]) {d : ℕ}
    (hd : ∀ i, (a i).natDegree ≤ d) : σ.artinGaloisDef_1432 (fun i => aeval T (a i)) ≤ d := by
  by_cases h : (fun i => aeval T (a i)) = 0
  · rw [h]; exact (σ.val_eq_zero_lem 0).trans_le zero_le
  have := σ.artin_galois_le_of_val_lem _ ![1, T] h 1 d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, val_exists_lem_78]
    exact Finset.sup_le fun i _ => polynomial_rings_le_of_poly_coeff_lem hO (hd i)
  rwa [Nat.cast_one, one_mul, g1, mul_one] at this

theorem count_2 {σ : CoreArithmeticNs3364} {T : σ.Q} (hT : σ.ConvexMeasurePermNs T) (g1 : σ.artinGaloisDef_1432 ![1, T] = 1) (tr : Transcendental ArtinGaloisStruct462 T)
    {B κ : Type} [Fintype B] [Fintype κ] {j : B → σ.Q} {u : B → κ → σ.Q} {m : ℕ} (hb : σ.IsArtinGaloisEventuallyPred4 j u m)
    {x : Fin 3 → ArtinGaloisStruct462[X]} (x0 : ∀ i, x i ≠ 0) (derivDef_58 : ∀ i, (x i).natDegree ≤ m) (β₀ : B) {c : ArtinGaloisStruct462} (c0 : c ≠ 0)
    (ideal_zmod_eventually_lem : j β₀ * (aeval T (x 1) / aeval T (x 0) * (aeval T (x 2) / aeval T (x 0)) * algebraMap ArtinGaloisStruct462 σ.Q c) = 1)
    (u0 : ∀ k, (∃ i, u β₀ k = aeval T (x i) / aeval T (x 0)) ∨ ∃ c ≠ 0, u β₀ k = algebraMap ArtinGaloisStruct462 σ.Q c)
    (S : Finset ArtinGaloisStruct462) (h : ∀ P ∈ S, (∀ i, (x i).eval P ≠ 0) ∧ ∃ (β : B) (a b : ArtinGaloisStruct462[X]), a.eval P ≠ 0 ∧
      j β * aeval T ((X - C P) ^ 2 * b) = aeval T a) : S.card ≤ 4 * m := by
  classical
  have n0 : ∀ a : ArtinGaloisStruct462[X], a ≠ 0 → aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  obtain ⟨E, hE⟩ := σ.norm_le_lem_12
  have matrix_linear_le_lem_2338 : ∀ {ι : Type} (a : ι → ArtinGaloisStruct462[X]), ∀ y ∈ linear_recurrence_le_lem fun i => aeval T (a i), σ.ConvexMeasurePermNs y := by
    have : ∀ a : ArtinGaloisStruct462[X], aeval T a ∈ E := fun a => by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    rintro ι a _ ⟨i, k, rfl⟩
    exact (hE _).1 (div_mem (this _) (this _))
  have t0 : ![1, T] ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨ι', _, a', a1, a2, -⟩ := σ.ArtinGaloisStruct116 ![1, T] (S.card * 2)
  let l : S → Fin 2 → ArtinGaloisStruct462[X] := fun P => ![1, X - C P.1]
  have convexMeasureDef_642 : ∀ P i, l P i ≠ 0 := fun P i => by fin_cases i; exacts [one_ne_zero, X_sub_C_ne_zero _]
  have A : ∀ O : ValuationSubring σ.Q, (∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)) →
      O.valuation (j β₀ / (∏ P ∈ S, aeval T (X - C P)) ^ 2) * valDef_34 O a' ≤ O.valuation (j β₀) ^ 1 * valDef_34 O a' ^ 0 :=
    fun O h => by
    rw [a1, val_exists_lem_78, map_div₀, map_pow, map_prod, Finset.prod_congr rfl h, Finset.prod_const, ← pow_mul, pow_one,
      pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')]
  have m1 := σ.artin_galois_prop_of_val_lem_30 a' (a2 t0) hb 1 0 0 (div_ne_zero (left_ne_zero_of_mul_eq_one ideal_zmod_eventually_lem) (pow_ne_zero 2
    (Finset.prod_ne_zero_iff.2 fun P (_ : P ∈ S) => n0 _ (X_sub_C_ne_zero P)))) ∅
    ({q | ∃ i, (σ.artinGaloisDef_1218 q).valuation (aeval T (x i)) ≠ valDef_34 (σ.artinGaloisDef_1218 q) fun i => aeval T (x i)} ∪
      ⋃ P : S, {q | (σ.artinGaloisDef_1218 q).valuation (aeval T (l P 1)) ≠ valDef_34 (σ.artinGaloisDef_1218 q) fun i => aeval T (l P i)})
    (fun O hO => ?_) (fun q hq => ⟨β₀, fun k => ?_, A _ fun P hP => (val_lt_lem_112 (σ.val_iff_lem_408 q) P).resolve_right fun e => ?_⟩)
    fun _ h => h.elim
  · have log_sum_prod_exists_lem := σ.artin_galois_le_of_val_lem ![1, T] a' t0 (S.card * 2) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
    have abelian_heights_eq_lem_2914 := (σ.card_val_abs_exists_lem_2 _ (matrix_linear_le_lem_2338 x) fun i => n0 _ (x0 i)).trans (mul_le_mul' le_rfl (abelian_heights_le_of_nat_deg_lem_2 g1 x derivDef_58))
    have val_fld_1812 := σ.card_le_lem_270 _ _ fun P : S => (val_abs_ne_lem σ _ (matrix_linear_le_lem_2338 (l P)) (fun i => n0 _ (convexMeasureDef_642 P i)) 1).trans
      (abelian_heights_le_of_nat_deg_lem_2 g1 (l P) (d := 1) fun i => by
        fin_cases i; exacts [natDegree_one.trans_le zero_le_one, natDegree_X_sub_C_le _])
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,    mul_one, g1, Fintype.card_coe,
      Fintype.card_fin] at m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812
    have val_fld_5106 := log_sum_prod_exists_lem.trans (m1.trans (add_le_add le_rfl ((σ.abs_le_lem_1060 _ _).trans (add_le_add abelian_heights_eq_lem_2914 val_fld_1812))))
    have : S.card * 2 ≤ m + (3 * m + S.card) := by exact_mod_cast val_fld_5106
    omega
  · by_cases e : ∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)
    · exact ⟨β₀, A O e⟩
    push Not at e
    obtain ⟨P, hP, e⟩ := e
    obtain ⟨e1, e2⟩ := (val_lt_lem_112 hO P).resolve_left e
    obtain ⟨h1, β, a, b, h2, h3⟩ := h P hP
    have linear_recurrence_eq_lem_486 := congrArg O.valuation ideal_zmod_eventually_lem
    have linear_recurrence_eq_lem_500 := congrArg O.valuation h3
    have linear_recurrence_eq_lem_320 := polynomial_rings_le_of_poly_coeff_lem hO (T := T) (le_refl b.natDegree)
    simp only [map_mul, map_div₀, map_one, val_eq_lem_264 hO e1 e2 (h1 _), nat_deg_val_le_lem_2 hO c0, div_one, mul_one] at linear_recurrence_eq_lem_486
    rw [val_eq_lem_264 hO e1 e2 h2, map_mul, map_mul, map_mul, map_pow, map_pow, ← mul_assoc] at linear_recurrence_eq_lem_500
    rw [e2, one_pow] at linear_recurrence_eq_lem_320
    refine ⟨β, ?_⟩
    rw [a1, val_exists_lem_78, e2, one_pow, one_pow, mul_one, mul_one, pow_one, map_div₀, linear_recurrence_eq_lem_486, map_pow, map_prod,
      Finset.prod_eq_single_of_mem P hP fun P' _ n => val_eq_lem_264 hO e1 e2 (by simpa [sub_eq_zero] using n.symm),
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((_root_.map_ne_zero _).2 (n0 _ (X_sub_C_ne_zero P)))))]
    exact linear_recurrence_eq_lem_500.ge.trans (mul_le_of_le_one_right' linear_recurrence_eq_lem_320)
  · rcases u0 k with ⟨i, e⟩ | ⟨c, c0, e⟩
    · have v : ∀ i, (σ.artinGaloisDef_1218 q).valuation (aeval T (x i)) = _ := fun i => not_not.1 fun e => hq (.inl ⟨i, e⟩)
      rw [e, map_div₀, (v i).trans (v 0).symm, div_self ((_root_.map_ne_zero _).2 (n0 _ (x0 0)))]
    · rw [e, nat_deg_val_le_lem_2 (σ.val_iff_lem_408 q) c0]
  · refine hq (.inr (Set.mem_iUnion.2 ⟨⟨P, hP⟩, (e.1.trans_le (le_trans (le_of_eq ?_) (Finset.le_sup
      (f := fun i => (σ.artinGaloisDef_1218 q).valuation (aeval T (l ⟨P, hP⟩ i))) (Finset.mem_univ 0)))).ne⟩))
    simp [l]

end
end ArtinGaloisNs2890.PolynomialRingsNs348
