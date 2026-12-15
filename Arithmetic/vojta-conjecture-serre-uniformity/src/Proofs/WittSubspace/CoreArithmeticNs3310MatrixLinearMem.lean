module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.AbelianHeights.PolynomialRingsNs496PolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs58IdealEq160

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
namespace WittSubspaceNs100
open MvPolynomial NumberField Height Arithmetic2.V.EffectiveForm AbcStatement

theorem matrix_linear_mem_of_coeff_sum_lem_2 {ι σ : Type} (s : Finset ι) (f : ι → σ →₀ ℕ) (hf : Set.InjOn f s) (c : ι → ℤ)
    {i : ι} (hi : i ∈ s) : (∑ j ∈ s, monomial (f j) (c j)).coeff (f i) = c i := by
  classical
  rw [coeff_sum, Finset.sum_eq_single i]
  · simp [coeff_monomial]
  · intro j hj hji
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (hf hj hi h) hji
  · exact fun h => absurd hi h

theorem supp_coeff_sum_le_lem_22 {ι σ : Type} (s : Finset ι) (f : ι → σ →₀ ℕ) (hf : Set.InjOn f s)
    (c : ι → ℤ) : ∑ e ∈ (∑ j ∈ s, monomial (f j) (c j)).support, ((∑ j ∈ s, monomial (f j) (c j)).coeff e).natAbs ≤
      ∑ j ∈ s, (c j).natAbs := by
  classical
  have hsub : (∑ j ∈ s, monomial (f j) (c j)).support ⊆ s.image f := by
    intro e he
    obtain ⟨j, hj, h_step_hyp_62094⟩ := Finset.mem_biUnion.1 (support_sum he)
    rw [Finset.mem_singleton.1 (support_monomial_subset h_step_hyp_62094)]
    exact Finset.mem_image_of_mem f hj
  calc _ ≤ ∑ e ∈ s.image f, ((∑ j ∈ s, monomial (f j) (c j)).coeff e).natAbs := Finset.sum_le_sum_of_subset hsub
    _ = ∑ j ∈ s, ((∑ j ∈ s, monomial (f j) (c j)).coeff (f j)).natAbs := Finset.sum_image hf
    _ = ∑ j ∈ s, (c j).natAbs := Finset.sum_congr rfl fun j hj => by rw [matrix_linear_mem_of_coeff_sum_lem_2 s f hf c hj]

def mvpolyPolySuppDef_58 {m : ℕ} (D : ℕ) (P : MvPolynomial (Fin m) ℤ) : MvPolynomial (Fin (m + 1)) ℤ :=
  ∑ d ∈ P.support, monomial (Finsupp.cons (D - d.degree) d) (P.coeff d)

theorem deg_eq_lem_82 {m : ℕ} (D : ℕ) (s : Set (Fin m →₀ ℕ)) :
    Set.InjOn (fun d : Fin m →₀ ℕ => Finsupp.cons (D - d.degree) d) s := by
  intro d _ d' _ h
  simpa only [Finsupp.tail_cons] using congrArg Finsupp.tail h

theorem deg_tot_deg_le_of_mvpoly_poly_lem_8 {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {d : Fin m →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := by
  exact le_totalDegree hd

theorem tot_deg_prop_of_mvpoly_poly_lem_6 {m D : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P.totalDegree ≤ D) :
    (mvpolyPolySuppDef_58 D P).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ ?_
  have h := deg_tot_deg_le_of_mvpoly_poly_lem_8 hd
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
  simp only [Finsupp.cons_succ]
  rw [← Finsupp.degree_eq_sum]
  omega

theorem coeff_deg_eq_of_mvpoly_poly_lem_2 {m D : ℕ} (P : MvPolynomial (Fin m) ℤ) {d : Fin m →₀ ℕ} (hd : d ∈ P.support) :
    (mvpolyPolySuppDef_58 D P).coeff (Finsupp.cons (D - d.degree) d) = P.coeff d :=
  matrix_linear_mem_of_coeff_sum_lem_2 P.support (fun d => Finsupp.cons (D - d.degree) d) (deg_eq_lem_82 D _) P.coeff hd

theorem supp_ne_zero_of_mvpoly_poly_lem {m D : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0) : mvpolyPolySuppDef_58 D P ≠ 0 := by
  obtain ⟨d, hd⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hP)
  intro h
  have hc := coeff_deg_eq_of_mvpoly_poly_lem_2 (D := D) P hd
  exact mem_support_iff.1 hd (by rw [← hc, h]; simp)

theorem witt_subspace_prop_of_mvpoly_poly_lem_372 {m e : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : Bounded2 e P) :
    Bounded2 e (mvpolyPolySuppDef_58 e P) :=
  ⟨(tot_deg_prop_of_mvpoly_poly_lem_6 hP.1).totalDegree_le,
    (supp_coeff_sum_le_lem_22 P.support _ (deg_eq_lem_82 e _) P.coeff).trans hP.2⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_168 {m D : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℚ) :
    aeval (Fin.cons 1 x : Fin (m + 1) → ℚ) (mvpolyPolySuppDef_58 D P) = aeval x P := by
  conv_rhs => rw [P.as_sum]
  rw [mvpolyPolySuppDef_58, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_succ]
  simp [Finsupp.cons_succ]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) : Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 1 ≤ G b :=
  calc b + 1 ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (combinatorics_graph_le_lem_1332 hG b)) h b

theorem mvpoly_poly_le_lem_240 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (combinatorics_graph_le_lem_1586 hL.1 hi b).trans (hL.2 b)

theorem exp_le_lem_200 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : (g : ℝ) * Real.exp (G (g + 1)) ≤ G' g := by
  set c := G (g + 1)
  have matrix_linear_mem_lem_2216 : g ≤ c := (Nat.le_succ g).trans ((Nat.le_succ _).trans (combinatorics_graph_le_lem_1332 hL.1 (g + 1)))
  have hc : c ≤ G (G g) := hL.1.1 (combinatorics_graph_le_lem_1332 hL.1 g)
  have log_height_abs_le_lem : g * 3 ^ c ≤ G' g := by
    calc g * 3 ^ c ≤ (c + 2) ^ 2 * (c + 2) ^ c := by
          apply Nat.mul_le_mul
          · nlinarith
          · exact Nat.pow_le_pow_left (by have := combinatorics_graph_le_lem_1332 hL.1 (g + 1); omega) c
      _ = (c + 2) ^ (c + 2) := by ring
      _ ≤ G c := hL.1.2 c
      _ ≤ G (G (G g)) := hL.1.1 hc
      _ = G^[3] g := rfl
      _ ≤ G' g := mvpoly_poly_le_lem_240 hL (by norm_num) g
  calc (g : ℝ) * Real.exp c ≤ g * 3 ^ c := by
        gcongr
        rw [← Real.exp_one_pow]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le c
    _ ≤ G' g := by exact_mod_cast log_height_abs_le_lem


theorem log_sum_le_of_fin_place_lem {m : ℕ} (a : Fin (m + 2) → ℤ) (ha : ∀ j, a j ≠ 0) (S : Set (FinitePlace ℚ))
    (hS : ∀ w ∈ S, ∃ j, w (a j : ℚ) ≠ 1) :
    ∑ᶠ w ∈ S, WittSubspaceNs1084.logNorm w ≤ Real.log (naturalRadical (∏ j, a j).natAbs) := by
  obtain ⟨e, he⟩ := Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58.prime_spectrum_fin_place_ideal_eq_lem_6
  set f : FinitePlace ℚ → ℕ := fun w => (e w : ℕ)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hsub : f '' S ⊆ ((∏ j, a j).natAbs.primeFactors : Set ℕ) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := hS w hw
    have := Fact.mk (e w).2
    have hdvd : ((f w : ℕ) : ℤ) ∣ a j := by
      by_contra hnd
      apply hj
      have h1 := (padicNorm.int_eq_one_iff (p := (e w : ℕ)) (a j)).2 hnd
      rw [(he w).2, Arithmetic2.V.MatrixLinearNs1664.padicNormAbsPrimeDef]
      simp [h1]
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    exact ⟨(e w).2, Int.natCast_dvd.1 (hdvd.trans (Finset.dvd_prod_of_mem a (Finset.mem_univ j))),
      Int.natAbs_ne_zero.2 mvpoly_poly_tot_deg_le_lem_206⟩
  have hinj : Set.InjOn f S := fun w _ w' _ h => e.injective (Subtype.ext h)
  have hfin : (f '' S).Finite := (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ w ∈ S, WittSubspaceNs1084.logNorm w = ∑ᶠ w ∈ S, Real.log (f w : ℝ) :=
        finsum_mem_congr rfl fun w _ => by rw [WittSubspaceNs1084.logNorm, (he w).1]
    _ = ∑ᶠ p ∈ f '' S, Real.log (p : ℝ) := (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (naturalRadical (∏ j, a j).natAbs : ℝ) := by
        rw [naturalRadical, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem witt_subspace_eq_of_sum_lem_18 {m : ℕ} (a : Fin (m + 2) → ℤ) (hsum : ∑ i, a i = 0) (hgcd : Finset.univ.gcd a = 1) :
    Finset.univ.gcd (Fin.init a) = 1 := by
  have hlast : a (Fin.last (m + 1)) = -∑ j, Fin.init a j := by
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.init]
    linarith
  have hd : Finset.univ.gcd (Fin.init a) ∣ Finset.univ.gcd a := Finset.dvd_gcd fun j _ => by
    induction j using Fin.lastCases with
    | last =>
      rw [hlast]
      exact dvd_neg.2 (Finset.dvd_sum fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
    | cast j => exact Finset.gcd_dvd (f := Fin.init a) (Finset.mem_univ j)
  rw [hgcd] at hd
  refine Int.eq_one_of_dvd_one ?_ hd
  exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

end WittSubspaceNs100

open WittSubspaceNs100 MvPolynomial NumberField Height Arithmetic2.V.EffectiveForm AbcStatement in
theorem witt_subspace_le_lem_730 : IsWittSubspaceEqPred1394 := by
  intro G G' hL hT g n hn a hsum hgcd
  have h_step_hyp_40434 : G g ≤ G' g := mvpoly_poly_le_lem_240 hL (i := 1) (by norm_num) g
  have hg1 : g + 1 ≤ G' g := (combinatorics_graph_le_lem_1332 hL.1 g).trans h_step_hyp_40434
  rcases n with _ | m
  · right
    intro i
    have hi : a i = 0 := by
      rw [Fin.sum_univ_one] at hsum
      rwa [Fin.fin_one_eq_zero i]
    rw [hi, Int.cast_zero, abs_zero]
    positivity
  by_cases h0 : ∃ j : Fin (m + 1), a j.castSucc = 0
  · obtain ⟨j, hj⟩ := h0
    left
    refine ⟨X j, 1, X_ne_zero j, isHomogeneous_X ℤ j, ⟨?_, ?_⟩, by simp [Fin.init, hj]⟩
    · rw [totalDegree_X]
      omega
    · rw [support_X]
      simp [Nat.one_le_two_pow]
  by_cases hl : a (Fin.last (m + 1)) = 0
  · left
    have hsum' : ∑ i : Fin (m + 1), a i.castSucc = 0 := by
      rw [Fin.sum_univ_castSucc, hl, add_zero] at hsum
      exact hsum
    have hinj : Set.InjOn (fun i : Fin (m + 1) => Finsupp.single i 1) (Finset.univ : Finset (Fin (m + 1))) :=
      (Finsupp.single_left_injective one_ne_zero).injOn
    have hhom : (∑ i : Fin (m + 1), monomial (Finsupp.single i 1) (1 : ℤ)).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ (by simp)
    refine ⟨∑ i : Fin (m + 1), monomial (Finsupp.single i 1) (1 : ℤ), 1, ?_, hhom, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have hc := matrix_linear_mem_of_coeff_sum_lem_2 Finset.univ _ hinj (fun _ => (1 : ℤ)) (Finset.mem_univ 0)
      rw [h] at hc
      simp at hc
    · exact hhom.totalDegree_le.trans (by omega)
    · refine (supp_coeff_sum_le_lem_22 Finset.univ _ hinj fun _ => (1 : ℤ)).trans ?_
      simp only [Int.natAbs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp [Fin.init, eval_monomial, hsum']
  simp only [not_exists] at h0
  have ha : ∀ j, a j ≠ 0 := fun j => by
    induction j using Fin.lastCases with
    | last => exact hl
    | cast j => exact h0 j
  have ha0 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set x : Fin m → ℚ := fun i => a i.succ.castSucc / a 0 with hx
  have hcons : (Fin.cons 1 x : Fin (m + 1) → ℚ) = (a 0 : ℚ)⁻¹ • (Int.cast ∘ Fin.init a) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [Fin.init, inv_mul_cancel₀ ha0]
    | succ i => simp [hx, Fin.init, div_eq_inv_mul]
  rcases hT g m (by omega) ℚ x with ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ | supp_coeff_le_of_mvpoly_poly_lem_80
  · left
    refine ⟨mvpolyPolySuppDef_58 (G g) H, G g, supp_ne_zero_of_mvpoly_poly_lem h_ne_zero_hyp_280, tot_deg_prop_of_mvpoly_poly_lem_6 h_step_hyp_60686.1,
      witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_40434 (witt_subspace_prop_of_mvpoly_poly_lem_372 h_step_hyp_60686), ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [← Arithmetic2.V.PolynomialRingsNs496.abelian_heights_eq_of_mvpoly_poly_lem_68, Int.cast_zero]
    have matrix_linear_exists_lem_288 : (fun i => ((Fin.init a i : ℤ) : ℚ)) = (a 0 : ℚ) • (Fin.cons 1 x : Fin (m + 1) → ℚ) := by
      rw [hcons, smul_smul, mul_inv_cancel₀ ha0, one_smul]
      rfl
    rw [matrix_linear_exists_lem_288, Arithmetic2.V.PolynomialRingsNs496.polynomial_rings_eq_of_mvpoly_poly_lem_662 (tot_deg_prop_of_mvpoly_poly_lem_6 h_step_hyp_60686.1),
      witt_subspace_eq_of_mvpoly_poly_lem_168, h_step_hyp_45232, mul_zero]
  · right
    have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
    simp only [wittSubspaceDef_390, Module.finrank_self, hdisc, add_zero, mul_one] at supp_coeff_le_of_mvpoly_poly_lem_80
    have hh : logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) = Real.log ((⨆ i, |Fin.init a i| : ℤ) : ℝ) := by
      rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero ha0)]
      exact Rat.logHeight_eq_max_abs_of_gcd_eq_one (witt_subspace_eq_of_sum_lem_18 a hsum hgcd)
    have hlast : 1 + ∑ i, x i = -(a (Fin.last (m + 1)) : ℚ) / a 0 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hsum
      have h := congrArg (fun z : ℤ => (z : ℚ)) hsum
      simp only [Int.cast_add, Int.cast_sum, Int.cast_zero, Fin.castSucc_zero] at h
      rw [hx, ← Finset.sum_div]
      field_simp
      linear_combination h
    have hS : ∑ᶠ (w : FinitePlace ℚ) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), WittSubspaceNs1084.logNorm w ≤
        Real.log (naturalRadical (∏ j, a j).natAbs) := by
      refine log_sum_le_of_fin_place_lem a ha {w | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1} fun w hw => ?_
      by_contra core_arithmetic_eq_lem_7230
      simp only [not_exists, not_not] at core_arithmetic_eq_lem_7230
      rcases hw with hw | ⟨i, hi⟩
      · apply hw
        rw [hlast, map_div₀, map_neg_eq_map, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_one]
      · apply hi
        simp only [hx, map_div₀, core_arithmetic_eq_lem_7230, div_one]
    set M : ℝ := ((⨆ i, |Fin.init a i| : ℤ) : ℝ) with h_step_hyp_22732
    set R : ℝ := (naturalRadical (∏ j, a j).natAbs : ℝ) with h_eq_hyp_7114
    have h_step_hyp_14068 : 0 < R := by rw [h_eq_hyp_7114]; exact_mod_cast Arithmetic2.V.PolynomialRingsNs496.exp_le_lem_430 _
    have hM : ∀ j : Fin (m + 1), |(a j.castSucc : ℝ)| ≤ M := fun j => by
      rw [h_step_hyp_22732, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |Fin.init a j|).bddAbove j
    have hM1 : 1 ≤ M := by
      have h1 : (1 : ℝ) ≤ |(a (0 : Fin (m + 1)).castSucc : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (ha _)
      exact h1.trans (hM 0)
    have hε : (0 : ℝ) ≤ 1 + 1 / (g + 1) := by positivity
    have diff_on_diff_exists_lem_8 : Real.log M ≤ (1 + 1 / (g + 1)) * Real.log R + G (g + 1) := by
      rw [hh] at supp_coeff_le_of_mvpoly_poly_lem_80
      exact supp_coeff_le_of_mvpoly_poly_lem_80.trans (by gcongr)
    have h_step_hyp_26600 : M ≤ Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ) := by
      calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((1 + 1 / (g + 1)) * Real.log R + G (g + 1)) := Real.exp_le_exp.2 diff_on_diff_exists_lem_8
        _ = Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ) := by
          rw [Real.rpow_def_of_pos h_step_hyp_14068, ← Real.exp_add]
          ring_nf
    have core_arithmetic_eq_lem_7230 : ∀ i, |(a i : ℝ)| ≤ (m + 1) * M := fun i => by
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.sum_univ_castSucc] at hsum
        have h := congrArg (fun z : ℤ => (z : ℝ)) hsum
        simp only [Int.cast_add, Int.cast_sum, Int.cast_zero] at h
        rw [show (a (Fin.last (m + 1)) : ℝ) = -∑ j : Fin (m + 1), (a j.castSucc : ℝ) by linarith, abs_neg]
        calc _ ≤ ∑ j : Fin (m + 1), |(a j.castSucc : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (m + 1), M := Finset.sum_le_sum fun j _ => hM j
          _ = (m + 1) * M := by simp
      | cast j =>
        have : (1 : ℝ) ≤ m + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
        exact (hM j).trans (le_mul_of_one_le_left (by linarith) this)
    have ideal_iff_lem_88 : (m + 1 : ℝ) ≤ g := by exact_mod_cast hn
    have hK : (m + 1 : ℝ) * Real.exp (G (g + 1)) ≤ G' g :=
      (mul_le_mul_of_nonneg_right ideal_iff_lem_88 (Real.exp_pos _).le).trans (exp_le_lem_200 hL g)
    intro i
    calc |(a i : ℝ)| ≤ (m + 1) * M := core_arithmetic_eq_lem_7230 i
      _ ≤ (m + 1) * (Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ)) := by gcongr
      _ = (m + 1) * Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ) := by ring
      _ ≤ G' g * R ^ (1 + 1 / (g + 1) : ℝ) := by gcongr

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
