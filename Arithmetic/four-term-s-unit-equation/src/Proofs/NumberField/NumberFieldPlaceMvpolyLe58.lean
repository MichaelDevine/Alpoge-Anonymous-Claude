module

public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.NumberField.NumberFieldMvpolyRingHomEq5
public import Proofs.NumberField.NumberFieldPlaceIdealEq8

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open MvPolynomial NumberField Height aux_sym_4157

private theorem aux_le_lem_8671 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem aux_le_lem_6886 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  calc G (G (G b)) ≤ G^[96] (G (G (G b))) :=
        Function.id_le_iterate_of_id_le
          (fun c => by have := aux_le_lem_8671 hG.1 c; change c ≤ G c; omega) 96 _
    _ = G^[99] b := by rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]; rfl
    _ ≤ G' b := hG.2 b

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b :=
  calc G b ≤ G (G (G b)) := by
        have := aux_le_lem_8671 hG.1 (G b)
        have := aux_le_lem_8671 hG.1 (G (G b))
        omega
    _ ≤ G' b := aux_le_lem_6886 hG b

private theorem aux_le_lem_7735 {G G' : ℕ → ℕ} (hG : Lift G G') {g m : ℕ} (hm : m + 1 ≤ g) :
    ((m + 1 : ℕ) : ℝ) * Real.exp (G (g + 1)) ≤ G' g := by
  have h2 := aux_le_lem_8671 hG.1
  have hX := h2 (g + 1)
  have h_step_9071 : G (g + 1) ≤ G (G g) := hG.1.1 (by linarith [h2 g])
  have aux_sym_1276 : (m + 1) * 3 ^ G (g + 1) ≤ G' g :=
    calc (m + 1) * 3 ^ G (g + 1) ≤ (G (g + 1) + 2) ^ 2 * (G (g + 1) + 2) ^ G (g + 1) :=
          Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
      _ = (G (g + 1) + 2) ^ (G (g + 1) + 2) := by ring
      _ ≤ G (G (g + 1)) := hG.1.2 _
      _ ≤ G (G (G g)) := hG.1.1 h_step_9071
      _ ≤ G' g := aux_le_lem_6886 hG g
  have aux_sym_4200 : Real.exp (G (g + 1)) ≤ 3 ^ G (g + 1) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
  calc ((m + 1 : ℕ) : ℝ) * Real.exp (G (g + 1)) ≤ ((m + 1 : ℕ) : ℝ) * 3 ^ G (g + 1) := by gcongr
    _ ≤ G' g := by exact_mod_cast aux_sym_1276

private theorem coeff_sum_le_of_mvpoly_lem_11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
        simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_sum_le_of_mvpoly_lem_26 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ k ∈ s, P k).support, ((∑ k ∈ s, P k).coeff a).natAbs ≤
      ∑ k ∈ s, ∑ a ∈ (P k).support, ((P k).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (coeff_sum_le_of_mvpoly_lem_11 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_sum_le_lem_13 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs ≤ c.natAbs := by
  classical
  calc _ ≤ ∑ a ∈ {s}, ((monomial s c).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_monomial_subset
    _ = c.natAbs := by simp

private theorem mvpoly_lem_226 {g n : ℕ} (hg : 1 ≤ g) (i : Fin n) :
    aux_sym_388 g (X i : MvPolynomial (Fin n) ℤ) :=
  ⟨(isHomogeneous_X ℤ i).totalDegree_le.trans hg,
    (coeff_sum_le_lem_13 (Finsupp.single i 1) 1).trans (Nat.one_le_two_pow)⟩

private theorem mvpoly_sum_lem_18 {g n : ℕ} (hn : n ≤ g) (hg : 1 ≤ g) :
    aux_sym_388 g (∑ i, X i : MvPolynomial (Fin n) ℤ) :=
  ⟨(IsHomogeneous.sum _ _ 1 fun i _ => isHomogeneous_X ℤ i).totalDegree_le.trans hg,
    (coeff_sum_le_of_mvpoly_lem_26 _ _).trans <| (Finset.sum_le_sum fun i _ =>
      coeff_sum_le_lem_13 (Finsupp.single i 1) 1).trans <| by
        simpa using (hn.trans_lt (Nat.lt_two_pow_self)).le⟩

private def aux_decl_462 {m : ℕ} (D : ℕ) (H : MvPolynomial (Fin m) ℤ) :
    MvPolynomial (Fin (m + 1)) ℤ :=
  ∑ s ∈ H.support, monomial (Finsupp.cons (D - s.degree) s) (H.coeff s)

private theorem finsupp_eq_lem_14 {m : ℕ} (y : ℕ) (s : Fin m →₀ ℕ) :
    (Finsupp.cons y s).degree = y + s.degree := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ]

private theorem of_mvpoly_lem_400 {m : ℕ} (H : MvPolynomial (Fin m) ℤ) :
    (aux_decl_462 H.totalDegree H).IsHomogeneous H.totalDegree :=
  IsHomogeneous.sum _ _ _ fun s hs => isHomogeneous_monomial _ <| by
    rw [finsupp_eq_lem_14]
    exact Nat.sub_add_cancel (le_totalDegree hs)

private theorem coeff_sum_le_of_mvpoly_lem_12 {m : ℕ} (D : ℕ) (H : MvPolynomial (Fin m) ℤ) :
    ∑ a ∈ (aux_decl_462 D H).support, ((aux_decl_462 D H).coeff a).natAbs ≤
      ∑ a ∈ H.support, (H.coeff a).natAbs :=
  (coeff_sum_le_of_mvpoly_lem_26 _ _).trans
    (Finset.sum_le_sum fun _ _ => coeff_sum_le_lem_13 _ _)

private theorem mvpoly_aeval_lem_54 {m : ℕ} (H : MvPolynomial (Fin m) ℤ) (y : Fin (m + 1) → ℚ)
    (hy : y 0 ≠ 0) : aeval y (aux_decl_462 H.totalDegree H) =
      y 0 ^ H.totalDegree * aeval (fun i => y i.succ / y 0) H := by
  have hH : aeval (fun i => y i.succ / y 0) H =
      ∑ s ∈ H.support, aeval (fun i => y i.succ / y 0) (monomial s (H.coeff s)) := by
    conv_lhs => rw [H.as_sum]
    rw [map_sum]
  rw [hH]
  simp only [aux_decl_462, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_succ,
    Finsupp.cons_zero, Finsupp.cons_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← pow_sub_mul_pow (y 0) (show s.degree ≤ H.totalDegree from le_totalDegree hs)]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  field_simp

private theorem mvpoly_ne_zero_lem_38 {m : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : H ≠ 0) :
    aux_decl_462 H.totalDegree H ≠ 0 := by
  intro h0
  refine hH (MvPolynomial.funext fun z => ?_)
  have h := mvpoly_aeval_lem_54 H (Fin.cons 1 fun i => (z i : ℚ)) one_ne_zero
  simp only [h0, map_zero, Fin.cons_zero, Fin.cons_succ, one_pow, div_one, one_mul,
    AuxNs1561.aeval_eval_eq_of_mvpoly_lem_60] at h
  rw [map_zero]
  exact_mod_cast h.symm

private theorem finset_eq_of_sum_lem {n : ℕ} (a : Fin (n + 1) → ℤ) (hsum : ∑ i, a i = 0)
    (hgcd : Finset.univ.gcd a = 1) : Finset.univ.gcd (Fin.init a) = 1 := by
  have hd : ∀ i, Finset.univ.gcd (Fin.init a) ∣ Fin.init a i :=
    fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hlast : Finset.univ.gcd (Fin.init a) ∣ a (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact (Finset.dvd_sum fun i _ => hd i).neg_right
  have h1 : Finset.univ.gcd (Fin.init a) ∣ 1 := hgcd ▸ Finset.dvd_gcd fun i _ => by
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hd j
  exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) h1

private theorem sum_eq_lem_58 {m : ℕ} (b : Fin (m + 1) → ℤ) (c : ℤ) (hb : b 0 ≠ 0)
    (hsum : ∑ i, b i + c = 0) : 1 + ∑ j : Fin m, (b j.succ : ℚ) / b 0 = -(c : ℚ) / b 0 := by
  have hb' : (b 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have h : ((∑ i, b i + c : ℤ) : ℚ) = 0 := by rw [hsum, Int.cast_zero]
  rw [Fin.sum_univ_succ] at h
  push_cast at h
  rw [← Finset.sum_div]
  field_simp
  linear_combination h

private theorem place_log_le_lem {m : ℕ} (b : Fin (m + 1) → ℤ) (c : ℤ) (hb : ∀ i, b i ≠ 0)
    (hc : c ≠ 0) (hsum : ∑ i, b i + c = 0) :
    ∑ᶠ (w : FinitePlace ℚ) (_ : w (1 + ∑ j : Fin m, (b j.succ : ℚ) / b 0) ≠ 1 ∨
      ∃ j : Fin m, w ((b j.succ : ℚ) / b 0) ≠ 1), AuxNs6103.aux_sym_4393 w ≤
        Real.log (aux_sym_9553 ((∏ i, b i) * c).natAbs) := by
  obtain ⟨e, he⟩ := aux_sym_6479.AuxNs370.aux_lem_25216
  set S : Set (FinitePlace ℚ) := {w | w (1 + ∑ j : Fin m, (b j.succ : ℚ) / b 0) ≠ 1 ∨
    ∃ j : Fin m, w ((b j.succ : ℚ) / b 0) ≠ 1}
  have aux_sym_8200 : (∏ i, b i) * c ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hb i) hc
  have hmem : ∀ w ∈ S, (e w : ℕ) ∈ ((∏ i, b i) * c).natAbs.primeFactors := by
    intro w hw
    refine Nat.mem_primeFactors.2 ⟨(e w).2, ?_, Int.natAbs_ne_zero.2 aux_sym_8200⟩
    by_contra hnd
    have := Fact.mk (e w).2
    have aux_sym_3753 : ∀ n : ℤ, n ∣ (∏ i, b i) * c → w (n : ℚ) = 1 := by
      intro n hn
      have h1 : padicNorm (e w) (n : ℚ) = 1 := (padicNorm.int_eq_one_iff n).2 fun hp =>
        hnd (Int.natCast_dvd.1 (hp.trans hn))
      rw [(he w).2, aux_sym_6479.aux_sym_5179, Option.elim, h1, Rat.cast_one]
    have hb1 : ∀ i, w (b i : ℚ) = 1 := fun i =>
      aux_sym_3753 _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem b (Finset.mem_univ i)) c)
    have hc1 : w (c : ℚ) = 1 := aux_sym_3753 _ (Dvd.intro_left _ rfl)
    rcases hw with hw | ⟨j, hj⟩
    · rw [sum_eq_lem_58 b c (hb 0) hsum, map_div₀, map_neg_eq_map, hc1, hb1, div_one] at hw
      exact hw rfl
    · rw [map_div₀, hb1, hb1, div_one] at hj
      exact hj rfl
  have hsub : (fun w => (e w : ℕ)) '' S ⊆ (((∏ i, b i) * c).natAbs.primeFactors : Set ℕ) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hmem w hw
  have hinj : Set.InjOn (fun w => (e w : ℕ)) S := fun w _ w' _ h => e.injective (Subtype.ext h)
  have hfin : ((fun w => (e w : ℕ)) '' S).Finite := (Finset.finite_toSet _).subset hsub
  change ∑ᶠ w ∈ S, AuxNs6103.aux_sym_4393 w ≤ _
  calc ∑ᶠ w ∈ S, AuxNs6103.aux_sym_4393 w = ∑ᶠ w ∈ S, Real.log ((e w : ℕ) : ℝ) :=
        finsum_mem_congr rfl fun w _ => by rw [AuxNs6103.aux_sym_4393, (he w).1]
    _ = ∑ᶠ p ∈ (fun w => (e w : ℕ)) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ ((∏ i, b i) * c).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          fun p _ _ => Real.log_natCast_nonneg p
    _ = Real.log (aux_sym_9553 ((∏ i, b i) * c).natAbs : ℝ) := by
        rw [aux_sym_9553, Nat.cast_prod, Real.log_prod]
        exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem aux_lem_18290 : auxDef_12539 := by
  intro G G' hG hT g n hn a hsum hgcd
  have hg : g + 2 ≤ G' g := (aux_le_lem_8671 hG.1 g).trans (aux_le_lem_5447 hG g)
  obtain _ | m := n
  · refine absurd hgcd ?_
    rw [Finset.gcd_eq_zero_iff.2 fun i _ => by
      obtain rfl := Fin.fin_one_eq_zero i
      simpa using hsum]
    exact zero_ne_one
  by_cases hz : ∃ j : Fin (m + 1), a j.castSucc = 0
  · obtain ⟨j, hj⟩ := hz
    exact Or.inl ⟨X j, 1, X_ne_zero j, isHomogeneous_X ℤ j, mvpoly_lem_226 (by omega) j,
      by simpa [Fin.init] using hj⟩
  simp only [not_exists] at hz
  have hsum' : ∑ i, Fin.init a i + a (Fin.last (m + 1)) = 0 := by
    rw [← hsum]
    exact (Fin.sum_univ_castSucc a).symm
  by_cases hl : a (Fin.last (m + 1)) = 0
  · refine Or.inl ⟨∑ j, X j, 1, fun h => ?_, IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_X ℤ j,
      mvpoly_sum_lem_18 (by omega) (by omega), ?_⟩
    · have h1 := congrArg (eval fun _ => (1 : ℤ)) h
      simp at h1
      omega
    · simpa [hl] using hsum'
  have aux_sym_989 : ((Fin.init a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hz 0)
  rcases hT g m (by omega) ℚ (fun j => (Fin.init a j.succ : ℚ) / Fin.init a 0) with
    ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ | h
  · refine Or.inl ⟨aux_decl_462 H.totalDegree H, H.totalDegree, mvpoly_ne_zero_lem_38 h_step_8519,
      of_mvpoly_lem_400 H, ⟨(of_mvpoly_lem_400 H).totalDegree_le.trans
        (h_step_53716.1.trans (aux_le_lem_5447 hG g)), (coeff_sum_le_of_mvpoly_lem_12 _ _).trans
        (h_step_53716.2.trans (Nat.pow_le_pow_right two_pos (aux_le_lem_5447 hG g)))⟩, ?_⟩
    have h := mvpoly_aeval_lem_54 H (fun i => (Fin.init a i : ℚ)) aux_sym_989
    rw [h_step_39941, mul_zero, AuxNs1561.aeval_eval_eq_of_mvpoly_lem_60] at h
    exact_mod_cast h
  right
  intro i
  set M : ℤ := ⨆ j, |Fin.init a j| with hM
  have h_step_43635 : ∀ j, |Fin.init a j| ≤ M := fun j =>
    le_ciSup (f := fun j => |Fin.init a j|) (Finite.bddAbove_range _) j
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Int.one_le_abs (hz 0)).trans (h_step_43635 0)
  have hcons : (Fin.cons 1 fun j => (Fin.init a j.succ : ℚ) / Fin.init a 0 : Fin (m + 1) → ℚ) =
      (Fin.init a 0 : ℚ)⁻¹ • (((↑) : ℤ → ℚ) ∘ Fin.init a) := by
    funext j
    induction j using Fin.cases with
    | zero => simp [aux_sym_989]
    | succ j => simp [div_eq_inv_mul]
  rw [hcons, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero aux_sym_989),
    ← logHeight_eq_log_mulHeight,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one (finset_eq_of_sum_lem a hsum hgcd), ← hM, auxDef_4561,
    Module.finrank_self, discr_rat] at h
  have hS := place_log_le_lem (Fin.init a) (a (Fin.last _)) hz hl hsum'
  rw [show (∏ j, Fin.init a j) * a (Fin.last _) = ∏ j, a j from
    (Fin.prod_univ_castSucc a).symm] at hS
  have hR : 0 < (aux_sym_9553 (∏ j, a j).natAbs : ℝ) := by exact_mod_cast AuxNs1561.aux_le_lem_6782 _
  have h_step_35219 : (M : ℝ) ≤
      Real.exp (G (g + 1)) * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ) := by
    rw [Real.rpow_def_of_pos hR, ← Real.exp_add]
    calc (M : ℝ) = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 <| by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 1 + 1 / (g + 1))
        simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at h
        linarith
  have hai : |(a i : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) * M := by
    have : |a i| ≤ (m + 1 : ℕ) * M := by
      induction i using Fin.lastCases with
      | last =>
        rw [eq_neg_of_add_eq_zero_right hsum', abs_neg]
        calc |∑ j, Fin.init a j| ≤ ∑ j, |Fin.init a j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (m + 1), M := Finset.sum_le_sum fun j _ => h_step_43635 j
          _ = (m + 1 : ℕ) * M := by simp
      | cast j =>
        exact (h_step_43635 j).trans
          (le_mul_of_one_le_left ((abs_nonneg _).trans (h_step_43635 j)) (by push_cast; omega))
    exact_mod_cast this
  calc |(a i : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) * M := hai
    _ ≤ ((m + 1 : ℕ) : ℝ) *
        (Real.exp (G (g + 1)) * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)) := by gcongr
    _ = ((m + 1 : ℕ) : ℝ) * Real.exp (G (g + 1)) *
        (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ) := by ring
    _ ≤ G' g * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ) := by
        gcongr
        exact aux_le_lem_7735 hG (by omega)

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
