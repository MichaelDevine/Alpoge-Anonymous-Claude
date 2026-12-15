import Proofs.WittSubspace.WittSubspaceNs60InfPlaceFinrank

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open NumberField Module _root_.AbcStatement

section Substitution

variable {γ α R : Type} [CommRing R]

private lemma mvpoly_poly_eq_lem_1478 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  simp [specialize]

private lemma witt_subspace_eq_of_mvpoly_poly_lem_374 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  simp [specialize]

private lemma mvpoly_poly_eq_lem_46 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  simp [specialize]

private lemma mvpoly_poly_eq_lem_572 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  simp [specialize]

private lemma tot_deg_le_lem_42 (l : α) :
    (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans (by simp)

end Substitution

section h_step_hyp_30276

variable {F : Type} [Field F] [NumberField F]

private lemma witt_subspace_le_lem_958 (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (k : 𝓞 F) ≤ (⌈Arithmetic2.artinGaloisDef k⌉₊ : ℝ) * L := by
  rw [WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma witt_subspace_le_lem_174 {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 A ≤ N₁ * L)
    (h₂ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 B ≤ N₂ * L) (hL : 1 ≤ L) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  have h₁' : 0 ≤ (N₁ : ℝ) * L := by positivity
  have h₂' : 0 ≤ (N₂ : ℝ) * L := by positivity
  refine (WittSubspaceComplexNs.witt_subspace_le_lem_850 A B).trans ?_
  push_cast
  linarith [max_le_add_of_nonneg h₁' h₂', max_le_max h₁ h₂]

private lemma witt_subspace_le_lem_92 {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 A ≤ N * L)
    (h₂ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 B ≤ L) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (WittSubspaceComplexNs.polynomial_rings_le_lem_316 A B).trans ?_
  push_cast
  linarith

end h_step_hyp_30276

theorem witt_subspace_eq_lem_1452 : InfPlaceIdealNormIdealStruct20 := by
  intro F _ _ I hI t ht
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hN1 : 1 ≤ Ideal.absNorm I :=
    Nat.one_le_iff_ne_zero.mpr fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have h_le_hyp_1950 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hN1
  set D := ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) with hD
  set s := D / d with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hds : d * s = D := by rw [hs]; field_simp
  have mvpoly_poly_tot_deg_le_lem_206 : (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (t w - s) ^ w.mult := by
    have e : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - s) = Real.log (Ideal.absNorm I) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248, hds, hD]
      ring
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, e, Real.exp_log h_le_hyp_1950, le_refl]
  obtain ⟨u, h_mem_hyp_2442, hu0, combinatoricsGraphDef_132⟩ := inf_place_exp_le_of_ideal_norm_lem I hI _ (fun w => Real.exp_pos _) mvpoly_poly_tot_deg_le_lem_206
  have h_lt_hyp_156 : ∀ w : InfinitePlace F, 0 < w (u : F) :=
    fun w => InfinitePlace.pos_iff.mpr (by exact_mod_cast hu0)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + (t w - s) :=
      fun w => by
    simpa [Real.log_mul, Real.log_exp] using Real.log_le_log (h_lt_hyp_156 w) (combinatoricsGraphDef_132 w)
  have hnorm :
      Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * Real.log (w (u : F)) := by
    rw [← inf_place_log_prop_of_sum_lem_2 u hu0, ← log_abs_eq_lem_2 hN1]
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 h_mem_hyp_2442)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hu0)) hdvd
    refine log_abs_le_lem_16 ?_
    rw [Int.cast_natCast, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hle
  set X : ℕ := ⌈Real.exp s⌉₊ with hX
  have hy1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have h_le_hyp_540 : Real.exp s ≤ X := Nat.le_ceil _
  have h_norm_lt_hyp_42 : (0 : ℝ) < X := by linarith
  have h_finrank_log_le_hyp_4 : s ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h_le_hyp_540
  have h_finrank_log_le_hyp_8 : Real.log X ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos s).le
    have := Real.log_le_log h_norm_lt_hyp_42 (show (X : ℝ) ≤ 2 * Real.exp s by linarith)
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have h_log_le_hyp_642 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := fun w => by
    rw [show (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * u by push_cast; ring, map_mul,
      InfinitePlace.map_natCast, Real.log_mul h_norm_lt_hyp_42.ne' (h_lt_hyp_156 w).ne']
  set e : InfinitePlace F → ℝ := fun w => Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w with he
  set A := Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + Real.log 2
  have hA : A ≤ 2 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by linarith [Real.log_two_lt_d9, discr_abs_le_lem_18 (F := F)]
  have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith [Real.log_nonneg one_le_two, discr_abs_le_lem_18 (F := F)]
  have h_step_hyp_44916 : ∀ w, e w ≤ A := fun w => by
    simp only [he, h_log_le_hyp_642]
    linarith [mvpoly_poly_ideal_exists_lem_42 w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    simp only [he, h_log_le_hyp_642, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, h_step_hyp_6248]
    nlinarith [mul_le_mul_of_nonneg_left h_finrank_log_le_hyp_4 (by linarith : (0 : ℝ) ≤ d)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ w, -(d * A) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v)
      (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤ ∑ v : InfinitePlace F, v.mult * A :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_hyp_44916 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1368)
    rw [← Finset.sum_mul, h_step_hyp_6248] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    rcases le_or_gt 0 (e w) with h_step_hyp_55148 | h_step_hyp_55148
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) h_ne_zero_hyp_1368]
    · nlinarith
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ h_mem_hyp_2442, mul_ne_zero ?_ hu0, fun w => ?_⟩
  · exact_mod_cast h_norm_lt_hyp_42.ne'
  rw [abs_le]
  constructor <;> nlinarith [polynomial_rings_le_of_mvpoly_poly_lem_152 w, h_step_hyp_44916 w]

theorem witt_subspace_le_of_mvpoly_poly_lem_66 (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) :
    ∃ N : ℕ, (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
        (∀ g, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c g) ≤ L) →
        (∀ a, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((specialize c f).coeff a) ≤ N * L) ∧
          ∀ x : α → 𝓞 F, (∀ l, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x l) ≤ L) →
            Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_56 c x f) ≤ N * L := by
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈Arithmetic2.artinGaloisDef k⌉₊, fun R _ c => ?_, fun F _ _ c L hL _ => ⟨fun a => ?_, ?_⟩⟩
    · rw [mvpoly_poly_eq_lem_1478, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [mvpoly_poly_eq_lem_1478, MvPolynomial.coeff_C]
      split_ifs
      · exact witt_subspace_le_lem_958 k hL
      · rw [log_height_eq_zero_lem_14]
        positivity
    · simpa [mvpolyPolyDef_56] using fun _ _ => witt_subspace_le_lem_958 (F := F) k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rw [witt_subspace_eq_of_mvpoly_poly_lem_374]
      have := hd₁ R c
      have := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · rw [witt_subspace_eq_of_mvpoly_poly_lem_374, AddMonoidAlgebra.coeff_add]
      exact witt_subspace_le_lem_174 ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
    · rw [map_add]
      exact witt_subspace_le_lem_174 ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    refine ⟨N + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rcases i with g | l
      · rw [mvpoly_poly_eq_lem_46]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        exact Nat.le_succ_of_le (hd R c)
      · rw [mvpoly_poly_eq_lem_572]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (hd R c) (tot_deg_le_lem_42 l))
    · rcases i with g | l
      · rw [mvpoly_poly_eq_lem_46, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
        exact witt_subspace_le_lem_92 ((hs F c L hL hc).1 a) (hc g)
      · rw [mvpoly_poly_eq_lem_572, MvPolynomial.coeff_mul_X']
        split_ifs
        · refine ((hs F c L hL hc).1 _).trans ?_
          push_cast
          linarith
        · rw [log_height_eq_zero_lem_14]
          positivity
    · rw [map_mul]
      rcases i with g | l
      · simpa [mvpolyPolyDef_56] using witt_subspace_le_lem_92 ((hs F c L hL hc).2 x hx) (hc g)
      · simpa [mvpolyPolyDef_56] using witt_subspace_le_lem_92 ((hs F c L hL hc).2 x hx) (hx l)

theorem witt_subspace_eq_lem_2114 : FinrankLogSumStruct2 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy diff_on_diff_exists_lem_8 hw using fun i => inf_place_finrank_log_le_lem_2 (x i)
  choose y₀ hy₀ using hy
  set H := ∑ i, ht (x i)
  have h_eq_hyp_7622 : ∀ i, 0 ≤ ht (x i) :=
    fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ H :=
    fun i => Finset.single_le_sum (fun j _ => h_eq_hyp_7622 j) (Finset.mem_univ i)
  have h_le_hyp_1950 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have h_log_le_hyp_632 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * H := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => diff_on_diff_exists_lem_8 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := fun i => by
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, h_le_hyp_1950, h_log_le_hyp_632,
    fun i => ⟨hyx i, ?_⟩⟩
  have h_le_hyp_11054 : 0 ≤ 2 * finrank ℚ F * H := by
    have : 0 ≤ H := Finset.sum_nonneg fun j _ => h_eq_hyp_7622 j
    positivity
  rw [inf_place_exp_le_lem_8 _ h_le_hyp_11054]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have h_finrank_exp_le_hyp : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * H) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast h_le_hyp_1950)).1 h_log_le_hyp_632
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * H) := by
    have h := (hw i w).trans (mul_le_mul_of_nonneg_left (hH i) (Nat.cast_nonneg _))
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * H) * Real.exp (finrank ℚ F * H) :=
        mul_le_mul h_finrank_exp_le_hyp hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * finrank ℚ F * H) := by rw [← Real.exp_add]; ring_nf

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
