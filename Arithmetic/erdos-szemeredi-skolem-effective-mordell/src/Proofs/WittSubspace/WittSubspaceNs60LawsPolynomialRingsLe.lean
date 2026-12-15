module
public import Proofs.WittSubspace.WittSubspaceNs60PrimeSpectrumFin

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma polynomial_rings_le_lem_316 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).1

private lemma witt_subspace_le_lem_850 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x y : 𝓞 F) : logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).2.1

private lemma log_abs_eq_lem_14 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) (hx : x ≠ 0) :
    artinGaloisDef (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma inf_place_exp_le_lem_8 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    logHeightFinrankDef_2 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma combinatorics_graph_eq_lem_2140 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (n : ℤ) : logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma log_height_eq_zero_lem_14 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h := combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [artinGaloisDef]

private lemma witt_subspace_le_lem_958 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    logHeightFinrankDef_2 (k : 𝓞 F) ≤ (⌈artinGaloisDef k⌉₊ : ℝ) * L := by
  rw [combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma witt_subspace_le_lem_174 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : logHeightFinrankDef_2 A ≤ N₁ * L)
    (h₂ : logHeightFinrankDef_2 B ≤ N₂ * L) (hL : 1 ≤ L) : logHeightFinrankDef_2 (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (witt_subspace_le_lem_850 witt_subspace_eq_of_mvpoly_poly_lem_350 A B).trans ?_
  have h_le_hyp_9660 : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_hyp_4838 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (logHeightFinrankDef_2 A) (logHeightFinrankDef_2 B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma witt_subspace_le_lem_92 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : logHeightFinrankDef_2 A ≤ N * L) (h₂ : logHeightFinrankDef_2 B ≤ L) :
    logHeightFinrankDef_2 (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma mvpoly_poly_eq_lem_1478 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold Arithmetic2.V.WittSubspaceNs60.specialize
  simp

private lemma witt_subspace_eq_of_mvpoly_poly_lem_374 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold Arithmetic2.V.WittSubspaceNs60.specialize
  simp

private lemma mvpoly_poly_eq_lem_46 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold Arithmetic2.V.WittSubspaceNs60.specialize
  simp

private lemma mvpoly_poly_eq_lem_572 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold Arithmetic2.V.WittSubspaceNs60.specialize
  simp

private lemma tot_deg_le_lem_42 (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma poly_eq_of_mvpoly_lem_74 (c : γ → R) (x : α → R) (k : ℤ) :
    abelianHeightsDef_36 c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [Arithmetic2.V.abelianHeightsDef_36]

private lemma mvpoly_poly_eq_lem_974 (c : γ → R) (x : α → R) (g : γ) :
    abelianHeightsDef_36 c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [Arithmetic2.V.abelianHeightsDef_36]

private lemma mvpoly_poly_eq_lem_2582 (c : γ → R) (x : α → R) (l : α) :
    abelianHeightsDef_36 c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [Arithmetic2.V.abelianHeightsDef_36]

end Substitution

theorem mvpoly_poly_coeff_eq_lem_206 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : MvpolyPolyCoeffStruct58 := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈artinGaloisDef k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [mvpoly_poly_eq_lem_1478, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [mvpoly_poly_eq_lem_1478, MvPolynomial.coeff_C]
        split_ifs
        · exact witt_subspace_le_lem_958 witt_subspace_eq_of_mvpoly_poly_lem_350 k hL
        · rw [log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [poly_eq_of_mvpoly_lem_74]
        exact witt_subspace_le_lem_958 witt_subspace_eq_of_mvpoly_poly_lem_350 k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [witt_subspace_eq_of_mvpoly_poly_lem_374]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [witt_subspace_eq_of_mvpoly_poly_lem_374, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact witt_subspace_le_lem_174 witt_subspace_eq_of_mvpoly_poly_lem_350 ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact witt_subspace_le_lem_174 witt_subspace_eq_of_mvpoly_poly_lem_350 ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvpoly_poly_eq_lem_46]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvpoly_poly_eq_lem_46, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact witt_subspace_le_lem_92 witt_subspace_eq_of_mvpoly_poly_lem_350 ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, mvpoly_poly_eq_lem_974]
          exact witt_subspace_le_lem_92 witt_subspace_eq_of_mvpoly_poly_lem_350 ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvpoly_poly_eq_lem_572]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (tot_deg_le_lem_42 l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvpoly_poly_eq_lem_572, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, mvpoly_poly_eq_lem_2582]
          exact witt_subspace_le_lem_92 witt_subspace_eq_of_mvpoly_poly_lem_350 ((hs F c L hL hc).2 x hx) (hx l)

theorem finrank_lt_lem_48 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (h_step_hyp_14374 : InfPlaceIdealNormIdealStruct16) : WittSubspaceNs124 := by
  intro F _ _ I hI t ht
  classical
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have val_fld_4070 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have h_le_hyp_1950 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero val_fld_4070
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have h_le_hyp_12744 : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 core_arithmetic_exists_lem_828.le)
  have h_le_hyp_540 : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have h_norm_lt_hyp_42 : (0 : ℝ) < X := by linarith
  have h_log_le_hyp_1170 : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have h_finrank_log_le_hyp_4 : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) h_le_hyp_540
    rwa [Real.log_exp] at this
  have h_finrank_log_le_hyp_8 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log h_norm_lt_hyp_42 h_log_le_hyp_1170
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have matrix_linear_eq_lem_9940 : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => matrix_linear_eq_lem_9940 w), Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248, h_le_hyp_12744, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log h_le_hyp_1950]
  obtain ⟨u, h_mem_hyp_2442, hu0, combinatoricsGraphDef_132⟩ :=
    h_step_hyp_14374 F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) mvpoly_poly_tot_deg_le_lem_206.ge
  have h_step_hyp_31588 : (u : F) ≠ 0 := by exact_mod_cast hu0
  have h_lt_hyp_156 : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr h_step_hyp_31588
  have mvpoly_poly_ideal_exists_lem_42 : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ discrLogAbsDef_6 F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (h_lt_hyp_156 w) (combinatoricsGraphDef_132 w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← log_abs_eq_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350 u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 h_mem_hyp_2442)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have coeff_ne_zero_of_val_lem : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold artinGaloisDef
    exact Real.log_le_log h_le_hyp_1950 (hle.trans (le_max_right _ _))
  have h_mem_hyp_3608 : X ≠ 0 := by exact_mod_cast h_norm_lt_hyp_42.ne'
  have h_step_hyp_61424 : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact h_mem_hyp_3608 (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have h_log_le_hyp_642 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul h_norm_lt_hyp_42.ne' (h_lt_hyp_156 w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have h_ne_zero_hyp_1368 : 0 ≤ discrLogAbsDef_6 F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have h_step_hyp_44916 : ∀ w, e w ≤ discrLogAbsDef_6 F + Real.log 2 := by
    intro w
    rw [he, h_log_le_hyp_642]
    linarith [mvpoly_poly_ideal_exists_lem_42 w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, h_log_le_hyp_642]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      h_step_hyp_6248]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left h_finrank_log_le_hyp_4 core_arithmetic_exists_lem_828.le
      rwa [h_le_hyp_12744] at this
    rw [hD] at h1
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ w, -((finrank ℚ F : ℝ) * (discrLogAbsDef_6 F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (discrLogAbsDef_6 F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_hyp_44916 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1368)
    rw [← Finset.sum_mul, h_step_hyp_6248] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (discrLogAbsDef_6 F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases h_step_hyp_55148 : 0 ≤ e w
    · linarith [mul_nonneg core_arithmetic_exists_lem_828.le h_ne_zero_hyp_1368]
    · have h_eq_hyp_372 := not_le.mp h_step_hyp_55148
      nlinarith
  have h_log_eq_hyp_6 : Real.log 2 ≤ discrLogAbsDef_6 F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ h_mem_hyp_2442, mul_ne_zero h_step_hyp_61424 hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := polynomial_rings_le_of_mvpoly_poly_lem_152 w
    nlinarith
  · have := h_step_hyp_44916 w
    nlinarith

theorem witt_subspace_eq_lem_226 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : FinrankLogSumStruct := by
  intro F ι _ _ _ x
  classical
  choose n hn hy diff_on_diff_exists_lem_8 hw using fun i => inf_place_finrank_log_le_lem_2 (x i)
  choose y₀ hy₀ using hy
  have h_eq_hyp_7622 : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => h_eq_hyp_7622 j) (Finset.mem_univ i)
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_le_hyp_1950 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have h_log_le_hyp_632 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => diff_on_diff_exists_lem_8 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, h_le_hyp_1950, h_log_le_hyp_632,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two core_arithmetic_exists_lem_828) (Finset.sum_nonneg fun j _ => h_eq_hyp_7622 j)
  rw [inf_place_exp_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have h_finrank_exp_le_hyp : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_1950
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr h_log_le_hyp_632
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) core_arithmetic_exists_lem_828)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul h_finrank_exp_le_hyp hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem witt_subspace_eq_lem_604 : IsWittSubspaceEqPred270 := fun witt_subspace_eq_of_mvpoly_poly_lem_350 => ⟨finrank_lt_lem_48 witt_subspace_eq_of_mvpoly_poly_lem_350, mvpoly_poly_coeff_eq_lem_206 witt_subspace_eq_of_mvpoly_poly_lem_350, witt_subspace_eq_lem_226 witt_subspace_eq_of_mvpoly_poly_lem_350⟩

end Arithmetic2.V.WittSubspaceNs60
