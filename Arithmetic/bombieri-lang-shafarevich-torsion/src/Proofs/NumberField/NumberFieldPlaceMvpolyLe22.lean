module
public import Proofs.NumberField.NumberFieldPlaceFinrankLe8

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma aux_le_lem_1580 (aux_sym_8186 : numberFieldPlaceDef_4) (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := ((aux_sym_8186 F).2 x y).1

private lemma aux_le_lem_6634 (aux_sym_8186 : numberFieldPlaceDef_4) (x y : 𝓞 F) : aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 :=
  ((aux_sym_8186 F).2 x y).2.1

private lemma norm_log_eq_lem_8 (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_17 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma place_exp_iff_lem (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    aux_sym_2211 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma aux_sym_3995 (aux_sym_8186 : numberFieldPlaceDef_4) (n : ℤ) : aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma aux_eq_zero_lem_513 (aux_sym_8186 : numberFieldPlaceDef_4) : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 aux_sym_8186 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [aux_sym_17]

private lemma aux_le_lem_7478 (aux_sym_8186 : numberFieldPlaceDef_4) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    aux_sym_2211 (k : 𝓞 F) ≤ (⌈aux_sym_17 k⌉₊ : ℝ) * L := by
  rw [aux_sym_3995 aux_sym_8186]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma aux_le_lem_1423 (aux_sym_8186 : numberFieldPlaceDef_4) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : aux_sym_2211 A ≤ N₁ * L)
    (h₂ : aux_sym_2211 B ≤ N₂ * L) (hL : 1 ≤ L) : aux_sym_2211 (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (aux_le_lem_6634 aux_sym_8186 A B).trans ?_
  have h_step_34411 : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_17469 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (aux_sym_2211 A) (aux_sym_2211 B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma aux_le_lem_925 (aux_sym_8186 : numberFieldPlaceDef_4) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : aux_sym_2211 A ≤ N * L) (h₂ : aux_sym_2211 B ≤ L) :
    aux_sym_2211 (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (aux_le_lem_1580 aux_sym_8186 A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma mvpoly_eq_lem_127 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold aux_sym_5167.V.aux_sym_309.specialize
  simp

private lemma eq_of_mvpoly_lem_234 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold aux_sym_5167.V.aux_sym_309.specialize
  simp

private lemma mvpoly_eq_lem_3 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold aux_sym_5167.V.aux_sym_309.specialize
  simp

private lemma mvpoly_eq_lem_48 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold aux_sym_5167.V.aux_sym_309.specialize
  simp

private lemma mvpoly_le_lem_89 (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma aux_eq_lem_7426 (c : γ → R) (x : α → R) (k : ℤ) :
    aux_sym_636 c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [aux_sym_5167.V.aux_sym_636]

private lemma mvpoly_eq_lem_79 (c : γ → R) (x : α → R) (g : γ) :
    aux_sym_636 c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [aux_sym_5167.V.aux_sym_636]

private lemma mvpoly_eq_lem_230 (c : γ → R) (x : α → R) (l : α) :
    aux_sym_636 c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [aux_sym_5167.V.aux_sym_636]

end Substitution

theorem aux_lem_29382 (aux_sym_8186 : numberFieldPlaceDef_4) : numberFieldMvpolyCoeffDef_6 := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈aux_sym_17 k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [mvpoly_eq_lem_127, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [mvpoly_eq_lem_127, MvPolynomial.coeff_C]
        split_ifs
        · exact aux_le_lem_7478 aux_sym_8186 k hL
        · rw [aux_eq_zero_lem_513 aux_sym_8186]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [aux_eq_lem_7426]
        exact aux_le_lem_7478 aux_sym_8186 k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [eq_of_mvpoly_lem_234]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [eq_of_mvpoly_lem_234, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact aux_le_lem_1423 aux_sym_8186 ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact aux_le_lem_1423 aux_sym_8186 ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvpoly_eq_lem_3]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvpoly_eq_lem_3, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact aux_le_lem_925 aux_sym_8186 ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, mvpoly_eq_lem_79]
          exact aux_le_lem_925 aux_sym_8186 ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvpoly_eq_lem_48]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (mvpoly_le_lem_89 l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvpoly_eq_lem_48, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [aux_eq_zero_lem_513 aux_sym_8186]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, mvpoly_eq_lem_230]
          exact aux_le_lem_925 aux_sym_8186 ((hs F c L hL hc).2 x hx) (hx l)

theorem aux_sym_4647 (aux_sym_8186 : numberFieldPlaceDef_4) (h_step_12674 : numberFieldPlaceIdealDef_8) : AuxNs770 := by
  intro F _ _ I hI t ht
  classical
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have h_step_54600 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have aux_sym_6804 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have h_step_7190 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero aux_sym_6804
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have h_step_45764 : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 aux_sym_6653.le)
  have h_step_1948 : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have h_step_24650 : (0 : ℝ) < X := by linarith
  have h_step_53387 : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have h_step_21155 : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) h_step_1948
    rwa [Real.log_exp] at this
  have h_step_37531 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log h_step_24650 h_step_53387
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have aux_sym_8200 : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have aux_sym_7858 : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => aux_sym_7858 w), Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457, h_step_45764, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log h_step_7190]
  obtain ⟨u, h_step_31596, hu0, aux_sym_1520⟩ :=
    h_step_12674 F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) aux_sym_8200.ge
  have h_step_27856 : (u : F) ≠ 0 := by exact_mod_cast hu0
  have h_step_4220 : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr h_step_27856
  have aux_sym_10764 : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ aux_sym_7133 F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (h_step_4220 w) (aux_sym_1520 w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← norm_log_eq_lem_8 aux_sym_8186 u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 h_step_31596)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have aux_sym_8036 : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_8036) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold aux_sym_17
    exact Real.log_le_log h_step_7190 (hle.trans (le_max_right _ _))
  have h_step_46345 : X ≠ 0 := by exact_mod_cast h_step_24650.ne'
  have h_step_54353 : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact h_step_46345 (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have h_step_33534 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul h_step_24650.ne' (h_step_4220 w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have h_step_37854 : 0 ≤ aux_sym_7133 F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have h_step_39651 : ∀ w, e w ≤ aux_sym_7133 F + Real.log 2 := by
    intro w
    rw [he, h_step_33534]
    linarith [aux_sym_10764 w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, h_step_33534]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      h_step_5457]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left h_step_21155 aux_sym_6653.le
      rwa [h_step_45764] at this
    rw [hD] at h1
    linarith
  have aux_sym_8976 : ∀ w, -((finrank ℚ F : ℝ) * (aux_sym_7133 F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (aux_sym_7133 F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_39651 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) h_step_37854)
    rw [← Finset.sum_mul, h_step_5457] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (aux_sym_7133 F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases h_step_48818 : 0 ≤ e w
    · linarith [mul_nonneg aux_sym_6653.le h_step_37854]
    · have h_step_2411 := not_le.mp h_step_48818
      nlinarith
  have h_step_11388 : Real.log 2 ≤ aux_sym_7133 F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ h_step_31596, mul_ne_zero h_step_54353 hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := aux_sym_8976 w
    nlinarith
  · have := h_step_39651 w
    nlinarith

theorem aux_decl_486 (aux_sym_8186 : numberFieldPlaceDef_4) : auxDef_6669 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy aux_sym_5417 hw using fun i => place_finrank_le_lem_2 (x i)
  choose y₀ hy₀ using hy
  have h_step_43670 : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => h_step_43670 j) (Finset.mem_univ i)
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_step_7190 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have h_step_33088 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => aux_sym_5417 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, h_step_7190, h_step_33088,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two aux_sym_6653) (Finset.sum_nonneg fun j _ => h_step_43670 j)
  rw [place_exp_iff_lem aux_sym_8186 _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have h_step_23965 : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast h_step_7190
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr h_step_33088
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) aux_sym_6653)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul h_step_23965 hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem aux_lem_5849 : auxDef_2361 := fun aux_sym_8186 => ⟨aux_sym_4647 aux_sym_8186, aux_lem_29382 aux_sym_8186, aux_decl_486 aux_sym_8186⟩

end aux_sym_5167.V.aux_sym_309
