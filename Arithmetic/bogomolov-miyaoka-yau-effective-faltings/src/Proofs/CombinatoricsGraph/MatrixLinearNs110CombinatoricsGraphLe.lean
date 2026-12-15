import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

namespace CombinatoricsGraphNs546

lemma combinatorics_graph_le_lem_1610 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp)
    (fun a => map_neg_eq_map w a) hw

lemma abs_sum_le_lem_98 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℕ) : w (n : K) ≤ 1 := by
  simpa using combinatorics_graph_le_lem_1610 w hw (n : ℤ)

lemma witt_subspace_le_of_supp_lem {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : m ∣ n) : w (n : K) ≤ w (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (combinatorics_graph_le_lem_1610 w hw k)

lemma combinatorics_graph_eq_of_coprime_lem_6 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : IsCoprime m n) : w (m : K) = 1 ∨ w (n : K) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : (a : K) * m + (b : K) * n = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have key := hw ((a : K) * m) ((b : K) * n)
  rw [h1, map_one, map_mul, map_mul] at key
  have ha := combinatorics_graph_le_lem_1610 w hw a
  have hb := combinatorics_graph_le_lem_1610 w hw b
  have hm1 := combinatorics_graph_le_lem_1610 w hw m
  have hn1 := combinatorics_graph_le_lem_1610 w hw n
  have e1 : w (a : K) * w (m : K) ≤ w (m : K) :=
    mul_le_of_le_one_left (w.nonneg _) ha
  have e2 : w (b : K) * w (n : K) ≤ w (n : K) :=
    mul_le_of_le_one_left (w.nonneg _) hb
  by_contra hc
  push Not at hc
  have : max (w (a : K) * w (m : K)) (w (b : K) * w (n : K)) < 1 :=
    max_lt (lt_of_le_of_lt e1 (lt_of_le_of_ne hm1 hc.1))
      (lt_of_le_of_lt e2 (lt_of_le_of_ne hn1 hc.2))
  linarith

lemma prime_lt_of_fin_place_lem {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {n : ℤ} (hn : n ≠ 0) (h : w (n : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n ∧ w (p : K) < 1 := by
  by_contra hc
  push Not at hc
  have habs : w ((n.natAbs : ℕ) : K) = w (n : K) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice n with h' | h' <;> rw [h']
    push_cast
    exact map_neg_eq_map w (n : K)
  have mvpoly_poly_tot_deg_le_lem_206 : ((n.natAbs : ℕ) : K) =
      ∏ p ∈ n.natAbs.primeFactors, (p : K) ^ n.natAbs.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have matrix_linear_le_lem_796 : w ((n.natAbs : ℕ) : K) = 1 := by
    rw [mvpoly_poly_tot_deg_le_lem_206, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [map_pow, le_antisymm (abs_sum_le_lem_98 w hw p) (hc p hpp hdvd), one_pow]
  linarith

end CombinatoricsGraphNs546

namespace CombinatoricsGraphNs546

def poly_tot_deg_mem_of_mvpoly_lem (a b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors, p

lemma polynomial_rings_lt_lem_98 (a b : ℤ) : 0 < poly_tot_deg_mem_of_mvpoly_lem a b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos

lemma coprime_ne_lem_6 (a b : ℤ) : (poly_tot_deg_mem_of_mvpoly_lem a b : ℤ) ∣ b := by
  refine Int.natCast_dvd.mpr (dvd_trans ?_ (Nat.prod_primeFactors_dvd _))
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

lemma coprime_eq_lem_16 {a : ℤ} (ha : a ≠ 0) (b : ℤ) : IsCoprime (poly_tot_deg_mem_of_mvpoly_lem a b : ℤ) a := by
  have hcop : Nat.Coprime (poly_tot_deg_mem_of_mvpoly_lem a b) a.natAbs := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd =>
      hp'.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, Int.natAbs_ne_zero.mpr ha⟩)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hcop

lemma abs_eq_lem_838 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_mem_of_ideal_lem_10 (a * b) = sum_mem_of_ideal_lem_10 a * poly_tot_deg_mem_of_mvpoly_lem a b := by
  unfold sum_mem_of_ideal_lem_10 poly_tot_deg_mem_of_mvpoly_lem
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  push_cast
  rfl

lemma core_arithmetic_eq_lem_1154 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {a b : ℤ} (hb : b ≠ 0) {l : ℕ} (hl : l.Prime) (hlb : (l : ℤ) ∣ b) (hla : ¬ (l : ℤ) ∣ a)
    (hwl : w (l : K) < 1) : w (poly_tot_deg_mem_of_mvpoly_lem a b : K) = w (l : K) := by
  have hl' : l ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors := by
    rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨⟨hl, Int.natCast_dvd.mp hlb, Int.natAbs_ne_zero.mpr hb⟩,
      fun h => hla (Int.natCast_dvd.mpr h.2.1)⟩
  unfold poly_tot_deg_mem_of_mvpoly_lem
  rw [← Finset.mul_prod_erase _ _ hl', Nat.cast_mul, map_mul]
  set S := (b.natAbs.primeFactors \ a.natAbs.primeFactors).erase l
  have hc : IsCoprime (l : ℤ) ((∏ x ∈ S, x : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact (Nat.coprime_primes hl
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp'.2).1)).mpr (Ne.symm hp'.1)
  rcases combinatorics_graph_eq_of_coprime_lem_6 w hw hc with h | h
  · simp only [Int.cast_natCast] at h
    linarith
  · simp only [Int.cast_natCast] at h
    rw [h, mul_one]

end CombinatoricsGraphNs546

namespace CombinatoricsGraphNs546

lemma matrix_linear_le_lem_1518 {x y : ℝ} (hx1 : x ≤ 1) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma combinatorics_graph_le_lem_2150 {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ a ^ 2)
    (h2 : x ≤ b ^ 2) : x ≤ a * b := by
  have h3 : x ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 hx (sq_nonneg a)
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg ha hb) two_ne_zero).mp h3

lemma discr_le_lem_4 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : DiscrPrimeStruct4) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : IsProdEqPred16 f α) :
    w ((((f.discr : ℚ) / (poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)) : ℚ)) : K) ≤
      core_arithmetic_eq_lem_70 w α ^ (d * (d - 1)) := by
  obtain ⟨h1, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ core_arithmetic_eq_lem_70 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hP0 : (0 : ℝ) < w (poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast (polynomial_rings_lt_lem_98 _ _).ne')
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hP0 _)]
  by_cases h : w (poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : K) = 1
  · rw [h, one_pow, mul_one]
    exact h1
  · have hD1 : w (f.discr : K) = 1 := by
      rcases combinatorics_graph_eq_of_coprime_lem_6 w hw (coprime_eq_lem_16 hD f.leadingCoeff) with h' | h'
      · simp only [Int.cast_natCast] at h'
        exact absurd h' h
      · exact h'
    have hle : w (f.leadingCoeff : K) ≤ w (poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : K) := by
      have := witt_subspace_le_of_supp_lem w hw (coprime_ne_lem_6 f.discr f.leadingCoeff)
      simpa only [Int.cast_natCast] using this
    rw [hD1] at h2 ⊢
    have h_le_hyp_7178 : 1 ≤ w (f.leadingCoeff : K) * core_arithmetic_eq_lem_70 w α :=
      (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (w.nonneg _) hW) two_ne_zero).mp
        (by simpa using h2)
    have h_step_hyp_48220 : 1 ≤ core_arithmetic_eq_lem_70 w α * w (poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : K) := by
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ h_step_hyp_48220

lemma discr_le_lem_2 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : DiscrPrimeStruct4) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (α : Fin d → K) (hα : IsProdEqPred16 f α) :
    w ((((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2 : ℚ)) : K) ≤ core_arithmetic_eq_lem_70 w α ^ 2 := by
  obtain ⟨-, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have h_ne_zero_hyp_1368 : (0 : ℝ) < w (f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast leadingCoeff_ne_zero.mpr hf)
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos h_ne_zero_hyp_1368 _)]
  nlinarith

end CombinatoricsGraphNs546

namespace CombinatoricsGraphNs546

lemma discr_le_lem_10 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : DiscrPrimeStruct4) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : IsProdEqPred16 f α) :
    w ((((d : ℚ) * f.discr / ((f.leadingCoeff : ℚ) * (poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : ℚ)) : ℚ)) :
      K) ≤ core_arithmetic_eq_lem_70 w α ^ 1 := by
  obtain ⟨-, h2, h3⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ core_arithmetic_eq_lem_70 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have h_ne_zero_hyp_1368 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h_step_hyp_3576 : (0 : ℝ) < w (f.leadingCoeff : K) := w.pos (by exact_mod_cast h_ne_zero_hyp_1368)
  have h_mem_hyp_2902 : (0 : ℝ) < w (f.discr : K) := w.pos (by exact_mod_cast hD)
  have hP0 : (0 : ℝ) < w (poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : K) :=
    w.pos (by exact_mod_cast (polynomial_rings_lt_lem_98 _ _).ne')
  have core_arithmetic_eq_lem_3242 := abs_sum_le_lem_98 w hw d
  have hD1 := combinatorics_graph_le_lem_1610 w hw f.discr
  have hA1 := combinatorics_graph_le_lem_1610 w hw f.leadingCoeff
  have h_eq_hyp_7906 := w.nonneg (d : K)
  push_cast
  rw [map_div₀, map_mul, map_mul, pow_one, div_le_iff₀ (mul_pos h_step_hyp_3576 hP0)]
  by_cases hA : w (f.leadingCoeff : K) < 1
  · have hP : w (poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : K) = 1 := by
      rcases combinatorics_graph_eq_of_coprime_lem_6 w hw (coprime_eq_lem_16 h_ne_zero_hyp_1368 f.discr) with h | h
      · simpa only [Int.cast_natCast] using h
      · exact absurd h hA.ne
    rw [hP, mul_one]
    have := matrix_linear_le_lem_1518 hD1 (mul_nonneg h_step_hyp_3576.le hW) h2
    nlinarith
  · have hA' : w (f.leadingCoeff : K) = 1 := le_antisymm hA1 (not_lt.mp hA)
    rw [hA', one_mul] at h2 ⊢
    have h_abs_le_hyp_186 : w (f.discr : K) ≤ w (poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : K) := by
      have := witt_subspace_le_of_supp_lem w hw (coprime_ne_lem_6 f.leadingCoeff f.discr)
      simpa only [Int.cast_natCast] using this
    by_cases val_fld_3716 : 1 ≤ core_arithmetic_eq_lem_70 w α
    · nlinarith
    · push Not at val_fld_3716
      have h_le_hyp_4714 : core_arithmetic_eq_lem_70 w α ^ 2 ≤ core_arithmetic_eq_lem_70 w α := by nlinarith
      have h_step_hyp_54958 : w (f.discr : K) < 1 := by nlinarith
      obtain ⟨l, hl, h_le_hyp_15032, hwl⟩ := prime_lt_of_fin_place_lem w hw hD h_step_hyp_54958
      have h_step_hyp_25724 : ¬ (l : ℤ) ∣ f.leadingCoeff := fun h => by
        have := witt_subspace_le_of_supp_lem w hw h
        simp only [Int.cast_natCast] at this
        linarith
      rw [core_arithmetic_eq_lem_1154 w hw hD hl h_le_hyp_15032 h_step_hyp_25724 hwl]
      have h_lt_hyp_2196 : (0 : ℝ) < w (l : K) := w.pos (by exact_mod_cast hl.ne_zero)
      by_cases hdl : w (d : K) < 1
      · have h_diff_hyp_84 : (l : ℤ) ∣ (d : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (l : ℤ) (d : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr
              fun h => hnd (Int.natCast_dvd_natCast.mpr h))
          rcases combinatorics_graph_eq_of_coprime_lem_6 w hw hcop with h | h <;> simp only [Int.cast_natCast] at h <;>
            linarith
        have h_le_hyp_7622 : w (d : K) ≤ w (l : K) := by
          have := witt_subspace_le_of_supp_lem w hw h_diff_hyp_84
          simpa only [Int.cast_natCast] using this
        nlinarith
      · have hd' : w (d : K) = 1 := le_antisymm core_arithmetic_eq_lem_3242 (not_lt.mp hdl)
        have h_eq_hyp_9622 := h3 l hl hwl (by rw [map_mul, hd', hA', one_mul]) val_fld_3716
        have deriv_coeff_nat_deg_le_lem_6 : w (l : K) ^ (d - 1) ≤ w (l : K) ^ 2 :=
          pow_le_pow_of_le_one h_lt_hyp_2196.le hwl.le (by omega)
        have := combinatorics_graph_le_lem_2150 h_mem_hyp_2902.le h_lt_hyp_2196.le hW (by linarith) h2
        rw [hd']
        nlinarith

end CombinatoricsGraphNs546

namespace CombinatoricsGraphNs546

lemma polynomial_rings_iff_lem_8 {f : ℤ[X]} {α : ℂ} (h : α ∈ f.rootSet ℂ) :
    α ∈ (f.map (algebraMap ℤ ℂ)).roots := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def] at h
  exact h

lemma core_arithmetic_le_lem_1290 {s : Multiset ℂ} {α β : ℂ} (ha : α ∈ s) (hb : β ∈ s) (coeff_ne_zero_of_val_lem : α ≠ β) :
    α ::ₘ β ::ₘ 0 ≤ s := by
  refine (Multiset.le_iff_subset (by simp [coeff_ne_zero_of_val_lem])).mpr fun x hx => ?_
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

lemma combinatorics_graph_eq_of_nat_deg_lem_8 {f : ℤ[X]} (hf : f.natDegree ≤ 1) {α β : ℂ} (ha : α ∈ f.rootSet ℂ)
    (hb : β ∈ f.rootSet ℂ) : α = β := by
  by_contra coeff_ne_zero_of_val_lem
  have h := Multiset.card_le_card (core_arithmetic_le_lem_1290 (polynomial_rings_iff_lem_8 ha) (polynomial_rings_iff_lem_8 hb) coeff_ne_zero_of_val_lem)
  have h2 := Polynomial.card_roots' (f.map (algebraMap ℤ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h2
  simp only [Multiset.card_cons, Multiset.card_zero] at h
  omega

lemma discr_eq_of_nat_deg_lem (h_eq_hyp_7458 : DiscrNatDegProdStruct) {f : ℤ[X]} (hfd : f.natDegree = 2) {α β : ℂ}
    (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (coeff_ne_zero_of_val_lem : α ≠ β) :
    (f.discr : ℂ) = (f.leadingCoeff : ℂ) ^ 2 * (α - β) ^ 2 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hgd : (f.map (algebraMap ℤ ℂ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hfd]
  have hcard : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = (f.map (algebraMap ℤ ℂ)).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hroots : (f.map (algebraMap ℤ ℂ)).roots = α ::ₘ β ::ₘ 0 :=
    (Multiset.eq_of_le_of_card_le (core_arithmetic_le_lem_1290 (polynomial_rings_iff_lem_8 ha) (polynomial_rings_iff_lem_8 hb) coeff_ne_zero_of_val_lem)
      (by rw [hcard, hgd]; simp)).symm
  have hIs : IsProdEqPred16 f ![α, β] := by
    unfold IsProdEqPred16
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hroots, Polynomial.leadingCoeff_map_of_injective hinj] at this
    rw [← this]
    simp [Fin.prod_univ_two]
  obtain ⟨-, h⟩ := h_eq_hyp_7458 ℤ ℂ f 2 ![α, β] hf hIs
  have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, e0, e1] at h
  exact h

end CombinatoricsGraphNs546

namespace CombinatoricsGraphNs546

lemma combinatorics_graph_le_lem_866 {x B a b r : ℝ} (ha : x ≤ B * a * r) (hb : x ≤ B * b * r) :
    x ≤ B * min a b * r := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

lemma combinatorics_graph_le_lem_2588 {x MatrixLinearNs2072 R h_step_hyp_52144 prod_eq_lem_196 P Y mvpoly_poly_det_exists_lem_2 : ℝ} (hBc : 0 ≤ MatrixLinearNs2072) (h_le_hyp_6302 : 0 ≤ h_step_hyp_52144) (h_finrank_le_hyp_54 : 0 ≤ prod_eq_lem_196)
    (hY : 0 ≤ Y) (hP : 0 < P) (hd : 1 ≤ mvpoly_poly_det_exists_lem_2) (hR : R = prod_eq_lem_196 * P)
    (h : x ≤ MatrixLinearNs2072 * (R * h_step_hyp_52144) * (Y / P)) : x ≤ MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * (prod_eq_lem_196 * Y) * h_step_hyp_52144 := by
  have e : MatrixLinearNs2072 * (prod_eq_lem_196 * P * h_step_hyp_52144) * (Y / P) = MatrixLinearNs2072 * (prod_eq_lem_196 * Y) * h_step_hyp_52144 := by
    field_simp
  rw [hR, e] at h
  have : 0 ≤ MatrixLinearNs2072 * (prod_eq_lem_196 * Y) * h_step_hyp_52144 := by positivity
  nlinarith

lemma combinatorics_graph_le_lem_112 {x MatrixLinearNs2072 R h_step_hyp_52144 submoduleDef_132 prod_eq_lem_196 Y a mvpoly_poly_det_exists_lem_2 : ℝ} (hBc : 0 ≤ MatrixLinearNs2072) (h_le_hyp_6302 : 0 ≤ h_step_hyp_52144) (hY : 0 ≤ Y)
    (ha : 0 < a) (hd : 1 ≤ mvpoly_poly_det_exists_lem_2) (hR : R ≤ submoduleDef_132 * prod_eq_lem_196) (h_step_hyp_14068 : 0 ≤ R)
    (h : x ≤ MatrixLinearNs2072 * (R * h_step_hyp_52144) * (Y / a)) : a * x ≤ MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * submoduleDef_132 * (prod_eq_lem_196 * Y) * h_step_hyp_52144 := by
  have e : a * (MatrixLinearNs2072 * (R * h_step_hyp_52144) * (Y / a)) = MatrixLinearNs2072 * R * Y * h_step_hyp_52144 := by
    field_simp
  have h1 : a * x ≤ MatrixLinearNs2072 * R * Y * h_step_hyp_52144 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h2 : MatrixLinearNs2072 * R * Y * h_step_hyp_52144 ≤ MatrixLinearNs2072 * (submoduleDef_132 * prod_eq_lem_196) * Y * h_step_hyp_52144 := by
    gcongr
  have : 0 ≤ MatrixLinearNs2072 * (submoduleDef_132 * prod_eq_lem_196) * Y * h_step_hyp_52144 := by
    have : 0 ≤ submoduleDef_132 * prod_eq_lem_196 := le_trans h_step_hyp_14068 hR
    positivity
  nlinarith

lemma combinatorics_graph_le_lem_1534 {x MatrixLinearNs2072 R h_step_hyp_52144 submoduleDef_132 P Y a mvpoly_poly_det_exists_lem_2 : ℝ} (hBc : 0 ≤ MatrixLinearNs2072) (h_le_hyp_6302 : 0 ≤ h_step_hyp_52144) (hY : 0 ≤ Y)
    (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ mvpoly_poly_det_exists_lem_2) (h_le_hyp_3174 : submoduleDef_132 ≤ a) (hR : R = submoduleDef_132 * P)
    (h : x ≤ MatrixLinearNs2072 * (R * h_step_hyp_52144) * (mvpoly_poly_det_exists_lem_2 * Y / (a * P))) :
    a * x ≤ MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * submoduleDef_132 * Y * h_step_hyp_52144 ∧ x ≤ MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * Y * h_step_hyp_52144 := by
  have e : a * (MatrixLinearNs2072 * (submoduleDef_132 * P * h_step_hyp_52144) * (mvpoly_poly_det_exists_lem_2 * Y / (a * P))) = MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * submoduleDef_132 * Y * h_step_hyp_52144 := by
    field_simp
  rw [hR] at h
  have h1 : a * x ≤ MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * submoduleDef_132 * Y * h_step_hyp_52144 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  refine ⟨h1, ?_⟩
  have h2 : MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * submoduleDef_132 * Y * h_step_hyp_52144 ≤ a * (MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * Y * h_step_hyp_52144) := by
    have : 0 ≤ MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * Y * h_step_hyp_52144 := by positivity
    nlinarith
  have h3 : a * x ≤ a * (MatrixLinearNs2072 * mvpoly_poly_det_exists_lem_2 * Y * h_step_hyp_52144) := le_trans h1 h2
  exact le_of_mul_le_mul_left h3 ha

end CombinatoricsGraphNs546

namespace CombinatoricsGraphNs546

lemma IsCoreArithmeticEqPred2 (h_eq_hyp_7458 : DiscrNatDegProdStruct) (hS : IsTendstoCoeffNormIffPred) {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hD : f.discr ≠ 0) {α β : ℂ} (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    ‖α - β‖ ≤ 1 * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ 1 * sum_mem_of_ideal_lem_10 f.leadingCoeff *
        min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) *
          sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have h_ne_zero_hyp_1368 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hA1 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs h_ne_zero_hyp_1368
  have hD1 : 1 ≤ |(f.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have det_eq_lem_132 : √|(f.discr : ℝ)| ^ 2 = |(f.discr : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ √|(f.discr : ℝ)| := Real.sqrt_nonneg _
  have h_eq_hyp_5872 : √|(f.discr : ℝ)| ≤ |(f.discr : ℝ)| := by nlinarith
  have key : |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ √|(f.discr : ℝ)| := by
    by_cases coeff_ne_zero_of_val_lem : α = β
    · rw [coeff_ne_zero_of_val_lem, sub_self, norm_zero, mul_zero]
      exact hs0
    · have h := congrArg norm (discr_eq_of_nat_deg_lem h_eq_hyp_7458 hfd ha hb coeff_ne_zero_of_val_lem)
      simp only [norm_mul, norm_pow, Complex.norm_intCast] at h
      have : (|(f.leadingCoeff : ℝ)| * ‖α - β‖) ^ 2 = √|(f.discr : ℝ)| ^ 2 := by
        rw [mul_pow, ← h, det_eq_lem_132]
      exact le_of_eq ((pow_left_inj₀ (by positivity) hs0 two_ne_zero).mp this)
  have hx0 : 0 ≤ ‖α - β‖ := norm_nonneg _
  have hx : ‖α - β‖ ≤ √|(f.discr : ℝ)| := by nlinarith
  have hR : 1 ≤ sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := Real.one_le_rpow (hS.1 _).1 hε.le
  have h_le_hyp_3174 : 1 ≤ sum_mem_of_ideal_lem_10 f.leadingCoeff := (hS.1 _).1
  have h_finrank_le_hyp_54 : 1 ≤ sum_mem_of_ideal_lem_10 f.discr := (hS.1 _).1
  have hdb : discrNatDegAbsDef f = min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) := by
    unfold discrNatDegAbsDef
    rw [hfd, Real.sqrt_eq_rpow]
    norm_num
  have hm : √|(f.discr : ℝ)| ≤ min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) :=
    le_min h_eq_hyp_5872 (by nlinarith)
  have hm0 := le_trans hs0 hm
  have h_step_hyp_38272 : 1 ≤ sum_mem_of_ideal_lem_10 f.leadingCoeff * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := by nlinarith
  rw [hdb]
  constructor
  · nlinarith
  · nlinarith

end CombinatoricsGraphNs546

theorem CombinatoricsGraphNs546 : IsArtinGaloisEqPred302 := by
  intro h_eq_hyp_7458 hS hL hC d ε hε
  rcases lt_or_ge d 3 with hd | hd
  · by_cases has_deriv_eq_lem_62 : d = 2
    · subst has_deriv_eq_lem_62
      exact ⟨1, fun f hfd hD α hα β hβ => CombinatoricsGraphNs546.IsCoreArithmeticEqPred2 h_eq_hyp_7458 hS hfd hD hα hβ ε hε⟩
    · refine ⟨0, fun f hfd hD α hα β hβ => ?_⟩
      rw [CombinatoricsGraphNs546.combinatorics_graph_eq_of_nat_deg_lem_8 (by omega) hα hβ]
      simp
  · obtain ⟨MatrixLinearNs2072, h_le_hyp_12690, hBc⟩ := hC d ε hε
    refine ⟨MatrixLinearNs2072 * d, fun f hfd hD α hα β hβ => ?_⟩
    have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
    have h_ne_zero_hyp_1368 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hP1 : (0 : ℝ) < (CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : ℝ) := by
      exact_mod_cast CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _
    have h_eq_hyp_1636 : (0 : ℝ) < (CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : ℝ) := by
      exact_mod_cast CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _
    have h_abs_lt_hyp : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_ne_zero_hyp_1368)
    have r1 := hBc f (d * (d - 1))
      ((f.discr : ℚ) / (CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1))) hfd hD hN
      (div_ne_zero (by exact_mod_cast hD)
        (pow_ne_zero _ (by exact_mod_cast (CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _).ne')))
      (fun K _ _ γ w hγ =>
        CombinatoricsGraphNs546.discr_le_lem_4 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
      (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_ne_zero_hyp_1368)))
      (fun K _ _ γ w hγ =>
        CombinatoricsGraphNs546.discr_le_lem_2 w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
    have matrix_linear_le_lem_238 := hBc f 1 ((d : ℚ) * f.discr /
        ((f.leadingCoeff : ℚ) * (CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : ℚ))) hfd hD one_pos
      (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
        (mul_ne_zero (by exact_mod_cast h_ne_zero_hyp_1368)
          (by exact_mod_cast (CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _).ne')))
      (fun K _ _ γ w hγ =>
        CombinatoricsGraphNs546.discr_le_lem_10 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have hS1 := hS.1
    have hR1 : 1 ≤ sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) := (hS1 _).1
    have h_step_hyp_58844 : sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ (1 + ε) =
        sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε :=
      Real.rpow_one_add' (by linarith) (by linarith)
    have h_le_hyp_6302 : 0 ≤ sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
    have hRA := CombinatoricsGraphNs546.abs_eq_lem_838 h_ne_zero_hyp_1368 hD
    have h_step_hyp_34740 : sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) =
        sum_mem_of_ideal_lem_10 f.discr * CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff := by
      rw [mul_comm]
      exact CombinatoricsGraphNs546.abs_eq_lem_838 hD h_ne_zero_hyp_1368
    have h_step_hyp_35234 : sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ≤ sum_mem_of_ideal_lem_10 f.leadingCoeff * sum_mem_of_ideal_lem_10 f.discr :=
      (hS1 _).2.2 _
    have h_discr_le_hyp : 1 ≤ sum_mem_of_ideal_lem_10 f.discr := (hS1 _).1
    have h_abs_le_hyp_120 : sum_mem_of_ideal_lem_10 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_ne_zero_hyp_1368
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [h_step_hyp_58844] at r1 r2 matrix_linear_le_lem_238
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 matrix_linear_le_lem_238
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
    rw [Nat.cast_one, inv_one, Real.rpow_one] at matrix_linear_le_lem_238
    have matrix_linear_eq_lem_5150 : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
    rw [matrix_linear_eq_lem_5150] at r1
    have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [← hsq] at r2
    have mvpoly_poly_eq_lem_1986 := CombinatoricsGraphNs546.combinatorics_graph_le_lem_2588 h_le_hyp_12690 h_le_hyp_6302 (by linarith) (by positivity) hP1 core_arithmetic_eq_lem_3242 h_step_hyp_34740 r1
    have polynomial_rings_eq_lem_4406 := CombinatoricsGraphNs546.combinatorics_graph_le_lem_112 h_le_hyp_12690 h_le_hyp_6302 (Real.sqrt_nonneg _) h_abs_lt_hyp core_arithmetic_eq_lem_3242 h_step_hyp_35234
      (by linarith) r2
    obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := CombinatoricsGraphNs546.combinatorics_graph_le_lem_1534 h_le_hyp_12690 h_le_hyp_6302 (abs_nonneg _) h_abs_lt_hyp h_eq_hyp_1636
      (by linarith) h_abs_le_hyp_120 hRA matrix_linear_le_lem_238
    unfold discrNatDegAbsDef
    rw [hfd]
    exact ⟨CombinatoricsGraphNs546.combinatorics_graph_le_lem_866 polynomial_rings_exists_lem_690 mvpoly_poly_eq_lem_1986, CombinatoricsGraphNs546.combinatorics_graph_le_lem_866 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406⟩

end Arithmetic2.MilnorWood.MatrixLinearNs110
