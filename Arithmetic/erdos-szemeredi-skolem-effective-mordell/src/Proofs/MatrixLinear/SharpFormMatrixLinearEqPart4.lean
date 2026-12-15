module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

private theorem matrix_linear_eq_of_prime_lem_20 (hPL : MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) (x : ℚ) :
    padicNormAbsPrimeDef w x = MatrixLinearNs12.norm_iff_lem w x :=
  (hPL.1 w x).symm

private theorem matrix_linear_eq_of_prime_lem_102 (hPL : MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) (x y : ℚ) :
    padicNormAbsPrimeDef w (x * y) = padicNormAbsPrimeDef w x * padicNormAbsPrimeDef w y := by
  simp only [matrix_linear_eq_of_prime_lem_20 hPL, map_mul]

private theorem matrix_linear_le_of_prime_lem_4 (hPL : MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) (x : ℚ) :
    0 ≤ padicNormAbsPrimeDef w x := by
  rw [matrix_linear_eq_of_prime_lem_20 hPL]
  exact AbsoluteValue.nonneg _ _

private theorem matrix_linear_lt_of_prime_lem_2 (hPL : MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) {x : ℚ}
    (hx : x ≠ 0) : 0 < padicNormAbsPrimeDef w x := by
  rw [matrix_linear_eq_of_prime_lem_20 hPL]
  exact AbsoluteValue.pos _ hx

private theorem matrix_linear_eq_of_prime_lem_48 (hPL : MatrixLinearNs12.WittSubspaceNs188) {ι : Type} (w : Option Nat.Primes)
    (c : ℚ) (x : ι → ℚ) : ⨆ a, padicNormAbsPrimeDef w (c * x a) = padicNormAbsPrimeDef w c * ⨆ a, padicNormAbsPrimeDef w (x a) := by
  simp_rw [matrix_linear_eq_of_prime_lem_102 hPL]
  exact (Real.mul_iSup_of_nonneg (matrix_linear_le_of_prime_lem_4 hPL w c) _).symm

private theorem matrix_linear_le_of_prime_lem_18 {ι : Type} [Finite ι] (w : Option Nat.Primes) (x : ι → ℚ)
    (a : ι) : padicNormAbsPrimeDef w (x a) ≤ ⨆ b, padicNormAbsPrimeDef w (x b) :=
  le_ciSup (f := fun b => padicNormAbsPrimeDef w (x b)) (Set.finite_range fun b => padicNormAbsPrimeDef w (x b)).bddAbove a

private theorem matrix_linear_lt_of_prime_lem_8 (hPL : MatrixLinearNs12.WittSubspaceNs188) {ι : Type} [Finite ι]
    (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) : 0 < ⨆ a, padicNormAbsPrimeDef w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (matrix_linear_lt_of_prime_lem_2 hPL w ha).trans_le (matrix_linear_le_of_prime_lem_18 w x a)

private theorem matrix_linear_exists_lem_856 {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ}
    (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with h_step_hyp_8568
  have hD : (D : ℚ) ≠ 0 := by
    rw [h_step_hyp_8568]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have h_ne_zero_hyp_436 : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

private theorem matrix_linear_eq_of_prime_lem_68 {ι : Type} [Fintype ι] [Nonempty ι]
    (q : Nat.Primes) {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ⨆ a, padicNormAbsPrimeDef (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, padicNormAbsPrimeDef (some q) (y a : ℚ) ≤ 1 := fun a => by
    change ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle)
    ((le_of_eq ?_).trans (matrix_linear_le_of_prime_lem_18 (some q) (fun b => (y b : ℚ)) a))
  change (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

private theorem log_prime_eq_of_sum_lem_2 {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, padicNormAbsPrimeDef w (y a : ℚ)) =
      Real.log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    change |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [matrix_linear_eq_of_prime_lem_68 q hy, Real.log_one]

private theorem log_prime_supp_eq_lem_4 (hPL : MatrixLinearNs12.WittSubspaceNs188) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => Real.log (⨆ a, padicNormAbsPrimeDef w (x a))).Finite := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_mem_hyp_4048, hy⟩ := matrix_linear_exists_lem_856 hx
  have hfin := (hPL.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, padicNormAbsPrimeDef (some q) (c * x a) = 1 := by
    have := matrix_linear_eq_of_prime_lem_68 q hy
    rw [← this]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, h_mem_hyp_4048]
    rfl
  rw [matrix_linear_eq_of_prime_lem_48 hPL] at h1
  have hpos := matrix_linear_lt_of_prime_lem_2 hPL (some q) hc
  have hc1 : padicNormAbsPrimeDef (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (padicNormAbsPrimeDef (some q) c) 1 with h | h | h
    · exact absurd this (Real.log_neg hpos h).ne
    · exact h
    · exact absurd this (Real.log_pos h).ne'
  rw [hc1, one_mul] at h1
  change Real.log (⨆ a, padicNormAbsPrimeDef (some q) (x a)) = 0
  rw [h1, Real.log_one]

private theorem log_height_log_eq_of_sum_lem (hPL : MatrixLinearNs12.WittSubspaceNs188) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, padicNormAbsPrimeDef w (x a)) = logHeight x := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_mem_hyp_4048, hy⟩ := matrix_linear_exists_lem_856 hx
  obtain ⟨hfin, hsum, -⟩ := hPL.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [h_mem_hyp_4048]; rfl
  have matrix_linear_exists_lem_288 : ∀ w : Option Nat.Primes,
      Real.log (⨆ a, padicNormAbsPrimeDef w (x a)) = Real.log (⨆ a, padicNormAbsPrimeDef w (y a : ℚ)) - Real.log (padicNormAbsPrimeDef w c) := by
    intro w
    have : ⨆ a, padicNormAbsPrimeDef w (y a : ℚ) = padicNormAbsPrimeDef w c * ⨆ a, padicNormAbsPrimeDef w (x a) := by
      rw [← matrix_linear_eq_of_prime_lem_48 hPL]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, Real.log_mul (matrix_linear_lt_of_prime_lem_2 hPL w hc).ne' (matrix_linear_lt_of_prime_lem_8 hPL w hx).ne']
    ring
  have h_ne_zero_hyp_1830 : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [matrix_linear_exists_lem_288]
  rw [finsum_sub_distrib (log_prime_supp_eq_lem_4 hPL h_ne_zero_hyp_1830) hfin, hsum, sub_zero,
    log_prime_eq_of_sum_lem_2 hy, ← logHeight_smul_eq_logHeight x hc, h_mem_hyp_4048,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

private def IsLinIndepSubmoduleAbsLePred {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (S : Set τ) : Prop :=
  (∀ t ∈ S, n t < j) ∧
    (∀ t ∈ S, ∀ t', n t' < j → x t' ∉ Submodule.span ℚ (x '' S) → n t ≤ n t') ∧
    ∀ k, Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' S) →
      Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' {t | t ∈ S ∧ n t < k})

private theorem lin_indep_prop_of_submodule_lem_6 {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) {m : ℕ}
    (c : Fin m → τ) (hli : LinearIndependent ℚ (x ∘ c)) (hg : IsLinIndepSubmoduleAbsLePred x n j (Set.range c))
    (h : ¬ Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)) :
    ∃ t₀ : τ, LinearIndependent ℚ (x ∘ (Fin.cons t₀ c : Fin (m + 1) → τ)) ∧
      IsLinIndepSubmoduleAbsLePred x n j (Set.range (Fin.cons t₀ c : Fin (m + 1) → τ)) := by
  classical
  set P := Submodule.span ℚ (x '' Set.range c) with hP
  have hex : ∃ k, ∃ t, n t = k ∧ n t < j ∧ x t ∉ P := by
    rw [Submodule.span_le] at h
    obtain ⟨v, ⟨t, ht, rfl⟩, core_arithmetic_eq_lem_15176⟩ := Set.not_subset.mp h
    exact ⟨n t, t, rfl, ht, core_arithmetic_eq_lem_15176⟩
  obtain ⟨t₀, hk₀, prop_fld_236, hP₀⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ t, n t < j → x t ∉ P → n t₀ ≤ n t := fun t ht core_arithmetic_eq_lem_15176 => by
    rw [hk₀]
    exact Nat.find_min' hex ⟨t, rfl, ht, core_arithmetic_eq_lem_15176⟩
  have hrange : Set.range (Fin.cons t₀ c : Fin (m + 1) → τ) = insert t₀ (Set.range c) :=
    Fin.range_cons t₀ c
  refine ⟨t₀, ?_, ?_⟩
  · rw [Fin.comp_cons, linearIndependent_finCons]
    exact ⟨hli, by rwa [Set.range_comp]⟩
  rw [hrange]
  have h_abs_le_hyp_186 : P ≤ Submodule.span ℚ (x '' insert t₀ (Set.range c)) :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  refine ⟨?_, ?_, ?_⟩
  · rintro t (rfl | ht)
    · exact prop_fld_236
    · exact hg.1 t ht
  · rintro t (rfl | ht) t' ht' core_arithmetic_eq_lem_15176
    · exact artin_galois_exists_of_submodule_matrix_lem t' ht' fun h => core_arithmetic_eq_lem_15176 (h_abs_le_hyp_186 h)
    · exact hg.2.1 t ht t' ht' fun h => core_arithmetic_eq_lem_15176 (h_abs_le_hyp_186 h)
  · intro k hk
    by_cases h_le_hyp_916 : k ≤ n t₀
    · have polynomial_rings_le_of_mvpoly_poly_lem_152 : Submodule.span ℚ (x '' {t | n t < k}) ≤ P := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        by_contra core_arithmetic_eq_lem_15176
        have := artin_galois_exists_of_submodule_matrix_lem t (lt_of_lt_of_le ht (h_le_hyp_916.trans prop_fld_236.le)) core_arithmetic_eq_lem_15176
        exact absurd (lt_of_lt_of_le ht h_le_hyp_916) (not_lt.mpr this)
      refine (hg.2.2 k polynomial_rings_le_of_mvpoly_poly_lem_152).trans (Submodule.span_mono (Set.image_mono ?_))
      rintro t ⟨ht, abs_exists_of_submodule_lem_2⟩
      exact ⟨Set.mem_insert_of_mem _ ht, abs_exists_of_submodule_lem_2⟩
    · refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
      intro t ht
      refine ⟨ht, ?_⟩
      rcases ht with rfl | ht
      · exact lt_of_not_ge h_le_hyp_916
      · exact lt_of_le_of_lt (hg.2.1 t ht t₀ prop_fld_236 hP₀) (lt_of_not_ge h_le_hyp_916)

private theorem lin_indep_submodule_abs_exists_lem {ν τ : Type} [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ)
    (j d : ℕ) : ∀ (m : ℕ) (c : Fin m → τ), card ν - m ≤ d → LinearIndependent ℚ (x ∘ c) →
      IsLinIndepSubmoduleAbsLePred x n j (Set.range c) → ∃ (m' : ℕ) (c' : Fin m' → τ),
        LinearIndependent ℚ (x ∘ c') ∧ IsLinIndepSubmoduleAbsLePred x n j (Set.range c') ∧
        Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c') := by
  induction d with
  | zero =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, h_lin_indep_hyp_58, -⟩ := lin_indep_prop_of_submodule_lem_6 x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using h_lin_indep_hyp_58.fintype_card_le_finrank
    omega
  | succ d ih =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, h_lin_indep_hyp_58, hg'⟩ := lin_indep_prop_of_submodule_lem_6 x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using h_lin_indep_hyp_58.fintype_card_le_finrank
    exact ih (m + 1) (Fin.cons t₀ c) (by omega) h_lin_indep_hyp_58 hg'

private theorem lin_indep_submodule_abs_exists_lem_2 {ν τ : Type} [Finite ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) :
    ∃ (m : ℕ) (c : Fin m → τ), LinearIndependent ℚ (x ∘ c) ∧ IsLinIndepSubmoduleAbsLePred x n j (Set.range c) ∧
      Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c) := by
  have := Fintype.ofFinite ν
  refine lin_indep_submodule_abs_exists_lem x n j (card ν) 0 Fin.elim0 (by omega)
    linearIndependent_empty_type ⟨?_, ?_, ?_⟩
  · rintro t ⟨i, -⟩
    exact i.elim0
  · rintro t ⟨i, -⟩
    exact i.elim0
  · intro k hk
    refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
    rintro t ⟨i, -⟩
    exact i.elim0

private theorem abs_lt_lem_118 {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) {m : ℕ} (c : Fin m → τ)
    (k : ℕ) : (x ∘ c) '' {i | n (c i) < k} = x '' {t | t ∈ Set.range c ∧ n t < k} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hk, rfl⟩
    exact ⟨c i, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
  · rintro ⟨t, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
    exact ⟨i, hk, rfl⟩

private theorem submodule_abs_le_lem_12 {ν τ : Type} {x : τ → ν → ℚ} {n : τ → ℕ} {j m : ℕ} {c : Fin m → τ}
    (hg : IsLinIndepSubmoduleAbsLePred x n j (Set.range c))
    (mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c))
    (i : Fin m) : Submodule.span ℚ (x '' {t | n t < n (c i)}) ≤
      Submodule.span ℚ ((x ∘ c) '' {k | n (c k) < n (c i)}) := by
  rw [abs_lt_lem_118]
  refine hg.2.2 _ (le_trans (Submodule.span_mono (Set.image_mono ?_)) mvpoly_poly_submodule_exists_lem_6)
  intro t ht
  exact lt_trans ht (hg.1 _ ⟨i, rfl⟩)

private theorem matrix_det_eq_of_submodule_abs_lem {ν : Type} {m : ℕ} (X Y : Fin m → ν → ℚ)
    (b : Fin m → ℕ) (h : ∀ i, Y i - X i ∈ Submodule.span ℚ (X '' {k | b k < b i})) (I : Fin m → ν) :
    ((Matrix.of Y).submatrix id I).det = ((Matrix.of X).submatrix id I).det := by
  classical
  choose a ha using fun i => (Finsupp.mem_span_image_iff_linearCombination ℚ).mp (h i)
  let N : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i k => a i k
  have hN : ∀ i k, b i ≤ b k → N i k = 0 := fun i k hik => by
    by_contra coeff_ne_zero_of_val_lem
    have := (Finsupp.mem_supported ℚ _).mp (ha i).1 (Finsupp.mem_support_iff.mpr coeff_ne_zero_of_val_lem)
    exact absurd this (not_lt.mpr hik)
  have hY : Matrix.of Y = (1 + N) * Matrix.of X := by
    ext i l
    have hl := congrFun (ha i).2 l
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hl
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, N, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    linarith
  have hT : (1 + N)ᵀ.BlockTriangular b := by
    intro i k hki
    rw [transpose_apply, Matrix.add_apply, one_apply_ne (fun h => lt_irrefl _ (h ▸ hki)),
      hN k i hki.le, zero_add]
  have diff_det_eq_of_matrix_lem_6 : (1 + N).det = 1 := by
    rw [← det_transpose, hT.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have : (1 + N)ᵀ.toSquareBlock b a = 1 := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      rw [toSquareBlock_def, of_apply, transpose_apply, Matrix.add_apply,
        hN k i (le_of_eq (hk.trans hi.symm)), add_zero]
      by_cases hik : i = k
      · subst hik
        simp
      · rw [one_apply_ne (Ne.symm hik), one_apply_ne fun h => hik (congrArg Subtype.val h)]
    rw [this, det_one]
  have hsub : (Matrix.of Y).submatrix id I = (1 + N) * (Matrix.of X).submatrix id I := by
    rw [hY]
    rfl
  rw [hsub, det_mul, diff_det_eq_of_matrix_lem_6, one_mul]

private theorem matrix_det_ne_zero_of_lin_indep_lem_8 {ν : Type} [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (hB : LinearIndependent ℚ B.row) : ∃ I : Fin m → ν, (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v core_arithmetic_eq_lem_15176
    have hsum : ∑ i, v i • B.row i = 0 := by
      ext l
      have := congrFun core_arithmetic_eq_lem_15176 l
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, transpose_apply,
        Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.mp hB v hsum)
  have hrank : Bᵀ.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htop : Submodule.span ℚ (Set.range Bᵀ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, -, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' ℚ Bᵀ.row
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, h_mem_hyp_2074, htop, finrank_top,
      Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent ℚ (Bᵀ.submatrix (a ∘ σ) id).row := hli.comp σ σ.injective
  have := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp h_lin_indep_hyp_58)).ne_zero
  rwa [← det_transpose, transpose_submatrix, transpose_transpose] at this

private theorem det_prod_le_of_matrix_prime_lem (hPL : MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℝ) (IsConvexMeasureExistsPred82 : ∀ i l, padicNormAbsPrimeDef w (Z i l) ≤ c i) :
    padicNormAbsPrimeDef w Z.det ≤ w.elim (m.factorial : ℝ) (fun _ => 1) * ∏ i, c i := by
  have h_abs_hyp_36 : ∀ σ : Equiv.Perm (Fin m),
      MatrixLinearNs12.norm_iff_lem w (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, Z (σ i) i) ≤ ∏ i, c i := by
    intro σ
    have hs : MatrixLinearNs12.norm_iff_lem w ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    calc ∏ i, MatrixLinearNs12.norm_iff_lem w (Z (σ i) i) ≤ ∏ i, c (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => by
            rw [← matrix_linear_eq_of_prime_lem_20 hPL]
            exact IsConvexMeasureExistsPred82 _ _
      _ = ∏ i, c i := Equiv.prod_comp σ c
  rw [matrix_linear_eq_of_prime_lem_20 hPL, det_apply']
  rcases w with _ | q
  · refine (AbsoluteValue.sum_le _ _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ i, c i := Finset.sum_le_sum fun σ _ => h_abs_hyp_36 σ
      _ = (m.factorial : ℝ) * ∏ i, c i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · refine (IsNonarchimedean.apply_sum_univ_le (hPL.2.1 q)).trans ?_
    change _ ≤ 1 * ∏ i, c i
    rw [one_mul]
    exact ciSup_le h_abs_hyp_36

private theorem log_le_lem_1118 {m N : ℕ} (hm : m ≤ N) :
    Real.log m.factorial ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one]
    positivity
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc Real.log m.factorial ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
    _ = m * Real.log m := Real.log_pow _ _
    _ ≤ m * m := mul_le_mul_of_nonneg_left (Real.log_le_self hm0) hm0
    _ ≤ (N : ℝ) ^ 2 := by nlinarith

theorem matrix_linear_eq_lem_5368 : IsMatrixLinearEqPred1362 := by
  intro hPL ν τ _ x n j ψ δ hψ hδ hyp
  classical
  obtain ⟨m, c, hli, hg, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_abs_exists_lem_2 x n j
  have hle : Submodule.span ℚ (x '' Set.range c) ≤ Submodule.span ℚ (x '' {t | n t < j}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact hg.1 _ ⟨i, rfl⟩
  refine ⟨m, c, fun i => hg.1 _ ⟨i, rfl⟩, hli, by rw [Set.range_comp]; exact le_antisymm hle mvpoly_poly_submodule_exists_lem_6,
    ?_⟩
  set S : ℕ := ∑ i, n (c i) with hS
  set D : (Fin m → ν) → ℚ := fun I => ((Matrix.of (x ∘ c)).submatrix id I).det with h_step_hyp_8568
  have hD : D ≠ 0 := by
    obtain ⟨I, hI⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 (Matrix.of (x ∘ c)) hli
    exact fun h => hI (congrFun h I)
  have h_le_hyp_2714 : m ≤ card ν := by simpa using hli.fintype_card_le_finrank
  set E : ℝ := Real.log m.factorial + S * Real.log δ with hE
  have hloc : ∀ w : Option Nat.Primes, Real.log (⨆ I, padicNormAbsPrimeDef w (D I)) ≤
      m * Real.log (⨆ l, padicNormAbsPrimeDef w (ψ l)) + w.elim E fun _ => 0 := by
    intro w
    obtain ⟨M, hM⟩ : ∃ M, M = ⨆ l, padicNormAbsPrimeDef w (ψ l) := ⟨_, rfl⟩
    rw [← hM]
    have h_lt_hyp_2154 : 0 < M := hM ▸ matrix_linear_lt_of_prime_lem_8 hPL w hψ
    have h_step_hyp_33890 : ∀ l, padicNormAbsPrimeDef w (ψ l) ≤ M := fun l => hM ▸ matrix_linear_le_of_prime_lem_18 w ψ l
    choose y hy1 hy2 using fun i => hyp w M h_step_hyp_33890 (c i) (hg.1 _ ⟨i, rfl⟩)
    have hbound : ∀ I, padicNormAbsPrimeDef w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      intro I
      have heq : D I = ((Matrix.of y).submatrix id I).det :=
        (matrix_det_eq_of_submodule_abs_lem (x ∘ c) y (n ∘ c) (fun i => submodule_abs_le_lem_12 hg mvpoly_poly_submodule_exists_lem_6 i (hy1 i)) I).symm
      rw [heq]
      have := det_prod_le_of_matrix_prime_lem hPL w ((Matrix.of y).submatrix id I)
        (fun i => M * (w.elim δ fun _ => 1) ^ n (c i)) (fun i l => hy2 i (I l))
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum] at this
    have hsup : ⨆ I, padicNormAbsPrimeDef w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      obtain ⟨I₀, -⟩ := Function.ne_iff.mp hD
      have : Nonempty (Fin m → ν) := ⟨I₀⟩
      exact ciSup_le hbound
    have hpos : 0 < ⨆ I, padicNormAbsPrimeDef w (D I) := matrix_linear_lt_of_prime_lem_8 hPL w hD
    refine (Real.log_le_log hpos hsup).trans (le_of_eq ?_)
    rcases w with _ | q
    · change Real.log ((m.factorial : ℝ) * (M ^ m * δ ^ S)) = (m : ℝ) * Real.log M + E
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos m).ne')
          (mul_pos (pow_pos h_lt_hyp_2154 _) (pow_pos hδ _)).ne',
        Real.log_mul (pow_pos h_lt_hyp_2154 _).ne' (pow_pos hδ _).ne', Real.log_pow, Real.log_pow, hE]
      ring
    · change Real.log (1 * (M ^ m * 1 ^ S)) = (m : ℝ) * Real.log M + 0
      rw [one_mul, one_pow, mul_one, Real.log_pow, add_zero]
  have h_eq_hyp_448 := log_prime_supp_eq_lem_4 hPL hD
  have h_eq_hyp_5312 := log_prime_supp_eq_lem_4 hPL hψ
  have h_step_hyp_42578 :
      (Function.support fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have h_prime_supp_eq_hyp : (Function.support fun w : Option Nat.Primes =>
      (m : ℝ) * Real.log (⨆ l, padicNormAbsPrimeDef w (ψ l))).Finite :=
    h_eq_hyp_5312.subset (Function.support_mul_subset_right (fun _ => (m : ℝ))
      fun w => Real.log (⨆ l, padicNormAbsPrimeDef w (ψ l)))
  have hsum := finsum_le_finsum h_eq_hyp_448 (h_prime_supp_eq_hyp.union h_step_hyp_42578 |>.subset (Function.support_add _ _)) hloc
  rw [finsum_add_distrib h_prime_supp_eq_hyp h_step_hyp_42578, ← mul_finsum, log_height_log_eq_of_sum_lem hPL hψ,
    finsum_eq_single (fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)) none
    fun w hw => ?_] at hsum
  · have h_le_hyp_9768 := log_le_lem_1118 h_le_hyp_2714
    change logHeight D ≤ _
    rw [← log_height_log_eq_of_sum_lem hPL hD]
    have hsum' : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ I, padicNormAbsPrimeDef w (D I)) ≤
        m * logHeight ψ + E := hsum
    rw [hE] at hsum'
    linarith
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

end Arithmetic2.V.SharpForm
