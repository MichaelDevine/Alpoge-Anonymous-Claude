module
public import Proofs.MatrixLinear.CorollariesAbelianHeights740
public import Proofs.PolynomialRings.CorollariesAbsLe2018Part2

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def IsAbelianHeightsLePred68 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (abelianHeightsDef_740 e (H * H) * 2) ^ 4 + 1

theorem abelian_heights_le_lem_650 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    IsAbelianHeightsLePred68 e H ≤ IsAbelianHeightsLePred68 e' H' := by
  have hb := matrix_linear_le_lem_1196 he (Nat.mul_le_mul hH hH)
  unfold IsAbelianHeightsLePred68
  gcongr

theorem abelian_heights_eq_lem_2348 : Primrec₂ IsAbelianHeightsLePred68 := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have h_iff_hyp_86 : Primrec fun p : ℕ × ℕ => p.2 * p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => abelianHeightsDef_740 p.1 (p.2 * p.2) :=
    matrix_linear_eq_lem_1644.comp Primrec.fst h_iff_hyp_86
  have ha : Primrec fun p : ℕ × ℕ => (2 * (p.1 + 1)) ^ 2 * (p.2 * p.2) :=
    Primrec.nat_mul.comp (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) h_iff_hyp_86
  have hc : Primrec fun p : ℕ × ℕ => (4 * (p.1 + 1)) ^ 2 * (abelianHeightsDef_740 p.1 (p.2 * p.2) * 2) ^ 4 :=
    Primrec.nat_mul.comp (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)

private def IsMvpolyPolySuppLePred16 (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma deg_tot_deg_le_of_mvpoly_poly_lem_6 (n : ℕ) (f : ℚ[X]) : (IsMvpolyPolySuppLePred16 n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma mvpoly_poly_eq_of_nat_deg_lem_18 {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (IsMvpolyPolySuppLePred16 n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), IsMvpolyPolySuppLePred16]
  simp [Algebra.smul_def]

private lemma mvpoly_poly_coeff_mem_lem_48 (n : ℕ) (f : ℚ[X]) :
    IsMvpolyPolySuppLePred16 n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

private lemma card_supp_le_lem_4 (n : ℕ) (f : ℚ[X]) : (IsMvpolyPolySuppLePred16 n f).support.card ≤ n + 1 := by
  classical
  have hsub : (IsMvpolyPolySuppLePred16 n f).support ⊆ (Finset.range (n + 1)).image
      fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i) := by
    rw [mvpoly_poly_coeff_mem_lem_48]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma coeff_abs_le_lem_8 {f : ℚ[X]} {D Hc : ℕ}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * f.coeff i) (n : ℕ) (s : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * (IsMvpolyPolySuppLePred16 n f).coeff s := by
  rw [mvpoly_poly_coeff_mem_lem_48, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∃ i ∈ Finset.range (n + 1), Finsupp.single 0 i + Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t : Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩

private lemma coeff_prod_eq_of_mvpoly_poly_lem {c : ℚ[X]} {m k D B K Hc : ℕ}
    (hc : ∀ i, ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ (z : ℚ) = (Polynomial.C (m : ℚ) * c).coeff i) (hk : k ≤ K)
    (h_step_hyp_46810 : K * B ≤ Hc) (hD : D = k * m) (i : ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * c.coeff i := by
  obtain ⟨z, hz, deriv_card_coeff_prop_lem⟩ := hc i
  refine ⟨k * z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k : ℤ) * |z| ≤ K * B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast h_step_hyp_46810
  · push_cast
    rw [deriv_card_coeff_prop_lem, coeff_C_mul, hD]
    push_cast
    ring

private lemma mvpoly_poly_coeff_le_lem_168 {n k : ℕ} (hn : n ≤ k) : AbelianHeightsNs144 ((X : ℚ[X]) ^ n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp

private lemma mvpoly_poly_eq_of_nat_deg_lem_4 {F : Type} [Field F] [CharZero F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (x : F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![IsMvpolyPolySuppLePred16 N p, IsMvpolyPolySuppLePred16 N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [mvpoly_poly_eq_of_nat_deg_lem_18 hp, mvpoly_poly_eq_of_nat_deg_lem_18 hq]

private lemma abs_le_lem_2106 {H h d K L N : ℝ} (hd : 0 < d) (mvpoly_poly_ideal_exists_lem_42 : H ≤ K * d + N * h)
    (hlo : N * h - L * d ≤ H) : |H / d - N * (h / d)| ≤ max K L := by
  have e : H / d - N * (h / d) = (H - N * h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith

private lemma log_height_le_of_discr_finrank_lem {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![IsMvpolyPolySuppLePred16 N p, IsMvpolyPolySuppLePred16 N q] j))) 1) ≤ K * finrank ℚ F) (x : F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K * finrank ℚ F + N * Height.logHeight ![x, 1] := by
  have hom : ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![IsMvpolyPolySuppLePred16 N p, IsMvpolyPolySuppLePred16 N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (deg_tot_deg_le_of_mvpoly_poly_lem_6 N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have core_arithmetic_eq_lem_15176 := mvpoly_poly_eq_of_nat_deg_lem_4 hp hq x
  rw [core_arithmetic_eq_lem_15176] at h
  linarith

private lemma abelian_heights_prop_of_mvpoly_poly_lem_58 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N M : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA : ∀ a, (A a).IsHomogeneous M) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K * finrank ℚ F) {x : F}
    (hrel : ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k) ^ (M + N)) :
    N * Height.logHeight ![x, 1] - (log 2 + K) * finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom : ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have core_arithmetic_eq_lem_15176 := mvpoly_poly_eq_of_nat_deg_lem_4 hp hq x
  have hv' := congrFun core_arithmetic_eq_lem_15176
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![IsMvpolyPolySuppLePred16 N p, IsMvpolyPolySuppLePred16 N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [core_arithmetic_eq_lem_15176] at h
  have hB : 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith

private lemma coprime_nat_deg_abs_le_lem {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a * b * c ≤ B ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))

private lemma nat_deg_abs_le_of_coprime_lem {P Q : ℚ[X]} {e H₀ : ℕ} (hpq : IsCoprime P Q) (hP : AbelianHeightsNs144 P e H₀)
    (hQ : AbelianHeightsNs144 Q e H₀) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree : ℕ) : ℝ) * ht x| ≤
      (((2 * (e + 1)) ^ 2 * H₀ + (4 * (e + 1)) ^ 2 * (abelianHeightsDef_740 e H₀ * 2) ^ 4 + 1 : ℕ) : ℝ) := by
  set N := max P.natDegree Q.natDegree with h_step_hyp_57466
  have hp : P.natDegree ≤ N := le_max_left _ _
  have hq : Q.natDegree ≤ N := le_max_right _ _
  have hNe : N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, abelianHeightsDef_740 e H₀ * 2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2 * (e + 1)) ^ 2 * H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4 * (e + 1)) ^ 2 * B ^ 4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have h_step_hyp_40776 : ∀ j s, ∃ z : ℤ, |z| ≤ (H₀ : ℤ) ∧
      (z : ℚ) = ((1 : ℕ) : ℚ) * (![IsMvpolyPolySuppLePred16 N P, IsMvpolyPolySuppLePred16 N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact coeff_abs_le_lem_8 (fun i => by simpa using hP.2 i) N s
    · exact coeff_abs_le_lem_8 (fun i => by simpa using hQ.2 i) N s
  have hsupp : ∀ j, (![IsMvpolyPolySuppLePred16 N P, IsMvpolyPolySuppLePred16 N Q] j).support.card ≤ e + 1 := by
    intro j
    fin_cases j <;> exact (card_supp_le_lem_4 N _).trans (by simp; omega)
  have hK₁ := mvpoly_poly_finrank_le_lem_6 ![IsMvpolyPolySuppLePred16 N P, IsMvpolyPolySuppLePred16 N Q] one_pos h_step_hyp_40776 hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, h_ne_zero_hyp_1758, hL⟩ : ∃ L : ℝ, L ≤ b + 1 ∧
      (N : ℝ) * Height.logHeight ![x, 1] - L * finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with val_fld_4070 | h_le_hyp_1950
    · refine ⟨0, by positivity, ?_⟩
      rw [val_fld_4070]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, h_step_hyp_49904, hs₀⟩, ⟨m₁, hm₁, h_step_hyp_7010, hs₁⟩⟩ :=
      nat_deg_le_of_coprime_lem hpq hP hQ h_le_hyp_1950 (mvpoly_poly_coeff_le_lem_168 le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, h_step_hyp_9292, hs₂⟩, ⟨m₃, h_le_hyp_13718, h_step_hyp_8638, hs₃⟩⟩ :=
      nat_deg_le_of_coprime_lem hpq hP hQ h_le_hyp_1950 (f := X ^ 0) (mvpoly_poly_coeff_le_lem_168 (Nat.zero_le _))
    have h_nat_deg_eq_hyp_30 : abelianHeightsDef_740 e H₀ * (1 + 1) = B := hB
    rw [h_nat_deg_eq_hyp_30] at h_step_hyp_49904 hs₀ h_step_hyp_7010 hs₁ h_step_hyp_9292 hs₂ h_step_hyp_8638 hs₃
    have h_step_hyp_46810 : B ^ 3 * B ≤ B ^ 4 := le_of_eq (by ring)
    let A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => IsMvpolyPolySuppLePred16 (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have h_exists_hyp_300 : ∀ j s, ∃ z : ℤ, |z| ≤ ((B ^ 4 : ℕ) : ℤ) ∧
        (z : ℚ) = ((m₀ * m₁ * m₂ * m₃ : ℕ) : ℚ) * (A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact coeff_abs_le_lem_8 (coeff_prod_eq_of_mvpoly_poly_lem hs₀.2 (coprime_nat_deg_abs_le_lem h_step_hyp_7010 h_step_hyp_9292 h_step_hyp_8638) h_step_hyp_46810 (by ring)) _ s
      · exact coeff_abs_le_lem_8 (coeff_prod_eq_of_mvpoly_poly_lem hs₁.2 (coprime_nat_deg_abs_le_lem h_step_hyp_49904 h_step_hyp_9292 h_step_hyp_8638) h_step_hyp_46810 (by ring)) _ s
      · exact coeff_abs_le_lem_8 (coeff_prod_eq_of_mvpoly_poly_lem hs₂.2 (coprime_nat_deg_abs_le_lem h_step_hyp_49904 h_step_hyp_7010 h_step_hyp_8638) h_step_hyp_46810 (by ring)) _ s
      · exact coeff_abs_le_lem_8 (coeff_prod_eq_of_mvpoly_poly_lem hs₃.2 (coprime_nat_deg_abs_le_lem h_step_hyp_49904 h_step_hyp_7010 h_step_hyp_9292) h_step_hyp_46810 (by ring)) _ s
    have h_step_hyp_40732 : ∀ j, (A j).support.card ≤ e + 1 := fun j => (card_supp_le_lem_4 _ _).trans (by omega)
    have hK₂ := mvpoly_poly_finrank_le_lem_6 A (by positivity) h_exists_hyp_300 h_step_hyp_40732 F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2 + log ((b : ℝ) + 1), ?_,
      abelian_heights_prop_of_mvpoly_poly_lem_58 hp hq (M := N - 1) (A := A) (fun a => deg_tot_deg_le_of_mvpoly_poly_lem_6 _ _) hK₂ ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
      have h2 := Real.log_two_lt_d9
      norm_num at h2
      linarith
    rw [Fin.forall_fin_two]
    constructor
    · have h := congrArg (aeval x) h₀
      simp only [map_add, map_mul, map_pow, aeval_X] at h
      rw [show N - 1 + N = 2 * N - 1 by omega]
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mvpoly_poly_eq_of_nat_deg_lem_18 hc₀, mvpoly_poly_eq_of_nat_deg_lem_18 he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mvpoly_poly_eq_of_nat_deg_lem_18 hc₁, mvpoly_poly_eq_of_nat_deg_lem_18 he₁, h]
      simp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (abs_le_lem_2106 hd (log_height_le_of_discr_finrank_lem hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
    have h3 : (0 : ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith

theorem nat_deg_abs_le_of_coprime_lem_2 {p q : ℚ[X]} {e H : ℕ} (hpq : IsCoprime p q) (hp : AbelianHeightsNs242 p e H)
    (hq : AbelianHeightsNs242 q e H) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤
      IsAbelianHeightsLePred68 e H := by
  obtain ⟨mp, hmp, h_step_hyp_50302, h_step_hyp_57490⟩ := hp
  obtain ⟨mvpolyPolyMvpolyDef_106, matrix_linear_iff_lem_194, h_step_hyp_5352, h_exp_le_hyp_120⟩ := hq
  have hc0 : ((mp * mvpolyPolyMvpolyDef_106 : ℕ) : ℚ) ≠ 0 := by positivity
  have hpd : (C ((mp : ℕ) : ℚ) * p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have h_step_hyp_9328 : (C ((mvpolyPolyMvpolyDef_106 : ℕ) : ℚ) * q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have h_le_hyp_2190 : AbelianHeightsNs144 (C ((mp * mvpolyPolyMvpolyDef_106 : ℕ) : ℚ) * p) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ h_step_hyp_57490.1), fun i => ?_⟩
    obtain ⟨z, hz, deriv_card_coeff_prop_lem⟩ := coeff_prod_eq_of_mvpoly_poly_lem (D := mp * mvpolyPolyMvpolyDef_106) h_step_hyp_57490.2 h_step_hyp_5352 le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact deriv_card_coeff_prop_lem⟩
  have h_eq_hyp_6798 : AbelianHeightsNs144 (C ((mp * mvpolyPolyMvpolyDef_106 : ℕ) : ℚ) * q) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (h_step_hyp_9328 ▸ h_exp_le_hyp_120.1), fun i => ?_⟩
    obtain ⟨z, hz, deriv_card_coeff_prop_lem⟩ := coeff_prod_eq_of_mvpoly_poly_lem (D := mp * mvpolyPolyMvpolyDef_106) h_exp_le_hyp_120.2 h_step_hyp_50302 le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact deriv_card_coeff_prop_lem⟩
  have hu : IsUnit (C ((mp * mvpolyPolyMvpolyDef_106 : ℕ) : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF : algebraMap ℚ F ((mp * mvpolyPolyMvpolyDef_106 : ℕ) : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have h := nat_deg_abs_le_of_coprime_lem ((isCoprime_mul_unit_left hu p q).mpr hpq) h_le_hyp_2190 h_eq_hyp_6798 F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h

end Corollaries
