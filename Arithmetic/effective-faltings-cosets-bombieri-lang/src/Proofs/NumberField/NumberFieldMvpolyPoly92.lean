module
public import Proofs.NumberField.NumberFieldPolyMatrix25
public import Proofs.NumberField.NumberFieldMvpolyPolyLe42

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_8158 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (auxDef_12330 e (H * H) * 2) ^ 4 + 1

theorem aux_le_lem_6039 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    auxDef_8158 e H ≤ auxDef_8158 e' H' := by
  have hb := aux_le_lem_5183 he (Nat.mul_le_mul hH hH)
  unfold auxDef_8158
  gcongr

theorem computable_lem_630 : Primrec₂ auxDef_8158 := by
  have aux_sym_5406 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have h_step_45267 : Primrec fun p : ℕ × ℕ => p.2 * p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => auxDef_12330 p.1 (p.2 * p.2) :=
    computable_lem_97.comp Primrec.fst h_step_45267
  have ha : Primrec fun p : ℕ × ℕ => (2 * (p.1 + 1)) ^ 2 * (p.2 * p.2) :=
    Primrec.nat_mul.comp (aux_sym_5406.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) h_step_45267
  have hc : Primrec fun p : ℕ × ℕ => (4 * (p.1 + 1)) ^ 2 * (auxDef_12330 p.1 (p.2 * p.2) * 2) ^ 4 :=
    Primrec.nat_mul.comp (aux_sym_5406.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (aux_sym_5406.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)

private def aux_sym_5556 (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma aux_sym_7265 (n : ℕ) (f : ℚ[X]) : (aux_sym_5556 n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma mvpoly_alg_hom_eq_of_poly_lem_3 {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (aux_sym_5556 n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), aux_sym_5556]
  simp [Algebra.smul_def]

private lemma mvpoly_finset_eq_of_poly_lem_2 (n : ℕ) (f : ℚ[X]) :
    aux_sym_5556 n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

private lemma card_le_of_poly_lem_5 (n : ℕ) (f : ℚ[X]) : (aux_sym_5556 n f).support.card ≤ n + 1 := by
  classical
  have hsub : (aux_sym_5556 n f).support ⊆ (Finset.range (n + 1)).image
      fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i) := by
    rw [mvpoly_finset_eq_of_poly_lem_2]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma coeff_le_of_poly_lem_5 {f : ℚ[X]} {D Hc : ℕ}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * f.coeff i) (n : ℕ) (s : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * (aux_sym_5556 n f).coeff s := by
  rw [mvpoly_finset_eq_of_poly_lem_2, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∃ i ∈ Finset.range (n + 1), Finsupp.single 0 i + Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t : Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩

private lemma coeff_lem_17 {c : ℚ[X]} {m k D B K Hc : ℕ}
    (hc : ∀ i, ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ (z : ℚ) = (Polynomial.C (m : ℚ) * c).coeff i) (hk : k ≤ K)
    (h_step_41356 : K * B ≤ Hc) (hD : D = k * m) (i : ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * c.coeff i := by
  obtain ⟨z, hz, aux_sym_1439⟩ := hc i
  refine ⟨k * z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k : ℤ) * |z| ≤ K * B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast h_step_41356
  · push_cast
    rw [aux_sym_1439, coeff_C_mul, hD]
    push_cast
    ring

private lemma poly_lem_174 {n k : ℕ} (hn : n ≤ k) : AuxNs1823 ((X : ℚ[X]) ^ n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp

private lemma mvpoly_alg_hom_of_poly_lem_2 {F : Type} [Field F] [CharZero F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (x : F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![aux_sym_5556 N p, aux_sym_5556 N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [mvpoly_alg_hom_eq_of_poly_lem_3 hp, mvpoly_alg_hom_eq_of_poly_lem_3 hq]

private lemma aux_le_lem_9030 {H h d K L N : ℝ} (hd : 0 < d) (aux_sym_10764 : H ≤ K * d + N * h)
    (hlo : N * h - L * d ≤ H) : |H / d - N * (h / d)| ≤ max K L := by
  have e : H / d - N * (h / d) = (H - N * h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith

private lemma aux_lem_1237 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![aux_sym_5556 N p, aux_sym_5556 N q] j))) 1) ≤ K * finrank ℚ F) (x : F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K * finrank ℚ F + N * Height.logHeight ![x, 1] := by
  have hom : ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![aux_sym_5556 N p, aux_sym_5556 N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (aux_sym_7265 N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have aux_sym_6589 := mvpoly_alg_hom_of_poly_lem_2 hp hq x
  rw [aux_sym_6589] at h
  linarith

private lemma log_le_of_number_field_lem_26 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N M : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA : ∀ a, (A a).IsHomogeneous M) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K * finrank ℚ F) {x : F}
    (hrel : ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k) ^ (M + N)) :
    N * Height.logHeight ![x, 1] - (log 2 + K) * finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom : ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have aux_sym_6589 := mvpoly_alg_hom_of_poly_lem_2 hp hq x
  have hv' := congrFun aux_sym_6589
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![aux_sym_5556 N p, aux_sym_5556 N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [aux_sym_6589] at h
  have hB : 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith

private lemma aux_le_lem_3335 {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a * b * c ≤ B ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))

private lemma poly_aeval_le_of_number_field_lem {P Q : ℚ[X]} {e H₀ : ℕ} (hpq : IsCoprime P Q) (hP : AuxNs1823 P e H₀)
    (hQ : AuxNs1823 Q e H₀) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree : ℕ) : ℝ) * ht x| ≤
      (((2 * (e + 1)) ^ 2 * H₀ + (4 * (e + 1)) ^ 2 * (auxDef_12330 e H₀ * 2) ^ 4 + 1 : ℕ) : ℝ) := by
  set N := max P.natDegree Q.natDegree with h_step_50861
  have hp : P.natDegree ≤ N := le_max_left _ _
  have hq : Q.natDegree ≤ N := le_max_right _ _
  have hNe : N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, auxDef_12330 e H₀ * 2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2 * (e + 1)) ^ 2 * H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4 * (e + 1)) ^ 2 * B ^ 4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have h_step_36023 : ∀ j s, ∃ z : ℤ, |z| ≤ (H₀ : ℤ) ∧
      (z : ℚ) = ((1 : ℕ) : ℚ) * (![aux_sym_5556 N P, aux_sym_5556 N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact coeff_le_of_poly_lem_5 (fun i => by simpa using hP.2 i) N s
    · exact coeff_le_of_poly_lem_5 (fun i => by simpa using hQ.2 i) N s
  have hsupp : ∀ j, (![aux_sym_5556 N P, aux_sym_5556 N Q] j).support.card ≤ e + 1 := by
    intro j
    fin_cases j <;> exact (card_le_of_poly_lem_5 N _).trans (by simp; omega)
  have hK₁ := mvpoly_finrank_le_of_number_field_lem_4 ![aux_sym_5556 N P, aux_sym_5556 N Q] one_pos h_step_36023 hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, h_step_47151, hL⟩ : ∃ L : ℝ, L ≤ b + 1 ∧
      (N : ℝ) * Height.logHeight ![x, 1] - L * finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with aux_sym_6804 | h_step_7190
    · refine ⟨0, by positivity, ?_⟩
      rw [aux_sym_6804]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, h_step_44164, hs₀⟩, ⟨m₁, hm₁, h_step_6143, hs₁⟩⟩ :=
      poly_le_lem_16 hpq hP hQ h_step_7190 (poly_lem_174 le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, h_step_8168, hs₂⟩, ⟨m₃, h_step_49666, h_step_7601, hs₃⟩⟩ :=
      poly_le_lem_16 hpq hP hQ h_step_7190 (f := X ^ 0) (poly_lem_174 (Nat.zero_le _))
    have h_step_45557 : auxDef_12330 e H₀ * (1 + 1) = B := hB
    rw [h_step_45557] at h_step_44164 hs₀ h_step_6143 hs₁ h_step_8168 hs₂ h_step_7601 hs₃
    have h_step_41356 : B ^ 3 * B ≤ B ^ 4 := le_of_eq (by ring)
    let A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => aux_sym_5556 (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have h_step_35536 : ∀ j s, ∃ z : ℤ, |z| ≤ ((B ^ 4 : ℕ) : ℤ) ∧
        (z : ℚ) = ((m₀ * m₁ * m₂ * m₃ : ℕ) : ℚ) * (A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact coeff_le_of_poly_lem_5 (coeff_lem_17 hs₀.2 (aux_le_lem_3335 h_step_6143 h_step_8168 h_step_7601) h_step_41356 (by ring)) _ s
      · exact coeff_le_of_poly_lem_5 (coeff_lem_17 hs₁.2 (aux_le_lem_3335 h_step_44164 h_step_8168 h_step_7601) h_step_41356 (by ring)) _ s
      · exact coeff_le_of_poly_lem_5 (coeff_lem_17 hs₂.2 (aux_le_lem_3335 h_step_44164 h_step_6143 h_step_7601) h_step_41356 (by ring)) _ s
      · exact coeff_le_of_poly_lem_5 (coeff_lem_17 hs₃.2 (aux_le_lem_3335 h_step_44164 h_step_6143 h_step_8168) h_step_41356 (by ring)) _ s
    have h_step_35988 : ∀ j, (A j).support.card ≤ e + 1 := fun j => (card_le_of_poly_lem_5 _ _).trans (by omega)
    have hK₂ := mvpoly_finrank_le_of_number_field_lem_4 A (by positivity) h_step_35536 h_step_35988 F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2 + log ((b : ℝ) + 1), ?_,
      log_le_of_number_field_lem_26 hp hq (M := N - 1) (A := A) (fun a => aux_sym_7265 _ _) hK₂ ?_⟩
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
      rw [mvpoly_alg_hom_eq_of_poly_lem_3 hc₀, mvpoly_alg_hom_eq_of_poly_lem_3 he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mvpoly_alg_hom_eq_of_poly_lem_3 hc₁, mvpoly_alg_hom_eq_of_poly_lem_3 he₁, h]
      simp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (aux_le_lem_9030 hd (aux_lem_1237 hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
    have h3 : (0 : ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith

theorem poly_aeval_le_of_number_field_lem_2 {p q : ℚ[X]} {e H : ℕ} (hpq : IsCoprime p q) (hp : AuxNs2898 p e H)
    (hq : AuxNs2898 q e H) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤
      auxDef_8158 e H := by
  obtain ⟨mp, hmp, h_step_44528, h_step_50881⟩ := hp
  obtain ⟨aux_sym_3042, aux_sym_1714, h_step_4706, h_step_43684⟩ := hq
  have hc0 : ((mp * aux_sym_3042 : ℕ) : ℚ) ≠ 0 := by positivity
  have hpd : (C ((mp : ℕ) : ℚ) * p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have h_step_8192 : (C ((aux_sym_3042 : ℕ) : ℚ) * q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have h_step_8033 : AuxNs1823 (C ((mp * aux_sym_3042 : ℕ) : ℚ) * p) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ h_step_50881.1), fun i => ?_⟩
    obtain ⟨z, hz, aux_sym_1439⟩ := coeff_lem_17 (D := mp * aux_sym_3042) h_step_50881.2 h_step_4706 le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact aux_sym_1439⟩
  have h_step_39029 : AuxNs1823 (C ((mp * aux_sym_3042 : ℕ) : ℚ) * q) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (h_step_8192 ▸ h_step_43684.1), fun i => ?_⟩
    obtain ⟨z, hz, aux_sym_1439⟩ := coeff_lem_17 (D := mp * aux_sym_3042) h_step_43684.2 h_step_44528 le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact aux_sym_1439⟩
  have hu : IsUnit (C ((mp * aux_sym_3042 : ℕ) : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF : algebraMap ℚ F ((mp * aux_sym_3042 : ℕ) : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have h := poly_aeval_le_of_number_field_lem ((isCoprime_mul_unit_left hu p q).mpr hpq) h_step_8033 h_step_39029 F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h

end AuxNs3019
