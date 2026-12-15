module
public import Proofs.ArtinGalois.ArtinGaloisNs1060PrimeSpectrumAbs
public import Proofs.ArtinGalois.ArtinGaloisSpreadNs6MvpolyPolyPrime
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060.ArtinGaloisSpreadNs6

open IsDedekindDomain NumberField
open scoped WithZero

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

def mvpolyPolyPrimeSpectrumDef (w : HeightOneSpectrum (𝓞 L)) (g : ℕ) :
    Subring (MvPolynomial (Fin g) L) where
  carrier := {P | ∀ d, w.valuation L (P.coeff d) ≤ 1}
  mul_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_mul]
    refine Valuation.map_sum_le _ fun x _ => ?_
    rw [map_mul]; exact mul_le_one' (ha _) (hb _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (ha d) (hb d))
  zero_mem' d := by simp
  neg_mem' {a} ha d := by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact ha d

theorem coeff_val_iff_of_mvpoly_poly_lem (w : HeightOneSpectrum (𝓞 L)) {P : MvPolynomial (Fin g) L} :
    P ∈ mvpolyPolyPrimeSpectrumDef w g ↔ ∀ d, w.valuation L (P.coeff d) ≤ 1 := Iff.rfl

section Spread

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) {m : ℕ} (s : K) (b : Fin m → K)

theorem artin_galois_mem_of_val_lem_42 {c : L} (hc : w.valuation L c ≤ 1) :
    algebraMap L K c ∈ primeSpectrumDef_60 w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))

theorem artin_galois_mem_lem_370 (i : Fin g) : u i ∈ primeSpectrumDef_60 w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem artin_galois_mem_lem_1070 : s⁻¹ ∈ primeSpectrumDef_60 w u s b :=
  Subring.subset_closure (Or.inl (Or.inr rfl))

theorem mvpoly_poly_mem_lem_204 (k : Fin m) : b k ∈ primeSpectrumDef_60 w u s b :=
  Subring.subset_closure (Or.inr ⟨k, rfl⟩)

theorem mvpoly_poly_mem_lem_246 {P : MvPolynomial (Fin g) L} (hP : P ∈ mvpolyPolyPrimeSpectrumDef w g) :
    MvPolynomial.aeval u P ∈ primeSpectrumDef_60 w u s b :=
  mvpoly_poly_mem_lem_62 w u _ (fun _ hc => artin_galois_mem_of_val_lem_42 w u s b hc)
    (artin_galois_mem_lem_370 w u s b) P hP

theorem mvpoly_poly_mem_lem_138 (S T : MvPolynomial (Fin g) L) (hT : T ∈ mvpolyPolyPrimeSpectrumDef w g)
    (val_fld_2864 : MvPolynomial.aeval u T ≠ 0) :
    (MvPolynomial.aeval u S)⁻¹ ∈ primeSpectrumDef_60 w u (MvPolynomial.aeval u (S * T)) b := by
  have e : (MvPolynomial.aeval u S)⁻¹ =
      (MvPolynomial.aeval u (S * T))⁻¹ * MvPolynomial.aeval u T := by
    rw [map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864, mul_one]
  rw [e]
  exact mul_mem (artin_galois_mem_lem_1070 w u _ b) (mvpoly_poly_mem_lem_246 w u _ b hT)

end Spread

section Fraction

def ArtinGaloisSpreadNs8 (A : Subring K) (x : K) : Prop := ∃ r ∈ A, ∃ s ∈ A, s ≠ 0 ∧ x * s = r

variable {A : Subring K}

theorem ArtinGaloisSpreadNs8.matrix_linear_prop_lem_36 {x : K} (hx : x ∈ A) : ArtinGaloisSpreadNs8 A x :=
  ⟨x, hx, 1, one_mem _, one_ne_zero, mul_one x⟩

theorem ArtinGaloisSpreadNs8.add {x y : K} (hx : ArtinGaloisSpreadNs8 A x) (hy : ArtinGaloisSpreadNs8 A y) :
    ArtinGaloisSpreadNs8 A (x + y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_hyp_1960, core_arithmetic_eq_lem_9086⟩ := hy
  refine ⟨r * s' + r' * s, add_mem (mul_mem hr hs') (mul_mem hr' hs), s * s', mul_mem hs hs',
    mul_ne_zero hs0 h_ne_zero_hyp_1960, ?_⟩
  rw [← hxs, ← core_arithmetic_eq_lem_9086]; ring

theorem ArtinGaloisSpreadNs8.mul {x y : K} (hx : ArtinGaloisSpreadNs8 A x) (hy : ArtinGaloisSpreadNs8 A y) :
    ArtinGaloisSpreadNs8 A (x * y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_hyp_1960, core_arithmetic_eq_lem_9086⟩ := hy
  refine ⟨r * r', mul_mem hr hr', s * s', mul_mem hs hs', mul_ne_zero hs0 h_ne_zero_hyp_1960, ?_⟩
  rw [← hxs, ← core_arithmetic_eq_lem_9086]; ring

theorem ArtinGaloisSpreadNs8.core_arithmetic_eq_lem_90 {x : K} (hx : ArtinGaloisSpreadNs8 A x) : ArtinGaloisSpreadNs8 A x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [inv_zero]; exact ArtinGaloisSpreadNs8.matrix_linear_prop_lem_36 (zero_mem _)
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  have hr0 : r ≠ 0 := by rw [← hxs]; exact mul_ne_zero hx0 hs0
  refine ⟨s, hs, r, hr, hr0, ?_⟩
  rw [← hxs]; field_simp

theorem ArtinGaloisSpreadNs8.core_arithmetic_prop_lem_8 {ι : Type} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, ArtinGaloisSpreadNs8 A (f i)) :
    ArtinGaloisSpreadNs8 A (∑ i ∈ t, f i) :=
  Finset.sum_induction f (ArtinGaloisSpreadNs8 A) (fun _ _ => ArtinGaloisSpreadNs8.add)
    (ArtinGaloisSpreadNs8.matrix_linear_prop_lem_36 (zero_mem _)) hf

end Fraction

section Primitive

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (O : ValuationSubring K)

theorem mvpoly_poly_ne_zero_lem_208 (hu : AlgebraicIndependent L u) {P : MvPolynomial (Fin g) L}
    (hP1 : ∃ d, w.valuation L (P.coeff d) = 1) : MvPolynomial.aeval u P ≠ 0 := by
  intro h
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.mp hu (by rw [h, map_zero])
  obtain ⟨d, hd⟩ := hP1
  simp [hP0] at hd

theorem coeff_val_exists_of_mvpoly_poly_lem (hO : IsPrimeSpectrumPropPred20 w u O)
    (h_step_hyp_48764 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) {P : MvPolynomial (Fin g) L}
    (hP : P ∈ mvpolyPolyPrimeSpectrumDef w g) (hP0 : MvPolynomial.aeval u P ≠ 0)
    (hinv : (MvPolynomial.aeval u P)⁻¹ ∈ O) : ∃ d, w.valuation L (P.coeff d) = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have hQ : MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) ∈ O := by
    rw [hO]; intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, hπ]
    have hle := mvpoly_poly_prime_spectrum_le_lem (lt_of_le_of_ne (hP d) (coeff_ne_zero_of_val_lem d))
    calc (WithZero.exp (-1 : ℤ))⁻¹ * w.valuation L (P.coeff d)
        ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := mul_le_mul_right hle _
      _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
  have hmem : (algebraMap L K π)⁻¹ ∈ O := by
    have e : (algebraMap L K π)⁻¹ = MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) *
        (MvPolynomial.aeval u P)⁻¹ := by
      rw [map_mul, MvPolynomial.aeval_C, map_inv₀, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
    rw [e]; exact mul_mem hQ hinv
  rw [← map_inv₀, h_step_hyp_48764, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem artin_galois_prop_of_mvpoly_poly_lem_390 (hO : IsPrimeSpectrumPropPred20 w u O)
    (h_step_hyp_48764 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {P Q : MvPolynomial (Fin g) L}
    (hP : P ∈ mvpolyPolyPrimeSpectrumDef w g) (hP1 : ∃ d, w.valuation L (P.coeff d) = 1)
    (hQ : Q ∈ mvpolyPolyPrimeSpectrumDef w g) (h_step_hyp_9322 : ∃ d, w.valuation L (Q.coeff d) = 1) :
    ∃ d, w.valuation L ((P * Q).coeff d) = 1 := by
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_dvd_hyp_206 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine coeff_val_exists_of_mvpoly_poly_lem w u O hO h_step_hyp_48764 hπ (mul_mem hP hQ) ?_ ?_
  · rw [map_mul]
    exact mul_ne_zero (mvpoly_poly_ne_zero_lem_208 w u hu hP1) (mvpoly_poly_ne_zero_lem_208 w u hu h_step_hyp_9322)
  · rw [map_mul, mul_inv]
    exact mul_mem (mvpoly_poly_mem_lem_198 u w π O hO nat_deg_lt_fld_2 h_dvd_hyp_206 hrank P hP hP1)
      (mvpoly_poly_mem_lem_198 u w π O hO nat_deg_lt_fld_2 h_dvd_hyp_206 hrank Q hQ h_step_hyp_9322)

theorem prod_mem_of_mvpoly_poly_lem_24 (hO : IsPrimeSpectrumPropPred20 w u O)
    (h_step_hyp_48764 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin g) L)
    (hf : ∀ i ∈ t, f i ∈ mvpolyPolyPrimeSpectrumDef w g ∧ ∃ d, w.valuation L ((f i).coeff d) = 1) :
    (∏ i ∈ t, f i) ∈ mvpolyPolyPrimeSpectrumDef w g ∧
      ∃ d, w.valuation L ((∏ i ∈ t, f i).coeff d) = 1 :=
  Finset.prod_induction f
    (fun P => P ∈ mvpolyPolyPrimeSpectrumDef w g ∧ ∃ d, w.valuation L (P.coeff d) = 1)
    (fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      artin_galois_prop_of_mvpoly_poly_lem_390 w u O hO h_step_hyp_48764 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩)
    ⟨one_mem _, ⟨0, by simp⟩⟩ hf

theorem mvpoly_poly_coeff_exists_lem_42 (hO : IsPrimeSpectrumPropPred20 w u O) (hu : AlgebraicIndependent L u)
    {y : K} (hy : y ∈ IntermediateField.adjoin L (Set.range u)) (h_mem_hyp_2612 : y ∈ O) :
    ∃ S p : MvPolynomial (Fin g) L, S ∈ mvpolyPolyPrimeSpectrumDef w g ∧
      (∃ d, w.valuation L (S.coeff d) = 1) ∧ p ∈ mvpolyPolyPrimeSpectrumDef w g ∧
      y * MvPolynomial.aeval u S = MvPolynomial.aeval u p := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) L) a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have artin_galois_eq_lem_9628 : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  obtain ⟨c, s₀, hc, rfl, hs₀, hs₁⟩ := mvpoly_poly_coeff_exists_lem_76 w s hs0
  have h_le_hyp_15204 : algebraMap L K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [map_mul, MvPolynomial.aeval_C] at artin_galois_eq_lem_9628 hy'
  have h_mvpoly_poly_ne_zero_hyp_16 : MvPolynomial.aeval u s₀ ≠ 0 := right_ne_zero_of_mul artin_galois_eq_lem_9628
  have he : y * MvPolynomial.aeval u s₀ = MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) := by
    rw [hy', map_mul, MvPolynomial.aeval_C, map_inv₀]; field_simp
  refine ⟨s₀, _, hs₀, hs₁, ?_, he⟩
  have hmem : MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) ∈ O := by
    rw [← he]; exact mul_mem h_mem_hyp_2612 ((hO s₀).2 hs₀)
  exact (hO _).1 hmem

theorem mvpoly_poly_exists_of_coeff_lem_6 (hO : IsPrimeSpectrumPropPred20 w u O)
    (h_step_hyp_48764 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) (f : Polynomial K) (hf : f.Monic)
    (hfc : ∀ i, f.coeff i ∈ IntermediateField.adjoin L (Set.range u) ∧ f.coeff i ∈ O) {x : K}
    (hx : f.eval x = 0) :
    ∃ (S : MvPolynomial (Fin g) L) (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ mvpolyPolyPrimeSpectrumDef w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧
      P.Monic ∧ (∀ i, P.coeff i ∈ mvpolyPolyPrimeSpectrumDef w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * x) = 0 := by
  classical
  set n := f.natDegree
  choose s p hs hs1 hp he using fun i : Fin n =>
    mvpoly_poly_coeff_exists_lem_42 w u O hO hu (hfc i).1 (hfc i).2
  obtain ⟨hS, hS1⟩ := prod_mem_of_mvpoly_poly_lem_24 w u O hO h_step_hyp_48764 hπ hrank hu Finset.univ s
    (fun i _ => ⟨hs i, hs1 i⟩)
  let Q : Fin n → MvPolynomial (Fin g) L :=
    fun i => p i * (∏ j ∈ Finset.univ.erase i, s j) * (∏ j, s j) ^ (n - i - 1)
  have hQ : ∀ i, Q i ∈ mvpolyPolyPrimeSpectrumDef w g := fun i =>
    mul_mem (mul_mem (hp i) (prod_mem fun j _ => hs j)) (pow_mem hS _)
  have hQe : ∀ i : Fin n,
      MvPolynomial.aeval u (Q i) = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
    intro i
    have hi := i.2
    have hni : n - (i : ℕ) = (n - i - 1) + 1 := by omega
    have h_ne_zero_hyp_1246 : MvPolynomial.aeval u (∏ j, s j) =
        MvPolynomial.aeval u (s i) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j) := by
      rw [map_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.aeval u (s j))
        (Finset.mem_univ i)).symm
    calc MvPolynomial.aeval u (Q i)
        = MvPolynomial.aeval u (p i) * (∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by
          simp only [Q, map_mul, map_pow, map_prod]
      _ = f.coeff i * (MvPolynomial.aeval u (s i) *
            ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by rw [← he i]; ring
      _ = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
          rw [← h_ne_zero_hyp_1246]; conv_rhs => rw [hni, pow_succ]
          ring
  let T := mvpolyPolyPrimeSpectrumDef w g
  let P₁ : Polynomial T :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (⟨Q i, hQ i⟩ : T) * Polynomial.X ^ (i : ℕ)
  have hP₁ : P₁.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  refine ⟨∏ j, s j, P₁.map T.subtype, hS, hS1, hP₁.map _, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (P₁.coeff i).2
  have hfx : f.eval x = x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul, add_comm,
      Fin.sum_univ_eq_sum_range (fun i => f.coeff i * x ^ i)]
  rw [Polynomial.map_map, Polynomial.eval_map]
  simp only [P₁, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hc : ∀ i : Fin n, ((MvPolynomial.aeval u).toRingHom.comp T.subtype) ⟨Q i, hQ i⟩ =
      MvPolynomial.aeval u (Q i) := fun i => rfl
  simp only [hc, hQe]
  generalize MvPolynomial.aeval u (∏ j, s j) = σ
  calc (σ * x) ^ n + ∑ i : Fin n, f.coeff i * σ ^ (n - i) * (σ * x) ^ (i : ℕ)
      = σ ^ n * (x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ)) := by
        rw [mul_add, Finset.mul_sum, mul_pow]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : σ ^ n = σ ^ (n - i) * σ ^ (i : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel i.2.le]
        rw [h, mul_pow]; ring
    _ = 0 := by rw [← hfx, hx, mul_zero]

end Primitive

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060.ArtinGaloisSpreadNs6
