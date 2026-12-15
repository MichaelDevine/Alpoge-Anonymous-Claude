import Proofs.CoreArithmetic.ArtinGaloisNs780
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticTypeclass2
import Proofs.CoreArithmetic.ArtinGaloisNs780PolynomialRingsNs712
import Proofs.CoreArithmetic.ArtinGaloisNs780ArtinGaloisLe
import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs780

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304


namespace ArtinGaloisNs340

def mk (a : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_9110 (a : ℝ) (n : ℤ) : matrixLinearDef_900 (mk a n) = a := by simp [matrixLinearDef_900, mk]

theorem artin_galois_ne_zero_lem_282 (a : ℝ) (n : ℤ) : IsPolynomialRingsIffPred48 (mk a n) = n := by simp [IsPolynomialRingsIffPred48, mk]

theorem artin_galois_eq_lem_10274 (γ : Γ) (h : γ ≠ 0) : γ = mk (matrixLinearDef_900 γ) (IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem artin_galois_eq_lem_122 (a b : ℝ) (m n : ℤ) : mk a m * mk b n = mk (a + b) (m + n) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex ((a, -m) + (b, -n)) = toLex (a + b, -(m + n))
  simp only [Prod.mk_add_mk, neg_add]

theorem artin_galois_iff_lem_638 (a : ℝ) (n m : ℤ) : mk a n ^ m = mk (m * a) (m * n) := by
  simp only [mk, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 2
  show toLex (m • (a, -n)) = _
  simp [zsmul_eq_mul]

theorem artin_galois_iff_lem_20 (a b : ℝ) (m n : ℤ) : mk a m ≤ mk b n ↔ a < b ∨ a = b ∧ n ≤ m := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem exp_norm_eq_lem : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl

theorem ideal_val_iff_of_fin_place_lem (γ : Γ) (h : matrixLinearDef_900 γ = 0) : γ ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 γ := by
  by_cases h0 : γ = 0
  · subst h0; simp [IsPolynomialRingsIffPred48]
  rw [artin_galois_eq_lem_10274 γ h0, h, exp_norm_eq_lem, artin_galois_iff_lem_20, artin_galois_ne_zero_lem_282]
  simp

theorem abs_ne_zero_lem_18 {γ : Γ} (h : γ ≤ 1) : matrixLinearDef_900 γ ≤ 0 := by
  by_cases h0 : γ = 0
  · subst h0; simp [matrixLinearDef_900]
  rw [artin_galois_eq_lem_10274 γ h0, exp_norm_eq_lem, artin_galois_iff_lem_20] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem artin_galois_ne_zero_lem_170 {γ : Γ} (h0 : γ ≠ 0) (h1 : matrixLinearDef_900 γ = 0) (h2 : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  rw [artin_galois_eq_lem_10274 γ h0, h1, h2, exp_norm_eq_lem]

theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  rw [artin_galois_eq_lem_10274 a ha, artin_galois_eq_lem_10274 b hb, artin_galois_eq_lem_122, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]

theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  rw [artin_galois_eq_lem_10274 a ha, artin_galois_eq_lem_10274 b hb, artin_galois_eq_lem_122, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110]

theorem artin_galois_lt_lem_596 {γ γ' : Γ} (len : ℝ) (hg0 : γ ≠ 0) (h1 : IsPolynomialRingsIffPred48 γ' = -IsPolynomialRingsIffPred48 γ)
    (h2 : matrixLinearDef_900 γ' = matrixLinearDef_900 γ - len * IsPolynomialRingsIffPred48 γ) (h3 : γ ≤ 1 ↔ γ' ≤ 1) (h : γ < 1) : γ' < 1 := by
  refine lt_of_le_of_ne (h3.1 h.le) fun he => ?_
  have hl : matrixLinearDef_900 γ' = 0 := by rw [he, exp_norm_eq_lem, artin_galois_eq_lem_9110]
  have ho : IsPolynomialRingsIffPred48 γ' = 0 := by rw [he, exp_norm_eq_lem, artin_galois_ne_zero_lem_282]
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 γ = 0 := by omega
  have hlg : matrixLinearDef_900 γ = 0 := by rw [matrix_linear_eq_lem_1488] at h2; simp at h2; linarith
  exact (ne_of_lt h) (artin_galois_ne_zero_lem_170 hg0 hlg matrix_linear_eq_lem_1488)

end ArtinGaloisNs340

namespace ArtinGaloisNs340

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]

theorem artin_galois_exists_lem_4 {u : Valuation F Γ} (hu : Place (PadicAlgCl 2) u) (r : PadicAlgCl 2) :
    u (algebraMap (PadicAlgCl 2) F r) ≤ 1 :=
  (ideal_val_iff_of_fin_place_lem _ (hu.1 _)).2 (hu.2 r).ge

theorem abs_le_lem_342 {u : Valuation F Γ} (hu : Place (PadicAlgCl 2) u) {g : F} (hg : g ≠ 0)
    (h : IsPolynomialRingsIffPred48 (u g) = 0) : u g = 1 := by
  rw [artin_galois_eq_lem_10274 _ ((Valuation.ne_zero_iff u).2 hg), hu.1, h, exp_norm_eq_lem]

theorem primeDef_174 {D : Derivation (PadicAlgCl 2) F F} (hF : IsDerivNormExistsPred D) {u : Valuation F Γ}
    (hu : Place (PadicAlgCl 2) u) {π : F} (hπ : IsPolynomialRingsIffPred48 (u π) = 1) (g : F) (hg : D g ≠ 0) :
    IsPolynomialRingsIffPred48 (u g) - 1 ≤ IsPolynomialRingsIffPred48 (u (D g)) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have nat_deg_lt_fld_2 : π ≠ 0 := by rintro rfl; simp [IsPolynomialRingsIffPred48] at hπ
  have h_step_hyp_43568 : u π = mk 0 1 := by rw [artin_galois_eq_lem_10274 _ ((Valuation.ne_zero_iff u).2 nat_deg_lt_fld_2), hu.1, hπ]
  set k := IsPolynomialRingsIffPred48 (u g) with hk
  have h_step_hyp_2964 : u g = mk 0 k := by rw [artin_galois_eq_lem_10274 _ ((Valuation.ne_zero_iff u).2 hg0), hu.1]
  set h := g * π ^ (-k) with hh
  have h_step_hyp_40394 : u h = 1 := by
    rw [hh, map_mul, map_zpow₀, h_step_hyp_2964, h_step_hyp_43568, artin_galois_iff_lem_638, artin_galois_eq_lem_122, exp_norm_eq_lem]
    simp
  have h_step_hyp_60666 : u (D h) ≤ 1 := hF.reg u hu h h_step_hyp_40394.le
  have h_step_hyp_10542 : u (D π) ≤ 1 := hF.reg u hu π (by rw [h_step_hyp_43568, exp_norm_eq_lem, artin_galois_iff_lem_20]; simp)
  have hgh : g = h * π ^ k := by
    rw [hh, mul_assoc, ← zpow_add₀ nat_deg_lt_fld_2]; simp
  have coreArithmeticDef_2274 : π * D g = (k : F) * h * π ^ k * D π + π * π ^ k * D h := by
    rw [hgh, Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ nat_deg_lt_fld_2]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
  have hpk : u (π ^ k) = u g := by rw [map_zpow₀, h_step_hyp_43568, artin_galois_iff_lem_638, h_step_hyp_2964]; simp
  have h_cont_hyp_248 : u (k : F) ≤ 1 := by
    rw [show (k : F) = algebraMap (PadicAlgCl 2) F (k : PadicAlgCl 2) by simp]
    exact artin_galois_exists_lem_4 hu _
  have hle : u (π * D g) ≤ u g := by
    rw [coreArithmeticDef_2274]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_mul, h_step_hyp_40394, hpk]
      calc u (k : F) * 1 * u g * u (D π) ≤ 1 * 1 * u g * 1 := by gcongr
        _ = u g := by simp
    · rw [map_mul, map_mul, hpk]
      calc u π * u g * u (D h) ≤ 1 * u g * 1 := by
            gcongr
            rw [h_step_hyp_43568, exp_norm_eq_lem, artin_galois_iff_lem_20]; simp
        _ = u g := by simp
  have h_eq_hyp_986 : u (D g) = mk 0 (IsPolynomialRingsIffPred48 (u (D g))) := by
    have := artin_galois_eq_lem_10274 _ ((Valuation.ne_zero_iff u).2 hg)
    rwa [hu.1] at this
  rw [map_mul, h_step_hyp_43568, h_eq_hyp_986, h_step_hyp_2964, artin_galois_eq_lem_122, artin_galois_iff_lem_20] at hle
  rcases hle with h1 | ⟨_, h1⟩
  · simp at h1
  · omega

theorem nat_deg_val_le_lem_2 {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : CoreArithmeticNs228 D z c)
    (a ρ x y : PadicAlgCl 2) (hxy : ‖x‖ ≤ ‖y‖) :
    H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F y) := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (norm_le_zero_iff.mp (by simpa using hxy))
  have h1 : H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hx)
  have h2 : H.v a ρ (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  rw [artin_galois_eq_lem_10274 _ h1, artin_galois_eq_lem_10274 _ h2, H.real, H.real, H.norm, H.norm, artin_galois_iff_lem_20]
  rcases (Real.log_le_log (norm_pos_iff.2 hx) hxy).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

variable {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}

theorem artin_galois_eq_lem_7012 (hF : IsDerivNormExistsPred D) {base base' : Set F} (hb : base ⊆ base')
    {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base' T) (e : Σ x, (N.S x).Dir)
    (h : A.IsFinrankNatDegLePred base' (N.src e) ((N.S e.1).w e.2)) : (N.S e.1).WittSubspaceNs64 base e.2 := by
  obtain ⟨P, hP, hw⟩ := h
  have matrix_linear_eq_lem_8968 : ∀ b ∈ P, Place (PadicAlgCl 2) ((A.H (N.src e).1).u b) := fun b hb =>
    ((A.H (N.src e).1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl 2) F :=
    { carrier := {g | ∀ b ∈ P, (A.H (N.src e).1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      add_mem' := fun {x y} hx hy b hb =>
        (Valuation.map_add _ _ _).trans (max_le (hx b hb) (hy b hb))
      algebraMap_mem' := fun r b hb => artin_galois_exists_lem_4 (matrix_linear_eq_lem_8968 b hb) r }
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩,
    fun g hg => ⟨fun b hb => ?_, fun b hb => ?_, hw g hg⟩⟩
  · exact (ideal_val_iff_of_fin_place_lem _ ((matrix_linear_eq_lem_8968 b hb).1 g)).2 ((hP b hb).2 g (hb' hg)).ge
  · by_cases hg0 : g = 0
    · simp [hg0]
    rw [map_inv₀, abs_le_lem_342 (matrix_linear_eq_lem_8968 b hb) hg0 ((hP b hb).2 g (hb' hg)), inv_one]
  · exact hF.reg _ (matrix_linear_eq_lem_8968 b hb) g (hg b hb)
  · rw [(N.convex_measure_eq_lem_4730 e).2.1]
    exact (A.H (N.src e).1).matrix_linear_mem_lem_64 _ b g (hP b hb).1 (hg b hb)
where hb' {g : F} (hg : g ∈ base) : g ∈ base' := hb hg

end
end ArtinGaloisNs340

namespace ArtinGaloisNs340
section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F
section matrix_linear_dvd_of_ideal_prime_lem
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem matrixDef_726 (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem mvpoly_poly_coeff_eq_lem_178 (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, matrixDef_726, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, matrixDef_726, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, matrixDef_726, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, matrixDef_726, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, matrixDef_726, norm_neg, pow_zero, mul_one] at this

theorem norm_eq_lem_36 (w : Valuation F Γ) (hN : FinPlaceDetStruct K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - ι r) = w (ι m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push_neg at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w (ι r) ≤ w (ι 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem poly_norm_eq_lem (w : Valuation F Γ) (hN : FinPlaceDetStruct K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, matrixDef_726]
    | cons r s ih =>
      obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := ih
      obtain ⟨m', h_le_hyp_4530, h_eq_hyp_7292⟩ := norm_eq_lem_36 w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, mvpoly_poly_coeff_eq_lem_178, norm_mul, h_le_hyp_4530, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [matrix_linear_eq_zero_lem_508, h_eq_hyp_7292]
  obtain ⟨m, h_eq_hyp_8490, h2'⟩ := mvpoly_poly_tot_deg_le_lem_206 P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, matrixDef_726, norm_mul, h_eq_hyp_8490]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem witt_subspace_prop_lem_326 (w : Valuation F Γ) (hN : FinPlaceDetStruct K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ PolynomialRingsNs106 K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := poly_norm_eq_lem w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [matrixDef_726, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [matrixDef_726, one_pow, mul_one] at this
    rw [hm]; exact this
end matrix_linear_dvd_of_ideal_prime_lem

end
end ArtinGaloisNs340

namespace ArtinGaloisNs340

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2}
  {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}

theorem artin_galois_prop_lem_572 {sum_eq_lem_2612 : (F → F) → Set F} {base' : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (hF : IsDerivNormExistsPred D) (hT : ∀ σ, sum_eq_lem_2612 ((A.H σ.1).δ σ.2) ⊆ T σ) (N : CoreArithmeticCatNs A base' T)
    (e : Σ x, (N.S x).Dir) (h : A.IsCoreArithmeticExistsPred140 (T (N.src e)) (N.src e) ((N.S e.1).w e.2)) :
    (N.S e.1).PolynomialRingsNs84 (sum_eq_lem_2612 ((N.S e.1).δ e.2)) 0 e.2 := by
  obtain ⟨hIn, hT'⟩ := h
  obtain ⟨matrix_linear_eq_lem_8968, hπ⟩ := (A.H (N.src e).1).place (N.src e).2 hIn
  refine ⟨(A.H (N.src e).1).u (N.src e).2, matrix_linear_eq_lem_8968.1, matrix_linear_eq_lem_8968.2, fun g hg => ⟨fun h0 => ?_, ?_⟩,
    fun g => ?_, ?_⟩
  · exact (ideal_val_iff_of_fin_place_lem _ (matrix_linear_eq_lem_8968.1 _)).1 (hF.reg _ matrix_linear_eq_lem_8968 g ((ideal_val_iff_of_fin_place_lem _ (matrix_linear_eq_lem_8968.1 _)).2 h0))
  · have := primeDef_174 hF matrix_linear_eq_lem_8968 hπ g hg
    omega
  · rw [(N.convex_measure_eq_lem_4730 e).2.1]
    exact ((A.H (N.src e).1).centre _ g hIn).1
  · rw [(N.convex_measure_eq_lem_4730 e).2.1]
    exact fun g hg => ⟨(hT' g (hT _ hg)).1, (hT' g (hT _ hg)).2.1⟩

def artinGaloisDef_132 (hF : IsDerivNormExistsPred D) {base base' : Set F} (hb : base ⊆ base') {sum_eq_lem_2612 : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, sum_eq_lem_2612 ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : CoreArithmeticCatNs A base' T) : Complex 2 (PadicAlgCl 2) F D base sum_eq_lem_2612 where
  V := N.V
  finite := N.finite
  root := N.root
  S := N.S
  Edge := N.Edge
  symm := N.symm
  kinds := fun x d => by
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (artin_galois_eq_lem_7012 hF hb N ⟨x, d⟩ h))
    · exact Or.inr (Or.inr ⟨0, le_rfl, artin_galois_prop_lem_572 hF hT N ⟨x, d⟩ h⟩)
  edge := fun e e' hE => by
    obtain ⟨hs, len, hlen, hg⟩ := N.edge e e' hE
    have h1 := (N.convex_measure_eq_lem_4730 e).2.1
    have h2 := (N.convex_measure_eq_lem_4730 e').2.1
    refine ⟨by rw [h1, h2, hs], len, hlen, fun g hg' => hg g (hT _ ?_)⟩
    rw [h1] at hg'
    exact hg'
  conn := N.conn

theorem artin_galois_exists_lem_1030 {base base' : Set F} (hb : base ⊆ base') {sum_eq_lem_2612 : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, sum_eq_lem_2612 ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : CoreArithmeticCatNs A base' T) (u : Valuation F Γ) (hu : Place (PadicAlgCl 2) u)
    (hbu : ∃ g ∈ base, IsPolynomialRingsIffPred48 (u g) ≠ 0) : ∃ x d, CoreArithmeticNs2162 2 (PadicAlgCl 2) (sum_eq_lem_2612 ((N.S x).δ d)) ((N.S x).w d)
      ((N.S x).δ d) u := by
  obtain ⟨g, hg, matrix_linear_eq_lem_1488⟩ := hbu
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, matrix_linear_eq_lem_1488⟩
  have core_arithmetic_eq_lem_15176 : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have matrix_linear_eq_lem_8968 := ((A.H i).place a hIn).1
  have hg0 : g ≠ 0 := by rintro rfl; simp [IsPolynomialRingsIffPred48] at matrix_linear_eq_lem_1488
  have h_step_hyp_13270 : IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0 := by
    intro h0
    have h1 := abs_le_lem_342 matrix_linear_eq_lem_8968 hg0 h0
    have h2 : u g ≤ 1 := (hiff g).2 h1.le
    have h3 : u g⁻¹ ≤ 1 := (hiff g⁻¹).2 (by rw [map_inv₀, h1, inv_one])
    have h4 : 0 ≤ IsPolynomialRingsIffPred48 (u g) := (ideal_val_iff_of_fin_place_lem _ (hu.1 _)).1 h2
    have h5 : 0 ≤ IsPolynomialRingsIffPred48 (u g⁻¹) := (ideal_val_iff_of_fin_place_lem _ (hu.1 _)).1 h3
    have core_arithmetic_eq_lem_23628 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
    rw [artin_galois_eq_lem_10274 _ ((Valuation.ne_zero_iff u).2 hg0), artin_galois_eq_lem_10274 _ ((Valuation.ne_zero_iff u).2
      (inv_ne_zero hg0)), artin_galois_eq_lem_122, exp_norm_eq_lem] at core_arithmetic_eq_lem_23628
    have h7 := congrArg IsPolynomialRingsIffPred48 core_arithmetic_eq_lem_23628
    rw [artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282] at h7
    omega
  obtain ⟨e, artin_galois_eq_lem_7136, IsTensorLiouvillePropPred10⟩ := N.marks i a hIn ⟨g, hb hg, h_step_hyp_13270⟩
  have hδ : (N.S e.1).δ e.2 = (A.H i).δ a := by rw [(N.convex_measure_eq_lem_4730 e).2.1, artin_galois_eq_lem_7136]
  have h_mem_hyp_3566 := (N.convex_measure_eq_lem_4730 e).1
  rw [artin_galois_eq_lem_7136] at h_mem_hyp_3566
  refine ⟨e.1, e.2, ?_⟩
  rw [hδ]
  refine ⟨fun g hg => ⟨fun hw => (hiff g).2 ((IsTensorLiouvillePropPred10.2 g (hT (i, a) hg)).2.1 hw),
    fun c hc hlt => (IsTensorLiouvillePropPred10.2 g (hT (i, a) hg)).2.2 c hc (core_arithmetic_eq_lem_15176.lt_one_iff_lt_one.1 hlt)⟩, ?_⟩
  intro g c hc hlt
  obtain ⟨t', ht', hnorm⟩ := ((A.H i).centre a g hIn).2 c hc (core_arithmetic_eq_lem_15176.lt_one_iff_lt_one.1 hlt)
  refine ⟨t', core_arithmetic_eq_lem_15176.lt_one_iff_lt_one.2 ht', ?_⟩
  rw [(A.H i).IsAbelianHeightsLePred24 a c, ← map_sub, show ((2 : ℕ) : F) = algebraMap (PadicAlgCl 2) F ((2 : ℕ) : PadicAlgCl 2) from (map_natCast _ 2).symm,
    ← map_mul, ← map_mul]
  refine h_mem_hyp_3566.2.2 _ _ fun ρ _ => nat_deg_val_le_lem_2 (A.H i).toCoreArithmeticNs228 a ρ _ _ ?_
  rw [norm_mul]
  exact hnorm

def matrix_linear_prop_of_matrix_lem (hF : IsDerivNormExistsPred D) {base base' : Set F} (hb : base ⊆ base') {sum_eq_lem_2612 : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, sum_eq_lem_2612 ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : CoreArithmeticCatNs A base' T) : Core (artinGaloisDef_132 hF hb hT N) where
  core := N.core
  up := N.up
  coreArithmeticDef_2112 := N.coreArithmeticDef_2112
  height := N.height
  side := fun e e' hE => by
    rcases N.side e e' hE with h | h | ⟨h1, h2, h3, _, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
  full := fun g hg h hh hD => N.full g (hb hg) h (hb hh) hD
  marks := fun u hu hbu => artin_galois_exists_lem_1030 hb hT N u hu hbu

end

theorem artin_galois_not_lem_32 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    {c : PadicAlgCl 2} (hw : w ∈ PolynomialRingsNs106 (PadicAlgCl 2) (algebraMap (PadicAlgCl 2) F c)) : False := by
  have h := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
    simp
  have h2 := Finset.le_sup (f := fun n => w (algebraMap (PadicAlgCl 2) F
    ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← h] at h2
  simp [Polynomial.coeff_X_one, Polynomial.coeff_C] at h2

end ArtinGaloisNs340

namespace ArtinGaloisNs340

def lam {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : CoreArithmeticNs212 2 (PadicAlgCl 2) F D) (s t : F) (k : ℕ) : ℝ :=
  matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 s) - k * max 0 (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t))

def WittSubspaceNs904 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : CoreArithmeticNs212 2 (PadicAlgCl 2) F D) (t : F) : Prop :=
  S.polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : PadicAlgCl 2, ¬ S.polynomial_rings_lt_lem_158 (t - algebraMap (PadicAlgCl 2) F c) < 1

theorem artin_galois_le_of_norm_lem_2 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T) (x : N.V)
    (c c' : PadicAlgCl 2) (h : ‖c‖ ≤ ‖c'‖) :
    (N.S x).polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F c) ≤ (N.S x).polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F c') := by
  refine abs_ne_zero_lem_330 (N.S x) (N.up x) ?_
  exact (N.convex_measure_eq_lem_4730 ⟨x, N.up x⟩).1.2.2 _ _ fun ρ _ =>
    nat_deg_val_le_lem_2 (A.H (N.src ⟨x, N.up x⟩).1).toCoreArithmeticNs228 _ ρ _ _ h

theorem artin_galois_lt_of_norm_lem {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T) (x : N.V)
    (m : PadicAlgCl 2) (hm : ‖m‖ < 1) :
    (N.S x).polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F m) < 1 := by
  have h2 : (0 : ℝ) < ‖(2 : PadicAlgCl 2)‖ := norm_pos_iff.2 two_ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h2 hm
  have hle := artin_galois_le_of_norm_lem_2 N x (m ^ k) 2 (by rw [norm_pow]; exact hk.le)
  have hs := (N.S x).small
  replace hs : (N.S x).polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F 2) < 1 := by
    rw [map_ofNat]; simpa using hs
  have deriv_coeff_nat_deg_le_lem_6 : (N.S x).polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F m) ^ k < 1 := by
    rw [← map_pow, ← map_pow]; exact lt_of_le_of_lt hle hs
  by_contra hc
  exact (not_lt.2 (one_le_pow_of_one_le' (not_lt.1 hc) k)) deriv_coeff_nat_deg_le_lem_6

theorem artin_galois_prop_lem_302 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T) (x : N.V) :
    FinPlaceDetStruct (PadicAlgCl 2) (N.S x).polynomial_rings_lt_lem_158 := by
  intro c c'
  refine ⟨fun h => ?_, artin_galois_le_of_norm_lem_2 N x c c'⟩
  by_contra hlt'
  have hlt : ‖c'‖ < ‖c‖ := lt_of_not_ge hlt'
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hm : ‖c' / c‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hc)]; exact hlt
  have h1 := artin_galois_lt_of_norm_lem N x _ hm
  have hw : (N.S x).polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
  have e : algebraMap (PadicAlgCl 2) F c' =
      algebraMap (PadicAlgCl 2) F (c' / c) * algebraMap (PadicAlgCl 2) F c := by
    rw [← map_mul, div_mul_cancel₀ _ hc]
  rw [e, map_mul] at h
  have := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hw)
  rw [one_mul] at this
  exact absurd h (not_le.2 this)

theorem artin_galois_le_of_norm_lem {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : MatrixLinearNs52 l D)
    {s : A.I × PadicAlgCl 2} {w : Valuation F Γ} (hR : A.ConvexMeasureNs108 s w) {x y : PadicAlgCl 2}
    (h : ‖x‖ ≤ ‖y‖) : w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
  hR.2.2 _ _ fun ρ _ => nat_deg_val_le_lem_2 (A.H s.1).toCoreArithmeticNs228 s.2 ρ x y h

theorem artin_galois_lt_of_norm_lem_2 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    (hs : ∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1)
    {x y : PadicAlgCl 2} (h : ‖x‖ < ‖y‖) :
    w (algebraMap (PadicAlgCl 2) F x) < w (algebraMap (PadicAlgCl 2) F y) := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg x))
  have h1 : ‖x / y‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hy)]; exact h
  have h2 : w (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  have e : algebraMap (PadicAlgCl 2) F x =
      algebraMap (PadicAlgCl 2) F (x / y) * algebraMap (PadicAlgCl 2) F y := by
    rw [← map_mul, div_mul_cancel₀ _ hy]
  rw [e, map_mul]
  calc _ < 1 * w (algebraMap (PadicAlgCl 2) F y) :=
        mul_lt_of_lt_one_left (zero_lt_iff.2 h2) (hs _ h1) |>.trans_eq (one_mul _).symm
    _ = _ := one_mul _

theorem artin_galois_lt_lem_412 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  rw [artin_galois_eq_lem_10274 γ h, ← zpow_natCast, artin_galois_iff_lem_638, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]

theorem poly_supp_coeff_exists_lem_4 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hn
  exact (not_lt.2 (mul_le_mul_of_nonneg_right (not_lt.1 hn) zero_le)) h

theorem poly_supp_coeff_exists_lem_2 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F}
    (hx : IsPolynomialRingsIffPred48 (w x) ≠ 0) {R : Polynomial (PadicAlgCl 2)} (hR : R ≠ 0) :
    ∃ i ∈ R.support, w (Polynomial.aeval x R - algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) <
      w (algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) := by
  have hx0 : w x ≠ 0 := by
    intro h
    rw [h] at hx
    exact hx (by simp [IsPolynomialRingsIffPred48])
  have coeff_ne_zero_of_val_lem : ∀ n ∈ R.support, w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n) ≠ 0 := by
    intro n hn
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2
      ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 hn))) (pow_ne_zero _ hx0)
  have matrix_linear_eq_lem_1488 : ∀ n ∈ R.support,
      IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n)) = n * IsPolynomialRingsIffPred48 (w x) := by
    intro n hn
    have ha := (Valuation.ne_zero_iff w).2
      ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 (Polynomial.mem_support_iff.1 hn))
    rw [map_mul, map_pow, artin_galois_ne_zero_lem_252 ha (pow_ne_zero _ hx0), h0, artin_galois_lt_lem_412 hx0, zero_add]
  obtain ⟨i, hi, hmax⟩ := R.support.exists_max_image
    (fun n => w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n))
    (Polynomial.support_nonempty.2 hR)
  refine ⟨i, hi, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    ← Finset.sum_erase_eq_sub hi]
  refine Valuation.map_sum_lt w (coeff_ne_zero_of_val_lem i hi) fun n hn => lt_of_le_of_ne
    (hmax n (Finset.mem_of_mem_erase hn)) fun he => (Finset.ne_of_mem_erase hn) ?_
  have := congrArg IsPolynomialRingsIffPred48 he
  rw [matrix_linear_eq_lem_1488 n (Finset.mem_of_mem_erase hn), matrix_linear_eq_lem_1488 i hi] at this
  exact_mod_cast mul_right_cancel₀ hx this

theorem mvpoly_poly_coeff_lt_lem_24 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    w (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0)) < 1 := by
  have e : MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0) =
      ∑ m ∈ B.support.erase 0,
        algebraMap (PadicAlgCl 2) F (B.coeff m) * m.prod fun k n => x k ^ n := by
    nth_rewrite 1 [B.as_sum]
    rw [map_sum]
    simp only [MvPolynomial.aeval_monomial]
    by_cases h0 : (0 : Fin 3 →₀ ℕ) ∈ B.support
    · rw [Finset.sum_erase_eq_sub h0, Finsupp.prod_zero_index, mul_one]
    · have : B.coeff 0 = 0 := by simpa using h0
      rw [this, map_zero, sub_zero, Finset.erase_eq_of_notMem h0]
  rw [e]
  refine Valuation.map_sum_lt w one_ne_zero fun m hm => ?_
  have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 hm0
  have hp : w (m.prod fun k n => x k ^ n) < 1 := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hk, map_mul, map_prod]
    have h1 : ∏ j ∈ m.support.erase k, w (x j ^ m j) ≤ 1 :=
      Finset.prod_le_one fun j _ => by rw [map_pow]; exact pow_le_one' (hx j).le _
    have h2 : w (x k ^ m k) < 1 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hk)
      rw [hn, pow_succ, map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (hx k).le _)) (hx k)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle _ (hB m))) hp

theorem mvpoly_poly_le_lem_100 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    (matrix_linear_le_lem_796 : ∀ c : PadicAlgCl 2, ‖c‖ = 1 → w (algebraMap (PadicAlgCl 2) F c) = 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {A B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 ∧
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B -
      algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0)) < 1 := by
  have hA' := mvpoly_poly_coeff_lt_lem_24 w hle hx hA
  have hB' := mvpoly_poly_coeff_lt_lem_24 w hle hx hB
  have hb : w (algebraMap (PadicAlgCl 2) F (B.coeff 0)) = 1 := matrix_linear_le_lem_796 _ hB0
  have h_ne_zero_hyp_872 : w (MvPolynomial.aeval x B) = 1 :=
    (Valuation.map_eq_of_sub_lt w (by rwa [hb])).trans hb
  have h_ne_zero_hyp_916 : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, map_zero] at h_ne_zero_hyp_872
    exact zero_ne_one h_ne_zero_hyp_872
  have polynomial_rings_eq_lem_496 : B.coeff 0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hB0
    exact zero_ne_one hB0
  have h_ne_zero_hyp_44 : algebraMap (PadicAlgCl 2) F (B.coeff 0) ≠ 0 := (map_ne_zero _).2 polynomial_rings_eq_lem_496
  have ha : w (algebraMap (PadicAlgCl 2) F (A.coeff 0)) ≤ 1 := hle _ (hA 0)
  refine ⟨?_, ?_⟩
  · rw [map_div₀, h_ne_zero_hyp_872, div_one]
    have e : MvPolynomial.aeval x A = (MvPolynomial.aeval x A -
        algebraMap (PadicAlgCl 2) F (A.coeff 0)) + algebraMap (PadicAlgCl 2) F (A.coeff 0) := by
      ring
    rw [e]
    exact Valuation.map_add_le w hA'.le ha
  · have e : MvPolynomial.aeval x A / MvPolynomial.aeval x B -
        algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0) =
        ((MvPolynomial.aeval x A - algebraMap (PadicAlgCl 2) F (A.coeff 0)) *
          algebraMap (PadicAlgCl 2) F (B.coeff 0) - algebraMap (PadicAlgCl 2) F (A.coeff 0) *
          (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0))) /
        (MvPolynomial.aeval x B * algebraMap (PadicAlgCl 2) F (B.coeff 0)) := by
      rw [map_div₀]
      field_simp
      ring
    rw [e, map_div₀, map_mul, h_ne_zero_hyp_872, hb, mul_one, div_one]
    refine Valuation.map_sub_lt w ?_ ?_
    · rw [map_mul, hb, mul_one]
      exact hA'
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hB'

theorem poly_coeff_le_of_supp_lem {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : CoreArithmeticNs228 D z c)
    {a ρ : PadicAlgCl 2} (hρ : ConvexMeasureNs1540 c a ρ) (P : Polynomial (PadicAlgCl 2)) {n : ℕ}
    (hn : n ∈ P.support) : H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n)) ≤
      H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) := by
  rw [H.matrix_linear_dvd_of_ideal_prime_lem a ρ hρ P]
  exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n))) hn

theorem poly_le_of_coeff_lem {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : CoreArithmeticNs228 D z c)
    {a ρ : PadicAlgCl 2} (hρ : ConvexMeasureNs1540 c a ρ) (P : Polynomial (PadicAlgCl 2)) (t : PadicAlgCl 2)
    (h : ∀ n, ‖P.coeff n‖ ≤ ‖t‖) : H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F t) := by
  rw [H.matrix_linear_dvd_of_ideal_prime_lem a ρ hρ P]
  exact Finset.sup_le fun n _ => nat_deg_val_le_lem_2 H a ρ _ _ (h n)

theorem artin_galois_eq_lem_854 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F} (hx : w x ≠ 0)
    {p : PadicAlgCl 2} (hp : p ≠ 0) (n : ℕ) :
    IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl 2) F p * x ^ n)) = n * IsPolynomialRingsIffPred48 (w x) := by
  have ha := (Valuation.ne_zero_iff w).2 ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hp)
  rw [map_mul, map_pow, artin_galois_ne_zero_lem_252 ha (pow_ne_zero _ hx), h0, artin_galois_lt_lem_412 hx, zero_add]

theorem artin_galois_prop_of_poly_norm_lem {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl 2) F c)) = 0)
    (hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y))
    {z g u : F} {a u0 c : PadicAlgCl 2} {P Q : Polynomial (PadicAlgCl 2)}
    (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (w (z - algebraMap (PadicAlgCl 2) F a)) ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : g * Polynomial.aeval z Q = u * Polynomial.aeval z P)
    (hu0 : w (u - algebraMap (PadicAlgCl 2) F u0) < 1) (hu : w u = 1)
    (hc1 : w (algebraMap (PadicAlgCl 2) F c) = 1)
    (hc : w (g - algebraMap (PadicAlgCl 2) F c) < 1) :
    ∃ i ∈ (Polynomial.taylor a P).support,
      ‖c - u0 * (Polynomial.taylor a P).coeff i / (Polynomial.taylor a Q).coeff i‖ < 1 := by
  set x := z - algebraMap (PadicAlgCl 2) F a with hx
  have hx0 : w x ≠ 0 := fun h => matrix_linear_eq_lem_1488 (by rw [h]; simp [IsPolynomialRingsIffPred48])
  have ht : ∀ R : Polynomial (PadicAlgCl 2),
      Polynomial.aeval z R = Polynomial.aeval x (Polynomial.taylor a R) := by
    intro R
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
    simp [hx]
  have hP' : Polynomial.taylor a P ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  have hQ' : Polynomial.taylor a Q ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  obtain ⟨i, hi, hPi⟩ := poly_supp_coeff_exists_lem_2 w h0 matrix_linear_eq_lem_1488 hP'
  obtain ⟨j, hj, h_step_hyp_55480⟩ := poly_supp_coeff_exists_lem_2 w h0 matrix_linear_eq_lem_1488 hQ'
  have hp0 := Polynomial.mem_support_iff.1 hi
  have polynomial_rings_eq_lem_1442 := Polynomial.mem_support_iff.1 hj
  rw [ht P, ht Q] at e
  set p := (Polynomial.taylor a P).coeff i with hp
  set q := (Polynomial.taylor a Q).coeff j with hq
  set MvpolyPolyStruct20 := Polynomial.aeval x (Polynomial.taylor a P) with hPx
  set h_mvpoly_poly_eq_hyp_28 := Polynomial.aeval x (Polynomial.taylor a Q) with hQx
  have h_step_hyp_25710 : w MvpolyPolyStruct20 = w (algebraMap (PadicAlgCl 2) F p * x ^ i) := Valuation.map_eq_of_sub_lt w hPi
  have h_eq_hyp_7032 : w h_mvpoly_poly_eq_hyp_28 = w (algebraMap (PadicAlgCl 2) F q * x ^ j) := Valuation.map_eq_of_sub_lt w h_step_hyp_55480
  have hw0 : w (algebraMap (PadicAlgCl 2) F u0) = 1 := by
    rw [← hu]
    exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap, hu]; exact hu0)
  have hg1 : w g = 1 := by
    rw [← hc1]
    exact Valuation.map_eq_of_sub_lt w (by rwa [hc1])
  have h_eq_hyp_9068 : w (algebraMap (PadicAlgCl 2) F p * x ^ i) =
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    have h := congrArg w e
    rw [map_mul, map_mul, hg1, hu, one_mul, one_mul, h_step_hyp_25710, h_eq_hyp_7032] at h
    exact h.symm
  obtain rfl : j = i := by
    have h := congrArg IsPolynomialRingsIffPred48 h_eq_hyp_9068
    rw [artin_galois_eq_lem_854 w h0 hx0 hp0, artin_galois_eq_lem_854 w h0 hx0 polynomial_rings_eq_lem_1442] at h
    exact_mod_cast (mul_right_cancel₀ matrix_linear_eq_lem_1488 h).symm
  have hm0 : w (algebraMap (PadicAlgCl 2) F q * x ^ j) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 polynomial_rings_eq_lem_1442)) (pow_ne_zero _ hx0)
  have hpos := zero_lt_iff.2 hm0
  have h_step_hyp_52730 : algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j =
      algebraMap (PadicAlgCl 2) F c * (algebraMap (PadicAlgCl 2) F q * x ^ j - h_mvpoly_poly_eq_hyp_28) +
      (algebraMap (PadicAlgCl 2) F c - g) * h_mvpoly_poly_eq_hyp_28 + (g * h_mvpoly_poly_eq_hyp_28 - u * MvpolyPolyStruct20) +
      (u - algebraMap (PadicAlgCl 2) F u0) * MvpolyPolyStruct20 +
      algebraMap (PadicAlgCl 2) F u0 * (MvpolyPolyStruct20 - algebraMap (PadicAlgCl 2) F p * x ^ j) := by
    rw [map_sub, map_mul, map_mul]
    ring
  have hlt : w (algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j) <
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    rw [h_step_hyp_52730, e, sub_self, add_zero]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_) ?_
    · rw [map_mul, hc1, one_mul, Valuation.map_sub_swap]
      exact h_step_hyp_55480
    · rw [map_mul, h_eq_hyp_7032, Valuation.map_sub_swap]
      exact mul_lt_of_lt_one_left hpos hc
    · rw [map_mul, h_step_hyp_25710, h_eq_hyp_9068]
      exact mul_lt_of_lt_one_left hpos hu0
    · rw [map_mul, hw0, one_mul, ← h_eq_hyp_9068]
      exact hPi
  rw [map_mul, map_mul] at hlt
  have h1 := poly_supp_coeff_exists_lem_4 hlt
  have h2 : ‖c * q - u0 * p‖ < ‖q‖ := by
    by_contra hn
    exact (not_lt.2 (hle _ _ (not_lt.1 hn))) h1
  refine ⟨j, hi, ?_⟩
  have e2 : c - u0 * p / q = (c * q - u0 * p) / q := by field_simp
  rw [e2, norm_div, div_lt_one (norm_pos_iff.2 polynomial_rings_eq_lem_1442)]
  exact h2

theorem norm_exists_lem_216 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : MatrixLinearNs52 l D)
    (hA : A.ConvexMeasureNs1206) (s : A.I × PadicAlgCl 2) (g : F) :
    ∃ S : Finset (PadicAlgCl 2), ∀ w : Valuation F Γ, A.ConvexMeasureNs108 s w →
      (∀ c : PadicAlgCl 2, IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl 2) F c)) = 0) →
      (∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1) →
      (∀ h, w h ≤ 1 → ∃ c : PadicAlgCl 2, w (h - algebraMap (PadicAlgCl 2) F c) < 1) →
      w g ≤ 1 → ∀ c : PadicAlgCl 2, w (g - algebraMap (PadicAlgCl 2) F c) < 1 →
      ∃ c' ∈ S, ‖c - c'‖ < 1 ∧ w (g - algebraMap (PadicAlgCl 2) F c') < 1 := by
  classical
  obtain ⟨η, Φ, hE, h_has_deriv_hyp_4, h_prod_le_hyp_18⟩ := hA s.1
  have h_step_hyp_21172 : A.z s.1 ≠ 0 := fun h => hE.free (h ▸ isAlgebraic_zero)
  have hPz : ∀ R : Polynomial (PadicAlgCl 2), R ≠ 0 → Polynomial.aeval (A.z s.1) R ≠ 0 :=
    fun R hR h => hE.free ⟨R, hR, h⟩
  by_cases hg : g = 0
  · refine ⟨{0}, fun w hR _ hs _ _ c hc => ⟨0, Finset.mem_singleton_self _, ?_, ?_⟩⟩
    · rw [sub_zero]
      by_contra hn
      have h1 := artin_galois_le_of_norm_lem A hR (x := 1) (y := c) (by simpa using not_lt.1 hn)
      rw [hg, zero_sub, Valuation.map_neg] at hc
      rw [map_one, map_one] at h1
      exact (lt_irrefl _) (lt_of_le_of_lt h1 hc)
    · simp [hg]
  obtain ⟨P, Q, -, hP0, h_ne_zero_hyp_604, hu, hu'⟩ := h_prod_le_hyp_18 g hg
  obtain ⟨A1, WittSubspaceNs1172, hA1, hB1, h_ne_zero_hyp_238, he1⟩ := hu
  obtain ⟨A2, SchemesCurvesNs650, hA2, val_fld_2436, h_le_hyp_7676, matrix_linear_eq_lem_6442⟩ := hu'
  refine ⟨insert 0 ((Polynomial.taylor s.2 P).support.image fun i => A1.coeff 0 / WittSubspaceNs1172.coeff 0 *
    (Polynomial.taylor s.2 P).coeff i / (Polynomial.taylor s.2 Q).coeff i), ?_⟩
  intro w hR h0 hs hres hg1 c hc
  have hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
    fun x y h => artin_galois_le_of_norm_lem A hR h
  have h_val_hyp_138 : ∀ x : PadicAlgCl 2, ‖x‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F x) ≤ 1 :=
    fun x h => by simpa using hle x 1 (by simpa using h)
  have matrix_linear_le_lem_796 : ∀ x : PadicAlgCl 2, ‖x‖ = 1 → w (algebraMap (PadicAlgCl 2) F x) = 1 :=
    fun x h => le_antisymm (h_val_hyp_138 x h.le) (by simpa using hle 1 x (by simp [h]))
  by_cases hc1 : ‖c‖ < 1
  · refine ⟨0, Finset.mem_insert_self _ _, by simpa using hc1, ?_⟩
    rw [map_zero, sub_zero]
    have e : g = (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F c := by ring
    rw [e]
    exact Valuation.map_add_lt w hc (hs c hc1)
  have hwc : w (algebraMap (PadicAlgCl 2) F c) = 1 := by
    have h1 : w 1 ≤ w (algebraMap (PadicAlgCl 2) F c) := by simpa using hle 1 c (by simpa using hc1)
    have matrix_linear_mem_lem_2216 : w g = w (algebraMap (PadicAlgCl 2) F c) :=
      Valuation.map_eq_of_sub_lt w (lt_of_lt_of_le (by simpa using hc) h1)
    refine matrix_linear_le_lem_796 c (le_antisymm (not_lt.1 fun h => ?_) (by simpa using hc1))
    have h2 := artin_galois_lt_of_norm_lem_2 hs (x := 1) (y := c) (by simpa using h)
    rw [map_one, map_one, ← matrix_linear_mem_lem_2216] at h2
    exact (not_lt.2 hg1) h2
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ : ∃ ρ, ConvexMeasureNs1540 (A.c s.1) s.2 ρ := by
    by_contra hn
    have h1 := hR.2.2 1 0 fun ρ hρ => absurd ⟨ρ, hρ⟩ hn
    simp at h1
  have hodd := hR.2.1
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2)) ≠ 0 := fun h => by
    rw [h] at hodd
    simp at hodd
  have polynomial_rings_lt_lem_106 : ‖s.2‖ < 1 := by
    rcases hR.1 with h | h
    · exact h.1
    · simp [h]
  have hza : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) < 1 := by
    have h1 : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) ≤ w 1 := hR.2.2 _ _ fun ρ hρ => by
      have e : A.z s.1 - algebraMap (PadicAlgCl 2) F s.2 = Polynomial.aeval
          ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
          (Polynomial.C ρ * Polynomial.X) := by
        simp [mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
      rw [e, ← map_one (algebraMap (PadicAlgCl 2) F)]
      refine poly_le_of_coeff_lem (A.H s.1).toCoreArithmeticNs228 hρ _ 1 fun n => ?_
      rw [Polynomial.coeff_C_mul_X]
      split_ifs
      · simpa using hρ.2.2.1.le
      · simp
    rw [map_one] at h1
    refine lt_of_le_of_ne h1 fun he => ?_
    rw [he] at hodd
    simp [exp_norm_eq_lem, artin_galois_ne_zero_lem_282] at hodd
  have matrix_linear_eq_lem_13028 : w (A.z s.1) < 1 := by
    have e : A.z s.1 = (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) +
        algebraMap (PadicAlgCl 2) F s.2 := by ring
    rw [e]
    exact Valuation.map_add_lt w hza (hs _ polynomial_rings_lt_lem_106)
  have hwz : w (A.z s.1) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_21172
  have hcz : w (algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1) < 1 := by
    by_cases hc0 : A.c s.1 = 0
    · simp [hc0]
    by_cases ha0 : s.2 = 0
    · have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤ w (A.z s.1) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C ρ * Polynomial.X) := by
            simp [ha0, mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
          have matrix_linear_eq_lem_10524 : (Polynomial.C ρ * Polynomial.X).coeff 1 = ρ := by simp
          refine le_trans (le_trans (nat_deg_val_le_lem_2 _ _ _ _ ((Polynomial.C ρ * Polynomial.X).coeff 1) ?_)
            (poly_coeff_le_of_supp_lem _ hρ _ ?_)) (le_of_eq (congrArg ((A.H s.1).v s.2 ρ) e.symm))
          · have h4 := hρ.2.2.2
            rw [ha0, norm_zero, max_eq_right (norm_nonneg _)] at h4
            rw [matrix_linear_eq_lem_10524]
            exact h4.le
          · rw [Polynomial.mem_support_iff, matrix_linear_eq_lem_10524]
            exact hρ.2.1
      have h2 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) < w (A.z s.1) := by
        refine lt_of_le_of_ne h1 fun he => matrix_linear_eq_lem_1488 ?_
        rw [ha0, map_zero, sub_zero, ← he, h0]
      rw [map_div₀]
      refine poly_supp_coeff_exists_lem_4 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      exact h2
    · have hIn : ArtinGaloisNs846 (A.c s.1) s.2 := hR.1.resolve_right ha0
      have hca : ‖A.c s.1‖ < ‖s.2‖ := hIn.2.resolve_left hc0
      have hq : ‖A.c s.1 / s.2‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 ha0)]
        exact hca
      have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤
          w (A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2) = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X + Polynomial.C (A.c s.1)) := by
            have h5 := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1
            have core_arithmetic_eq_lem_23628 := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 ha0
            simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀]
            field_simp
            ring
          have matrix_linear_eq_lem_10524 : (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X +
              Polynomial.C (A.c s.1)).coeff 0 = A.c s.1 := by simp
          rw [e]
          refine le_trans (nat_deg_val_le_lem_2 _ _ _ _ _ (le_of_eq (congrArg norm matrix_linear_eq_lem_10524.symm)))
            (poly_coeff_le_of_supp_lem _ hρ _ ?_)
          rw [Polynomial.mem_support_iff, matrix_linear_eq_lem_10524]
          exact hc0
      rw [map_mul] at h1
      rw [map_div₀]
      refine poly_supp_coeff_exists_lem_4 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      calc _ ≤ w (A.z s.1) * w (algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) := h1
        _ < w (A.z s.1) * 1 := by
          rw [mul_comm, mul_comm _ (1 : Γ)]
          exact mul_lt_of_lt_one_left (zero_lt_iff.2 hwz) (hs _ hq) |>.trans_eq (one_mul _).symm
        _ = _ := mul_one _
  have hη : w η < 1 := by
    have h1 : w η ≤ 1 := by
      have h2 := hR.2.2 η 1 fun ρ hρ => by rw [map_one]; exact (h_has_deriv_hyp_4.small _ ρ hρ).le
      rwa [map_one] at h2
    obtain ⟨r, hr⟩ := hres η h1
    by_cases hr1 : ‖r‖ < 1
    · have e : η = (η - algebraMap (PadicAlgCl 2) F r) + algebraMap (PadicAlgCl 2) F r := by ring
      rw [e]
      exact Valuation.map_add_lt w hr (hs r hr1)
    exfalso
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr1
    have core_arithmetic_eq_lem_15176 : ∀ ρ, ConvexMeasureNs1540 (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ (η - algebraMap (PadicAlgCl 2) F r) =
        (A.H s.1).v s.2 ρ (algebraMap (PadicAlgCl 2) F r) := fun ρ hρ =>
      Valuation.map_sub_eq_of_lt_right _ (lt_of_lt_of_le (h_has_deriv_hyp_4.small _ ρ hρ)
        (by simpa using nat_deg_val_le_lem_2 (A.H s.1).toCoreArithmeticNs228 s.2 ρ 1 r (by simpa using not_lt.1 hr1)))
    have coeff_ne_zero_of_val_lem : η - algebraMap (PadicAlgCl 2) F r ≠ 0 := by
      intro h
      have h2 := core_arithmetic_eq_lem_15176 IsCoreArithmeticExistsPred468 h_lt_hyp_894
      rw [h, map_zero] at h2
      exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hr0)) h2.symm
    have h2 : w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) ≤ w (algebraMap (PadicAlgCl 2) F r⁻¹) :=
      hR.2.2 _ _ fun ρ hρ => by
        simp only [map_inv₀]
        rw [core_arithmetic_eq_lem_15176 ρ hρ]
    have h3 : w (algebraMap (PadicAlgCl 2) F r⁻¹) ≤ 1 :=
      h_val_hyp_138 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 hr1))
    have h4 : (1 : Γ) ≤ w (η - algebraMap (PadicAlgCl 2) F r) := by
      calc (1 : Γ) = w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) *
            w (η - algebraMap (PadicAlgCl 2) F r) := by
            rw [← map_mul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, map_one]
        _ ≤ 1 * w (η - algebraMap (PadicAlgCl 2) F r) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) zero_le
        _ = _ := one_mul _
    exact (not_lt.2 h4) hr
  have hx3 : ∀ k, w (![A.z s.1, algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1, η] k) < 1 := by
    intro k
    fin_cases k
    · exact matrix_linear_eq_lem_13028
    · exact hcz
    · exact hη
  obtain ⟨hu1, hu0⟩ := mvpoly_poly_le_lem_100 w h_val_hyp_138 matrix_linear_le_lem_796 hx3 hA1 hB1 h_ne_zero_hyp_238
  obtain ⟨h_step_hyp_16400, -⟩ := mvpoly_poly_le_lem_100 w h_val_hyp_138 matrix_linear_le_lem_796 hx3 hA2 val_fld_2436 h_le_hyp_7676
  rw [← he1] at hu1 hu0
  rw [← matrix_linear_eq_lem_6442] at h_step_hyp_16400
  have h_step_hyp_16276 := hPz P hP0
  have h_eq_hyp_1146 := hPz Q h_ne_zero_hyp_604
  have hw1 : w (g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P) = 1 := by
    refine le_antisymm hu1 (not_lt.1 fun h => ?_)
    have h2 := mul_lt_one_of_lt_of_le h h_step_hyp_16400
    have e1 : g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        (Polynomial.aeval (A.z s.1) P / (g * Polynomial.aeval (A.z s.1) Q)) = 1 := by
      field_simp
    rw [← map_mul, e1, map_one] at h2
    exact lt_irrefl _ h2
  have e : g * Polynomial.aeval (A.z s.1) Q =
      g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        Polynomial.aeval (A.z s.1) P := by
    rw [div_mul_cancel₀ _ h_step_hyp_16276]
  obtain ⟨i, hi, hci⟩ := artin_galois_prop_of_poly_norm_lem w h0 hle matrix_linear_eq_lem_1488 hP0 h_ne_zero_hyp_604 e hu0 hw1 hwc hc
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), hci, ?_⟩
  have e2 : ∀ c' : PadicAlgCl 2, g - algebraMap (PadicAlgCl 2) F c' =
      (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F (c - c') := by
    intro c'
    rw [map_sub]
    ring
  rw [e2]
  exact Valuation.map_add_lt w hc (hs _ hci)

theorem artin_galois_eq_lem_4782 (r : ℝ) (s : ℤ) :
    matrixLinearDef_900 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold matrixLinearDef_900
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem artin_galois_eq_lem_5230 (r : ℝ) (s : ℤ) :
    IsPolynomialRingsIffPred48 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold IsPolynomialRingsIffPred48
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem artin_galois_exists_lem_110 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem artin_galois_eq_lem_5470 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem artin_galois_iff_lem_92 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    matrixLinearDef_900 (γ * δ) = matrixLinearDef_900 γ + matrixLinearDef_900 δ ∧ IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ ∧ matrixLinearDef_900 γ⁻¹ = -matrixLinearDef_900 γ ∧ IsPolynomialRingsIffPred48 γ⁻¹ = -IsPolynomialRingsIffPred48 γ ∧
    (γ ≤ δ ↔ matrixLinearDef_900 γ < matrixLinearDef_900 δ ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 δ ∧ IsPolynomialRingsIffPred48 δ ≤ IsPolynomialRingsIffPred48 γ)) ∧
    (matrixLinearDef_900 γ = matrixLinearDef_900 δ → IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 δ → γ = δ) ∧ matrixLinearDef_900 1 = 0 ∧ IsPolynomialRingsIffPred48 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := artin_galois_exists_lem_110 γ hγ
  obtain ⟨b, n, rfl⟩ := artin_galois_exists_lem_110 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, artin_galois_eq_lem_4782, artin_galois_eq_lem_4782, artin_galois_eq_lem_4782]
  · rw [hmul, artin_galois_eq_lem_5230, artin_galois_eq_lem_5230, artin_galois_eq_lem_5230]
    ring
  · rw [hinv, artin_galois_eq_lem_4782, artin_galois_eq_lem_4782]
  · rw [hinv, artin_galois_eq_lem_5230, artin_galois_eq_lem_5230]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, artin_galois_eq_lem_4782,
      artin_galois_eq_lem_4782, artin_galois_eq_lem_5230, artin_galois_eq_lem_5230]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [artin_galois_eq_lem_4782, artin_galois_eq_lem_4782, artin_galois_eq_lem_5230, artin_galois_eq_lem_5230]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [artin_galois_eq_lem_5470, artin_galois_eq_lem_4782]
  · rw [artin_galois_eq_lem_5470, artin_galois_eq_lem_5230]
    simp

theorem artin_galois_le_lem_1078 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.polynomial_rings_lt_lem_158 x ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.2 hx
    have hy0 : S.polynomial_rings_lt_lem_158 y ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have h_step_hyp_37684 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := artin_galois_iff_lem_92 _ _ hxd h_step_hyp_37684
    obtain ⟨-, -, -, -, h_le_hyp_10054, h_step_hyp_62208, -, -⟩ := artin_galois_iff_lem_92 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact h_le_hyp_10054.2 (Or.inl h)
    · exact (h_step_hyp_62208 h ((S.prop_fld_810 x).trans (S.prop_fld_810 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.polynomial_rings_lt_lem_158 (p : F) ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, matrix_linear_le_lem_2040⟩ := artin_galois_iff_lem_92 1 (S.polynomial_rings_lt_lem_158 (p : F)) one_ne_zero h0
    have hlg : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, matrix_linear_le_lem_2040, S.prop_fld_810]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, h_eq_hyp_8490, -⟩ := artin_galois_iff_lem_92 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', h_eq_hyp_8490, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem artin_galois_eq_lem_9086 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.polynomial_rings_lt_lem_158 x = S.polynomial_rings_lt_lem_158 y :=
  le_antisymm ((artin_galois_le_lem_1078 S d).1 x y h.le) ((artin_galois_le_lem_1078 S d).1 y x h.ge)

theorem artin_galois_prop_of_prime_lem_80 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : CoreArithmeticNs212 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) (A B C : F → F)
    (core_arithmetic_eq_lem_3242 : ∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g)
    (has_deriv_eq_lem_62 : ∀ ρ, ConvexMeasureNs1540 c a ρ → LevelSeven.CoreArithmeticNs2976 (z - algebraMap _ F a) A B C (H.v a ρ))
    (hodd : Odd (IsPolynomialRingsIffPred48 (S.w d (z - algebraMap _ F a))))
    (h_mem_hyp_3566 : ∀ g h, (∀ ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    LevelSeven.IsCombinatoricsGraphExistsPred26 S.polynomial_rings_lt_lem_158 (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (artin_galois_le_lem_1078 S d).1
  have complex_analytic_mem_lem_58 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, complex_analytic_mem_lem_58] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  refine ⟨matrix_linear_exists_lem_1318, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have coeff_ne_zero_of_val_lem : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg IsPolynomialRingsIffPred48 heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (artin_galois_iff_lem_92 _ _ hwx hwx).2.1, (artin_galois_iff_lem_92 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (artin_galois_iff_lem_92 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) coeff_ne_zero_of_val_lem
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact artin_galois_eq_lem_9086 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact artin_galois_eq_lem_9086 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := core_arithmetic_eq_lem_3242 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact h_mem_hyp_3566 _ _ fun ρ hρ => ((has_deriv_eq_lem_62 ρ hρ) g).2.2

theorem artin_galois_le_of_prime_lem_56 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (w : Valuation F Γ) (h_mem_hyp_3566 : ∀ g h, (∀ ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply h_mem_hyp_3566
  intro ρ hρ
  have h_lt_hyp_894 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have core_arithmetic_eq_lem_15176 : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have coeff_ne_zero_of_val_lem : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact h_lt_hyp_894
    rw [div_eq_one_iff_eq coeff_ne_zero_of_val_lem] at hg
    exact hg
  have hl := H.IsSumZmodLePred8 a ρ hρ g
  rw [map_mul, map_mul, core_arithmetic_eq_lem_15176]
  rw [map_mul] at hl
  exact hl

theorem artin_galois_eq_lem_10448 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : LevelSeven.ArtinGaloisNs758 S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (D (τ d)) * S.polynomial_rings_lt_lem_158 t = S.polynomial_rings_lt_lem_158 (τ d) * S.polynomial_rings_lt_lem_158 (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (artin_galois_le_lem_1078 S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.polynomial_rings_lt_lem_158 (τ d)), mul_comm (S.polynomial_rings_lt_lem_158 (D (τ d)))]
  exact h2

theorem artin_galois_ne_zero_lem_758 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : LevelSeven.ArtinGaloisNs758 S t) (h_step_hyp_24056 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      IsPolynomialRingsIffPred48 (S.w d g) + IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) + IsPolynomialRingsIffPred48 (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact h_step_hyp_24056 (map_zero D)
  have h_eq_hyp_986 : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_step_hyp_24056))
      heq.symm
  refine ⟨h_eq_hyp_986, ?_⟩
  obtain ⟨h_le_hyp_8702, h_step_hyp_7012⟩ := hτ d
  have hrel := artin_galois_eq_lem_10448 S t hB τ hlip d
  have hw0 : S.polynomial_rings_lt_lem_158 (D g * τ d) = S.polynomial_rings_lt_lem_158 (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.polynomial_rings_lt_lem_158 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.polynomial_rings_lt_lem_158 (D g) * S.polynomial_rings_lt_lem_158 (τ d) * S.polynomial_rings_lt_lem_158 t = (S.polynomial_rings_lt_lem_158 (D g) * S.polynomial_rings_lt_lem_158 t) * S.polynomial_rings_lt_lem_158 (τ d) := by ac_rfl
      _ = S.polynomial_rings_lt_lem_158 g * (S.polynomial_rings_lt_lem_158 (τ d) * S.polynomial_rings_lt_lem_158 (D t)) := by rw [heq]; ac_rfl
      _ = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D (τ d)) * S.polynomial_rings_lt_lem_158 t := by rw [← hrel]; ac_rfl
  have hlg : matrixLinearDef_900 (S.w d (D g * τ d)) = matrixLinearDef_900 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero h_eq_hyp_986 h_le_hyp_8702)
  have polynomial_rings_not_lem_24 : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg h_step_hyp_7012)
  rcases ((artin_galois_iff_lem_92 _ _ n1 polynomial_rings_not_lem_24).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (artin_galois_iff_lem_92 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_step_hyp_7012)).2.1,
      (artin_galois_iff_lem_92 _ _ ((Valuation.ne_zero_iff _).2 h_eq_hyp_986) ((Valuation.ne_zero_iff _).2 h_le_hyp_8702)).2.1]
      at h
    linarith

theorem artin_galois_le_lem_2130 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : LevelSeven.ArtinGaloisNs758 S t) (h_step_hyp_24056 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (τ d)) - IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)) (d : S.Dir)
    (hz : IsPolynomialRingsIffPred48 (S.w d g) = 0) : 0 ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) := by
  have h_eq_hyp_986 := (artin_galois_ne_zero_lem_758 S t hB h_step_hyp_24056 τ hτ hlip g hg heq d).1
  have h_ne_zero_hyp_722 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact h_ne_zero_hyp_722 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := artin_galois_iff_lem_92 (1 : Γ) 1 one_ne_zero one_ne_zero
  have h_step_hyp_13736 : matrixLinearDef_900 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have h_step_hyp_43292 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h_step_hyp_61834 : S.polynomial_rings_lt_lem_158 (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have h_step_hyp_16824 : IsPolynomialRingsIffPred48 (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have h_step_hyp_44806 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have h_step_hyp_41892 : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have coeff_ne_zero_of_val_lem : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (artin_galois_iff_lem_92 _ _ coeff_ne_zero_of_val_lem one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, h_step_hyp_61834, h_step_hyp_13736]
    · rw [map_mul, (artin_galois_iff_lem_92 _ _ h_step_hyp_44806 ((Valuation.ne_zero_iff _).2 hg)).2.1, h_step_hyp_16824, hz,
        h_step_hyp_4370, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq h_step_hyp_41892)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have h_eq_hyp_6942 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, h_step_hyp_43292]
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    intro h0
    have := h_eq_hyp_6942
    rw [h0, map_zero] at this
    exact mul_ne_zero hci h_eq_hyp_986 this.symm
  have h_ne_zero_hyp_846 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 infPlaceFinPlaceDiscrDef
  have h_step_hyp_6580 : matrixLinearDef_900 (S.w d h) ≤ 0 := by
    rcases ((artin_galois_iff_lem_92 _ _ h_ne_zero_hyp_846 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have h_le_hyp_1430 : S.polynomial_rings_lt_lem_158 h ≤ 1 := by
    refine ((artin_galois_iff_lem_92 _ _ ((Valuation.ne_zero_iff _).2 infPlaceFinPlaceDiscrDef) one_ne_zero).2.2.2.2.1).2 ?_
    rw [h_step_hyp_13736, h_step_hyp_4370, S.prop_fld_810, ← S.size d]
    rcases lt_or_eq_of_le h_step_hyp_6580 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have h_step_hyp_30500 : S.polynomial_rings_lt_lem_158 (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_24056
  have h_step_hyp_35538 : S.polynomial_rings_lt_lem_158 (D h * t) = S.polynomial_rings_lt_lem_158 (D t) := by
    rw [h_eq_hyp_6942, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, h_step_hyp_61834, one_mul]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : S.polynomial_rings_lt_lem_158 (D h * t) ≤ S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (D t) := hB.2 h
  have h_step_hyp_20280 : S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (D t) ≤ S.polynomial_rings_lt_lem_158 (D t) := mul_le_of_le_one_left' h_le_hyp_1430
  have h_step_hyp_10474 : S.polynomial_rings_lt_lem_158 (D h * t) = S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (D t) :=
    le_antisymm supp_coeff_le_of_mvpoly_poly_lem_80 (by rw [h_step_hyp_35538]; exact h_step_hyp_20280)
  have h_step_hyp_810 : S.polynomial_rings_lt_lem_158 h = 1 := by
    apply mul_right_cancel₀ h_step_hyp_30500
    rw [one_mul, ← h_step_hyp_10474, h_step_hyp_35538]
  have h_le_hyp_15464 : 1 ≤ IsPolynomialRingsIffPred48 (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((artin_galois_iff_lem_92 _ _ one_ne_zero h_ne_zero_hyp_846).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [h_step_hyp_13736, S.size, h_step_hyp_810, h_step_hyp_13736]
    · rw [h_step_hyp_4370]; omega
  obtain ⟨-, hk⟩ := artin_galois_ne_zero_lem_758 S t hB h_step_hyp_24056 τ hτ hlip h infPlaceFinPlaceDiscrDef h_step_hyp_10474 d
  have h_step_hyp_21614 : IsPolynomialRingsIffPred48 (S.w d (D h)) = IsPolynomialRingsIffPred48 (S.w d (D g)) := by
    rw [h_eq_hyp_6942, map_mul, (artin_galois_iff_lem_92 _ _ h_step_hyp_44806 ((Valuation.ne_zero_iff _).2 h_eq_hyp_986)).2.1, h_step_hyp_16824,
      zero_add]
  have := h1 d
  linarith

theorem artin_galois_prop_lem_2808 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : LevelSeven.ArtinGaloisNs758 S t) (h_step_hyp_24056 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (τ d)) - IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, IsPolynomialRingsIffPred48 (S.w d (τ d)) - IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ 0) : LevelSeven.IsCoreArithmeticExistsPred284 S X := by
  refine ⟨t, hB, h_step_hyp_24056, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := artin_galois_ne_zero_lem_758 S t hB h_step_hyp_24056 τ hτ hlip g hg heq d
  have ha : IsPolynomialRingsIffPred48 (S.w d g) - 1 ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun h_ne_zero_hyp_1114 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le h_ne_zero_hyp_1114 with hpos | witt_subspace_eq_zero_lem_174
    · linarith
    · exact artin_galois_le_lem_2130 S t hB h_step_hyp_24056 τ hτ hlip h1 g hg heq d witt_subspace_eq_zero_lem_174.symm
  · have := h0 d hX
    linarith

theorem artin_galois_ne_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (hA : A.ConvexMeasureNs1206) (hfl : IsDerivNormExistsPred D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)


theorem artin_galois_prop_lem_1620 (hS : LevelSeven.PolynomialRingsNs1300) {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : MatrixLinearNs52 l D)
    (hA : A.ConvexMeasureNs1206) (hF : IsDerivNormExistsPred D) {base : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (N : CoreArithmeticCatNs A base T) (x : N.V) : LevelSeven.IsCoreArithmeticExistsPred284 (N.S x) ∅ := by
  set d0 := N.up x with core_arithmetic_exists_lem_828
  have h_mem_hyp_3566 : ∀ d, A.ConvexMeasureNs108 (N.src ⟨x, d⟩) ((N.S x).w d) := fun d => (N.convex_measure_eq_lem_4730 ⟨x, d⟩).1
  have hDz : ∀ d : (N.S x).Dir,
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro d
    simp
  have coeff_ne_zero_of_val_lem : ∀ d : (N.S x).Dir,
      A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro d h
    have := (h_mem_hyp_3566 d).2.1
    rw [h, map_zero] at this
    simp [IsPolynomialRingsIffPred48] at this
  obtain ⟨η, Φ, he, h_eq_hyp_5914, hpr⟩ := hA (N.src ⟨x, d0⟩).1
  obtain ⟨A', B', C', h1, h2, -⟩ := hS 2 F D rfl (A.z (N.src ⟨x, d0⟩).1) (A.c (N.src ⟨x, d0⟩).1)
    η Φ (A.H (N.src ⟨x, d0⟩).1).toCoreArithmeticNs228 he h_eq_hyp_5914 hpr (N.src ⟨x, d0⟩).2 (h_mem_hyp_3566 d0).1
  refine artin_galois_prop_lem_2808 (N.S x)
    (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
    (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ ∅ ?_
    (fun d hd => absurd hd (Set.notMem_empty d))
  · exact artin_galois_prop_of_prime_lem_80 (N.S x) d0 (A.H _).toCoreArithmeticNs228 A' B' C' h1 h2 (h_mem_hyp_3566 d0).2.1 (h_mem_hyp_3566 d0).2.2
  · intro g
    rw [← map_mul]
    exact (artin_galois_le_lem_1078 (N.S x) d0).1 _ _
      (artin_galois_le_of_prime_lem_56 (A.H _).toCoreArithmeticNs228 _ (h_mem_hyp_3566 d0).2.2 g)
  · rw [hDz]
    exact artin_galois_ne_zero_of_prime_lem_4 A hA hF _
  · intro d
    refine ⟨coeff_ne_zero_of_val_lem d, ?_⟩
    rw [hDz]
    exact artin_galois_ne_zero_of_prime_lem_4 A hA hF _
  · intro d g
    exact artin_galois_le_of_prime_lem_56 (A.H _).toCoreArithmeticNs228 _ (h_mem_hyp_3566 d).2.2 g
  · intro d
    rw [hDz]
    exact (N.convex_measure_eq_lem_4730 ⟨x, d⟩).2.2

theorem poly_mem_of_nat_deg_lem {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) {k : ℕ} (hk : P.natDegree ≤ k) : Polynomial.aeval t P ∈ CoreArithmeticNs912 K t k := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_induction _ (· ∈ CoreArithmeticNs912 K t k) (fun a b ha hb => by simpa using CoreArithmeticNs912.add ha hb)
    (CoreArithmeticNs912.mono (by simpa using CoreArithmeticNs912.c (K := K) (t := t) (0 : K)) (Nat.zero_le k)) fun i hi => ?_
  rw [Algebra.smul_def]
  have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
  have h1 : algebraMap K F (P.coeff i) ∈ CoreArithmeticNs912 K t 0 := CoreArithmeticNs912.c (P.coeff i)
  have h2 : t ^ i ∈ CoreArithmeticNs912 K t (1 * i) := CoreArithmeticNs912.pow CoreArithmeticNs912.coeff_abs_eq_zero_lem i
  have h3 := CoreArithmeticNs912.mul h1 h2
  rw [zero_add, one_mul] at h3
  exact CoreArithmeticNs912.mono h3 hi'

theorem artin_galois_mem_of_poly_nat_deg_lem_2 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t g : F}
    (n : ℕ) (a : ℕ → Polynomial K) {k : ℕ} (hk : ∀ i < n, (a i).natDegree ≤ k)
    (hg : g ^ n + ∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i = 0) :
    g ∈ CoreArithmeticNs912 K t k := by
  intro u hu
  by_contra hlt
  rw [not_le] at hlt
  have hM : (1 : Γ) ≤ max 1 (u t) ^ k := one_le_pow₀ (le_max_left _ _)
  have hg1 : 1 < u g := lt_of_le_of_lt hM hlt
  have hsum : u (∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i) < u (g ^ n) := by
    refine Valuation.map_sum_lt u
      (by rw [map_pow]; exact pow_ne_zero _ (lt_trans zero_lt_one hg1).ne') fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow, map_pow]
    have h1 := poly_mem_of_nat_deg_lem (K := K) t (a i) (hk i hi') u hu
    calc u (Polynomial.aeval t (a i)) * u g ^ i < u g * u g ^ i :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hlt)
            (pow_pos (lt_trans zero_lt_one hg1) i)
      _ = u g ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ u g ^ n := pow_le_pow_right₀ hg1.le hi'
  have he : g ^ n = -∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i :=
    eq_neg_of_add_eq_zero_left hg
  rw [he, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem artin_galois_eq_lem_874 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  rw [artin_galois_eq_lem_10274 γ hγ, artin_galois_eq_lem_10274 δ hδ, artin_galois_eq_lem_122, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]

theorem abs_eq_zero_lem_438 (γ : Γ) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp [IsPolynomialRingsIffPred48]; rfl
    · simp [IsPolynomialRingsIffPred48]
  · induction n with
    | zero => simp [IsPolynomialRingsIffPred48]; rfl
    | succ n ih =>
      rw [pow_succ, artin_galois_eq_lem_874 (pow_ne_zero _ h) h, ih]
      push_cast; ring

theorem artin_galois_eq_zero_lem_430 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (c : K) : IsPolynomialRingsIffPred48 (w (algebraMap K F c)) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c
    (show 0 < (IsPolynomialRingsIffPred48 (w (algebraMap K F c))).natAbs + 1 by omega)
  have e := abs_eq_zero_lem_438 (w (algebraMap K F d)) ((IsPolynomialRingsIffPred48 (w (algebraMap K F c))).natAbs + 1)
  rw [← map_pow, ← map_pow, hd] at e
  set m := IsPolynomialRingsIffPred48 (w (algebraMap K F c))
  set m' := IsPolynomialRingsIffPred48 (w (algebraMap K F d))
  push_cast at e
  rcases eq_or_ne m' 0 with h0 | h0
  · simpa [h0] using e
  · exfalso
    have a := congrArg abs e
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < |m| + 1)] at a
    have : 1 ≤ |m'| := Int.one_le_abs h0
    nlinarith [abs_nonneg m]

namespace ArtinGaloisNs1498

theorem artin_galois_prop_lem_2640 {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (ht : Transcendental K t) : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀ := by
  classical
  by_contra h
  have h1 : Transcendental (Algebra.adjoin K ({t} : Set F)) t₀ := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.transcendental_adjoin_iff.mp h
  have hx : AlgebraicIndependent K (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h2 : AlgebraicIndependent K (fun o : Option Unit => o.elim t₀ (fun _ => t)) := by
    refine AlgebraicIndependent.option_iff.mpr ⟨hx, ?_⟩
    have e : Set.range (fun _ : Unit => t) = {t} := Set.range_const
    rw [e]
    exact h1
  have h3 := h2.cardinalMk_le_trdeg
  have ha : Algebra.IsAlgebraic (IntermediateField.adjoin K ({t₀} : Set F)) F := inferInstance
  have hb : Algebra.IsAlgebraic (Algebra.adjoin K ({t₀} : Set F)) F := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.isAlgebraic_adjoin_iff_top.mp ha
  have h4 := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({t₀} : Set F)
  have h5 := h3.trans h4
  simp at h5

theorem artin_galois_finite_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (halg : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀) :
    FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F := by
  set E := IntermediateField.adjoin K ({t} : Set F)
  set PolynomialRingsNs1206 := IntermediateField.adjoin K ({t₀} : Set F)
  set M : IntermediateField E F := IntermediateField.adjoin E ({t₀} : Set F)
  have hM : FiniteDimensional E M := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have hle : PolynomialRingsNs1206 ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self E t₀
  let _ : SMul PolynomialRingsNs1206 M := ⟨fun r m => ⟨(r : F) * m, M.mul_mem (hle r.2) m.2⟩⟩
  have : IsScalarTower PolynomialRingsNs1206 M F := ⟨fun r m x => by
    show ((r : F) * m) * x = r * (m * x)
    exact mul_assoc _ _ _⟩
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite PolynomialRingsNs1206 M F
  exact Module.Finite.trans M F

theorem poly_mem_lem_44 {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) :
    ∃ c : K, ∀ w ∈ PolynomialRingsNs106 K t, w (Polynomial.aeval t P) = w (algebraMap K F c) := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨0, fun w _ => by simp⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image P.support (fun m => ‖P.coeff m‖)
    (Polynomial.support_nonempty.2 hP)
  refine ⟨P.coeff n, fun w hw => ?_⟩
  rw [hw.2 P]
  exact le_antisymm (Finset.sup_le fun m hm => (hw.1 _ _).2 (hmax m hm))
    (Finset.le_sup (f := fun m => w (algebraMap K F (P.coeff m))) hn)

theorem poly_iff_lem_12 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) (hw' : w' ∈ PolynomialRingsNs106 K t) (P R : Polynomial K) :
    w (Polynomial.aeval t P) ≤ w (Polynomial.aeval t R) ↔
      w' (Polynomial.aeval t P) ≤ w' (Polynomial.aeval t R) := by
  obtain ⟨c, hc⟩ := poly_mem_lem_44 t P
  obtain ⟨d, hd⟩ := poly_mem_lem_44 t R
  rw [hc w hw, hd w hw, hc w' hw', hd w' hw', hw.1, hw'.1]

theorem artin_galois_iff_lem_280 {F : Type} [Field F] (v : Valuation F Γ) {a b c d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : v (a / b) ≤ v (c / d) ↔ v (a * d) ≤ v (c * b) := by
  have hpos : 0 < v (b * d) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff v).2 (mul_ne_zero hb hd)
  rw [← mul_le_mul_iff_of_pos_right hpos, ← map_mul, ← map_mul]
  have e1 : a / b * (b * d) = a * d := by field_simp
  have e2 : c / d * (b * d) = c * b := by field_simp
  rw [e1, e2]

theorem artin_galois_iff_lem_746 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) (hw' : w' ∈ PolynomialRingsNs106 K t) {x y : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F))
    (hy : y ∈ IntermediateField.adjoin K ({t} : Set F)) :
    w x ≤ w y ↔ w' x ≤ w' y := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  obtain ⟨R, S, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K y).1 hy
  rcases eq_or_ne (Polynomial.aeval t Q) 0 with hQ | hQ
  · simp [hQ]
  rcases eq_or_ne (Polynomial.aeval t S) 0 with hS | hS
  · simp only [hS, div_zero, map_zero, le_zero_iff, Valuation.zero_iff]
  rw [artin_galois_iff_lem_280 w hQ hS, artin_galois_iff_lem_280 w' hQ hS, ← map_mul, ← map_mul]
  exact poly_iff_lem_12 hw hw' _ _

theorem poly_eq_zero_lem_24 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) (P : Polynomial K) :
    IsPolynomialRingsIffPred48 (w (Polynomial.aeval t P)) = 0 := by
  rw [hw.2 P]
  refine Finset.sup_induction (p := fun γ : Γ => IsPolynomialRingsIffPred48 γ = 0) ?_ ?_ ?_
  · show IsPolynomialRingsIffPred48 (⊥ : Γ) = 0
    have h : (⊥ : Γ) = 0 := rfl
    rw [h]; simp [IsPolynomialRingsIffPred48]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_of_le_right h]; exact hb
    · rw [sup_of_le_left h]; exact ha
  · intro n _
    exact artin_galois_eq_zero_lem_430 w (P.coeff n)

theorem artin_galois_eq_lem_10170 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    IsPolynomialRingsIffPred48 (γ / δ) = IsPolynomialRingsIffPred48 γ - IsPolynomialRingsIffPred48 δ := by
  have h1 : IsPolynomialRingsIffPred48 (δ * δ⁻¹) = 0 := by rw [mul_inv_cancel₀ hδ, exp_norm_eq_lem, artin_galois_ne_zero_lem_282]
  rw [artin_galois_eq_lem_874 hδ (inv_ne_zero hδ)] at h1
  rw [div_eq_mul_inv, artin_galois_eq_lem_874 hγ (inv_ne_zero hδ)]
  omega

theorem artin_galois_eq_zero_lem_792 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) {x : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) : IsPolynomialRingsIffPred48 (w x) = 0 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  rcases eq_or_ne (Polynomial.aeval t r) 0 with hr | hr
  · rw [hr, zero_div, map_zero]; simp [IsPolynomialRingsIffPred48]
  rcases eq_or_ne (Polynomial.aeval t s) 0 with hs | hs
  · rw [hs, div_zero, map_zero]; simp [IsPolynomialRingsIffPred48]
  rw [map_div₀, artin_galois_eq_lem_10170 ((w.ne_zero_iff).2 hr) ((w.ne_zero_iff).2 hs),
    poly_eq_zero_lem_24 hw, poly_eq_zero_lem_24 hw, sub_zero]

theorem artin_galois_eq_zero_lem_480 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F]
    {t : F} (hfin : FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
    {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) (g : F) : IsPolynomialRingsIffPred48 (w g) = 0 := by
  classical
  set E := IntermediateField.adjoin K ({t} : Set F)
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; simp [IsPolynomialRingsIffPred48]
  by_contra hm
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set p := minpoly E g
  have h_step_hyp_18768 : p.Monic := minpoly.monic hint
  have hp : Polynomial.aeval g p = 0 := minpoly.aeval E g
  set n := p.natDegree
  set T : ℕ → F := fun i => ((p.coeff i : E) : F) * g ^ i
  have hsum : ∑ i ∈ Finset.range (n + 1), T i = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have h_step_hyp_20044 : w g ≠ 0 := (w.ne_zero_iff).2 hg
  have matrix_linear_eq_lem_1488 : ∀ i, T i ≠ 0 → IsPolynomialRingsIffPred48 (w (T i)) = i * IsPolynomialRingsIffPred48 (w g) := by
    intro i hi
    have hc : ((p.coeff i : E) : F) ≠ 0 := fun h => hi (by simp only [T, h, zero_mul])
    simp only [T]
    rw [map_mul, map_pow, artin_galois_eq_lem_874 ((w.ne_zero_iff).2 hc) (pow_ne_zero _ h_step_hyp_20044),
      abs_eq_zero_lem_438, artin_galois_eq_zero_lem_792 hw (p.coeff i).2, zero_add]
  have h_eq_hyp_5220 : T n ≠ 0 := by
    simp only [T]
    rw [show ((p.coeff n : E) : F) = 1 by
      rw [show p.coeff n = 1 from h_step_hyp_18768.coeff_natDegree]; rfl, one_mul]
    exact pow_ne_zero _ hg
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun i => w (T i))
    ⟨n, Finset.self_mem_range_succ n⟩
  have hpos : w (T i0) ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0] at this
    exact (w.ne_zero_iff).2 h_eq_hyp_5220 (le_antisymm this zero_le')
  have val_fld_2864 : T i0 ≠ 0 := (w.ne_zero_iff).1 hpos
  have hlt : ∀ i ∈ (Finset.range (n + 1)).erase i0, w (T i) < w (T i0) := by
    intro i hi
    obtain ⟨coeff_ne_zero_of_val_lem, hi'⟩ := Finset.mem_erase.1 hi
    refine lt_of_le_of_ne (hmax i hi') fun heq => ?_
    by_cases hTi : T i = 0
    · exact hpos (by rw [← heq, hTi, map_zero])
    · have h1 := matrix_linear_eq_lem_1488 i hTi
      rw [heq, matrix_linear_eq_lem_1488 i0 val_fld_2864] at h1
      have h2 : ((i0 : ℤ) - i) * IsPolynomialRingsIffPred48 (w g) = 0 := by rw [sub_mul]; omega
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact coeff_ne_zero_of_val_lem (by omega)
      · exact hm h3
  have h_prod_mem_hyp_4 := Valuation.map_sum_lt w hpos hlt
  have hw0 := congrArg w hsum
  rw [← Finset.add_sum_erase _ _ matrix_linear_eq_zero_lem_1390, Valuation.map_add_eq_of_lt_left w h_prod_mem_hyp_4, map_zero] at hw0
  exact hpos hw0

theorem artin_galois_eq_lem_7694 {F : Type} [Field F] {w : Valuation F Γ} (h : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    {g : F} (hg : g ≠ 0) : w g = mk (matrixLinearDef_900 (w g)) 0 := by
  conv_lhs => rw [artin_galois_eq_lem_10274 (w g) ((Valuation.ne_zero_iff w).mpr hg), h g]

theorem artin_galois_iff_lem_884 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) {g : F} (hg : g ≠ 0) : w g < 1 ↔ matrixLinearDef_900 (w g) < 0 := by
  have e := artin_galois_eq_lem_7694 h hg
  generalize matrixLinearDef_900 (w g) = a at e ⊢
  rw [e, exp_norm_eq_lem, ← not_le, artin_galois_iff_lem_20]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inr ⟨h1.symm, le_rfl⟩) hh
    · exact absurd (Or.inl h1) hh
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem artin_galois_iff_lem_206 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) {g : F} (hg : g ≠ 0) : 1 < w g ↔ 0 < matrixLinearDef_900 (w g) := by
  have e := artin_galois_eq_lem_7694 h hg
  generalize matrixLinearDef_900 (w g) = a at e ⊢
  rw [e, exp_norm_eq_lem, ← not_le, artin_galois_iff_lem_20]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact absurd (Or.inl h1) hh
    · exact absurd (Or.inr ⟨h1, le_rfl⟩) hh
    · exact h1
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem artin_galois_eq_lem_4662 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    matrixLinearDef_900 (w (g * k)) = matrixLinearDef_900 (w g) + matrixLinearDef_900 (w k) := by
  have eg := artin_galois_eq_lem_7694 h hg
  have mvpolyPolyDef_862 := artin_galois_eq_lem_7694 h hk
  generalize matrixLinearDef_900 (w g) = a at eg ⊢
  generalize matrixLinearDef_900 (w k) = b at mvpolyPolyDef_862 ⊢
  rw [map_mul, eg, mvpolyPolyDef_862, artin_galois_eq_lem_122, artin_galois_eq_lem_9110]

theorem artin_galois_eq_lem_3264 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) {g : F} (hg : g ≠ 0) : matrixLinearDef_900 (w g⁻¹) = -matrixLinearDef_900 (w g) := by
  have e := artin_galois_eq_lem_4662 h hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one, exp_norm_eq_lem, artin_galois_eq_lem_9110] at e
  linarith

theorem artin_galois_eq_lem_1450 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) {b x : F} (hb : b ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (w (b * x ^ n)) = matrixLinearDef_900 (w b) + n * matrixLinearDef_900 (w x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, artin_galois_eq_lem_4662 h (mul_ne_zero hb (pow_ne_zero _ hx)) hx,
      ih]
    push_cast; ring

theorem artin_galois_exists_lem_628 {F : Type} [Field F] {w₁ w₂ : Valuation F Γ}
    (h₁ : ∀ g, IsPolynomialRingsIffPred48 (w₁ g) = 0) (h₂ : ∀ g, IsPolynomialRingsIffPred48 (w₂ g) = 0)
    (n₁ : ∃ g, g ≠ 0 ∧ w₁ g < 1) (n₂ : ∃ g, g ≠ 0 ∧ w₂ g < 1)
    (coeff_ne_zero_of_val_lem : ¬ w₁.IsEquiv w₂) : ∃ c, w₁ c < 1 ∧ 1 < w₂ c := by
  have key : ∃ x, (w₁ x ≤ 1 ∧ 1 < w₂ x) ∨ (1 < w₁ x ∧ w₂ x ≤ 1) := by
    by_contra hc
    push_neg at hc
    apply coeff_ne_zero_of_val_lem
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rcases hc x with ⟨h1, h2⟩
    constructor
    · intro hx
      by_contra hx'
      exact (not_le.mp hx') |> fun hx'' => absurd (h1 hx) (not_le.mpr hx'')
    · intro hx
      by_contra hx'
      exact absurd hx (not_le.mpr (h2 (not_le.mp hx')))
  obtain ⟨x, hx⟩ := key
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx2
    obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := n₁
    have s2 := (artin_galois_iff_lem_206 h₂ x0).mp hx2
    have s1 := abs_ne_zero_lem_18 hx1
    have t1 := (artin_galois_iff_lem_884 h₁ matrix_linear_eq_lem_4104).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-matrixLinearDef_900 (w₂ b) / matrixLinearDef_900 (w₂ x))
    have c0 : b * x ^ n ≠ 0 := mul_ne_zero matrix_linear_eq_lem_4104 (pow_ne_zero _ x0)
    refine ⟨b * x ^ n, ?_, ?_⟩
    · rw [artin_galois_iff_lem_884 h₁ c0, artin_galois_eq_lem_1450 h₁ matrix_linear_eq_lem_4104 x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    · rw [artin_galois_iff_lem_206 h₂ c0, artin_galois_eq_lem_1450 h₂ matrix_linear_eq_lem_4104 x0]
      rw [div_lt_iff₀ s2] at hn
      linarith
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx1
    obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := n₂
    have s1 := (artin_galois_iff_lem_206 h₁ x0).mp hx1
    have s2 := abs_ne_zero_lem_18 hx2
    have t2 := (artin_galois_iff_lem_884 h₂ matrix_linear_eq_lem_4104).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-matrixLinearDef_900 (w₁ b) / matrixLinearDef_900 (w₁ x))
    have bi : b⁻¹ ≠ 0 := inv_ne_zero matrix_linear_eq_lem_4104
    have IsMvpolyPolyMvpolyLePred2 : x⁻¹ ≠ 0 := inv_ne_zero x0
    have c0 : b⁻¹ * x⁻¹ ^ n ≠ 0 := mul_ne_zero bi (pow_ne_zero _ IsMvpolyPolyMvpolyLePred2)
    refine ⟨b⁻¹ * x⁻¹ ^ n, ?_, ?_⟩
    · rw [artin_galois_iff_lem_884 h₁ c0, artin_galois_eq_lem_1450 h₁ bi IsMvpolyPolyMvpolyLePred2,
        artin_galois_eq_lem_3264 h₁ matrix_linear_eq_lem_4104, artin_galois_eq_lem_3264 h₁ x0]
      rw [div_lt_iff₀ s1] at hn
      rw [mul_neg]
      linarith
    · rw [artin_galois_iff_lem_206 h₂ c0, artin_galois_eq_lem_1450 h₂ bi IsMvpolyPolyMvpolyLePred2,
        artin_galois_eq_lem_3264 h₂ matrix_linear_eq_lem_4104, artin_galois_eq_lem_3264 h₂ x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith

theorem artin_galois_lt_lem_546 {a b : Γ} (ha : a < 1) (h_abs_le_hyp_136 : IsPolynomialRingsIffPred48 a = 0) (h_eq_hyp_9796 : IsPolynomialRingsIffPred48 b = 0) :
    ∀ᶠ n : ℕ in Filter.atTop, a ^ n * b < 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact Filter.Eventually.of_forall fun n => by simp
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Filter.eventually_atTop.2 ⟨1, fun n hn => by simp [zero_pow (by omega : n ≠ 0)]⟩
  obtain ⟨α, rfl⟩ : ∃ α, a = mk α 0 := ⟨matrixLinearDef_900 a, h_abs_le_hyp_136 ▸ artin_galois_eq_lem_10274 a ha0⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = mk β 0 := ⟨matrixLinearDef_900 b, h_eq_hyp_9796 ▸ artin_galois_eq_lem_10274 b hb⟩
  have hα : α < 0 := by
    by_contra h
    replace h := not_lt.1 h
    refine ha.not_ge ?_
    rw [exp_norm_eq_lem, artin_galois_iff_lem_20]
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (β / -α)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have deriv_coeff_nat_deg_le_lem_6 : mk α 0 ^ n = mk (n * α) 0 := by
    rw [← zpow_natCast, artin_galois_iff_lem_638]
    simp
  have hβ : β < n * -α := by
    have h1 := (div_lt_iff₀ (neg_pos.2 hα)).1 hN
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [deriv_coeff_nat_deg_le_lem_6, artin_galois_eq_lem_122, add_zero]
  refine lt_of_not_ge fun h => ?_
  rw [exp_norm_eq_lem, artin_galois_iff_lem_20] at h
  rcases h with h | ⟨h, -⟩ <;> linarith

theorem artin_galois_exists_lem_878 {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, IsPolynomialRingsIffPred48 (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (coeff_ne_zero_of_val_lem : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) (S : Finset (Fin m))
    (hS : i ∉ S) : ∃ z, 1 < ws i z ∧ ∀ j ∈ S, ws j z < 1 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg0, hg⟩ := hn i
    refine ⟨g⁻¹, ?_, by simp⟩
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((ws i).ne_zero_iff.2 hg0))).2 hg
  | insert k S hk ih =>
    obtain ⟨z, hzi, h_step_hyp_3496⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    have hki : k ≠ i := fun h => hS (h ▸ Finset.mem_insert_self k S)
    obtain ⟨y, hyk, hyi⟩ := artin_galois_exists_lem_628 (hr k) (hr i) (hn k) (hn i) (coeff_ne_zero_of_val_lem k i hki)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ n : ℕ in Filter.atTop, ∀ j ∈ S, ws j z ^ n * ws j y < 1 :=
      (Filter.eventually_all_finset S).2 fun j hj =>
        artin_galois_lt_lem_546 (h_step_hyp_3496 j hj) (hr j z) (hr j y)
    obtain ⟨n, hnS, hn1⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and (Filter.eventually_ge_atTop 1)).exists
    have h_ne_zero_hyp_308 : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
    rcases lt_trichotomy (ws k z) 1 with h | h | h
    · refine ⟨z, hzi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [h, h_step_hyp_3496 j hj]
    · refine ⟨z ^ n * y, ?_, fun j hj => ?_⟩
      · rw [map_mul, map_pow]
        exact lt_of_lt_of_le hyi (le_mul_of_one_le_left' (one_le_pow₀ hzi.le))
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, map_pow, h, one_pow, one_mul]
          exact hyk
        · rw [map_mul, map_pow]
          exact hnS j hj
    · have h_eq_hyp_6070 : ∀ l, 1 < ws l z → ws l (z ^ n * y / (1 + z ^ n)) = ws l y := by
        intro l hl
        have h_ne_zero_hyp_608 : ws l z ^ n ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hl).ne'
        have val_fld_1682 : ws l 1 < ws l (z ^ n) := by
          rw [map_one, map_pow]
          exact one_lt_pow₀ hl (by omega)
        have e : ws l (1 + z ^ n) = ws l z ^ n := by
          rw [(ws l).map_add_eq_of_lt_right val_fld_1682, map_pow]
        rw [map_div₀, map_mul, map_pow, e, mul_comm, mul_div_assoc, div_self h_ne_zero_hyp_608, mul_one]
      refine ⟨z ^ n * y / (1 + z ^ n), by rw [h_eq_hyp_6070 i hzi]; exact hyi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [h_eq_hyp_6070 j h]
        exact hyk
      · have hj1 : ws j (z ^ n) < ws j 1 := by
          rw [map_one, map_pow]
          exact pow_lt_one₀ zero_le (h_step_hyp_3496 j hj) (by omega)
        have e : ws j (1 + z ^ n) = 1 := by
          rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
        rw [map_div₀, e, div_one, map_mul, map_pow]
        exact hnS j hj

theorem artin_galois_exists_lem_206 {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, IsPolynomialRingsIffPred48 (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (coeff_ne_zero_of_val_lem : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) :
    ∃ f, ws i (f - 1) < 1 ∧ ∀ j, j ≠ i → ws j f < 1 := by
  obtain ⟨z, hzi, h_step_hyp_3496⟩ := artin_galois_exists_lem_878 ws hr hn coeff_ne_zero_of_val_lem i (Finset.univ.erase i) (by simp)
  have h_step_hyp_21172 : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
  have hi1 : ws i 1 < ws i z := by rw [map_one]; exact hzi
  have h1 : ws i (1 + z) = ws i z := (ws i).map_add_eq_of_lt_right hi1
  have h_step_hyp_48100 : (1 + z) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact h_step_hyp_21172 h1.symm
  refine ⟨z / (1 + z), ?_, fun j hj => ?_⟩
  · have e : z / (1 + z) - 1 = -(1 + z)⁻¹ := by
      field_simp
      ring
    rw [e, Valuation.map_neg, map_inv₀, h1]
    exact (inv_lt_one₀ (zero_lt_iff.2 h_step_hyp_21172)).2 hzi
  · have hj' := h_step_hyp_3496 j (by simp [hj])
    have hj1 : ws j z < ws j 1 := by rw [map_one]; exact hj'
    have e : ws j (1 + z) = 1 := by rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
    rw [map_div₀, e, div_one]
    exact hj'

theorem lin_indep_prop_lem_56 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} {m : ℕ}
    (ws : Fin m → Valuation F Γ) (hw : ∀ i, ws i ∈ PolynomialRingsNs106 K t) (f : Fin m → F)
    (h1 : ∀ i, ws i (f i - 1) < 1) (h2 : ∀ i j, j ≠ i → ws j (f i) < 1) :
    LinearIndependent (IntermediateField.adjoin K ({t} : Set F)) f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨k, hk⟩ := coeff_ne_zero_of_val_lem
  have zmodDef_48 : ∀ i j, ws j (a i • f i) = ws j (a i : F) * ws j (f i) := fun i j => by
    rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply]
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ws k (a i : F))
    ⟨k, Finset.mem_univ _⟩
  have hle : ∀ i, ws i0 (a i : F) ≤ ws i0 (a i0 : F) := fun i =>
    (artin_galois_iff_lem_746 (hw k) (hw i0) (a i).2 (a i0).2).1 (hmax i (Finset.mem_univ _))
  have core_arithmetic_exists_lem_758 : (a k : F) ≠ 0 := fun h => hk (Subtype.ext h)
  have hpos : ws i0 (a i0 : F) ≠ 0 := by
    intro h0
    have h' : ws i0 (a k : F) = 0 := le_antisymm (h0 ▸ hle k) zero_le
    exact core_arithmetic_exists_lem_758 ((Valuation.zero_iff _).1 h')
  have hf1 : ws i0 (f i0) = 1 := by
    have := Valuation.map_eq_of_sub_lt (ws i0) (x := 1) (y := f i0) (by rw [map_one]; exact h1 i0)
    simpa using this
  have hT : ws i0 (a i0 • f i0) = ws i0 (a i0 : F) := by rw [zmodDef_48, hf1, mul_one]
  have h_prod_mem_hyp_4 : ws i0 (∑ i ∈ Finset.univ.erase i0, a i • f i) < ws i0 (a i0 : F) := by
    refine Valuation.map_sum_lt _ hpos fun i hi => ?_
    have matrix_linear_eq_zero_lem_1390 : i ≠ i0 := Finset.ne_of_mem_erase hi
    rw [zmodDef_48]
    rcases eq_or_ne (ws i0 (a i : F)) 0 with h0 | h0
    · rw [h0, zero_mul]; exact lt_of_le_of_ne zero_le (Ne.symm hpos)
    · calc ws i0 (a i : F) * ws i0 (f i) < ws i0 (a i : F) * 1 :=
            mul_lt_mul_of_pos_left (h2 i i0 (Ne.symm matrix_linear_eq_zero_lem_1390)) (lt_of_le_of_ne zero_le (Ne.symm h0))
        _ ≤ ws i0 (a i0 : F) := by rw [mul_one]; exact hle i
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i • f i) (Finset.mem_univ i0)
  rw [hsum] at hsplit
  have he : a i0 • f i0 = -∑ i ∈ Finset.univ.erase i0, a i • f i :=
    eq_neg_of_add_eq_zero_left hsplit
  rw [← hT, he, Valuation.map_neg] at h_prod_mem_hyp_4
  exact lt_irrefl _ h_prod_mem_hyp_4

theorem artin_galois_exists_lem_340 {F : Type} [Field F] (S : Set (Valuation F Γ)) (N : ℕ)
    (hN : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) → m ≤ N) :
    ∃ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) ∧
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) ∧ ∀ w ∈ S, ∃ i, (ws i).IsEquiv w := by
  classical
  let P : ℕ → Prop := fun m => ∃ ws : Fin m → Valuation F Γ, (∀ i, ws i ∈ S) ∧
    (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j))
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨ws, hS, coeff_ne_zero_of_val_lem⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨_, ws, hS, coeff_ne_zero_of_val_lem, ?_⟩
  intro w hw
  by_contra hc
  push Not at hc
  have hP1 : P (Nat.findGreatest P N + 1) := by
    refine ⟨Fin.snoc (α := fun _ => Valuation F Γ) ws w, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · simpa only [Fin.snoc_castSucc] using hS i
      · simpa only [Fin.snoc_last] using hw
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact coeff_ne_zero_of_val_lem i j (fun h => hij (by rw [h]))
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hc i
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact fun h => hc j h.symm
      · exact absurd rfl hij
  obtain ⟨ws', hS', hne'⟩ := hP1
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hN _ ws' hS' hne') ⟨ws', hS', hne'⟩

theorem poly_ne_zero_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F] {t x : F}
    (ht : Transcendental K t) (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Q P : Polynomial K, Q ≠ 0 ∧ x * Polynomial.aeval t Q = Polynomial.aeval t P := by
  rw [IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, rfl⟩ := hx
  by_cases hs : s = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hs]⟩
  · have h0 : Polynomial.aeval t s ≠ 0 := fun h => ht ⟨s, hs, h⟩
    exact ⟨s, r, hs, div_mul_cancel₀ _ h0⟩

theorem poly_eq_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F] {t : F}
    (ht : Transcendental K t) (n : ℕ) (c : ℕ → F)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Δ : Polynomial K, Δ ≠ 0 ∧ ∀ i ∈ Finset.range n, ∃ b : Polynomial K,
      c i * Polynomial.aeval t Δ = Polynomial.aeval t b := by
  choose Q P hQ hP using fun i => poly_ne_zero_lem_36 ht (hc i)
  refine ⟨∏ i ∈ Finset.range n, Q i, Finset.prod_ne_zero_iff.mpr fun i _ => hQ i,
    fun i hi => ⟨P i * ∏ j ∈ (Finset.range n).erase i, Q j, ?_⟩⟩
  rw [← Finset.mul_prod_erase _ _ hi, map_mul, map_mul, ← mul_assoc, hP]

theorem poly_sum_exists_lem {K F : Type} [Field K] [Field F] [Algebra K F] {t f : F}
    (ht : Transcendental K t) (hf : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) f) :
    ∃ (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K), Δ ≠ 0 ∧
      (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0 := by
  classical
  have hi : IsIntegral (IntermediateField.adjoin K ({t} : Set F)) f := hf.isIntegral
  obtain ⟨q, h_step_hyp_9328⟩ : ∃ q, q = minpoly (IntermediateField.adjoin K ({t} : Set F)) f := ⟨_, rfl⟩
  have hm : q.Monic := h_step_hyp_9328 ▸ minpoly.monic hi
  have hq : f ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree,
      algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i = 0 := by
    have h : Polynomial.aeval f q = 0 := h_step_hyp_9328 ▸ minpoly.aeval _ f
    rw [hm.as_sum] at h
    simpa only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul,
      Polynomial.aeval_C] using h
  obtain ⟨Δ, hΔ, hb⟩ := poly_eq_lem_92 ht q.natDegree
    (fun i => algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i))
    (fun i => (q.coeff i).2)
  choose! b hb using hb
  refine ⟨Δ, q.natDegree, fun i => b i * Δ ^ (q.natDegree - 1 - i), hΔ, ?_⟩
  have key : ∀ i ∈ Finset.range q.natDegree,
      Polynomial.aeval t (b i * Δ ^ (q.natDegree - 1 - i)) * (Polynomial.aeval t Δ * f) ^ i =
      Polynomial.aeval t Δ ^ q.natDegree *
        (algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i) := by
    intro i hi
    have core_arithmetic_prop_lem_2620 := Finset.mem_range.mp hi
    have e : Polynomial.aeval t Δ ^ q.natDegree = Polynomial.aeval t Δ ^ (q.natDegree - 1 - i) *
        Polynomial.aeval t Δ ^ i * Polynomial.aeval t Δ := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [map_mul, map_pow, ← hb i hi, mul_pow, e]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, hq, mul_zero]

theorem artin_galois_exists_of_poly_sum_lem {K F : Type} [NormedField K] [Field F] [Algebra K F] {t f : F}
    (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K) (hΔ : Δ ≠ 0)
    (he : (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0) :
    ∃ (D : F) (k : ℕ), (∀ w ∈ PolynomialRingsNs106 K t, w D = 1) ∧ D * f ∈ CoreArithmeticNs912 K t k := by
  classical
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, hmax⟩ := Finset.exists_max_image Δ.support (fun i => ‖Δ.coeff i‖)
    (Polynomial.support_nonempty.2 hΔ)
  have hc0 : Δ.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 matrix_linear_eq_zero_lem_1390
  refine ⟨algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ,
    (Finset.range n).sup fun i => (a i).natDegree, ?_, ?_⟩
  · intro w hw
    have hs : w (Polynomial.aeval t Δ) = w (algebraMap K F (Δ.coeff i0)) := by
      rw [hw.2 Δ]
      apply le_antisymm
      · exact Finset.sup_le fun i hi => (hw.1 _ _).2 (hmax i hi)
      · exact Finset.le_sup (f := fun m => w (algebraMap K F (Δ.coeff m))) matrix_linear_eq_zero_lem_1390
    have coeff_ne_zero_of_val_lem : w (algebraMap K F (Δ.coeff i0)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc0
    rw [map_mul, hs, map_inv₀, map_inv₀, inv_mul_cancel₀ coeff_ne_zero_of_val_lem]
  · apply artin_galois_mem_of_poly_nat_deg_lem_2 n (fun i => a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i)))
    · intro i hi
      exact (Polynomial.natDegree_mul_C_le _ _).trans
        (Finset.le_sup (f := fun m => (a m).natDegree) (Finset.mem_range.2 hi))
    · have key : ∀ i ∈ Finset.range n,
          Polynomial.aeval t (a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i))) *
            (algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ * f) ^ i =
          algebraMap K F (Δ.coeff i0)⁻¹ ^ n *
            (Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i) := by
        intro i hi
        rw [map_mul, Polynomial.aeval_C, map_pow]
        conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
        ring
      rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_assoc, mul_pow, ← mul_add, he,
        mul_zero]

theorem artin_galois_lt_lem_622 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {t : F}
    {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 (PadicAlgCl 2) t) :
    w (algebraMap (PadicAlgCl 2) F 2) < 1 := by
  obtain ⟨hN, -⟩ := hw
  have h2 : ‖(2 : PadicAlgCl 2)‖ < 1 := by
    have e : (2 : PadicAlgCl 2) = algebraMap ℚ_[2] (PadicAlgCl 2) ((2 : ℕ) : ℚ_[2]) := by
      rw [map_natCast]; norm_num
    rw [e, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have h := (hN 1 2).not.2 (by rw [norm_one]; exact not_le.2 h2)
  rw [map_one, map_one] at h
  exact not_le.1 h

end ArtinGaloisNs1498

theorem ArtinGaloisNs1498 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    (hC : MatrixLinearNs232 (PadicAlgCl 2) F) (t : F) (ht : Transcendental (PadicAlgCl 2) t) :
    ∃ E : Finset (ℕ × F), ∀ w ∈ PolynomialRingsNs106 (PadicAlgCl 2) t, ∃ q ∈ E,
      q.2 ∈ CoreArithmeticNs912 (PadicAlgCl 2) t q.1 ∧ Le (PadicAlgCl 2) t q.2 1 ∧ w q.2 = 1 ∧
      ∀ w' ∈ PolynomialRingsNs106 (PadicAlgCl 2) t, w' q.2 = 1 → w'.IsEquiv w := by
  classical
  obtain ⟨⟨t₀, -, h_step_hyp_25364⟩, -⟩ := hC
  have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F :=
    ArtinGaloisNs1498.artin_galois_finite_lem_56 h_step_hyp_25364 (ArtinGaloisNs1498.artin_galois_prop_lem_2640 h_step_hyp_25364 ht)
  have hr : ∀ w ∈ PolynomialRingsNs106 (PadicAlgCl 2) t, ∀ g, IsPolynomialRingsIffPred48 (w g) = 0 :=
    fun w hw g => ArtinGaloisNs1498.artin_galois_eq_zero_lem_480 hfin hw g
  have hn : ∀ w ∈ PolynomialRingsNs106 (PadicAlgCl 2) t, ∃ g : F, g ≠ 0 ∧ w g < 1 := fun w hw =>
    ⟨algebraMap (PadicAlgCl 2) F 2, (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 two_ne_zero,
      ArtinGaloisNs1498.artin_galois_lt_lem_622 hw⟩
  have hbound : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ PolynomialRingsNs106 (PadicAlgCl 2) t) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) →
      m ≤ Module.finrank (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F := by
    intro m ws hws coeff_ne_zero_of_val_lem
    choose f hf1 hf2 using fun i =>
      ArtinGaloisNs1498.artin_galois_exists_lem_206 ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) coeff_ne_zero_of_val_lem i
    have hli := ArtinGaloisNs1498.lin_indep_prop_lem_56 ws hws f hf1 hf2
    simpa using hli.fintype_card_le_finrank
  obtain ⟨m, ws, hws, coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_7230⟩ := ArtinGaloisNs1498.artin_galois_exists_lem_340 _ _ hbound
  choose f hf1 hf2 using fun i =>
    ArtinGaloisNs1498.artin_galois_exists_lem_206 ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) coeff_ne_zero_of_val_lem i
  choose Δ n a hΔ he using fun i =>
    ArtinGaloisNs1498.poly_sum_exists_lem ht (Algebra.IsAlgebraic.isAlgebraic (R :=
      IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) (f i))
  choose D k hD hk using fun i => ArtinGaloisNs1498.artin_galois_exists_of_poly_sum_lem (Δ i) (n i) (a i) (hΔ i) (he i)
  have hfi : ∀ i, ws i (f i) = 1 := fun i => by
    have h := (ws i).map_eq_of_sub_lt (x := 1) (y := f i) (by rw [map_one]; exact hf1 i)
    rwa [map_one] at h
  have zmodDef_48 : ∀ i, ∀ w' ∈ PolynomialRingsNs106 (PadicAlgCl 2) t, w' (D i * f i) = w' (f i) := fun i w' hw' => by
    rw [map_mul, hD i w' hw', one_mul]
  have hle : ∀ i, ∀ w' ∈ PolynomialRingsNs106 (PadicAlgCl 2) t, w' (f i) ≤ 1 := by
    intro i w' hw'
    obtain ⟨j, hj⟩ := core_arithmetic_eq_lem_7230 w' hw'
    have h1 : ws j (f i) ≤ ws j 1 := by
      rw [map_one]
      by_cases hji : j = i
      · subst hji; exact (hfi j).le
      · exact (hf2 i j hji).le
    simpa using (hj (f i) 1).1 h1
  refine ⟨Finset.univ.image (fun i => (k i, D i * f i)), ?_⟩
  intro w hw
  obtain ⟨i, hi⟩ := core_arithmetic_eq_lem_7230 w hw
  refine ⟨(k i, D i * f i), Finset.mem_image_of_mem _ (Finset.mem_univ i), hk i, ?_, ?_, ?_⟩
  · intro w' hw' c hc
    rw [zmodDef_48 i w' hw']
    have h1 : w' (algebraMap (PadicAlgCl 2) F 1) ≤ w' (algebraMap (PadicAlgCl 2) F c) :=
      (hw'.1 1 c).2 (by simpa using hc)
    rw [map_one, map_one] at h1
    exact (hle i w' hw').trans h1
  · show w (D i * f i) = 1
    rw [zmodDef_48 i w hw]
    refine le_antisymm (hle i w hw) ?_
    have h1 : ws i 1 ≤ ws i (f i) := by rw [hfi i, map_one]
    simpa using (hi 1 (f i)).1 h1
  · intro w' hw' h1
    rw [zmodDef_48 i w' hw'] at h1
    obtain ⟨j, hj⟩ := core_arithmetic_eq_lem_7230 w' hw'
    have hji : j = i := by
      by_contra hji
      have h2 : w' 1 ≤ w' (f i) := by rw [h1, map_one]
      have h3 := (hj 1 (f i)).2 h2
      rw [map_one] at h3
      exact absurd (hf2 i j hji) (not_lt.2 h3)
    subst hji
    exact hj.symm.trans hi

theorem artin_galois_ne_zero_lem_168 {γ : Γ} (h : 1 ≤ γ) : 0 ≤ matrixLinearDef_900 γ := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    exact absurd h (not_le.2 zero_lt_one)
  rw [artin_galois_eq_lem_10274 γ h0, exp_norm_eq_lem, artin_galois_iff_lem_20] at h
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem artin_galois_prop_of_norm_lem_4 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T)
    (hn : ∀ x, FinPlaceDetStruct (PadicAlgCl 2) (N.S x).polynomial_rings_lt_lem_158) (s t : F) (k : ℕ) (b c : PadicAlgCl 2)
    (u : Valuation F Γ) (hu : Place (PadicAlgCl 2) u) (hb : ‖b‖ ≤ 1) (hc : 1 ≤ ‖c‖)
    (hut : u (t - algebraMap (PadicAlgCl 2) F b) < 1)
    (hus : u (s - algebraMap (PadicAlgCl 2) F c) < 1)
    (hbase : t - algebraMap (PadicAlgCl 2) F b ∈ base)
    (coeff_ne_zero_of_val_lem : t - algebraMap (PadicAlgCl 2) F b ≠ 0) (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) :
    ∃ x, 0 ≤ lam (N.S x) s t k := by
  set g := t - algebraMap (PadicAlgCl 2) F b with hg
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, fun h0 => by
    have h1 := abs_le_lem_342 hu coeff_ne_zero_of_val_lem h0
    rw [h1] at hut
    exact lt_irrefl _ hut⟩
  have core_arithmetic_eq_lem_15176 : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have matrix_linear_eq_lem_8968 := ((A.H i).place a hIn).1
  have h_le_hyp_6738 : (A.H i).u a g < 1 := core_arithmetic_eq_lem_15176.lt_one_iff_lt_one.1 hut
  have h_step_hyp_13270 : IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0 := fun h0 => by
    have h1 := abs_le_lem_342 matrix_linear_eq_lem_8968 coeff_ne_zero_of_val_lem h0
    rw [h1] at h_le_hyp_6738
    exact lt_irrefl _ h_le_hyp_6738
  obtain ⟨e, -, IsTensorLiouvillePropPred10⟩ := N.marks i a hIn ⟨g, hbase, h_step_hyp_13270⟩
  obtain ⟨-, hE⟩ := IsTensorLiouvillePropPred10
  refine ⟨e.1, ?_⟩
  have hS := (N.S e.1).size e.2
  have hTs := hT (i, a)
  have h_ne_zero_hyp_144 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc
    linarith
  have hws : (N.S e.1).w e.2 s = (N.S e.1).w e.2 (algebraMap (PadicAlgCl 2) F c) :=
    (hE s hTs.1).2.2 c h_ne_zero_hyp_144 (core_arithmetic_eq_lem_15176.lt_one_iff_lt_one.1 hus)
  have hs0 : 0 ≤ matrixLinearDef_900 ((N.S e.1).polynomial_rings_lt_lem_158 s) := by
    rw [← hS s, hws, hS]
    apply artin_galois_ne_zero_lem_168
    have := ((hn e.1) 1 c).2 (by simpa using hc)
    simpa using this
  have matrix_linear_exists_lem_1318 : matrixLinearDef_900 ((N.S e.1).polynomial_rings_lt_lem_158 t) ≤ 0 := by
    rw [← hS t]
    by_cases polynomial_rings_eq_lem_496 : b = 0
    · have h1 : (A.H i).u a (t - 1 - algebraMap (PadicAlgCl 2) F (-1)) < 1 := by
        have : t - 1 - algebraMap (PadicAlgCl 2) F (-1) = g := by simp [hg, polynomial_rings_eq_lem_496]
        rw [this]
        exact h_le_hyp_6738
      have h2 := (hE (t - 1) hTs.2.2).2.2 (-1) (neg_ne_zero.2 one_ne_zero) h1
      apply abs_ne_zero_lem_18
      have : t = (t - 1) + 1 := by ring
      rw [this]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [h2]
        simp
      · simp
    · have h2 := (hE t hTs.2.1).2.2 b polynomial_rings_eq_lem_496 h_le_hyp_6738
      rw [h2, hS]
      apply abs_ne_zero_lem_18
      have := ((hn e.1) b 1).2 (by simpa using hb)
      simpa using this
  unfold lam
  rw [max_eq_left matrix_linear_exists_lem_1318, mul_zero, sub_zero]
  exact hs0

theorem artin_galois_le_lem_2666 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {S : CoreArithmeticNs212 2 (PadicAlgCl 2) F D} (d : S.Dir) {g : F}
    (h : S.polynomial_rings_lt_lem_158 g ≤ 1) (ho : IsPolynomialRingsIffPred48 (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases matrixLinearDef_936 : g = 0
  · simp [matrixLinearDef_936]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
  have hx0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
  rw [artin_galois_le_of_val_lem hx0 one_ne_zero] at h
  rw [artin_galois_le_of_val_lem hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.prop_fld_810 g] at h'⟩

theorem artin_galois_le_lem_2426 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : CoreArithmeticNs212 2 (PadicAlgCl 2) F D) {t : F}
    (mvpoly_poly_submodule_exists_lem_6 : ¬ (S.polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : PadicAlgCl 2, ¬ S.polynomial_rings_lt_lem_158 (t - algebraMap (PadicAlgCl 2) F c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 t) 1 with h | h | h
  · exact Or.inl fun d => (core_arithmetic_lt_lem_446 (S := S) d h).le
  · push_neg at mvpoly_poly_submodule_exists_lem_6
    obtain ⟨c, hc⟩ := mvpoly_poly_submodule_exists_lem_6 h
    left
    intro d
    have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.polynomial_rings_lt_lem_158.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (core_arithmetic_lt_lem_446 (S := S) d hc).le (artin_galois_le_lem_2666 d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using core_arithmetic_lt_lem_164 (S := S) d (show S.polynomial_rings_lt_lem_158 1 < S.polynomial_rings_lt_lem_158 t by simpa using h)

theorem artin_galois_exists_lem_494 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T) (hF : IsDerivNormExistsPred D) (t : F)
    (matrix_linear_mem_lem_1702 : Transcendental (PadicAlgCl 2) t) (h1 : (1 : F) ∈ base) (val_prod_le_lem_4 : t ∈ base)
    (hT : ∀ σ, t ∈ T σ) : ∃ x, WittSubspaceNs904 (N.S x) t := by
  have hD : D t ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hF.ker t h
    exact matrix_linear_mem_lem_1702 (by rw [hc]; exact isAlgebraic_algebraMap c)
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  by_contra hno
  have sg : ∀ x, (∀ d, (N.S x).w d t ≤ 1) ∨ ∀ d, 1 < (N.S x).w d t :=
    fun x => artin_galois_le_lem_2426 (N.S x) fun h => hno ⟨x, h⟩
  obtain ⟨x, d, hx⟩ := N.full t val_prod_le_lem_4 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := N.full 1 h1 t val_prod_le_lem_4 (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have step : ∀ y z, (∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) →
      ((∀ d, (N.S y).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    rintro y z ⟨e1, e2, he⟩
    obtain ⟨-, len, -, hl⟩ := N.edge _ _ he
    have key := (hl t (hT _)).2.2
    constructor
    · intro hy
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (key.1 (hy e1))
    · intro hz
      exact (sg y).resolve_right fun h => not_le.2 (h e1) (key.2 (hz e2))
  have core_arithmetic_eq_lem_7230 : ∀ z, ((∀ d, (N.S N.root).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    intro z
    have hz := N.conn z
    induction hz with
    | refl => exact Iff.rfl
    | tail _ hyz ih => exact ih.trans (step _ _ hyz)
  have polynomialRingsDef_452 : ∀ d, (N.S x).w d t ≤ 1 := (sg x).resolve_right fun h => lt_asymm hx (h d)
  exact not_lt.2 ((core_arithmetic_eq_lem_7230 x').1 ((core_arithmetic_eq_lem_7230 x).2 polynomialRingsDef_452) d') hx'

theorem artin_galois_ne_zero_lem_430 {γ : Γ} (h : 1 < γ) : 0 ≤ matrixLinearDef_900 γ := by
  have h0 : γ ≠ 0 := (zero_lt_one.trans h).ne'
  have h1 := not_le.2 h
  rw [artin_galois_eq_lem_10274 γ h0, exp_norm_eq_lem, artin_galois_iff_lem_20] at h1
  push_neg at h1
  exact h1.1

theorem artin_galois_le_lem_1218 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : CoreArithmeticNs212 2 (PadicAlgCl 2) F D) (d : S.Dir) {g : F}
    (h : S.polynomial_rings_lt_lem_158 g ≤ 1) (ho : IsPolynomialRingsIffPred48 (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases matrixLinearDef_936 : g = 0
  · simp [matrixLinearDef_936]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
  have hx0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
  rw [artin_galois_le_of_val_lem hx0 one_ne_zero] at h
  rw [artin_galois_le_of_val_lem hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.prop_fld_810 g] at h'⟩

theorem artin_galois_le_lem_1572 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : CoreArithmeticNs212 2 (PadicAlgCl 2) F D) {t : F}
    (mvpoly_poly_submodule_exists_lem_6 : ¬ WittSubspaceNs904 S t) : (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 t) 1 with h | h | h
  · exact Or.inl fun d => (core_arithmetic_lt_lem_446 S d h).le
  · have hc : ∃ c : PadicAlgCl 2, S.polynomial_rings_lt_lem_158 (t - algebraMap (PadicAlgCl 2) F c) < 1 := by
      by_contra hn
      push_neg at hn
      exact mvpoly_poly_submodule_exists_lem_6 ⟨h, fun c => not_lt.2 (hn c)⟩
    obtain ⟨c, hc⟩ := hc
    left
    intro d
    have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.polynomial_rings_lt_lem_158.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (core_arithmetic_lt_lem_446 S d hc).le (artin_galois_le_lem_1218 S d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using core_arithmetic_lt_lem_164 S d (show S.polynomial_rings_lt_lem_158 1 < S.polynomial_rings_lt_lem_158 t by simpa using h)

theorem artin_galois_eq_lem_2580 {F : Type} [Field F] (w : Valuation F Γ) {s t : F} (hs : s ≠ 0)
    (ht : t ≠ 0) (k : ℕ) : IsPolynomialRingsIffPred48 (w (s * t ^ (-(k : ℤ)))) = IsPolynomialRingsIffPred48 (w s) - k * IsPolynomialRingsIffPred48 (w t) := by
  have e1 := artin_galois_eq_lem_10274 (w s) ((Valuation.ne_zero_iff w).2 hs)
  have e2 := artin_galois_eq_lem_10274 (w t) ((Valuation.ne_zero_iff w).2 ht)
  rw [map_mul, map_zpow₀, e1, e2, artin_galois_iff_lem_638, artin_galois_eq_lem_122]
  simp only [artin_galois_ne_zero_lem_282]
  ring

theorem artin_galois_eq_zero_of_abs_sum_lem_2 {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (hnn : ∀ d, 0 ≤ f d) (d : α) : f d = 0 :=
  le_antisymm (hsum ▸ single_le_finsum d hfin hnn) (hnn d)

theorem artin_galois_le_lem_2680 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {u : Valuation F Γ}
    (hu : Place (PadicAlgCl 2) u) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) {k : ℕ}
    (h : u s ≤ u t ^ k) : k * IsPolynomialRingsIffPred48 (u t) ≤ IsPolynomialRingsIffPred48 (u s) := by
  rw [artin_galois_eq_lem_10274 (u s) ((Valuation.ne_zero_iff _).2 hs), artin_galois_eq_lem_10274 (u t) ((Valuation.ne_zero_iff _).2 ht),
    hu.1, hu.1, ← zpow_natCast, artin_galois_iff_lem_638, artin_galois_iff_lem_20] at h
  rcases h with h | ⟨-, h⟩
  · simp at h
  · exact h

theorem artin_galois_lt_lem_600 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : (N.S x).w d t ≤ 1) :
    ∃ len : ℝ, 0 < len ∧
      lam (N.S e'.1) s t k = lam (N.S x) s t k - len * IsPolynomialRingsIffPred48 ((N.S x).w d s) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, det_eq_lem_132, -⟩ := hg s (hT _).1
  obtain ⟨-, -, polynomial_rings_le_lem_24⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have ex : matrixLinearDef_900 ((N.S x).polynomial_rings_lt_lem_158 t) ≤ 0 := by rw [← (N.S x).size d t]; exact abs_ne_zero_lem_18 h1
  have mvpolyPolyMvpolyDef_202 : matrixLinearDef_900 ((N.S e'.1).polynomial_rings_lt_lem_158 t) ≤ 0 := by
    rw [← (N.S e'.1).size e'.2 t]; exact abs_ne_zero_lem_18 (polynomial_rings_le_lem_24.1 h1)
  have sum_eq_lem_1098 : matrixLinearDef_900 ((N.S e'.1).polynomial_rings_lt_lem_158 s) = matrixLinearDef_900 ((N.S x).polynomial_rings_lt_lem_158 s) - len * IsPolynomialRingsIffPred48 ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact det_eq_lem_132
  unfold lam
  rw [max_eq_left ex, max_eq_left mvpolyPolyMvpolyDef_202, sum_eq_lem_1098]
  ring

theorem artin_galois_lt_lem_628 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : 1 < (N.S x).w d t) :
    ∃ len : ℝ, 0 < len ∧ lam (N.S e'.1) s t k =
      lam (N.S x) s t k - len * (IsPolynomialRingsIffPred48 ((N.S x).w d s) - k * IsPolynomialRingsIffPred48 ((N.S x).w d t)) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, det_eq_lem_132, -⟩ := hg s (hT _).1
  obtain ⟨-, polynomial_rings_eq_lem_2624, polynomial_rings_le_lem_24⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have h_eq_hyp_8490 : 1 < (N.S e'.1).w e'.2 t := lt_of_not_ge fun h => not_le.2 h1 (polynomial_rings_le_lem_24.2 h)
  have ex : 0 ≤ matrixLinearDef_900 ((N.S x).polynomial_rings_lt_lem_158 t) := by
    rw [← (N.S x).size d t]; exact artin_galois_ne_zero_lem_430 h1
  have mvpolyPolyMvpolyDef_202 : 0 ≤ matrixLinearDef_900 ((N.S e'.1).polynomial_rings_lt_lem_158 t) := by
    rw [← (N.S e'.1).size e'.2 t]; exact artin_galois_ne_zero_lem_430 h_eq_hyp_8490
  have sum_eq_lem_1098 : matrixLinearDef_900 ((N.S e'.1).polynomial_rings_lt_lem_158 s) = matrixLinearDef_900 ((N.S x).polynomial_rings_lt_lem_158 s) - len * IsPolynomialRingsIffPred48 ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact det_eq_lem_132
  have measurableDef_2 : matrixLinearDef_900 ((N.S e'.1).polynomial_rings_lt_lem_158 t) = matrixLinearDef_900 ((N.S x).polynomial_rings_lt_lem_158 t) - len * IsPolynomialRingsIffPred48 ((N.S x).w d t) := by
    rw [← (N.S e'.1).size e'.2 t, ← (N.S x).size d t]; exact polynomial_rings_eq_lem_2624
  unfold lam
  rw [max_eq_right ex, max_eq_right mvpolyPolyMvpolyDef_202, sum_eq_lem_1098, measurableDef_2]
  ring

theorem artin_galois_prop_lem_2362 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : MatrixLinearNs52 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : CoreArithmeticCatNs A base T) (s t : F) (k : ℕ)
    (hs0 : s ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0) (finrank_le_lem_260 : s ∈ base) (val_prod_le_lem_4 : t ∈ base)
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) (h_step_hyp_8086 : s ∈ CoreArithmeticNs912 (PadicAlgCl 2) t k) (x : N.V)
    (hmax : ∀ y, lam (N.S y) s t k ≤ lam (N.S x) s t k) (mvpoly_poly_submodule_exists_lem_6 : ¬ WittSubspaceNs904 (N.S x) t) :
    ∀ d y d', N.Edge ⟨x, d⟩ ⟨y, d'⟩ → lam (N.S y) s t k = lam (N.S x) s t k := by
  intro d y d' he
  have matrix_linear_eq_lem_8968 : ∀ (i : A.I) (a : PadicAlgCl 2), ArtinGaloisNs846 (A.c i) a → Place (PadicAlgCl 2) ((A.H i).u a) :=
    fun i a h => ((A.H i).place a h).1
  rcases artin_galois_le_lem_1572 (N.S x) mvpoly_poly_submodule_exists_lem_6 with h1 | h1
  · have hnn : ∀ d0, 0 ≤ IsPolynomialRingsIffPred48 ((N.S x).w d0 s) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', matrix_linear_eq_zero_lem_1192⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · obtain ⟨len, hlen, hl⟩ := artin_galois_lt_lem_600 N hT matrix_linear_eq_zero_lem_1192 (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push_neg at hneg
        have h_eventually_hyp_108 : ((IsPolynomialRingsIffPred48 ((N.S x).w d0 s) : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
        linarith [mul_neg_of_pos_of_neg hlen h_eventually_hyp_108]
      · exact hw s fun b hb => (abs_le_lem_342 (matrix_linear_eq_lem_8968 _ b (hP b hb).1) hs0 ((hP b hb).2 s finrank_le_lem_260)).le
      · have hu := matrix_linear_eq_lem_8968 _ _ hIn
        obtain ⟨primeSpectrumIdealDef_6, -, -⟩ := hT' s (hT _).1
        obtain ⟨-, hut, -⟩ := hT' t (hT _).2.1
        have hus := h_step_hyp_8086 _ hu
        rw [max_eq_left (hut (h1 d0)), one_pow] at hus
        have h_step_hyp_43558 : IsPolynomialRingsIffPred48 ((N.S x).w d0 s) = _ := primeSpectrumIdealDef_6
        rw [h_step_hyp_43558]
        exact (ideal_val_iff_of_fin_place_lem _ (hu.1 s)).1 hus
    have h0 := artin_galois_eq_zero_of_abs_sum_lem_2 _ ((N.S x).fin s) ((N.S x).sum s) hnn d
    obtain ⟨len, -, hl⟩ := artin_galois_lt_lem_600 N hT he (h1 d)
    rw [h0, Int.cast_zero, mul_zero, sub_zero] at hl
    exact hl
  · have hf : ∀ w : Valuation F Γ, IsPolynomialRingsIffPred48 (w (s * t ^ (-(k : ℤ)))) = IsPolynomialRingsIffPred48 (w s) - k * IsPolynomialRingsIffPred48 (w t) :=
      fun w => artin_galois_eq_lem_2580 w hs0 matrix_linear_exists_lem_1318 k
    have hnn : ∀ d0, 0 ≤ IsPolynomialRingsIffPred48 ((N.S x).w d0 (s * t ^ (-(k : ℤ)))) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', matrix_linear_eq_zero_lem_1192⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · rw [hf]
        obtain ⟨len, hlen, hl⟩ := artin_galois_lt_lem_628 N hT matrix_linear_eq_zero_lem_1192 (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push_neg at hneg
        have h_eventually_hyp_108 : ((IsPolynomialRingsIffPred48 ((N.S x).w d0 s) - k * IsPolynomialRingsIffPred48 ((N.S x).w d0 t) : ℤ) : ℝ) < 0 := by
          exact_mod_cast hneg
        push_cast at h_eventually_hyp_108
        linarith [mul_neg_of_pos_of_neg hlen h_eventually_hyp_108]
      · refine hw _ fun b hb => ?_
        have hu := matrix_linear_eq_lem_8968 _ b (hP b hb).1
        rw [map_mul, map_zpow₀, abs_le_lem_342 hu hs0 ((hP b hb).2 s finrank_le_lem_260),
          abs_le_lem_342 hu matrix_linear_exists_lem_1318 ((hP b hb).2 t val_prod_le_lem_4)]
        simp
      · have hu := matrix_linear_eq_lem_8968 _ _ hIn
        obtain ⟨primeSpectrumIdealDef_6, -, -⟩ := hT' s (hT _).1
        obtain ⟨h_exists_hyp_350, -, -⟩ := hT' t (hT _).2.1
        obtain ⟨h_le_hyp_1830, -, -⟩ := hT' (t - 1) (hT _).2.2
        have h_step_hyp_43558 : IsPolynomialRingsIffPred48 ((N.S x).w d0 s) = _ := primeSpectrumIdealDef_6
        have h_step_hyp_50590 : IsPolynomialRingsIffPred48 ((N.S x).w d0 t) = _ := h_exists_hyp_350
        have h_le_hyp_14966 : IsPolynomialRingsIffPred48 ((N.S x).w d0 (t - 1)) = _ := h_le_hyp_1830
        have core_arithmetic_eq_lem_1284 : 1 ≤ (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 t := by
          by_contra hlt
          push_neg at hlt
          have e1 : (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 (t - 1) = 1 := by
            rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
          have e2 : (N.S x).w d0 (t - 1) = (N.S x).w d0 t :=
            Valuation.map_sub_eq_of_lt_left _ (by rw [map_one]; exact h1 d0)
          refine hlt.ne (abs_le_lem_342 hu matrix_linear_exists_lem_1318 ?_)
          rw [← h_step_hyp_50590, ← e2, h_le_hyp_14966, e1, exp_norm_eq_lem, artin_galois_ne_zero_lem_282]
        rw [hf, h_step_hyp_43558, h_step_hyp_50590]
        have hus := h_step_hyp_8086 _ hu
        rw [max_eq_right core_arithmetic_eq_lem_1284] at hus
        linarith [artin_galois_le_lem_2680 hu hs0 matrix_linear_exists_lem_1318 hus]
    have h0 := artin_galois_eq_zero_of_abs_sum_lem_2 _ ((N.S x).fin _) ((N.S x).sum _) hnn d
    rw [hf] at h0
    obtain ⟨len, -, hl⟩ := artin_galois_lt_lem_628 N hT he (h1 d)
    have h_deriv_hyp_28 : ((IsPolynomialRingsIffPred48 ((N.S x).w d s) : ℝ) - k * IsPolynomialRingsIffPred48 ((N.S x).w d t)) = 0 := by exact_mod_cast h0
    rw [h_deriv_hyp_28, mul_zero, sub_zero] at hl
    exact hl

theorem artin_galois_prop_lem_1146 {V : Type} (R : V → V → Prop) (hsymm : ∀ x y, R x y → R y x)
    {a b : V} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih

theorem artin_galois_exists_lem_584 {V : Type} [Finite V] (R : V → V → Prop) (root : V)
    (hsymm : ∀ x y, R x y → R y x) (hconn : ∀ x, Relation.ReflTransGen R root x) (f : V → ℝ)
    (G : V → Prop) (hG : ∃ x, G x)
    (core_arithmetic_exists_lem_630 : ∀ x, (∀ y, f y ≤ f x) → ¬ G x → ∀ y, R x y → f y = f x) :
    ∃ x, G x ∧ ∀ y, f y ≤ f x := by
  classical
  obtain ⟨x0, hx0⟩ := hG
  obtain ⟨m, hm⟩ : ∃ m, ∀ y, f y ≤ f m := by
    haveI := Fintype.ofFinite V
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ f ⟨x0, Finset.mem_univ _⟩
    exact ⟨m, fun y => hm y (Finset.mem_univ _)⟩
  by_contra hno
  have key : ∀ x, (∀ y, f y ≤ f x) → ¬ G x := fun x hx hg => hno ⟨x, hg, hx⟩
  have h_mem_hyp_3012 : Relation.ReflTransGen R m x0 :=
    (artin_galois_prop_lem_1146 R hsymm (hconn m)).trans (hconn x0)
  have core_arithmetic_eq_lem_7230 : ∀ z, Relation.ReflTransGen R m z → ∀ y, f y ≤ f z := by
    intro z hz
    induction hz with
    | refl => exact hm
    | tail _ hbc ih =>
      intro y
      rw [core_arithmetic_exists_lem_630 _ ih (key _ ih) _ hbc]
      exact ih y
  exact key x0 (core_arithmetic_eq_lem_7230 x0 h_mem_hyp_3012) hx0

theorem norm_eq_lem_456 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := by
  have h := PadicAlgCl.norm_extends (p := 2) ((2 : ℕ) : ℚ_[2])
  rw [map_natCast, Padic.norm_p] at h
  rw [show (2 : PadicAlgCl 2) = ((2 : ℕ) : PadicAlgCl 2) by norm_num, h]
  norm_num

end ArtinGaloisNs340

namespace ArtinGaloisNs340

theorem artin_galois_prop_lem_1796 (hSp : ExpanderPlaquetteDuality) (hN : IsCoreArithmeticEqPred2424) (h_ideal_hyp_96 : LevelSeven.PolynomialRingsNs1300) {F : Type} [Field F]
    [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F}
    (A : MatrixLinearNs52 l D) (hA : A.ConvexMeasureNs1206) (hF : IsDerivNormExistsPred D) (hC : MatrixLinearNs232 (PadicAlgCl 2) F) : ArtinGaloisNs1314 D := by
  classical
  intro base sum_eq_lem_2612 hb ht
  let ι := algebraMap (PadicAlgCl 2) F
  let Q : Set F := (fun q : F × F => q.1 / q.2) '' (base ×ˢ base)
  have hQ : Q.Finite := (hb.prod hb).image _
  let E : F → Finset (ℕ × F) := fun t =>
    if h : Transcendental (PadicAlgCl 2) t then (ArtinGaloisNs1498 hC t h).choose else ∅
  let h_step_hyp_55896 : F → F → PadicAlgCl 2 := fun t s =>
    if h : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), Place (PadicAlgCl 2) u ∧
      u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (s - ι c) < 1 ∧ 1 ≤ ‖c‖ then h.choose else 0
  let X : Set F := ⋃ t ∈ Q, ⋃ q ∈ (E t : Set (ℕ × F)), ({t, q.2, t - ι (h_step_hyp_55896 t q.2), t - 1} : Set F)
  have hX : X.Finite := hQ.biUnion fun t _ => (E t).finite_toSet.biUnion fun q _ =>
    (((Set.finite_singleton _).insert _).insert _).insert _
  let base' : Set F := insert 1 (base ∪ X)
  have hb' : base'.Finite := (hb.union hX).insert _
  have hsub : base ⊆ base' := fun g hg => Set.mem_insert_of_mem _ (Or.inl hg)
  let cand : A.I × PadicAlgCl 2 → F → Finset (PadicAlgCl 2) := fun σ g =>
    (norm_exists_lem_216 A hA σ g).choose
  let T : A.I × PadicAlgCl 2 → Set F := fun σ => sum_eq_lem_2612 ((A.H σ.1).δ σ.2) ∪ X ∪
    ⋃ g ∈ sum_eq_lem_2612 ((A.H σ.1).δ σ.2), (fun c => g - ι c) '' (cand σ g : Set (PadicAlgCl 2))
  have hT : ∀ σ, (T σ).Finite := fun σ => ((ht _).union hX).union ((ht _).biUnion fun g _ =>
    (cand σ g).finite_toSet.image _)
  have h_step_hyp_43706 : ∀ σ, sum_eq_lem_2612 ((A.H σ.1).δ σ.2) ⊆ T σ := fun σ g hg => Or.inl (Or.inl hg)
  have h_le_hyp_470 : ∀ σ, X ⊆ T σ := fun σ g hg => Or.inl (Or.inr hg)
  obtain ⟨N⟩ := hN 2 F D l A hF base' T hb' hT
  have hn : ∀ x, FinPlaceDetStruct (PadicAlgCl 2) (N.S x).polynomial_rings_lt_lem_158 := fun x => artin_galois_prop_lem_302 N x
  have h_step_hyp_47216 : ∀ (x : N.V) (d : (N.S x).Dir) (c : PadicAlgCl 2), ‖c‖ < 1 → (N.S x).w d (ι c) < 1 := by
    intro x d c hc
    refine core_arithmetic_lt_lem_446 (N.S x) d ?_
    have : ¬ (N.S x).polynomial_rings_lt_lem_158 (ι 1) ≤ (N.S x).polynomial_rings_lt_lem_158 (ι c) := fun h => (not_le.2 hc) (by simpa using (hn x 1 c).1 h)
    simpa [ι] using lt_of_not_ge this
  refine ⟨artinGaloisDef_132 hF hsub h_step_hyp_43706 N, ⟨matrix_linear_prop_of_matrix_lem hF hsub h_step_hyp_43706 N⟩,
    fun x => ⟨artin_galois_prop_lem_1620 h_ideal_hyp_96 A hA hF N x, hn x⟩, ?_, ?_⟩
  · intro g hg h hh w hw
    have h_step_hyp_22374 : g / h ∈ Q := ⟨(g, h), ⟨hg, hh⟩, rfl⟩
    by_cases matrix_linear_mem_lem_1702 : Transcendental (PadicAlgCl 2) (g / h)
    swap
    · obtain ⟨c, hc⟩ := hC.2 (g / h) (not_not.1 matrix_linear_mem_lem_1702)
      rw [← hc] at hw
      exact (artin_galois_not_lem_32 hw).elim
    set t := g / h with h_step_hyp_29808
    obtain ⟨q, h_ne_zero_hyp_1862, polynomial_rings_eq_lem_774, norm_le_lem_540, hq3, hq4⟩ := (ArtinGaloisNs1498 hC t matrix_linear_mem_lem_1702).choose_spec w hw
    have h_mem_hyp_3178 : q ∈ E t := by simp only [E, dif_pos matrix_linear_mem_lem_1702]; exact h_ne_zero_hyp_1862
    have h2 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := norm_eq_lem_456
    have hspec : Spec (PadicAlgCl 2) t := by
      have := hSp (PadicAlgCl 2) F D ![t, t, t, t] 0 h2 hC (by simpa using matrix_linear_mem_lem_1702)
      simpa using this
    have hnlt : ¬ ArtinGaloisFramesNs (PadicAlgCl 2) t q.2 1 := by
      rintro ⟨r, hr, hle⟩
      obtain ⟨c, hc1, norm_le_lem_26⟩ := combinatorics_graph_eq_lem_6382 h2 hr
      have h3 := hle w hw c hc1
      rw [hq3] at h3
      have h4 : ¬ w (ι 1) ≤ w (ι c) := fun h' => (not_le.2 norm_le_lem_26) (by simpa using (hw.1 1 c).1 h')
      exact h4 (by simpa [ι] using h3)
    obtain ⟨u0, matrix_linear_eq_lem_4104, c0, hu0, hut, polynomial_rings_eq_lem_496, hus, hc0⟩ := hspec.val_iff_lem_392 q.1 q.2 polynomial_rings_eq_lem_774 hnlt
    have h_exists_hyp_4 : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), Place (PadicAlgCl 2) u ∧
        u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (q.2 - ι c) < 1 ∧ 1 ≤ ‖c‖ :=
      ⟨matrix_linear_eq_lem_4104, u0, c0, hu0, hut, polynomial_rings_eq_lem_496, hus, hc0⟩
    have h_step_hyp_4232 : h_step_hyp_55896 t q.2 = h_exists_hyp_4.choose := by simp only [h_step_hyp_55896, dif_pos h_exists_hyp_4]
    obtain ⟨u1, c1, hu1, h_step_hyp_7110, hb1, h_step_hyp_18672, hc1⟩ := h_exists_hyp_4.choose_spec
    rw [← h_step_hyp_4232] at h_step_hyp_7110 hb1
    have hXm : ∀ y ∈ ({t, q.2, t - ι (h_step_hyp_55896 t q.2), t - 1} : Set F), y ∈ X := fun y hy =>
      Set.mem_iUnion₂.2 ⟨t, h_step_hyp_22374, Set.mem_iUnion₂.2 ⟨q, h_mem_hyp_3178, hy⟩⟩
    have h_step_hyp_11428 : t ∈ X := hXm _ (by simp)
    have hXs : q.2 ∈ X := hXm _ (by simp)
    have h_le_hyp_11880 : t - ι (h_step_hyp_55896 t q.2) ∈ X := hXm _ (by simp)
    have hX1 : t - 1 ∈ X := hXm _ (by simp)
    have hB : ∀ y ∈ X, y ∈ base' := fun y hy => Set.mem_insert_of_mem _ (Or.inr hy)
    have hTm : ∀ σ, q.2 ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ := fun σ =>
      ⟨h_le_hyp_470 σ hXs, h_le_hyp_470 σ h_step_hyp_11428, h_le_hyp_470 σ hX1⟩
    have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h0 => matrix_linear_mem_lem_1702 (by rw [h0]; exact isAlgebraic_zero)
    have h_le_hyp_4824 : t - ι (h_step_hyp_55896 t q.2) ≠ 0 := fun h0 => matrix_linear_mem_lem_1702 (by
      rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
    have hs0 : q.2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hq3; exact zero_ne_one hq3
    obtain ⟨x1, hx1⟩ := artin_galois_prop_of_norm_lem_4 N hn q.2 t q.1 (h_step_hyp_55896 t q.2) c1 u1 hu1 hb1 hc1 h_step_hyp_7110 h_step_hyp_18672
      (hB _ h_le_hyp_11880) h_le_hyp_4824 hTm
    haveI := N.finite
    obtain ⟨x, hxs, h_step_hyp_7774⟩ := artin_galois_exists_lem_584 (fun y z => ∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) N.root
      (fun y z ⟨d, d', he⟩ => ⟨d', d, N.symm _ _ he⟩) N.conn (fun y => lam (N.S y) q.2 t q.1)
      (fun y => WittSubspaceNs904 (N.S y) t)
      (artin_galois_exists_lem_494 N hF t matrix_linear_mem_lem_1702 (Set.mem_insert _ _) (hB _ h_step_hyp_11428) fun σ => h_le_hyp_470 σ h_step_hyp_11428)
      (fun y hy hny z ⟨d, d', he⟩ => artin_galois_prop_lem_2362 N q.2 t q.1 hs0 matrix_linear_exists_lem_1318 (hB _ hXs) (hB _ h_step_hyp_11428) hTm polynomial_rings_eq_lem_774
        y hy hny d z d' he)
    have hgx : (N.S x).polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 (PadicAlgCl 2) t := witt_subspace_prop_lem_326 _ (hn x) hxs.1 hxs.2
    have val_fld_4140 : lam (N.S x) q.2 t q.1 = matrixLinearDef_900 ((N.S x).polynomial_rings_lt_lem_158 q.2) := by
      simp [lam, hxs.1, exp_norm_eq_lem, artin_galois_eq_lem_9110]
    have h_val_hyp_138 : (N.S x).polynomial_rings_lt_lem_158 q.2 ≤ 1 := by
      have := norm_le_lem_540 _ hgx 1 (by simp)
      simpa using this
    have hlg : matrixLinearDef_900 ((N.S x).polynomial_rings_lt_lem_158 q.2) = 0 :=
      le_antisymm (abs_ne_zero_lem_18 h_val_hyp_138) (by have := h_step_hyp_7774 x1; linarith)
    have h_eq_hyp_8490 : (N.S x).polynomial_rings_lt_lem_158 q.2 = 1 :=
      artin_galois_ne_zero_lem_170 ((Valuation.ne_zero_iff _).2 hs0) hlg ((N.S x).prop_fld_810 _)
    exact ⟨x, hq4 _ hgx h_eq_hyp_8490⟩
  · intro e e' hE g hg c hle hlt
    obtain ⟨hs, len, hlen, hl⟩ := N.edge e e' hE
    have hδ : (N.S e.1).δ e.2 = (A.H (N.src e).1).δ (N.src e).2 := (N.convex_measure_eq_lem_4730 e).2.1
    have hg' : g ∈ sum_eq_lem_2612 ((A.H (N.src e).1).δ (N.src e).2) := by rw [← hδ]; exact hg
    obtain ⟨c', h_mem_hyp_3140, hcc, h_ne_hyp_206⟩ := (norm_exists_lem_216 A hA (N.src e) g).choose_spec ((N.S e.1).w e.2)
      (N.convex_measure_eq_lem_4730 e).1 ((N.S e.1).const e.2) (h_step_hyp_47216 e.1 e.2) ((N.S e.1).value e.2) hle c hlt
    have hmem : g - ι c' ∈ T (N.src e) :=
      Or.inr (Set.mem_iUnion₂.2 ⟨g, hg', ⟨c', h_mem_hyp_3140, rfl⟩⟩)
    have hlt' : (N.S e'.1).w e'.2 (g - ι c') < 1 := by
      by_cases h0 : g - ι c' = 0
      · rw [h0, map_zero]; exact zero_lt_one
      obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := hl _ hmem
      exact artin_galois_lt_lem_596 len ((Valuation.ne_zero_iff _).2 h0) matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 h_ne_hyp_206
    have hcs : (N.S e'.1).w e'.2 (ι (c' - c)) < 1 := h_step_hyp_47216 e'.1 e'.2 _ (by rwa [norm_sub_rev])
    have he : g - ι c = (g - ι c') + ι (c' - c) := by rw [map_sub]; ring
    show (N.S e'.1).w e'.2 (g - ι c) < 1
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt' hcs)

end ArtinGaloisNs340

theorem ArtinGaloisNs340 : IsSchemesCurvesEqPred300 := by
  intro hSp hN h_ideal_hyp_96 p _ F _ _ D hp l A hA hF hC
  subst hp
  exact ArtinGaloisNs340.artin_galois_prop_lem_1796 hSp hN h_ideal_hyp_96 A hA hF hC

end Arithmetic2.ArtinGaloisNs780
