module
public import Proofs.Galois.GaloisNumberFieldMvpolyDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.Loc

open NumberField aux_sym_5167.aux_sym_10678.Core

def coeffSumDef_11 {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ F.support, (F.coeff a).natAbs

theorem mvpoly_coeff_eq_of_ring_hom_lem {σ T : Type} [CommRing T] (f : MvPolynomial σ ℤ →+* T) (F : MvPolynomial σ ℤ) :
    f F = ∑ a ∈ F.support, (F.coeff a : T) * ∏ i ∈ a.support, f (MvPolynomial.X i) ^ a i := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), map_intCast,
    Finsupp.prod, map_prod]
  simp only [map_pow]

theorem aux_lem_327 {L : Type} [Field L] (n : ℤ) : IsIntegral ℤ (n : L) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L n))

theorem of_mvpoly_ring_hom_lem_27 {σ L : Type} [Field L] (f : MvPolynomial σ ℤ →+* L) (δ : L) (g : ℕ)
    (F : MvPolynomial σ ℤ) (hF : F.totalDegree ≤ g) (hδ : IsIntegral ℤ δ)
    (hX : ∀ i, IsIntegral ℤ (δ * f (MvPolynomial.X i))) : IsIntegral ℤ (δ ^ g * f F) := by
  rw [mvpoly_coeff_eq_of_ring_hom_lem, Finset.mul_sum]
  refine IsIntegral.sum _ fun a ha => ?_
  have aux_sym_8921 : (∑ i ∈ a.support, a i) ≤ g := (MvPolynomial.le_totalDegree ha).trans hF
  have key : δ ^ g * ((F.coeff a : L) * ∏ i ∈ a.support, f (MvPolynomial.X i) ^ a i) =
      (F.coeff a : L) * δ ^ (g - ∑ i ∈ a.support, a i) *
        ∏ i ∈ a.support, (δ * f (MvPolynomial.X i)) ^ a i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel aux_sym_8921, pow_add]
    ring
  rw [key]
  exact ((aux_lem_327 _).mul (hδ.pow _)).mul (IsIntegral.prod _ fun i _ => (hX i).pow _)

theorem of_poly_coeff_lem_5 {σ L : Type} [Field L] [NumberField L] (f : MvPolynomial σ ℤ →+* L)
    (m : Polynomial (MvPolynomial σ ℤ)) (hm : m.Monic) (s x : L) (hs : IsIntegral ℤ s)
    (hc : ∀ i, IsIntegral ℤ (s * f (m.coeff i))) (hx : m.eval₂ f x = 0) : IsIntegral ℤ (s * x) := by
  have h_step_1237 : (m.map f).Monic := hm.map f
  have hPdeg : (m.map f).natDegree = m.natDegree := hm.natDegree_map f
  have aux_sym_5102 : Polynomial.eval₂ (RingHom.id L) (s * x) ((m.map f).scaleRoots s) = 0 := by
    have h := Polynomial.scaleRoots_eval₂_mul (p := m.map f) (RingHom.id L) x s
    rw [RingHom.id_apply] at h
    rw [h, Polynomial.eval₂_map, RingHom.id_comp, hx, mul_zero]
  have hcoeff : ∀ i, IsIntegral ℤ (((m.map f).scaleRoots s).coeff i) := by
    intro i
    rw [Polynomial.coeff_scaleRoots, hPdeg]
    rcases lt_or_ge i m.natDegree with h | h
    · obtain ⟨j, hj⟩ : ∃ j, m.natDegree - i = j + 1 := ⟨m.natDegree - i - 1, by omega⟩
      rw [hj, pow_succ', Polynomial.coeff_map, ← mul_assoc, mul_comm (f _) s]
      exact (hc i).mul (hs.pow j)
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
      rcases h.eq_or_lt with h | h
      · rw [← h, ← hPdeg, h_step_1237.coeff_natDegree]; exact isIntegral_one
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact isIntegral_zero
  have h_step_30683 : ((m.map f).scaleRoots s).Monic := (Polynomial.monic_scaleRoots_iff s).2 h_step_1237
  have hlift : ((m.map f).scaleRoots s) ∈ Polynomial.lifts (algebraMap (𝓞 L) L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hcoeff i⟩, rfl⟩
  obtain ⟨Q, h_step_25853, -, h_step_55054⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift h_step_30683
  have h1 : IsIntegral (𝓞 L) (s * x) := ⟨Q, h_step_55054, by rw [← Polynomial.eval_map, h_step_25853]; exact aux_sym_5102⟩
  exact isIntegral_trans (R := ℤ) (A := 𝓞 L) _ h1

theorem norm_le_of_mvpoly_ring_hom_lem_2 {σ : Type} (f : MvPolynomial σ ℤ →+* ℂ) (F : MvPolynomial σ ℤ) (g : ℕ) (R : ℝ)
    (hF : F.totalDegree ≤ g) (hR : 1 ≤ R) (hX : ∀ i, ‖f (MvPolynomial.X i)‖ ≤ R) :
    ‖f F‖ ≤ coeffSumDef_11 F * R ^ g := by
  have hsum : (coeffSumDef_11 F : ℝ) = ∑ a ∈ F.support, |((F.coeff a : ℤ) : ℝ)| := by
    simp [coeffSumDef_11, Nat.cast_natAbs, Int.cast_abs]
  rw [mvpoly_coeff_eq_of_ring_hom_lem, hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  have aux_sym_8921 : (∑ i ∈ a.support, a i) ≤ g := (MvPolynomial.le_totalDegree ha).trans hF
  rw [norm_mul, norm_prod]
  have h1 : ‖((F.coeff a : ℤ) : ℂ)‖ = |((F.coeff a : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i ∈ a.support, ‖f (MvPolynomial.X i) ^ a i‖ ≤ ∏ i ∈ a.support, R ^ a i := by
        gcongr with i hi
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hX i) _
    _ = R ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ g := pow_le_pow_right₀ hR aux_sym_8921

theorem norm_le_of_complex_lem_113 (z : ℂ) (r : ℕ) (μ : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hμ : ∀ i < r, ‖μ i‖ ≤ M) (h : z ^ r + ∑ i ∈ Finset.range r, μ i * z ^ i = 0) :
    ‖z‖ ≤ 1 + r * M := by
  by_cases hz : ‖z‖ ≤ 1
  · have : (0 : ℝ) ≤ r * M := by positivity
    linarith
  push_neg at hz
  have hsum : ‖z‖ ^ r ≤ ∑ i ∈ Finset.range r, M * ‖z‖ ^ i := by
    have h2 : z ^ r = -∑ i ∈ Finset.range r, μ i * z ^ i := eq_neg_of_add_eq_zero_left h
    rw [← norm_pow, h2, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hμ i (Finset.mem_range.1 hi)) (by positivity)
  cases r with
  | zero => exact absurd hsum (by simp)
  | succ r =>
    have hle : ∑ i ∈ Finset.range (r + 1), M * ‖z‖ ^ i ≤ ((r : ℝ) + 1) * (M * ‖z‖ ^ r) := by
      calc ∑ i ∈ Finset.range (r + 1), M * ‖z‖ ^ i ≤ ∑ _i ∈ Finset.range (r + 1), M * ‖z‖ ^ r :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) hM
        _ = ((r : ℝ) + 1) * (M * ‖z‖ ^ r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hpos : 0 < ‖z‖ ^ r := by positivity
    have h3 : ‖z‖ ^ r * ‖z‖ ≤ ‖z‖ ^ r * (((r : ℝ) + 1) * M) := by
      rw [← pow_succ]
      calc ‖z‖ ^ (r + 1) ≤ _ := hsum
        _ ≤ _ := hle
        _ = ‖z‖ ^ r * (((r : ℝ) + 1) * M) := by ring
    have h4 := le_of_mul_le_mul_left h3 hpos
    push_cast
    linarith

theorem norm_finset_le_of_complex_lem_7 (s : ℕ) (b : ℕ → ℂ) (z : ℂ) (A X : ℝ) (hA : ∀ j, ‖b j‖ ≤ A) (hX : 1 ≤ X)
    (hz : ‖z‖ ≤ X) : ‖∑ j ∈ Finset.range (s + 1), b j * z ^ j‖ ≤ ((s : ℝ) + 1) * (A * X ^ s) := by
  have h_step_37854 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (s + 1), ‖b j * z ^ j‖ ≤ ∑ _j ∈ Finset.range (s + 1), A * X ^ s := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_pow]
        have hj' : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc ‖b j‖ * ‖z‖ ^ j ≤ A * X ^ j := by gcongr; exact hA j
          _ ≤ A * X ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hj') h_step_37854
    _ = ((s : ℝ) + 1) * (A * X ^ s) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem le_of_number_field_ring_hom_lem_2 {L : Type} [Field L] [NumberField L] {α : L} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : L →+* ℂ, ‖φ α‖ ≤ B) : house α ≤ B := by
  rw [house_eq_sup']
  have hs : (Finset.univ.sup' Finset.univ_nonempty fun φ : L →+* ℂ => ‖φ α‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => NNReal.coe_le_coe.1 (by rw [coe_nnnorm]; exact h φ)
  calc _ ≤ ((⟨B, hB⟩ : NNReal) : ℝ) := NNReal.coe_le_coe.2 hs
    _ = B := rfl

theorem exp_le_lem_134 (n : ℕ) {J : ℝ} (aux_sym_5952 : 1 ≤ J) : (n : ℝ) ≤ Real.exp J ^ n := by
  rw [← Real.exp_nat_mul]
  have h1 : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
  have h2 : Real.exp n ≤ Real.exp (n * J) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

theorem exp_le_lem_237 (t : ℚ) (H : ℝ) (h : Height.logHeight₁ t ≤ H) :
    ((t.num.natAbs : ℕ) : ℝ) ≤ Real.exp H ∧ ((t.den : ℕ) : ℝ) ≤ Real.exp H := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max t.num.natAbs t.den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le t.den_pos (le_max_right _ _)
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  exact ⟨le_trans (by exact_mod_cast le_max_left _ _) hmax, le_trans (by exact_mod_cast le_max_right _ _) hmax⟩

theorem aux_le_lem_347 (q : ℚ) : |(q : ℝ)| ≤ ((q.num.natAbs : ℕ) : ℝ) := by
  have h : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Nat.cast_natAbs, Int.cast_abs, ← h, abs_mul, Nat.abs_cast]
  nlinarith [abs_nonneg (q : ℝ)]

theorem aux_lem_5203 {L : Type} [Field L] [CharZero L] (t : ℚ) (D : ℕ) (hD : t.den ∣ D) :
    IsIntegral ℤ ((D : L) * (t : L)) := by
  obtain ⟨e, he⟩ := hD
  have hL : (t.num : L) = (t : L) * (t.den : L) := by
    have h := congrArg (fun u : ℚ => (u : L)) (Rat.mul_den_eq_num t)
    push_cast at h
    exact h.symm
  have h2 : (D : L) * (t : L) = (((e : ℤ) * t.num : ℤ) : L) := by
    rw [he]; push_cast; rw [hL]; ring
  rw [h2]
  exact aux_lem_327 _

theorem exp_card_le_lem_7 {ι : Type} [Fintype ι] (t : ι → ℚ) (k : ℕ) (J : ℝ)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    ((∏ l, (t l).den : ℕ) : ℝ) ≤ Real.exp J ^ (k * Fintype.card ι) := by
  have hden : ∀ l, ((t l).den : ℝ) ≤ Real.exp J ^ k := fun l => by
    rw [← Real.exp_nat_mul]; exact (exp_le_lem_237 (t l) _ (ht l)).2
  rw [Nat.cast_prod, pow_mul]
  calc ∏ l, ((t l).den : ℝ) ≤ ∏ _l : ι, Real.exp J ^ k := by
        gcongr with l; exact hden l
    _ = (Real.exp J ^ k) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

theorem poly_prod_of_number_field_lem {γ ι L : Type} [Fintype ι] [Field L] [NumberField L]
    (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (g : ℕ) (hm : m.Monic)
    (hgm : ∀ i, (m.coeff i).totalDegree ≤ g) (hga : ∀ i, (a.coeff i).totalDegree ≤ g)
    (c : γ → ℤ) (t : ι → ℚ) (x : L) (hx : aux_sym_7206 c (fun l => (t l : L)) x m = 0) :
    IsIntegral ℤ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      aux_sym_7206 c (fun l => (t l : L)) x a) := by
  have hδ : IsIntegral ℤ (((∏ l, (t l).den : ℕ) : L)) := by
    simpa using aux_lem_327 (L := L) ((∏ l, (t l).den : ℕ) : ℤ)
  have hX : ∀ i, IsIntegral ℤ (((∏ l, (t l).den : ℕ) : L) *
      aux_sym_3563 c (fun l => (t l : L)) (MvPolynomial.X i)) := by
    intro i
    cases i with
    | inl j =>
        simp only [aux_sym_3563, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl]
        simpa using aux_lem_327 (L := L) (((∏ l, (t l).den : ℕ) : ℤ) * c j)
    | inr l =>
        simp only [aux_sym_3563, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr]
        exact aux_lem_5203 _ _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have hm' := fun i => of_mvpoly_ring_hom_lem_27 (aux_sym_3563 c (fun l => (t l : L))) _ g (m.coeff i) (hgm i) hδ hX
  have ha' := fun j => of_mvpoly_ring_hom_lem_27 (aux_sym_3563 c (fun l => (t l : L))) _ g (a.coeff j) (hga j) hδ hX
  have hz := of_poly_coeff_lem_5 (aux_sym_3563 c (fun l => (t l : L))) m hm _ x (hδ.pow g) hm' hx
  unfold aux_sym_7206
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have key : ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      (aux_sym_3563 c (fun l => (t l : L)) (a.coeff j) * x ^ j)) =
      ((((∏ l, (t l).den : ℕ) : L) ^ g * aux_sym_3563 c (fun l => (t l : L)) (a.coeff j)) *
        (((∏ l, (t l).den : ℕ) : L) ^ g * x) ^ j * ((∏ l, (t l).den : ℕ) : L) ^ (g * q)) := by
    rw [hq, Nat.cast_pow, show g * (j + q + 1) = g + g * j + g * q by ring, pow_add, pow_add, pow_mul,
      mul_pow]
    ring
  rw [key]
  exact ((ha' j).mul (hz.pow j)).mul (hδ.pow _)

def auxDef_4200 (n k g r s aux_sym_10453 aux_sym_8460 : ℕ) : ℕ :=
  k * n * g * (s + 1) + (s + 1 + aux_sym_8460 + (k + 1) * g + (1 + r * aux_sym_10453 + (k + 1) * g) * s)

theorem exp_card_le_lem_2 {ι : Type} [Fintype ι] (t : ι → ℚ) (k g s : ℕ) (J : ℝ)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    (((∏ l, (t l).den) ^ (g * (s + 1)) : ℕ) : ℝ) ≤ Real.exp J ^ (k * Fintype.card ι * g * (s + 1)) := by
  rw [Nat.cast_pow, show k * Fintype.card ι * g * (s + 1) = k * Fintype.card ι * (g * (s + 1)) by ring,
    pow_mul (Real.exp J)]
  exact pow_le_pow_left₀ (by positivity) (exp_card_le_lem_7 t k J ht) _

theorem norm_le_of_ring_hom_complex_lem_16 {γ ι L : Type} [Fintype ι] [Field L] [NumberField L]
    (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (k g aux_sym_10453 aux_sym_8460 : ℕ) (hm : m.Monic)
    (hgm : ∀ i, (m.coeff i).totalDegree ≤ g) (hga : ∀ i, (a.coeff i).totalDegree ≤ g)
    (h_step_50624 : ∀ i, coeffSumDef_11 (m.coeff i) ≤ aux_sym_10453) (h_step_49188 : ∀ i, coeffSumDef_11 (a.coeff i) ≤ aux_sym_8460)
    (J : ℝ) (c : γ → ℤ) (t : ι → ℚ) (aux_sym_5952 : 1 ≤ J) (hc : ∀ j, aux_sym_17 (c j) ≤ J)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) (x : L) (hx : aux_sym_7206 c (fun l => (t l : L)) x m = 0)
    (φ : L →+* ℂ) :
    ‖φ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) * aux_sym_7206 c (fun l => (t l : L)) x a)‖ ≤
      Real.exp J ^ auxDef_4200 (Fintype.card ι) k g m.natDegree a.natDegree aux_sym_10453 aux_sym_8460 := by
  have aux_sym_4735 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
  have hR1 : 1 ≤ Real.exp J ^ (k + 1) := one_le_pow₀ aux_sym_4735
  have h_step_42629 : ∀ i, ‖(φ.comp (aux_sym_3563 c (fun l => (t l : L)))) (MvPolynomial.X i)‖ ≤ Real.exp J ^ (k + 1) := by
    intro i
    rw [RingHom.comp_apply]
    cases i with
    | inl j =>
      simp only [aux_sym_3563, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl, map_intCast]
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < max 1 |((c j : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
      calc |((c j : ℤ) : ℝ)| ≤ Real.exp J :=
            (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 (hc j))
        _ ≤ Real.exp J ^ (k + 1) := le_self_pow₀ aux_sym_4735 (by omega)
    | inr l =>
      simp only [aux_sym_3563, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr, map_ratCast]
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      calc |((t l : ℚ) : ℝ)| ≤ (((t l).num.natAbs : ℕ) : ℝ) := aux_le_lem_347 _
        _ ≤ Real.exp (k * J) := (exp_le_lem_237 _ _ (ht l)).1
        _ = Real.exp J ^ k := Real.exp_nat_mul J k
        _ ≤ Real.exp J ^ (k + 1) := pow_le_pow_right₀ aux_sym_4735 (by omega)
  have hMb : ∀ i, ‖φ (aux_sym_3563 c (fun l => (t l : L)) (m.coeff i))‖ ≤ aux_sym_10453 * (Real.exp J ^ (k + 1)) ^ g := fun i =>
    (norm_le_of_mvpoly_ring_hom_lem_2 _ (m.coeff i) g _ (hgm i) hR1 h_step_42629).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_50624 i) (by positivity))
  have h_step_51502 : ∀ j, ‖φ (aux_sym_3563 c (fun l => (t l : L)) (a.coeff j))‖ ≤ aux_sym_8460 * (Real.exp J ^ (k + 1)) ^ g := fun j =>
    (norm_le_of_mvpoly_ring_hom_lem_2 _ (a.coeff j) g _ (hga j) hR1 h_step_42629).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_49188 j) (by positivity))
  have h0 : φ x ^ m.natDegree + ∑ i ∈ Finset.range m.natDegree,
      φ (aux_sym_3563 c (fun l => (t l : L)) (m.coeff i)) * φ x ^ i = 0 := by
    have h := congrArg φ (show m.eval₂ (aux_sym_3563 c (fun l => (t l : L))) x = 0 from hx)
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ, hm.coeff_natDegree, map_zero] at h
    simp only [map_mul, map_pow, map_one, one_mul] at h
    linear_combination h
  have aux_sym_5102 := norm_le_of_complex_lem_113 (φ x) m.natDegree (fun i => φ (aux_sym_3563 c (fun l => (t l : L)) (m.coeff i)))
    (aux_sym_10453 * (Real.exp J ^ (k + 1)) ^ g) (by positivity) (fun i _ => hMb i) h0
  have h_step_26514 : 1 ≤ 1 + (m.natDegree : ℝ) * (aux_sym_10453 * (Real.exp J ^ (k + 1)) ^ g) := by
    have : 0 ≤ (m.natDegree : ℝ) * (aux_sym_10453 * (Real.exp J ^ (k + 1)) ^ g) := by positivity
    linarith
  have aux_sym_1515 : ‖φ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      aux_sym_7206 c (fun l => (t l : L)) x a)‖ ≤ (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) *
        (((a.natDegree : ℝ) + 1) * ((aux_sym_8460 * (Real.exp J ^ (k + 1)) ^ g) *
          (1 + (m.natDegree : ℝ) * (aux_sym_10453 * (Real.exp J ^ (k + 1)) ^ g)) ^ a.natDegree)) := by
    unfold aux_sym_7206
    rw [map_mul, map_natCast, Polynomial.eval₂_eq_sum_range, map_sum, norm_mul, Complex.norm_natCast]
    simp only [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (norm_finset_le_of_complex_lem_7 _ _ _ _ _ h_step_51502 h_step_26514 aux_sym_5102) (by positivity)
  have hV := exp_card_le_lem_2 t k g a.natDegree J ht
  have hs1 : (a.natDegree : ℝ) + 1 ≤ Real.exp J ^ (a.natDegree + 1) := by
    have h := exp_le_lem_134 (a.natDegree + 1) aux_sym_5952
    push_cast at h
    exact h
  have h_step_18221 : (aux_sym_8460 : ℝ) ≤ Real.exp J ^ aux_sym_8460 := exp_le_lem_134 aux_sym_8460 aux_sym_5952
  have h_step_4125 : (Real.exp J ^ (k + 1)) ^ g ≤ Real.exp J ^ ((k + 1) * g) := (pow_mul _ _ _).symm.le
  have h_step_54353 : 1 + (m.natDegree : ℝ) * (aux_sym_10453 * (Real.exp J ^ (k + 1)) ^ g) ≤
      Real.exp J ^ (1 + m.natDegree * aux_sym_10453 + (k + 1) * g) := by
    have h1 := exp_le_lem_134 (1 + m.natDegree * aux_sym_10453) aux_sym_5952
    push_cast at h1
    have h_step_16189 : 1 ≤ (Real.exp J ^ (k + 1)) ^ g := one_le_pow₀ hR1
    calc 1 + (m.natDegree : ℝ) * (aux_sym_10453 * (Real.exp J ^ (k + 1)) ^ g)
        ≤ (1 + (m.natDegree : ℝ) * aux_sym_10453) * (Real.exp J ^ (k + 1)) ^ g := by nlinarith
      _ ≤ Real.exp J ^ (1 + m.natDegree * aux_sym_10453) * Real.exp J ^ ((k + 1) * g) := by gcongr
      _ = Real.exp J ^ (1 + m.natDegree * aux_sym_10453 + (k + 1) * g) := by rw [← pow_add]
  calc _ ≤ _ := aux_sym_1515
    _ ≤ Real.exp J ^ (k * Fintype.card ι * g * (a.natDegree + 1)) * (Real.exp J ^ (a.natDegree + 1) *
          ((Real.exp J ^ aux_sym_8460 * Real.exp J ^ ((k + 1) * g)) *
            (Real.exp J ^ (1 + m.natDegree * aux_sym_10453 + (k + 1) * g)) ^ a.natDegree)) := by gcongr
    _ = Real.exp J ^ auxDef_4200 (Fintype.card ι) k g m.natDegree a.natDegree aux_sym_10453 aux_sym_8460 := by
        unfold auxDef_4200; ring

theorem number_field_poly_eq_zero_of_mvpoly_lem (γ ι : Type) [Fintype γ] [Fintype ι] (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (k g aux_sym_10453 aux_sym_8460 : ℕ) (hm : m.Monic) (hgm : ∀ i, (m.coeff i).totalDegree ≤ g)
    (hga : ∀ i, (a.coeff i).totalDegree ≤ g) (h_step_50624 : ∀ i, coeffSumDef_11 (m.coeff i) ≤ aux_sym_10453)
    (h_step_49188 : ∀ i, coeffSumDef_11 (a.coeff i) ≤ aux_sym_8460) (J : ℝ) (c : γ → ℤ) (t : ι → ℚ) (aux_sym_5952 : 1 ≤ J)
    (hc : ∀ j, aux_sym_17 (c j) ≤ J) (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ auxDef_4200 (Fintype.card ι) k g m.natDegree a.natDegree aux_sym_10453 aux_sym_8460 * J ∧
      ∀ (L : Type) [Field L] [NumberField L] (x : L), aux_sym_7206 c (fun l => (t l : L)) x m = 0 →
        IsIntegral ℤ (V * aux_sym_7206 c (fun l => (t l : L)) x a) ∧
        house (V * aux_sym_7206 c (fun l => (t l : L)) x a) ≤
          Real.exp (auxDef_4200 (Fintype.card ι) k g m.natDegree a.natDegree aux_sym_10453 aux_sym_8460 * J) := by
  have hD : 0 < (∏ l, (t l).den) ^ (g * (a.natDegree + 1)) :=
    pow_pos (Finset.prod_pos fun l _ => (t l).den_pos) _
  refine ⟨(∏ l, (t l).den) ^ (g * (a.natDegree + 1)), hD, ?_, fun L _ _ x hx => ?_⟩
  · have aux_sym_4735 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
    have hpos : (0 : ℝ) < (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) := by exact_mod_cast hD
    have hV : (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) ≤
        Real.exp J ^ auxDef_4200 (Fintype.card ι) k g m.natDegree a.natDegree aux_sym_10453 aux_sym_8460 :=
      (exp_card_le_lem_2 t k g a.natDegree J ht).trans (pow_le_pow_right₀ aux_sym_4735 (Nat.le_add_right _ _))
    calc Real.log _ ≤ Real.log (Real.exp J ^ auxDef_4200 (Fintype.card ι) k g m.natDegree a.natDegree aux_sym_10453 aux_sym_8460) :=
          Real.log_le_log hpos hV
      _ = _ := by rw [Real.log_pow, Real.log_exp]
  · refine ⟨poly_prod_of_number_field_lem m a g hm hgm hga c t x hx, ?_⟩
    rw [Real.exp_nat_mul]
    exact le_of_number_field_ring_hom_lem_2 (by positivity)
      fun φ => norm_le_of_ring_hom_complex_lem_16 m a k g aux_sym_10453 aux_sym_8460 hm hgm hga h_step_50624 h_step_49188 J c t aux_sym_5952 hc ht x hx φ

theorem mvpoly_poly_le_lem_72 {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (p.coeff i).totalDegree ≤ (Finset.range (p.natDegree + 1)).sup fun j => (p.coeff j).totalDegree := by
  by_cases h : i ≤ p.natDegree
  · exact Finset.le_sup (f := fun j => (p.coeff j).totalDegree) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

theorem poly_finset_le_of_mvpoly_lem_3 {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    coeffSumDef_11 (p.coeff i) ≤ ∑ j ∈ Finset.range (p.natDegree + 1), coeffSumDef_11 (p.coeff j) := by
  by_cases h : i ≤ p.natDegree
  · exact Finset.single_le_sum (f := fun j => coeffSumDef_11 (p.coeff j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeffSumDef_11]

theorem aux_lem_9853 : numberFieldMvpolyPolyDef_11 := by
  intro γ ι _ _ m a k hm
  exact ⟨auxDef_4200 (Fintype.card ι) k
      (((Finset.range (m.natDegree + 1)).sup fun j => (m.coeff j).totalDegree) ⊔
        (Finset.range (a.natDegree + 1)).sup fun j => (a.coeff j).totalDegree)
      m.natDegree a.natDegree (∑ j ∈ Finset.range (m.natDegree + 1), coeffSumDef_11 (m.coeff j))
      (∑ j ∈ Finset.range (a.natDegree + 1), coeffSumDef_11 (a.coeff j)),
    fun J c t aux_sym_5952 hc ht => number_field_poly_eq_zero_of_mvpoly_lem γ ι m a k _ _ _ hm
      (fun i => (mvpoly_poly_le_lem_72 m i).trans le_sup_left)
      (fun i => (mvpoly_poly_le_lem_72 a i).trans le_sup_right)
      (poly_finset_le_of_mvpoly_lem_3 m) (poly_finset_le_of_mvpoly_lem_3 a) J c t aux_sym_5952 hc ht⟩

end aux_sym_5167.aux_sym_10678.Loc
