import Proofs.NumberField.NumberFieldPlaceFinrankLe85
import Proofs.NumberField.NumberFieldMvpolyFinrankEq18

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open MvPolynomial NumberField Module _root_.aux_sym_4157

theorem aux_sym_2091 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem aux_le_lem_992 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd]
  calc _ ≤ _ := h
    _ = _ := by field_simp

theorem aux_sym_8418 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x * y) ≤ ht x + ht y := by
  simp only [ht, ← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

theorem aux_le_lem_9477 {F : Type} [Field F] [NumberField F] (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (aux_sym_8418 x y⁻¹).trans_eq ?_
  simp [ht, Height.logHeight₁_inv]

theorem number_field_le_of_mvpoly_lem {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L →
      (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht (aux_sym_416 c x P) ≤ A * (L + 1) := by
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ c x L hL _ _ => ?_⟩
    rw [show aux_sym_416 c x (C a) = a by simp [aux_sym_416]]
    exact (aux_le_lem_4174 a).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  | add p q hp hq =>
    obtain ⟨aux_sym_1633, h_step_35244, hp⟩ := hp
    obtain ⟨aux_sym_1863, h_step_37499, hq⟩ := hq
    refine ⟨aux_sym_1633 + aux_sym_1863 + Real.log 2, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have := aux_le_lem_992 (aux_sym_416 c x p) (aux_sym_416 c x q)
    have := hp F c x L hL hc hx
    have := hq F c x L hL hc hx
    rw [map_add]
    nlinarith [mul_nonneg aux_sym_5417 hL]
  | mul_X p v hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have aux_sym_6589 : ht (Sum.elim c x v) ≤ L := by cases v <;> simp [hc, hx]
    have := aux_sym_8418 (aux_sym_416 c x p) (Sum.elim c x v)
    have := hp F c x L hL hc hx
    rw [map_mul, show aux_sym_416 c x (X v) = Sum.elim c x v by simp [aux_sym_416]]
    linarith

theorem number_field_le_of_mvpoly_poly_lem {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ),
      0 ≤ L → (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L →
        ht (mvpolyPolyEvalDef_8 c x ϑ P) ≤ A * (L + 1) := by
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, hA, ha⟩ := number_field_le_of_mvpoly_lem a
    exact ⟨A, hA, fun F _ _ c x ϑ L hL hc hx _ => by
      simpa [mvpolyPolyEvalDef_8] using ha F c x L hL hc hx⟩
  | add p q hp hq =>
    obtain ⟨aux_sym_1633, h_step_35244, hp⟩ := hp
    obtain ⟨aux_sym_1863, h_step_37499, hq⟩ := hq
    refine ⟨aux_sym_1633 + aux_sym_1863 + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx aux_sym_4395 => ?_⟩
    have := aux_le_lem_992 (mvpolyPolyEvalDef_8 c x ϑ p) (mvpolyPolyEvalDef_8 c x ϑ q)
    have := hp F c x ϑ L hL hc hx aux_sym_4395
    have := hq F c x ϑ L hL hc hx aux_sym_4395
    simp only [mvpolyPolyEvalDef_8, Polynomial.eval₂_add] at *
    nlinarith [mul_nonneg aux_sym_5417 hL]
  | monomial n a hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx aux_sym_4395 => ?_⟩
    have := hp F c x ϑ L hL hc hx aux_sym_4395
    have := aux_sym_8418 (mvpolyPolyEvalDef_8 c x ϑ (Polynomial.C a * Polynomial.X ^ n)) ϑ
    simp only [mvpolyPolyEvalDef_8, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, pow_succ, ← mul_assoc] at *
    linarith

theorem alg_hom_of_number_field_mvpoly_lem {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (aux_sym_416 c x P) =
      aux_sym_416 (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  rw [aux_sym_416, aux_sym_416, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂,
    RingHom.ext_int ((algebraMap (𝓞 F) F).comp (Int.castRingHom (𝓞 F))) (Int.castRingHom F)]
  congr 1
  ext (g | l) <;> rfl

private theorem coeff_eval_of_mvpoly_lem_2 {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R]
    (f : S →+* R) (g : MvPolynomial γ S) {D : ℕ} (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g =
      ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have aux_sym_8921 : a.degree ≤ D := (le_totalDegree ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [← Nat.sub_add_cancel aux_sym_8921, pow_add, Nat.add_sub_cancel]
  ring

theorem of_number_field_mvpoly_lem_3 {γ F R : Type} [Fintype γ] [Field F] [NumberField F]
    [CommRing R] {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : mvpolyIdealAevalDef_2 I c) (N : ℕ)
    (y : γ → 𝓞 F) (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s N * u = 1) : mvpolyIdealAevalDef_2 I fun g => u * s (y g) := by
  intro P hP
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  let Q : 𝓞 F := ∑ a ∈ P.support, (P.coeff a : 𝓞 F) * (N : 𝓞 F) ^ (D - a.degree) * ∏ g, y g ^ a g
  have hQ : Q = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    have h0 := hc P hP
    rw [aeval_def, algebraMap_int_eq] at h0
    have h := coeff_eval_of_mvpoly_lem_2 (Int.castRingHom F) P hD.le (N : F) c
    rw [h0, mul_zero] at h
    rw [map_zero, h]
    simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast, map_natCast, eq_intCast, hy]
  have h_step_1917 : s Q = 0 := by rw [hQ, map_zero]
  simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast] at h_step_1917
  have hR := coeff_eval_of_mvpoly_lem_2 (Int.castRingHom R) P hD.le (s N) fun g => u * s (y g)
  simp only [eq_intCast, ← mul_assoc, hu, one_mul] at hR
  rw [h_step_1917] at hR
  rw [aeval_def, algebraMap_int_eq]
  exact ((isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D).mul_right_eq_zero.mp hR

theorem of_number_field_alg_hom_lem {σ F : Type} [Fintype σ] [Field F] [NumberField F] {κ : ℕ}
    {r : ℝ} (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F)
    (hP0 : P none = N) (hPs : ∀ l, P (some l) = y l)
    (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : numberFieldMvpolyCoeffDef_4 κ r P) : mvpolyDef_267 κ r t := by
  classical
  obtain ⟨H, h_step_8519, h_step_40869, h_step_3871, h_step_10615⟩ := h
  have aux_sym_8921 : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun aux_sym_8036 => mem_support_iff.mp ha (h_step_40869.coeff_eq_zero aux_sym_8036)
  have hsplit (a : Option σ →₀ ℕ) : a.degree = a none + ∑ l, a.some l := by
    simp [Finsupp.degree_eq_sum, Fintype.sum_option]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext (_ | l)
    · have h1 := hsplit a
      have h2 := hsplit b
      rw [aux_sym_8921 a ha, hab] at h1
      rw [aux_sym_8921 b hb] at h2
      omega
    · rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F :=
    ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_step_47210
  have hcoeff (a) (ha : a ∈ H.support) : H'.coeff a.some = algebraMap (𝓞 F) F (H.coeff a) := by
    rw [h_step_47210, coeff_sum, Finset.sum_eq_single_of_mem a ha fun b hb aux_sym_8036 => ?_, coeff_monomial,
      ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun h => aux_sym_8036 (hinj b hb a ha h)]
  have h_step_12391 (b) (hb : ∀ a ∈ H.support, a.some ≠ b) : H'.coeff b = 0 := by
    rw [h_step_47210, coeff_sum]
    exact Finset.sum_eq_zero fun a ha => by rw [coeff_monomial, ite_eq_right (hb a ha)]
  obtain ⟨a0, ha0⟩ := support_nonempty.mpr h_step_8519
  refine ⟨H', fun h0 => ?_, ?_, fun b => ?_, ?_⟩
  · have hc := hcoeff a0 ha0
    rw [h0] at hc
    exact mem_support_iff.mp ha0 (IsFractionRing.injective (𝓞 F) F (by simpa using hc.symm))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha =>
      (totalDegree_monomial_le _ _).trans ?_)
    have := hsplit a
    rw [aux_sym_8921 a ha] at this
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.some_apply, id_eq] at this ⊢
    omega
  · by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [hcoeff a ha]
      exact (aux_le_lem_7866 _).trans (h_step_3871 a)
    · rw [h_step_12391 b fun a ha h => hb ⟨a, ha, h⟩, aux_sym_2091]
      exact (aux_le_lem_8466 _).trans (h_step_3871 a0)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_step_47210, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod,
        Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by simpa [hsplit a] using aux_sym_8921 a ha
      rw [← hk, pow_add]
      ring
    rw [h_step_10615, map_zero, eq_comm, mul_eq_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ F)).mpr hN
    exact key.resolve_left (pow_ne_zero _ hN')

theorem sum_prod_lem_33 {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : aux_sym_758 ι φ → F) (D : F)
    (B : φ → F) (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    auxDef_8776 A x D B j s =
      (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (aux_sym_758.aux_decl_360 f s) ^ A / (B f / D) := by
  classical
  unfold auxDef_8776
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

end aux_sym_4781.aux_sym_5681.aux_sym_309
