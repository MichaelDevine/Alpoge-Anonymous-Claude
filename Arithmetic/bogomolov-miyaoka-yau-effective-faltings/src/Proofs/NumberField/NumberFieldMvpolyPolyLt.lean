module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 Height
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

namespace AuxNs5739

section Height
variable {F : Type} [Field F] [NumberField F]

theorem finrank_lt_lem_8 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem finrank_eq_lem_62 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem aux_sym_2091 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem aux_sym_7452 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem aux_le_lem_992 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_8 (F := F)
  have h := logHeight₁_add_le x y
  rw [finrank_eq_lem_62] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem aux_sym_1665 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

theorem aux_le_lem_9477 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := aux_sym_8418 x y⁻¹
  rwa [aux_lem_7544] at h

theorem aux_lem_21960 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, aux_sym_2091, le_refl]
  | succ n ih =>
    push_cast
    have h := aux_le_lem_992 (n : F) 1
    rw [aux_sym_7452] at h
    linarith

theorem log_lem_44 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact aux_lem_21960 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, aux_sym_1665]
    exact aux_lem_21960 _

end Height

theorem number_field_eval_le_of_mvpoly_lem {V : Type} (P : MvPolynomial V ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : V → F) (L : ℝ), 0 ≤ L → (∀ v, ht (x v) ≤ L) →
      ht (eval₂ (Int.castRingHom F) x P) ≤ A * (L + 1) := by
  have aux_sym_5417 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ x L hL _ => ?_⟩
    rw [eval₂_C, eq_intCast]
    have h := log_lem_44 (F := F) a
    have h1 : (a.natAbs : ℝ) * Real.log 2 ≤ a.natAbs * Real.log 2 * (L + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  | add p q hp hq =>
    obtain ⟨aux_sym_1633, h_step_53073, hp⟩ := hp
    obtain ⟨aux_sym_1863, h_step_28871, hq⟩ := hq
    refine ⟨aux_sym_1633 + aux_sym_1863 + Real.log 2, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_add]
    have h := aux_le_lem_992 (eval₂ (Int.castRingHom F) x p) (eval₂ (Int.castRingHom F) x q)
    have h1 := hp F x L hL hx
    have h2 := hq F x L hL hx
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right aux_sym_5417 (by linarith)
    linear_combination h + h1 + h2 + h3
  | mul_X p v hp =>
    obtain ⟨aux_sym_1633, h_step_53073, hp⟩ := hp
    refine ⟨aux_sym_1633 + 1, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_mul, eval₂_X]
    have h := aux_sym_8418 (eval₂ (Int.castRingHom F) x p) (x v)
    have h1 := hp F x L hL hx
    have h2 := hx v
    linear_combination h + h1 + h2

theorem number_field_le_of_mvpoly_lem {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht (aux_sym_636 c x P) ≤ A * (L + 1) := by
  obtain ⟨A, h_step_37854, hA⟩ := number_field_eval_le_of_mvpoly_lem P
  refine ⟨A, h_step_37854, fun F _ _ c x L hL hc hx => hA F (Sum.elim c x) L hL ?_⟩
  rintro (g | l)
  exacts [hc g, hx l]

theorem number_field_le_of_mvpoly_poly_lem {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L → ht (mvpolyPolyEvalDef_14 c x ϑ P) ≤ A * (L + 1) := by
  have aux_sym_5417 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, h_step_37854, hA⟩ := number_field_le_of_mvpoly_lem a
    refine ⟨A, h_step_37854, fun F _ _ c x ϑ L hL hc hx _ => ?_⟩
    unfold mvpolyPolyEvalDef_14
    rw [Polynomial.eval₂_C]
    exact hA F c x L hL hc hx
  | add p q hp hq =>
    obtain ⟨aux_sym_1633, h_step_53073, hp⟩ := hp
    obtain ⟨aux_sym_1863, h_step_28871, hq⟩ := hq
    refine ⟨aux_sym_1633 + aux_sym_1863 + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx aux_sym_4395 => ?_⟩
    have e : mvpolyPolyEvalDef_14 c x ϑ (p + q) = mvpolyPolyEvalDef_14 c x ϑ p + mvpolyPolyEvalDef_14 c x ϑ q := by
      unfold mvpolyPolyEvalDef_14; rw [Polynomial.eval₂_add]
    rw [e]
    have h := aux_le_lem_992 (mvpolyPolyEvalDef_14 c x ϑ p) (mvpolyPolyEvalDef_14 c x ϑ q)
    have h1 := hp F c x ϑ L hL hc hx aux_sym_4395
    have h2 := hq F c x ϑ L hL hc hx aux_sym_4395
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right aux_sym_5417 (by linarith)
    linear_combination h + h1 + h2 + h3
  | monomial m a hp =>
    obtain ⟨A, h_step_37854, hA⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx aux_sym_4395 => ?_⟩
    have e : mvpolyPolyEvalDef_14 c x ϑ (Polynomial.C a * Polynomial.X ^ (m + 1)) =
        mvpolyPolyEvalDef_14 c x ϑ (Polynomial.C a * Polynomial.X ^ m) * ϑ := by
      unfold mvpolyPolyEvalDef_14
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_succ, mul_assoc]
    rw [e]
    have h := aux_sym_8418 (mvpolyPolyEvalDef_14 c x ϑ (Polynomial.C a * Polynomial.X ^ m)) ϑ
    have h1 := hA F c x ϑ L hL hc hx aux_sym_4395
    linear_combination h + h1 + aux_sym_4395

theorem mvpoly_le_lem_229 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S} {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem coeff_eval_of_mvpoly_lem_2 {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have aux_sym_8921 : a.degree ≤ D := (mvpoly_le_lem_229 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel aux_sym_8921]]
  ring

theorem alg_hom_of_number_field_mvpoly_lem {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (aux_sym_636 c x P) = aux_sym_636 (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold aux_sym_636
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem of_number_field_mvpoly_lem_3 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AuxNs1139 I c) (N : ℕ) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R) (hu : s N * u = 1) :
    AuxNs1139 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := coeff_eval_of_mvpoly_lem_2 (Int.castRingHom F) P D le_rfl (N : F) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * (N : 𝓞 F) ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have h_step_54353 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast, eq_intCast, hy]
  have hR := coeff_eval_of_mvpoly_lem_2 (Int.castRingHom R) P D le_rfl (s N) fun g => u * s (y g)
  have h_step_18188 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s N ^ (D - a.degree) * ∏ i, (s N * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_step_18188, h_step_54353, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s N ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem of_number_field_alg_hom_lem_3 {σ F : Type} [Fintype σ] [Field F] [NumberField F] (aux_sym_8186 : numberFieldPlaceDef_4) {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : AuxNs1135 κ r P) : mvpolyDef_257 κ r t := by
  classical
  obtain ⟨H, h_step_8519, h_step_40869, h_step_3871, h_step_10615⟩ := h
  have aux_sym_8921 : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun aux_sym_8036 => (mem_support_iff.mp ha) (h_step_40869.coeff_eq_zero aux_sym_8036)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [aux_sym_8921 a ha, hab] at h1
      rw [aux_sym_8921 b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_step_47210
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b = algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [h_step_47210, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha aux_sym_8036 => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => aux_sym_8036 (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp h_step_8519
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((aux_sym_8186 F).2 (H.coeff a0) 0).2.2.2.1).trans (h_step_3871 a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [h_step_47210, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha aux_sym_8036 => ?_, coeff_monomial, ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => aux_sym_8036 (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← aux_sym_8921 a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, AuxNs5739.aux_sym_2091]; exact hr
    · rw [h]; exact (((aux_sym_8186 F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (h_step_3871 a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_step_47210, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod, Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← aux_sym_8921 a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [h_step_10615, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 := fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem sum_prod_lem_33 {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : aux_sym_311 ι φ → F) (D : F) (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    auxDef_8776 A x D B j s = (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (aux_sym_311.aux_decl_360 f s) ^ A / (B f / D) := by
  classical
  unfold auxDef_8776
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

theorem log_eq_lem_24 (N : ℕ) (h : 0 < N) : aux_sym_17 (N : ℤ) = Real.log N := by
  show Real.log (max 1 |((N : ℤ) : ℝ)|) = _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast h)]

end AuxNs5739

end aux_sym_5167.V.aux_sym_309
