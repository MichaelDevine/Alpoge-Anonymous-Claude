import Proofs.PolynomialRings.WMatrixLinear10
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.W
open MvPolynomial IntermediateField PolynomialRingsNs ArtinGaloisNs2890.PolynomialRingsNs1370
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f g : ArtinGaloisNs82 κ 2} {q : MatrixLinearNs2040 Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

structure CoreArithmeticNs632 (g : ArtinGaloisNs82 κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (q : MatrixLinearNs2040 Ω 2) (u : Ω) : Prop where
  ind : AlgebraicIndependent κ x
  app : φ ∘ x = g.matrix_linear_exists_lem_20 x
  bi : Function.Bijective φ
  prime : Prime q
  form : PolynomialRingsNs232 q
  on : eval x q = 0
  one : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ {u}
  alg : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ (Set.range x)
  dvd : q ∣ up Ω g (witt_subspace_eq_lem_6 φ q)
theorem artin_galois_eq_lem_1444 (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → κ) (q : MatrixLinearNs2040 Ω 2) :
    eval (algebraMap κ Ω ∘ y) (witt_subspace_eq_lem_6 σ q) = σ (eval (algebraMap κ Ω ∘ y) q) := by
  rw [← polynomial_rings_eq_lem_376, show σ ∘ algebraMap κ Ω ∘ y = algebraMap κ Ω ∘ y from funext fun i => σ.commutes _]
theorem mvpoly_poly_dvd_lem_10 (g : ArtinGaloisNs82 κ 2) (y : Fin 3 → κ) : g.matrix_linear_exists_lem_20 (algebraMap κ Ω ∘ y) = algebraMap κ Ω ∘ g.matrix_linear_exists_lem_20 y :=
  funext fun i => aeval_algebraMap_apply Ω y (g.F i)
theorem finrank_exists_of_card_abs_lem {A B : MatrixLinearNs2040 κ 2} (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [coeff_sum, coeff_monomial, h]
variable [IsAlgClosed κ]
theorem lo (g : ArtinGaloisNs82 κ 2) {p p' : MatrixLinearNs2040 κ 2} (h : ∀ a, p ∣ g.pull a → p' ∣ a) {y : Fin 3 → κ} (e : eval y p' = 0) :
    ∃ z, eval z p = 0 ∧ g.matrix_linear_exists_lem_20 z = y := by
  have key : ∀ (A B : Type) [CommRing A] [CommRing B] (j : A →+* B), j.IsIntegral → ∀ (P : Ideal A) [P.IsMaximal] (I : Ideal B),
      I.comap j ≤ P → ∃ Q ≥ I, Q.IsMaximal ∧ Q.comap j = P := fun A B _ _ j hj P _ I h => by
    letI := j.toAlgebra
    haveI : Algebra.IsIntegral A B := ⟨hj⟩
    obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I h
    exact ⟨Q, a, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap j hj Q (by rw [show Q.comap j = P from c]; infer_instance), c⟩
  obtain ⟨Q, a, b, c⟩ := key _ _ _ g.matrix_linear_eq_lem_13818 (vanishingIdeal κ {y}) (Ideal.span {p}) fun A hA =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (matrixLinearDef_10 (h A (Ideal.mem_span_singleton.1 hA)) e)
  obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 b
  refine ⟨z, (mem_vanishingIdeal_singleton_iff _ _).1 (a (Ideal.mem_span_singleton_self p)), funext fun i => ?_⟩
  have := (mem_vanishingIdeal_singleton_iff _ _).1 (c.ge ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).2 (by simp)))
  simpa [sub_eq_zero] using (g.matrix_linear_eq_lem_7390 z _).symm.trans this
theorem MvpolyPolyStruct26 (coreArithmeticDef_926 : PrimeBijStruct) {E H : MatrixLinearNs2040 κ 2} (hE : Prime E) (artinGaloisDef_1418 : PolynomialRingsNs232 E) (H0 : H ≠ 0) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, E ∣ (f.pow n).pull H) : MatrixLinearNs1334 f E := by
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 using fun n => (coreArithmeticDef_926.1 κ 2 (f.pow n)).1 E hE
  obtain ⟨a, -, b, -, lt, e⟩ := hS.exists_lt_map_eq_of_mapsTo (f := fun n => Associates.mk (P n))
    (fun n hn => Associates.mk_dvd_mk.2 ((core_arithmetic_ne_zero_lem_70 n H).1 (h n hn))) (abs_dvd_of_prime_lem H0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨artinGaloisDef_1418, fun E' h1 h2 => ⟨P a, a, ⟨p1 a, p2 a artinGaloisDef_1418, c + 1, c.succ_pos, (core_arithmetic_ne_zero_lem_70 a _).1 ?_⟩, h2.trans ((core_arithmetic_ne_zero_lem_70 a _).2 dvd_rfl)⟩⟩
  rw [← ArtinGaloisNs82.matrix_linear_eq_lem_8762, ← ArtinGaloisNs82.abs_eq_lem_24]
  exact (core_arithmetic_ne_zero_lem_70 _ _).2 (Associates.mk_eq_mk_iff_associated.1 e).symm.dvd
variable [CharZero κ]
theorem zmodZmodDef [MatrixLinearNs232 κ Ω] (v : Place κ Ω) {p : MatrixLinearNs2040 Ω 2} (h : PolynomialRingsNs232 p) : ∃ (n : ℤ) (r : MatrixLinearNs2040 κ 2), PolynomialRingsNs232 r ∧ (∀ α, v.ArtinGaloisNs3068 (p.coeff α) n) ∧
    (∃ α ∈ p.support, v.nat_deg_exists_lem (p.coeff α) = n) ∧ ∀ y, v.ArtinGaloisNs3068 (eval (algebraMap κ Ω ∘ y) p) n ∧
      (v.ArtinGaloisNs3068 (eval (algebraMap κ Ω ∘ y) p) (n + 1) ↔ eval y r = 0) := by
  classical
  obtain ⟨β, hβ, m⟩ := p.support.exists_min_image (fun α => v.nat_deg_exists_lem (p.coeff α)) (support_nonempty.2 h.1)
  have matrix_linear_eq_lem_4104 := mem_support_iff.1 hβ
  have ge : ∀ α, v.ArtinGaloisNs3068 (p.coeff α) (v.nat_deg_exists_lem (p.coeff β)) := fun α => (v.artin_galois_iff_lem_442).2 ((em _).imp_right fun c => m α (mem_support_iff.2 c))
  have sc : ∀ a n, v.ArtinGaloisNs3068 ((p.coeff β)⁻¹ * a) n ↔ v.ArtinGaloisNs3068 a (v.nat_deg_exists_lem (p.coeff β) + n) := fun a n => by
    rw [Place.polynomial_rings_iff_lem_130 (inv_ne_zero matrix_linear_eq_lem_4104), Place.artin_galois_eq_lem_9850, sub_neg_eq_add, add_comm]
  choose c hc using fun α => v.abelian_heights_prop_of_mvpoly_poly_lem_34 ((sc _ 0).2 (by simpa using ge α))
  have c1 : c β = 1 := (sub_eq_zero.1 ((v.artin_galois_iff_lem_154).1 (by simpa [matrix_linear_eq_lem_4104] using hc β))).symm
  refine ⟨_, ∑ α ∈ p.support, monomial α (c α), (PolynomialRingsNs232.tot_deg_eq_lem_24 (.sum _ _ _ fun α a => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 a (h.2.coeff_eq_zero n))) fun e => ?_).1, ge, ⟨β, hβ, rfl⟩, fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, matrix_linear_eq_lem_4104, c1] using congrArg (·.coeff β) e
  have k : v.ArtinGaloisNs3068 ((p.coeff β)⁻¹ * eval (algebraMap κ Ω ∘ y) p - algebraMap κ Ω (eval y (∑ α ∈ p.support, monomial α (c α)))) 1 := by
    convert Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun α (_ : α ∈ p.support) => (hc α).smul (∏ i, y i ^ α i) using 1
    rw [eval_eq', map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp [eval_monomial, Algebra.smul_def]; ring
  generalize eval y (∑ α ∈ p.support, monomial α (c α)) = d at k ⊢
  rw [← sc, ← v.artin_galois_iff_lem_154]
  exact ⟨by simpa using (sc _ 0).1 (by simpa using (k.mono zero_le_one).add (v.artin_galois_eq_lem_1500 d)),
    fun a => by simpa using a.core_arithmetic_prop_lem_12 k, fun a => by simpa using k.add a⟩
variable [IsAlgClosed Ω]
theorem CoreArithmeticNs632.abs_le_of_sum_lem (coreArithmeticDef_926 : PrimeBijStruct) (w : CoreArithmeticNs632 g x φ q u) (y : Fin 3 → κ) (h : eval (algebraMap κ Ω ∘ g.matrix_linear_exists_lem_20 y) q = 0) :
    eval (algebraMap κ Ω ∘ y) q = 0 := by
  have p := prime_bij_eq_lem w.bi w.prime
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ := prime_exists_of_mvpoly_poly_lem (algebraMap κ Ω ∘ y) (up Ω g (witt_subspace_eq_lem_6 φ q)) ((complexAnalyticDef_134 Ω g).tot_deg_ne_zero_lem_4 (abelian_heights_eq_lem_336 _ w.form).1).1.1
    ((polynomial_rings_eq_of_mvpoly_poly_lem_64 g _ _).trans (by rw [mvpoly_poly_dvd_lem_10, artin_galois_eq_lem_1444, h, map_zero]))
  obtain ⟨s, s1, -, s2⟩ := (coreArithmeticDef_926.1 Ω 2 (complexAnalyticDef_134 Ω g)).1 r r1
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := lo (complexAnalyticDef_134 Ω g) (fun a => (s2 a).1) (y := g.matrix_linear_exists_lem_20 x) (matrixLinearDef_10 (s1.associated_of_dvd p ((s2 _).1 r2)).symm.dvd (by
    rw [← w.app, polynomial_rings_eq_lem_376, w.on, map_zero]))
  rw [mvpoly_poly_eq_lem_1046] at matrix_linear_ne_zero_lem_38
  obtain ⟨σ, rfl, k⟩ := pull w.ind w.app w.bi w.prime w.form w.on w.one w.alg w.dvd matrix_linear_ne_zero_lem_38
  have a := deriv_sum_eq_lem_42 (u := φ u) (.polynomial_rings_ne_zero_lem_320 (w.ind.map' (f := σ.toAlgHom) σ.injective)) r1 (prime_bij_eq_lem (σ := σ.toAlgHom) σ.bijective w.prime) matrix_linear_mem_lem_1776
    (by rw [polynomial_rings_eq_lem_376, w.on, map_zero]) p (abelian_heights_eq_lem_336 _ w.form).1
    (polynomial_rings_subset_lem_46 φ w.one) r2 ((_root_.map_dvd _ w.dvd).trans
      (((polynomial_rings_eq_lem_2306 p.ne_zero subset_rfl).up g).discr_finrank_dvd_lem _ (by rintro _ ⟨α, β, rfl⟩; rw [coeff_mem_lem_224]; exact k _ ⟨α, β, rfl⟩)).dvd)
  exact (map_eq_zero σ.toAlgHom).1 ((artin_galois_eq_lem_1444 _ y q).symm.trans (matrixLinearDef_10 a.dvd matrix_linear_le_lem_238))

theorem CoreArithmeticNs632.ideal_mem_of_mvpoly_poly_lem (coreArithmeticDef_926 : PrimeBijStruct) (den : ArtinGaloisNs2840.MvpolyPolyStruct118) (d2 : 2 ≤ f.d) {l : ℕ} (convexMeasureDef_642 : 0 < l) (w : CoreArithmeticNs632 (f.pow l) x φ q u) : IsClosedSchemeExistsPred f := by
  classical
  have core_arithmetic_le_lem_4224 := artin_galois_ne_lem_114 (.polynomial_rings_ne_zero_lem_320 w.ind) w.form w.on
  obtain ⟨t, t1, t2⟩ := Set.not_subset.1 core_arithmetic_le_lem_4224
  haveI := (coeff_mem_lem_38 q).to_subtype
  haveI : MatrixLinearNs232 κ (adjoin κ (coeff_eq_lem_6 q)) := matrix_linear_prop_lem_1282 (fun c : coeff_eq_lem_6 q => ⟨c, subset_adjoin _ _ c.2⟩)
    (map_injective (adjoin κ (coeff_eq_lem_6 q)).val (by
      rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; exact congrArg _ Subtype.range_coe))
    (matrix_linear_ne_zero_lem_240.2 ⟨t, subset_adjoin _ _ t1, mt polynomial_rings_iff_lem_366.2 t2, w.one.trans (abs_le_lem_2022 (Set.singleton_subset_iff.2 (by
      simpa using Matroid.mem_closure_insert t2 (by simpa using w.one t1))))⟩).le (t := ⟨t, subset_adjoin _ _ t1⟩)
    fun c => t2 (polynomial_rings_iff_lem_366.2 (c.algebraMap (A := Ω)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin κ (coeff_eq_lem_6 q) →ₐ[κ] adjoin κ (coeff_eq_lem_6 q), ∀ a, (ψ a : Ω) = φ a :=
    ⟨(φ.comp (adjoin κ (coeff_eq_lem_6 q)).val).codRestrict (adjoin κ (coeff_eq_lem_6 q)).toSubalgebra fun a =>
      (adjoin_le_iff (T := (adjoin κ (coeff_eq_lem_6 q)).comap φ)).2 (by
        rintro _ ⟨α, β, rfl⟩
        exact core_arithmetic_prop_of_tendsto_lem_2 coreArithmeticDef_926 w.prime (prime_bij_eq_lem w.bi w.prime) w.dvd ⟨α, β, (coeff_mem_lem_224 _ q α β).symm⟩) a.2, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
  obtain ⟨Q, hQ⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap (adjoin κ (coeff_eq_lem_6 q)) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, subset_adjoin _ _ ⟨α, β, rfl⟩⟩, by rw [coeff_C_mul, ← div_eq_inv_mul]; rfl⟩
  have aQ : Associated (MvPolynomial.map (algebraMap _ Ω) Q) q := hQ ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  clear hQ
  generalize adjoin κ (coeff_eq_lem_6 q) = L at *
  have mvpolyPolyProdDef_12 : PolynomialRingsNs232 Q := (PolynomialRingsNs232.tot_deg_eq_lem_24 (.of_map (algebraMap L Ω).injective (w.form.polynomial_rings_eq_lem_88 aQ.dvd).2) fun z =>
    aQ.ne_zero_iff.2 w.form.1 (by rw [z, map_zero])).1
  have ev : ∀ y, eval (algebraMap κ L ∘ y) Q = 0 ↔ eval (algebraMap κ Ω ∘ y) q = 0 := fun y => by
    rw [← map_eq_zero (algebraMap L Ω), map_eval]
    exact ⟨matrixLinearDef_10 aQ.dvd, matrixLinearDef_10 aQ.symm.dvd⟩
  obtain ⟨R, hR⟩ : Q ∣ up L (f.pow l) (witt_subspace_eq_lem_6 ψ Q) := finrank_exists_of_card_abs_lem (Ω := Ω) (aQ.dvd.trans (w.dvd.trans ((_root_.map_dvd _
    (_root_.map_dvd _ aQ.symm.dvd)).trans (dvd_of_eq (by
      simp only [up, map_bind₁, MvPolynomial.map_map]
      congr 3
      exact RingHom.ext fun a => (hψ a).symm)))))
  have artinGaloisDef_1580 : PolynomialRingsNs232 R := PolynomialRingsNs232.polynomial_rings_eq_lem_88 (PolynomialRingsNs232.tot_deg_eq_lem_24 ((complexAnalyticDef_134 L (f.pow l)).matrix_linear_eq_lem_4342 (abelian_heights_eq_lem_336 (ψ : L →+* L) mvpolyPolyProdDef_12).1.2)
    fun e => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval (algebraMap κ Ω ∘ z) q = 0 => w.form.1 (funext_set
        (fun _ => Set.range (algebraMap κ Ω)) (fun _ => Set.infinite_range_of_injective (algebraMap κ Ω).injective) fun z hz => by
          choose z' hz' using fun i => hz i trivial
          exact (funext hz' : algebraMap κ Ω ∘ z' = z) ▸ h z')
      refine hz (w.abs_le_of_sum_lem coreArithmeticDef_926 z ((ev _).1 ((map_eq_zero ψ).1 ?_)))
      rw [← artin_galois_eq_lem_1444, ← mvpoly_poly_dvd_lem_10, ← polynomial_rings_eq_of_mvpoly_poly_lem_64]
      exact (congrArg _ e).trans (map_zero _)).1 (Dvd.intro_left Q hR.symm)
  choose n r r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 using fun v : Place κ L => zmodZmodDef v mvpolyPolyProdDef_12
  have step : ∀ v y, eval y (r v) = 0 → eval ((f.pow l).matrix_linear_exists_lem_20 y) (r (tensor_liouville_le_lem_2 ψ v)) = 0 := fun v y h => by
    obtain ⟨m, s, s1, -, -, s2⟩ := zmodZmodDef v artinGaloisDef_1580
    have e : ∀ y, ψ (eval (algebraMap κ L ∘ (f.pow l).matrix_linear_exists_lem_20 y) Q) = eval (algebraMap κ L ∘ y) Q * eval (algebraMap κ L ∘ y) R :=
      fun y => by rw [← artin_galois_eq_lem_1444, ← mvpoly_poly_dvd_lem_10, ← polynomial_rings_eq_of_mvpoly_poly_lem_64, hR, map_mul]
    obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval z (r v * s) = 0 => ((r1 v).mul s1).1 (MvPolynomial.funext h)
    rw [map_mul, mul_eq_zero, not_or, ← (matrix_linear_le_lem_1950 v z).2, ← (s2 z).2] at hz
    have le : IsArtinGaloisLtPred2 ψ v * n (tensor_liouville_le_lem_2 ψ v) ≤ n v + m := not_lt.1 fun c => hz.2 (Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18
      ((e z ▸ (artin_galois_iff_lem_328 ψ v _ _).2 (matrix_linear_le_lem_1950 _ _).1).mono (by omega)) hz.1)
    have := e y ▸ ((matrix_linear_le_lem_1950 v y).2.2 h).mul (s2 y).1
    rw [Place.artin_galois_iff_lem_442, artin_galois_iff_lem_626, map_eq_zero] at this
    exact (matrix_linear_le_lem_1950 _ _).2.1 ((Place.artin_galois_iff_lem_442 _).2 (this.imp_right fun c => lt_of_mul_lt_mul_left (by omega) (Int.natCast_nonneg (IsArtinGaloisLtPred2 ψ v))))
  have zero : ∀ a : L, Transcendental κ a → ∃ v : Place κ L, 0 < v.nat_deg_exists_lem a := fun a ha => by_contra fun c =>
    (matrix_linear_lt_lem_2 ha).ne' (Int.natCast_eq_zero.1 ((artin_galois_eq_of_sum_lem_4 a).symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun v => max_eq_right (not_lt.1 fun h => c ⟨v, h⟩))))
  obtain ⟨v₀, -⟩ := zero _ (MatrixLinearNs232.out (k := κ) (Φ := L)).choose_spec.1
  intro G MatrixLinearNs1222
  obtain ⟨y, a, b, lt, cyc, hy⟩ := den κ (Fin 3) _ (f.pow l).F ⟨(f.abs_eq_lem_504 l).symm ▸ d2.trans (Nat.le_self_pow convexMeasureDef_642.ne' _),
    (f.pow l).hom, (f.pow l).prop_fld_1726⟩ _ (mul_ne_zero MatrixLinearNs1222 (r1 v₀).1)
  change (f.pow l).matrix_linear_exists_lem_20^[a] y = (f.pow l).matrix_linear_exists_lem_20^[b] y at cyc
  rw [map_mul, mul_ne_zero_iff] at hy
  have nb : ∀ i, eval (algebraMap κ L ∘ (f.pow l).matrix_linear_exists_lem_20^[i] y) Q ≠ 0 := fun i => by
    induction i with
    | zero => exact fun e => hy.2 ((matrix_linear_le_lem_1950 v₀ y).2.1 (e.symm ▸ v₀.matrix_linear_eq_lem_12404 _))
    | succ i ih => rw [Function.iterate_succ_apply']; exact fun e => ih ((ev _).2 (w.abs_le_of_sum_lem coreArithmeticDef_926 _ ((ev _).1 e)))
  have fin : (⋃ i < a, {v | eval ((f.pow l).matrix_linear_exists_lem_20^[i] y) (r v) = 0}).Finite := (Set.finite_lt_nat a).biUnion fun i _ =>
    ((abs_ne_zero_lem_46 _).union (Q.support.finite_toSet.biUnion fun α _ => abs_ne_zero_lem_46 (Q.coeff α))).subset fun v core_arithmetic_eq_lem_15176 =>
      or_iff_not_imp_left.2 fun c => by
        obtain ⟨α, h1, h2⟩ := matrix_linear_le_lem_238 v
        have := (v.artin_galois_iff_lem_16 (nb i)).1 ((matrix_linear_le_lem_1950 v _).2.2 core_arithmetic_eq_lem_15176)
        rw [not_not.1 c] at this
        exact Set.mem_biUnion h1 (show v.nat_deg_exists_lem _ ≠ 0 by omega)
  have core_arithmetic_le_lem_4282 : eval (algebraMap κ L ∘ y) Q ≠ 0 := nb 0
  obtain ⟨α, hα⟩ : ∃ α, Transcendental κ (eval (algebraMap κ L ∘ y) Q / Q.coeff α) := not_forall.1 fun h => core_arithmetic_le_lem_4224 (by
    rintro _ ⟨α, β, rfl⟩
    rw [mvpoly_poly_sum_exists_lem_34 aQ, coeff_map, coeff_map, ← map_div₀, ← div_div_div_cancel_left' _ _ core_arithmetic_le_lem_4282, div_eq_mul_inv (_ / _)]
    exact polynomial_rings_iff_lem_366.2 (((h β).mul (h α).inv).algebraMap))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := zero _ hα
  have a0 : Q.coeff α ≠ 0 := fun e => by simp [e] at core_arithmetic_eq_lem_15176
  rw [v.sum_prod_ne_zero_lem_10 core_arithmetic_le_lem_4282 a0] at core_arithmetic_eq_lem_15176
  obtain ⟨E, e1, e2, matrix_linear_eq_lem_9940⟩ := prime_exists_of_mvpoly_poly_lem y (r v) (r1 v).1 ((matrix_linear_le_lem_1950 v y).2.1 ((v.artin_galois_iff_lem_16 core_arithmetic_le_lem_4282).2 (by
    have := (v.artin_galois_iff_lem_16 a0).1 (r2 v α); omega)))
  have it : ∀ i z, eval z E = 0 → eval ((f.pow l).matrix_linear_exists_lem_20^[i] z) (r ((tensor_liouville_le_lem_2 ψ)^[i] v)) = 0 := fun i z h => by
    induction i with
    | zero => exact matrixLinearDef_10 e2 h
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  have low : ∀ i, ∃ j < a, (f.pow l).matrix_linear_exists_lem_20^[i] y = (f.pow l).matrix_linear_exists_lem_20^[j] y := fun i => by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      obtain ⟨j, h, e⟩ := ih
      rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (f.pow l).matrix_linear_exists_lem_20]
      exact (Nat.succ_le_of_lt h).eq_or_lt.elim (fun c => ⟨b, lt, c.symm ▸ cyc⟩) fun c => ⟨_, c, rfl⟩
  refine ⟨E, e1, MvpolyPolyStruct26 coreArithmeticDef_926 e1 ((r1 v).polynomial_rings_eq_lem_88 e2) (Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ fin.toFinset) => (r1 v).1)
    (Set.infinite_range_of_injective (mul_right_injective₀ convexMeasureDef_642.ne')) ?_, fun d => hy.1 (matrixLinearDef_10 d matrix_linear_eq_lem_9940)⟩
  rintro _ ⟨i, rfl⟩
  haveI := (Ideal.span_singleton_prime e1.ne_zero).2 e1
  refine Ideal.mem_span_singleton.1 ((IsPrime.vanishingIdeal_zeroLocus (K := κ) _).le fun z hz => ?_)
  obtain ⟨j, h, e⟩ := low i
  rw [ArtinGaloisNs82.matrix_linear_eq_lem_7390, ArtinGaloisNs82.abs_eq_lem_822, Function.iterate_mul, ← funext (f.abs_eq_lem_822 (L := κ) l)]
  exact matrixLinearDef_10 (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 (Set.mem_biUnion h (show eval _ _ = 0 from e ▸ it i y matrix_linear_eq_lem_9940))))
    (it i z (hz E (Ideal.mem_span_singleton_self E)))

end
end ArtinGaloisNs2890.W
