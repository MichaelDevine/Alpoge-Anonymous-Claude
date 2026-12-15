import Proofs.ArtinGalois.PolynomialRingsNs526CoreArithmeticNs2402
import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisEqPart3
import Proofs.MatrixLinear.MatrixLinearNs2CoreArithmeticNs654

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
open Matrix IsLocalRing PureShimura.CoreArithmeticNs3762 MvPolynomial

section
variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ} {a b : A}
theorem val_iff_lem_160 (f : A →+* B) (h : (p : A) ∣ a) : (p : B) ∣ f a := map_natCast f p ▸ map_dvd f h
theorem val_abs_ne_zero_lem_4 (f : A →+* B) (h : (p : A) ∣ a - b) : (p : B) ∣ f a - f b := map_sub f a b ▸ val_iff_lem_160 f h
theorem core_arithmetic_exists_lem_1170 (c : CoreArithmeticNs782 p A) (u : IsUnit a) (h : (p : A) ∣ b - a) : IsUnit b := by
  obtain ⟨u, rfl⟩ := u
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton.2 h)) u⁻¹.1
  convert this.mul u.isUnit using 1
  rw [add_mul, mul_assoc, u.inv_mul]; ring
theorem artin_galois_dvd_lem_6 (r : A) : (algebraMap A (Localization.Away r)).Etale := RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway r)
theorem artin_galois_eq_lem_3604 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) {n : ℕ} {t : Fin n → A} (g : PolynomialRingsNs712 p t) (h : ¬ (p : A) ∣ a) : PolynomialRingsNs712 p (algebraMap A (Localization.Away a) ∘ t) := by
  haveI := g.2.1
  have I := (Ideal.Quotient.isDomain_iff_prime _).1 g.2.2
  refine ⟨((schemes_curves_eq_lem_1186 _ A t g.1).2.2.2.1 _ _).1.2 (artin_galois_dvd_lem_6 a), IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun e => h (e ▸ dvd_zero _)), (Ideal.Quotient.isDomain_iff_prime _).2 ?_⟩
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a) _ I
    (Set.disjoint_left.2 fun _ ⟨k, e⟩ m => h (Ideal.mem_span_singleton.1 (I.mem_of_pow_mem k (by subst e; exact m))))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
variable {A₀ S : Type} [CommRing A₀] [CommRing S] {i : A₀ →+* A} {u : A₀ →+* S} {f : A →+* B} {ψ : S →+* B}
theorem artin_galois_eq_of_surj_lem_30 (hi : Function.Surjective i) (c : f.comp i = ψ.comp u) (hu : u.Etale) (hf : f.Etale) : ψ.range.subtype.Etale := by
  let f' : A →+* ψ.range := f.codRestrict _ fun a => by obtain ⟨a, rfl⟩ := hi a; exact ⟨u a, (RingHom.congr_fun c a).symm⟩
  have e : f'.comp i = ψ.rangeRestrict.comp u := RingHom.ext fun a => Subtype.ext (RingHom.congr_fun c a)
  have h1 : f'.FormallyUnramified := .of_comp (f := i) (e ▸ (RingHom.Etale.formallyUnramified u hu).comp (.of_surjective ψ.rangeRestrict_surjective))
  have h2 : f'.FiniteType := .of_comp_finiteType (f := i) (e ▸ RingHom.FiniteType.comp_surjective
    (by algebraize [u]; exact (inferInstance : Algebra.FiniteType A₀ S)) ψ.rangeRestrict_surjective)
  letI := f'.toAlgebra
  letI := f.toAlgebra
  haveI : IsScalarTower A ψ.range B := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale A B := hf
  haveI : Algebra.FormallyUnramified A ψ.range := h1
  haveI : Algebra.FiniteType A ψ.range := h2
  exact RingHom.etale_algebraMap.2 ⟨.of_restrictScalars (R := A), .of_restrict_scalars_finitePresentation A _ _⟩
theorem schemes_curves_prop_lem_880 (hi : Function.Surjective i) (c : f.comp i = ψ.comp u) (hu : u.Etale) (hf : f.Etale) {w : B} {s : S} (ws : w * ψ s = 1)
    {T : Subring B} (h1 : w ∈ T) (h2 : ∀ a, ψ a ∈ T) (h3 : ∀ T' : Subring B, w ∈ T' → (∀ a, ψ a ∈ T') → T ≤ T') : T.subtype.Etale := by
  let ψ' : Localization.Away s →+* B := IsLocalization.Away.lift s (IsUnit.of_mul_eq_one_right w ws)
  have e : ∀ a, ψ' (algebraMap _ _ a) = ψ a := IsLocalization.Away.lift_eq s _
  have k : ∀ q a (k : ℕ), q * algebraMap _ _ s ^ k = algebraMap _ _ a → ψ' q = ψ a * w ^ k := fun q a k h => by
    rw [← e, ← h, map_mul, map_pow, e, mul_assoc, ← mul_pow, mul_comm (ψ s), ws, one_pow, mul_one]
  obtain rfl : T = ψ'.range := le_antisymm (h3 _ ⟨IsLocalization.Away.invSelf s, by
    simpa using k (IsLocalization.Away.invSelf s) 1 1 (by rw [mul_comm]; simp)⟩ fun a => ⟨_, e a⟩) (by
    rintro _ ⟨q, rfl⟩
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s q
    exact k q a n h ▸ mul_mem (h2 a) (pow_mem h1 n))
  exact artin_galois_eq_of_surj_lem_30 (u := (algebraMap _ _).comp u) hi (c.trans (RingHom.ext fun a => (e _).symm))
    (RingHom.Etale.stableUnderComposition _ _ hu (artin_galois_dvd_lem_6 s)) hf
end

section
variable {F : Type} [Field F] {T : Subring F} {a h : F}
theorem core_arithmetic_exists_of_coprime_lem_14 (m : h ∈ T) (i : IsIntegral T h⁻¹) : h⁻¹ ∈ T := by
  rcases eq_or_ne h 0 with rfl | n
  · simp
  haveI : FaithfulSMul T (integralClosure T F) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (congrArg Subtype.val e :)
  obtain ⟨b, e⟩ := ((Algebra.IsIntegral.isLocalHom T (integralClosure T F)).1 ⟨h, m⟩
    (IsUnit.of_mul_eq_one ⟨_, i⟩ (Subtype.ext (mul_inv_cancel₀ n)))).exists_right_inv
  exact inv_eq_of_mul_eq_one_right (congrArg Subtype.val e : h * b = 1) ▸ b.2
theorem artin_galois_mem_lem_852 (n : h ≠ 0) (i : h⁻¹ ∈ T) {k : ℕ} (m : h ^ k * a ∈ T) : a ∈ T := by
  have := mul_mem (pow_mem i k) m
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ n, one_pow, one_mul] at this
theorem schemes_curves_eq_lem_1408 [Algebra AlgebraicNumbers F] {b : T} {q : AlgebraicNumbers} (e : b.1 = algebraMap _ _ q) {R : Type} [CommRing R] (μ : T →+* R) : IsAlgebraic ℤ (μ b) := by
  have h : IsAlgebraic ℤ q := (isAlgebraic_algHom_iff (algebraMap AlgebraicNumbers ℂ).toIntAlgHom Subtype.val_injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 q.2))
  exact ((isAlgebraic_algHom_iff T.subtype.toIntAlgHom Subtype.val_injective).1
    (show IsAlgebraic ℤ b.1 from e ▸ h.algHom (algebraMap AlgebraicNumbers F).toIntAlgHom)).algHom μ.toIntAlgHom
end

section
variable {V : ValuationSubring ℂ} {a b : ℂ}
theorem artin_galois_eq_lem_8920 (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := by
  refine IsAlgClosed.of_exists_root _ fun q mvpolyPolyDef_182 ir => ?_
  obtain ⟨P, rfl, coeffDef_30, matrix_linear_mem_lem_2048⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts q).2 (Polynomial.map_surjective _ (residue_surjective (R := V)) q)) mvpolyPolyDef_182
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap V ℂ)) (by
    rw [matrix_linear_mem_lem_2048.degree_map, coeffDef_30]; exact (Polynomial.degree_pos_of_irreducible ir).ne')
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hz
  obtain ⟨w, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := ℂ)).1 ⟨P, matrix_linear_mem_lem_2048, hz⟩
  rw [Polynomial.eval₂_at_apply] at hz
  exact ⟨residue V w, by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval w = 0 from Subtype.ext hz, map_zero]⟩
theorem val_lt_of_mvpoly_poly_lem_10 {a : V} : residue V a = 0 ↔ V.valuation a < 1 := (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
theorem abelianHeightsDef_410 {a : V} : residue V a ≠ 0 ↔ V.valuation a = 1 := (residue_ne_zero_iff_isUnit a).trans (V.valuation_eq_one_iff a)
theorem matrix_linear_ne_zero_lem_16 (h : a ∈ V) (h' : b ∈ V) (e : V.valuation (a * b) = 1) : V.valuation a = 1 :=
  le_antisymm ((V.valuation_le_one_iff a).2 h) (by rw [← e, map_mul]; exact mul_le_of_le_one_right' ((V.valuation_le_one_iff b).2 h'))
variable {p : ℕ} {v : CoreArithmeticNs226 p}
theorem val_eq_zero_lem_4 (v : CoreArithmeticNs226 p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans (val_lt_of_mvpoly_poly_lem_10.2 v.lt)
theorem artin_galois_eq_lem_3120 {a b : v.V} (h : (p : v.V) ∣ a - b) : residue _ a = residue _ b := by
  have := val_abs_ne_zero_lem_4 (residue _) h
  rwa [val_eq_zero_lem_4, zero_dvd_iff, sub_eq_zero] at this
theorem poly_ideal_prime_mem_lem_2 (v : CoreArithmeticNs226 p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff _).2 v.lt
theorem prime_eq_of_ideal_lem_2 (a : V) (h : a ∈ maximalIdeal V) : IsUnit (1 + a) := by
  simpa using isUnit_one_sub_self_of_mem_nonunits (-a) (neg_mem h)
theorem supp_coeff_eq_lem_16 [hp : Fact p.Prime] {σ : ℂ ≃+* ℂ} {σ' : v.V →+* v.V} (f : v.IsValLtPred4 σ ∨ v.ArtinGaloisNs1728 σ) (e : ∀ x, (σ' x : ℂ) = σ x) : ArtinGaloisNs78 v.V σ := fun x _ => by
  refine ⟨fun h => by_contra fun n => ?_, fun h => e ⟨x, h⟩ ▸ (σ' _).2⟩
  have x0 : x ≠ 0 := fun u => n (u ▸ zero_mem _)
  have i := (v.V.mem_or_inv_mem x).resolve_left n
  have l : v.V.valuation x⁻¹ < 1 := lt_of_le_of_ne ((v.V.valuation_le_one_iff _).2 i) fun u =>
    n ((v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, inv_eq_one] at u; exact u.le))
  have k : v.V.valuation (σ x⁻¹) < 1 := by
    rcases f with f | f
    · simpa using v.V.valuation.map_add_lt (f _ i) (y := x⁻¹ ^ p) (by rw [map_pow]; exact pow_lt_one₀ zero_le' l hp.out.ne_zero)
    · simpa using v.V.valuation.map_add_lt (f _ i) l
  exact k.ne (matrix_linear_ne_zero_lem_16 ((v.V.valuation_le_one_iff _).1 k.le) h (by rw [← map_mul σ, inv_mul_cancel₀ x0, map_one, map_one]))
theorem polynomial_rings_exists_lem {K : CoreArithmeticNs2402} (fd : FiniteDimensional ℚ K) (p0 : p ≠ 0) (c : CoreArithmeticNs782 p V) (h : ∀ a ∈ K, a ∈ V → ∃ z : ℤ, (a - z) / p ∈ V) {σ : ℂ ≃+* ℂ}
    (d : ArtinGaloisNs78 V σ) : ConvexMeasureConeNs2 K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ V → ∃ w : V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a (IntermediateField.isAlgebraic_iff.1 (.of_finite ℚ (⟨a, m⟩ : K)))).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, w⟩ := h a m u
      obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) w
      refine ⟨w, ?_⟩
      rw [map_div₀, map_sub, map_intCast, map_natCast] at e
      rw [pow_succ', mul_assoc, ← e]; field_simp; ring
  have k : ∀ a ∈ K, a ∈ V → σ a = a := fun a m u => by
    obtain ⟨w, e⟩ := k 0 a m u
    have : w = 0 := IsHausdorff.haus c.toIsHausdorff w fun n => by
      obtain ⟨w', e'⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨w', Subtype.ext (by simpa using e.symm.trans e')⟩
    simpa [this, sub_eq_zero] using e
  exact fun a m => (V.mem_or_inv_mem a).elim (k a m) fun u => by simpa using k _ (inv_mem m) u
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {M : ℕ} {i : Fin (C.r 3)} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
theorem mvpoly_poly_eq_lem_564 (c : v.V) : AbelianHeightsNs314 v C M i fun _ => c := ⟨fun _ _ => c.2, fun _ _ _ =>
  ⟨0, MvPolynomial.C c.1, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩⟩
theorem artin_galois_eq_lem_8432 (h : AbelianHeightsNs314 v C M i f) (h' : AbelianHeightsNs314 v C M i g) : AbelianHeightsNs314 v C M i (f + g) ∧ AbelianHeightsNs314 v C M i (f * g) := by
  refine ⟨⟨fun y c => add_mem (h.1 y c) (h'.1 y c), fun y m n => ?_⟩, fun y c => mul_mem (h.1 y c) (h'.1 y c), fun y m n => ?_⟩
  all_goals
    obtain ⟨k, P, Q, a, b, c, d⟩ := h.2 y m n
    obtain ⟨k', P', Q', a', b', c', d'⟩ := h'.2 y m n
  · exact ⟨k + k', P * Q' + Q * P', Q * Q', (a.mul b').add (b.mul a'), b.mul b', by simp [c, c'], fun y m n => by
      simp only [Pi.add_apply, map_mul, map_add, ← d y m n, ← d' y m n]; ring⟩
  · exact ⟨k + k', P * P', Q * Q', a.mul a', b.mul b', by simp [c, c'], fun y m n => by
      simp only [Pi.mul_apply, map_mul, ← d y m n, ← d' y m n]; ring⟩
theorem abs_le_lem_1984 (h : AbelianHeightsNs314 v C M i f) (n : ℕ) : AbelianHeightsNs314 v C M i (f ^ n) := by
  induction n with
  | zero => exact mvpoly_poly_eq_lem_564 1
  | succ n ih => exact pow_succ f n ▸ (artin_galois_eq_lem_8432 ih h).2
end

section
variable {n l : ℕ}
theorem zmodDef_266 (G : Submonoid (CoreArithmeticNs1920 n ℂ)) (k : ℕ) : ∀ M : CoreArithmeticNs1920 n ℂ, M ^ 2 ^ k = 0 → (∀ b : ℂ, 1 + b • M ∈ G) → ∀ b : ℂ, ∃ g ∈ G, (1 + b • M) * g = 1 := by
  induction k with
  | zero => exact fun M h _ b => ⟨1, one_mem _, by simp_all⟩
  | succ k ih =>
    intro M h m b
    have e : ∀ b : ℂ, (1 + b • M) * (1 + (-b) • M) = 1 + (-b ^ 2) • M ^ 2 := fun b => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two M]; module
    obtain ⟨g, u, e'⟩ := ih (M ^ 2) (by rwa [← pow_mul, ← pow_succ']) (fun c => by
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-c) two_pos
      have := mul_mem (m b) (m (-b))
      rwa [e, hb, neg_neg] at this) (-b ^ 2)
    exact ⟨_, mul_mem (m (-b)) u, by rw [← mul_assoc, e, e']⟩
theorem witt_subspace_exists_lem_2 (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) {i : Fin n} (h : H.wt i ≠ 0) : ∃ m : ℕ, ad H.L ℂ (Pi.single i 1) ^ m = 0 := by
  have e : ad H.L ℂ (Pi.single i 1) = (H.L.c i).map Int.cast := by simp [ad, Pi.single_apply]
  have k : ∀ m : ℕ, ∀ a b, (ad H.L ℂ (Pi.single i 1) ^ m) a b ≠ 0 → H.wt a - H.wt b = m • H.wt i := fun m => by
    induction m with
    | zero => exact fun a b u => by rw [show a = b from by_contra fun w => u (one_apply_ne w)]; simp
    | succ m ih =>
      intro a b u
      rw [pow_succ', mul_apply] at u
      obtain ⟨c, -, w⟩ := Finset.exists_ne_zero_of_sum_ne_zero u
      rw [H.matrixLinearDef_1292 i c a (by simpa [e] using left_ne_zero_of_mul w), succ_nsmul, ← ih c b (right_ne_zero_of_mul w)]; abel
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h
  obtain ⟨_, ⟨m, rfl⟩, u⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => m • H.wt i) fun m m' e => by
    simpa [show H.wt i c ≠ 0 from hc] using congrFun e c).exists_notMem_finite (Set.finite_range fun q : Fin n × Fin n => H.wt q.1 - H.wt q.2)
  exact ⟨m, Matrix.ext fun a b => by_contra fun w => u ⟨(a, b), k m a b w⟩⟩
open MatrixLinearNs1452 MatrixLinearNs1452.MatrixLinearNs2 in
theorem polynomial_rings_mem_lem_516 {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {g : CoreArithmeticNs1920 n ℂ} (h : g ∈ G H ⊤ ⊤) : ∃ g' ∈ G H ⊤ ⊤, g * g' = 1 :=
  matrix_linear_prop_lem_2156 (P := fun g => ∃ g' ∈ G H ⊤ ⊤, g * g' = 1) (fun u a => ⟨_, matrix_linear_ne_zero_lem_222 (coeff_iff_lem_50.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), matrix_linear_eq_lem_11394 u⟩)
    (fun i a b c _ => by
      have e : ∀ c : ℂ, x H i c * x H i (-c) = 1 + (c ^ 4 / 4) • ad H.L ℂ (Pi.single i 1) ^ 4 := fun c => by
        simp only [x, Ring.inverse_eq_inv', mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_succ, pow_zero, mul_assoc]
        module
      obtain ⟨m, hm⟩ := witt_subspace_exists_lem_2 H a
      obtain ⟨g, u, e'⟩ := zmodDef_266 (G H ⊤ ⊤) m (ad H.L ℂ (Pi.single i 1) ^ 4) (by
        rw [← pow_mul]; exact pow_eq_zero_of_le (by have := @Nat.lt_two_pow_self m; omega) hm) (fun c => by
          obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c * 4) four_pos
          have := mul_mem (matrix_linear_le_lem_2054 (A := ⊤) (a := d) a b trivial) (matrix_linear_le_lem_2054 (a := -d) a b trivial)
          rwa [e, hd, mul_div_cancel_right₀ _ (by norm_num)] at this) (c ^ 4 / 4)
      exact ⟨_, mul_mem (matrix_linear_le_lem_2054 (a := -c) a b trivial) u, by rw [← mul_assoc, e, e']⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, matrix_linear_exists_lem_1462 b d⟩) h
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : WittSubspaceNs8}
theorem matrix_det_eq_lem_296 (h : MatrixLinearNs2048.CoreArithmeticNs1252 s B) (ψ : B →+* B') : MatrixLinearNs2048.CoreArithmeticNs1252 s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  have := h.2.map ψ
  rwa [RingHom.map_det, show ψ.mapMatrix (matrix_linear_mem_lem_2370 s.L B) = matrix_linear_mem_lem_2370 s.L B' from Matrix.ext fun _ _ => map_intCast ψ _] at this⟩
theorem sum_eq_lem_1688 {P : MatrixLinearNs2048.MatrixLinearNs1610 A s.N n} {φ : A →+* B} {g d a} (h : MatrixLinearNs2048.ArtinGaloisNs2926 P φ g d a) (ψ : B →+* B') {d' : Derivation ℤ B' B'}
    (e : ∀ r, d' (ψ r) = ψ (d r)) : MatrixLinearNs2048.ArtinGaloisNs2926 P (ψ.comp φ) (g.map ψ) d' (ψ ∘ a) := ⟨fun x => by
  rw [RingHom.comp_apply, e, h.1 x, map_sum]; simp only [map_mul, RingHom.comp_apply, e], by
  rw [← MatrixLinearNs2048.matrix_eq_lem_380, ← Matrix.map_mul, ← h.2, show P.convex_measure_le_lem_46 (ψ.comp φ) d' = (P.convex_measure_le_lem_46 φ d).map ψ from Matrix.ext fun _ _ => by
    simp [MatrixLinearNs2048.MatrixLinearNs1610.convex_measure_le_lem_46, Matrix.sum_apply, e], ← Matrix.map_mul]
  exact Matrix.ext fun _ _ => by simp only [Matrix.add_apply, Matrix.map_apply, e, map_add]⟩
end

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
