import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 Subring

theorem inj_exists_lem_4 (τ : AlgebraicNumbers →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ c : AlgebraicNumbers, σ c = τ c :=
  (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 AlgebraicNumbers.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)).1 τ
theorem zmod_eq_lem_1162 {S R k : Type} [CommRing S] [CommRing R] [Field k] [IsAlgClosed k] {φ : S →+* R} (i : φ.IsIntegral)
    (j : Function.Injective φ) (ε : S →+* k) : ∃ ε' : R →+* k, ε'.comp φ = ε := by
  algebraize [φ]
  haveI := RingHom.ker_isPrime ε
  obtain ⟨q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker ε) ⊥
    ((RingHom.injective_iff_ker_eq_bot φ).1 j ▸ bot_le :)
  haveI : q.LiesOver (RingHom.ker ε) := ⟨e.symm⟩
  letI := ε.kerLift.toAlgebra
  haveI : FaithfulSMul (S ⧸ RingHom.ker ε) k := (faithfulSMul_iff_algebraMap_injective _ _).2 ε.kerLift_injective
  haveI : Module.IsTorsionFree (S ⧸ RingHom.ker ε) (R ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : (R ⧸ q) →ₐ[S ⧸ RingHom.ker ε] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩
section
variable {F : Type} [Field F] [CharZero F] {S : Subring F} {a : F}
def primeDef (S : Subring F) : Subring F where
  carrier := {a | ∃ n : ℕ, n ≠ 0 ∧ n * a ∈ S}
  mul_mem' := fun ⟨n, n0, u⟩ ⟨k, linear_recurrence_eq_lem_476, w⟩ => ⟨n * k, mul_ne_zero n0 linear_recurrence_eq_lem_476, by convert mul_mem u w using 1; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨n, n0, u⟩ ⟨k, linear_recurrence_eq_lem_476, w⟩ => ⟨n * k, mul_ne_zero n0 linear_recurrence_eq_lem_476, by
    convert add_mem (mul_mem (natCast_mem S k) u) (mul_mem (natCast_mem S n) w) using 1; push_cast; ring⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, n0, u⟩ => ⟨n, n0, by simpa using u⟩
theorem polynomial_rings_le_lem_1094 : S ≤ primeDef S := fun a u => ⟨1, one_ne_zero, by simpa using u⟩
theorem polynomial_rings_eq_lem_7292 : letI := (inclusion (polynomial_rings_le_lem_1094 (S := S))).toAlgebra; IsLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) (primeDef S) := by
  letI := (inclusion (polynomial_rings_le_lem_1094 (S := S))).toAlgebra
  refine ⟨?_, fun ⟨a, n, n0, u⟩ => ⟨⟨⟨_, u⟩, _, n, mem_nonZeroDivisors_of_ne_zero n0, rfl⟩, Subtype.ext (mul_comm _ _)⟩,
    fun e => ⟨1, congrArg _ (inclusion_injective _ e)⟩⟩
  rintro ⟨_, n, m, rfl⟩
  have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (nonZeroDivisors.ne_zero m)
  exact .of_mul_eq_one ⟨(n : F)⁻¹, n, nonZeroDivisors.ne_zero m, by simp [this]⟩ (Subtype.ext (mul_inv_cancel₀ this))
theorem polynomial_rings_ne_zero_lem_226 (i : IsIntegral (primeDef S) a) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral S (n * a) := by
  letI := (inclusion (polynomial_rings_le_lem_1094 (S := S))).toAlgebra
  haveI := polynomial_rings_eq_lem_7292 (S := S)
  haveI : IsScalarTower S (primeDef S) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, n, m, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) a
  exact ⟨n, nonZeroDivisors.ne_zero m, u⟩
theorem polynomial_rings_eq_lem_5344 {k : Type} [Field k] [CharZero k] (ε : S →+* k) : ∃ ε' : primeDef S →+* k, ε'.comp (inclusion polynomial_rings_le_lem_1094) = ε := by
  letI := (inclusion (polynomial_rings_le_lem_1094 (S := S))).toAlgebra
  haveI := polynomial_rings_eq_lem_7292 (S := S)
  exact ⟨_, IsLocalization.lift_comp (M := (nonZeroDivisors ℕ).map (Nat.castRingHom S)) (by
    rintro ⟨_, n, m, rfl⟩; simpa using nonZeroDivisors.ne_zero m)⟩
end
theorem val_eq_lem_86 {a : ℂ} (n : a ≠ 0) : (⊤ : ValuationSubring ℂ).valuation a = 1 :=
  ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨a, trivial⟩).1 (.of_mul_eq_one ⟨a⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ n)))
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {σ τ : ℂ ≃+* ℂ} {y y' y'' : IsPolynomialRingsEqPred490 D.n ℝ} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ} {M : ℕ} {K : CoreArithmeticNs2402}
theorem artin_galois_ne_zero_lem_100 (h : C.SchemesCurvesNs244 σ y y' u) : ∃ w, C.SchemesCurvesNs244 σ.symm y' y w ∧ ∀ N, 0 < N → MatrixLinearNs774 N (w N * u N) 1 ∧ MatrixLinearNs774 N (u N * w N) 1 := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w', -, c⟩ := C.inv _ _ _ _ a
  refine ⟨w, a, fun N n => ⟨b N n, core_arithmetic_dvd_lem_168 (artin_galois_prop_lem_720 (core_arithmetic_dvd_lem_168 (B := w' N * w N * u N) ?_ ?_) artin_galois_eq_lem_6518) (c N n)⟩⟩
  · simpa using artin_galois_prop_lem_720 (matrix_eq_lem_450 (c N n)) (artin_galois_eq_lem_6518 (A := u N))
  · simpa [mul_assoc] using artin_galois_prop_lem_720 (artin_galois_eq_lem_6518 (A := w' N)) (b N n)
theorem polynomial_rings_exists_lem_152 (h : C.SchemesCurvesNs244 σ y y' u) (h' : C.SchemesCurvesNs244 σ y y'' u') (m : 0 < M) (e : MatrixLinearNs774 M (u M) (u' M)) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y'' = arithmeticAction γ y' := by
  obtain ⟨γ, k, a, b⟩ := core_arithmetic_exists_lem_518 h h'
  obtain ⟨w, -, c⟩ := artin_galois_ne_zero_lem_100 h
  refine ⟨γ, core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 k).1, core_arithmetic_dvd_lem_168 ?_ (core_arithmetic_dvd_lem_168 (artin_galois_prop_lem_720 (matrix_eq_lem_450 (core_arithmetic_dvd_lem_168 e (b M m))) artin_galois_eq_lem_6518) (c M m).2)⟩, a⟩
  simpa [mul_assoc] using artin_galois_prop_lem_720 (artin_galois_eq_lem_6518 (A := γ.1)) (matrix_eq_lem_450 (c M m).2)
theorem MatrixLinearNs2044.at (h : MatrixLinearNs2044 C σ M) (l : ConvexMeasureNs412 M) (m : y ∈ D.X) : ∃ y' u, C.SchemesCurvesNs244 σ y y' u ∧ MatrixLinearNs774 M (u M) 1 :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨y', w, c, d⟩ := core_arithmetic_exists_lem_286 a l.1 l.2 m; ⟨y', w, c, core_arithmetic_dvd_lem_168 d b⟩
theorem polynomial_rings_eq_lem_7142 (m : y ∈ D.X) : C.SchemesCurvesNs244 (.refl ℂ) y y fun _ => 1 := by simpa [core_arithmetic_eq_lem_248] using core_arithmetic_mem_lem_414 (C := C) (one_mem _) m
theorem MatrixLinearNs2044.core_arithmetic_eq_lem_114 : MatrixLinearNs2044 C (.refl ℂ) M := ⟨_, _, _, polynomial_rings_eq_lem_7142 (mem_connectedComponentIn D.mem), artin_galois_eq_lem_6518⟩
theorem MatrixLinearNs2044.symm (h : MatrixLinearNs2044 C σ M) (l : ConvexMeasureNs412 M) : MatrixLinearNs2044 C σ.symm M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨w, c, d⟩ := artin_galois_ne_zero_lem_100 a
  ⟨_, _, w, c, core_arithmetic_dvd_lem_168 (by simpa using artin_galois_prop_lem_720 (artin_galois_eq_lem_6518 (A := w M)) (matrix_eq_lem_450 b)) (d M l.1).1⟩
theorem MatrixLinearNs2044.trans (h : MatrixLinearNs2044 C σ M) (h' : MatrixLinearNs2044 C τ M) (l : ConvexMeasureNs412 M) : MatrixLinearNs2044 C (σ.trans τ) M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨_, _, c, d⟩ := h'.at l (C.wf _ _ _ _ a).2.1
  ⟨_, _, _, C.mul _ _ _ _ _ _ _ a c, by simpa using artin_galois_prop_lem_720 d b⟩
theorem MatrixLinearNs2044.discr_finrank_dvd_lem (h : MatrixLinearNs2044 C σ M) (m : 0 < M) {M' : ℕ} (l : M' ∣ M) : MatrixLinearNs2044 C σ M' :=
  let ⟨_, _, _, a, b⟩ := h; ⟨_, _, _, a, core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_17568 a m l) (core_arithmetic_eq_lem_21510 l b)⟩
theorem ConvexMeasureConeNs2.symm (h : ConvexMeasureConeNs2 K σ) : ConvexMeasureConeNs2 K σ.symm := fun a m => σ.symm_apply_eq.2 (h a m).symm
theorem ConvexMeasureConeNs2.trans (h : ConvexMeasureConeNs2 K σ) (h' : ConvexMeasureConeNs2 K τ) : ConvexMeasureConeNs2 K (σ.trans τ) := fun a m => (congrArg τ (h a m)).trans (h' a m)
theorem artin_galois_prop_lem_1174 [FiniteDimensional ℚ K] (h : ∀ a : 𝓞 K, σ (a : K) = (a : K)) : ConvexMeasureConeNs2 K σ := fun a m => by
  haveI : NumberField K := ⟨⟩
  obtain ⟨b, c, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = (b : K) / (c : K) from (congrArg Subtype.val e).symm, map_div₀, h, h]
variable {V : ValuationSubring ℂ}
theorem ArtinGaloisNs78.symm (h : ArtinGaloisNs78 V σ) : ArtinGaloisNs78 V σ.symm := fun x a => by
  simpa using (h _ (a.algHom σ.symm.toRingHom.toRatAlgHom)).symm
theorem ArtinGaloisNs78.trans (h : ArtinGaloisNs78 V σ) (h' : ArtinGaloisNs78 V τ) : ArtinGaloisNs78 V (σ.trans τ) := fun x a => (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
end

namespace ArtinGaloisNs530
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a a' a'' : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' : ℕ} {i : Fin (C.r 3)} {j : Fin W.n} {σ τ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {u₀ : CoreArithmeticNs1920 D.n ℤ} {Ψ : W.F ≃+* W.F}
  {V : ValuationSubring ℂ}
theorem polynomial_rings_le_lem_756 : W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F ⊤) ≤ primeDef (W.artinGaloisDef_822 S) := fun a h => by
  have : S ⊔ IsAbelianHeightsLePred24 W.F ⊤ ≤ W.artinGaloisDef_822 (primeDef S) := sup_le (polynomial_rings_le_lem_1094.trans schemes_curves_le_lem_326) (abelian_heights_le_lem_778 fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict (primeDef S) fun q =>
      ⟨q.den, q.den_ne_zero, (congrArg (· ∈ S) (by rw [← map_natCast (Rat.castHom W.F), ← map_mul, q.den_mul_eq_num, map_intCast])).mpr
        (intCast_mem S q.num)⟩) _ (Subsingleton.elim _ _))
  exact polynomial_rings_ne_zero_lem_226 (schemes_curves_le_lem_132 this h)
theorem polynomial_rings_eq_lem_7132 (ε : S →+* ℂ) : ∃ ε' : W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F ⊤) →+* ℂ, ε'.comp (inclusion (le_sup_left.trans schemes_curves_le_lem_326)) = ε := by
  obtain ⟨ε₁, rfl⟩ := zmod_eq_lem_1162 (φ := inclusion (schemes_curves_le_lem_326 (S := S))) (fun a => integralClosure.isIntegral a) (inclusion_injective _) ε
  obtain ⟨ε₂, rfl⟩ := polynomial_rings_eq_lem_5344 ε₁
  exact ⟨ε₂.comp (inclusion polynomial_rings_le_lem_756), rfl⟩
theorem polynomial_rings_le_lem_1616 : W.B ⊤ M i ≤ primeDef (W.B O M i) := fun _ h =>
  let ⟨n, a, b⟩ := polynomial_rings_le_lem_756 (S := W.Z O i) (schemes_curves_le_lem_360 (schemes_curves_le_lem_160 le_sup_right fun l => le_sup_left (a := W.Z O i) (schemes_curves_le_lem_324 l)) h.2)
  ⟨n, a, mul_mem (natCast_mem _ n) h.1, b⟩
theorem polynomial_rings_le_lem_1898 (l : S ≤ S' ⊔ IsAbelianHeightsLePred24 W.F O) : primeDef S ≤ S' ⊔ IsAbelianHeightsLePred24 W.F ⊤ := fun a ⟨n, n0, h⟩ => by
  simpa [n0] using mul_mem (le_sup_right (a := S') (matrix_linear_mem_lem_932 (O := ⊤) (c := (n : AlgebraicNumbers)⁻¹) trivial)) (sup_le_sup_left (schemes_curves_le_lem_304 le_top) _ (l h))
theorem ConvexMeasureNs1594.c (h : W.ConvexMeasureNs1594 σ u Ψ) (c : AlgebraicNumbers) : Ψ (algebraMap _ _ c) = algebraMap _ _ (cont_measurable_norm_eq_lem σ c) := h.cs c _ rfl
theorem ConvexMeasureNs1594.c' (h : W.ConvexMeasureNs1594 σ u Ψ) (c : AlgebraicNumbers) : Ψ.symm (algebraMap _ _ c) = algebraMap _ _ (cont_measurable_norm_eq_lem σ.symm c) :=
  Ψ.symm_apply_eq.2 (h.cs _ c (σ.apply_symm_apply _).symm).symm
theorem ConvexMeasureNs1594.artinGaloisDef_822 (h : W.ConvexMeasureNs1594 σ u Ψ) (d : ArtinGaloisNs78 V σ) : Ψ a ∈ W.artinGaloisDef_822 (W.Z V.toSubring i) ↔ a ∈ W.artinGaloisDef_822 (W.Z V.toSubring i) := by
  have k : ∀ (σ : ℂ ≃+* ℂ) (Ψ : W.F ≃+* W.F), ArtinGaloisNs78 V σ → (∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (cont_measurable_norm_eq_lem σ c)) →
      (∀ l, Ψ (W.f i l) = W.f i l) → ∀ a ∈ W.artinGaloisDef_822 (W.Z V.toSubring i), Ψ a ∈ W.artinGaloisDef_822 (W.Z V.toSubring i) := fun σ Ψ d c f a =>
    schemes_curves_le_lem_248 Ψ.toRingHom fun s m => schemes_curves_le_lem_326 (schemes_curves_le_lem_160 (S := (W.Z V.toSubring i).comap Ψ.toRingHom) (abelian_heights_le_lem_778 fun x u =>
      (congrArg (· ∈ W.Z V.toSubring i) (c x)).mpr (le_sup_left (a := IsAbelianHeightsLePred24 _ _) (matrix_linear_mem_lem_932 ((d _ (mem_algebraicClosure_iff.1 x.2)).2 u))))
      (fun l => (congrArg (· ∈ W.Z V.toSubring i) (f l)).mpr (schemes_curves_le_lem_324 l)) m)
  exact ⟨fun m => Ψ.symm_apply_apply a ▸ k _ _ d.symm h.c' (fun l => Ψ.symm_apply_eq.2 (h.fx i l).symm) _ m, k _ _ d h.c (h.fx i) a⟩
theorem ConvexMeasureNs1594.B (h : W.ConvexMeasureNs1594 σ u Ψ) (d : ArtinGaloisNs78 V σ) (l : ConvexMeasureNs412 M) : Ψ a ∈ W.B V.toSubring M i ↔ a ∈ W.B V.toSubring M i :=
  and_congr (h.lv M l a).1 (h.artinGaloisDef_822 d)
theorem CoreArithmeticNs3204.polynomial_rings_eq_lem_78 {u₁ : CoreArithmeticNs1920 D.n ℤ} (h : W.CoreArithmeticNs3204 σ M u₀ a a') (e : MatrixLinearNs774 M u₁ u₀) : W.CoreArithmeticNs3204 σ M u₁ a a' := fun y y' w z m c => h y y' w z m (core_arithmetic_dvd_lem_168 c e)
theorem CoreArithmeticNs3204.discr_finrank_dvd_lem (h : W.CoreArithmeticNs3204 σ M u₀ a a') (m : 0 < M') (l : M ∣ M') : W.CoreArithmeticNs3204 σ M' u₀ a a' := fun y y' w z k c =>
  h y y' w z k (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_17568 k m l) (core_arithmetic_eq_lem_21510 l c))
theorem PolynomialRingsNs172.polynomial_rings_exists_lem {N p : ℕ} {v : CoreArithmeticNs226 p} (P : W.PolynomialRingsNs172 N v) [FiniteDimensional ℚ K] (d : ArtinGaloisNs78 v.V σ) : ConvexMeasureConeNs2 K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ v.V → ∃ w : v.V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a ((Algebra.IsAlgebraic.isAlgebraic (⟨a, m⟩ : K)).algHom K.val)).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, e⟩ := P.pr.2.2.2 a m u
      refine (ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) e).imp fun w hw => ?_
      rw [pow_succ', mul_assoc, ← hw, map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
  have e : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m u => by
    obtain ⟨w, hw⟩ := k 0 a m u
    have := P.pr.2.2.1.toIsHausdorff.haus w fun n => by
      obtain ⟨x, hx⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨x, Subtype.ext (by simpa using hw.symm.trans hx)⟩
    simpa [this, sub_eq_zero] using hw
  exact fun a m => (v.V.mem_or_inv_mem a).elim (e a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (e _ (inv_mem m) u))
theorem PolynomialRingsNs172.nu_2 {N p : ℕ} {v : CoreArithmeticNs226 p} (P : W.PolynomialRingsNs172 N v) : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := ((P.pr.1.coprime_iff_not_dvd.2 fun d => P.pr.2.1 (d.mul_left 3)).cast : IsCoprime (p : v.V) N)
  refine (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => ?_))
  exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))

variable {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (A : W.SchemesCurvesNs726 H N)
include A
namespace SchemesCurvesNs726
theorem polynomial_rings_eq_lem_358 (h : W.ConvexMeasureNs1594 σ u Ψ) (k : ConvexMeasureConeNs2 K σ) (m : a ∈ W.S j) : Ψ a = a := by
  have c : ∀ b, Ψ (W.κ b) = W.κ b := fun b => let ⟨c, e, _, w⟩ := A.ackermannBound b; w ▸ h.cs c c (e ▸ k _ (b : K).2).symm
  refine (A.convex_measure_le_lem_3748 (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨c, h.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ ?_)⟩ m
  exact core_arithmetic_le_lem_10 (S := Ψ.toRingHom.eqLocus (.id _)) c (h.fx _) _
theorem matrix_linear_exists_lem_880 (k : ConvexMeasureConeNs2 K σ) : MatrixLinearNs2044 C σ 3 :=
  ⟨_, (C.ex 3 σ three_pos dvd_rfl (k _ A.fin.2.1)).1 _ (mem_connectedComponentIn D.mem)⟩
theorem polynomial_rings_eq_lem_5266 (l : W.S j ≤ S) (h : W.mvpolyPolyDef_48 S σ) : ConvexMeasureConeNs2 K σ :=
  haveI := A.fin.1; artin_galois_prop_lem_1174 fun a => let ⟨c, e, _, w⟩ := A.ackermannBound a; e ▸ h c (w ▸ l (A.schemes_curves_mem_lem_20 a))
theorem polynomial_rings_exists_lem_544 (c : AlgebraicNumbers) : W.CoreArithmeticNs3204 σ M u₀ (algebraMap _ _ c) (algebraMap _ _ (cont_measurable_norm_eq_lem σ c)) := fun _ _ _ _ m _ e =>
  (A.polynomial_rings_iff_lem_382 e.1 c).matrix_linear_eq_of_mvpoly_poly_lem_8 e ▸ A.polynomial_rings_iff_lem_382 (C.wf _ _ _ _ m).2.1 _
theorem matrix_linear_exists_lem_382 (l : 0 < M) (m : a' ∈ W.ConvexMeasureSitesNs M)
    (h : ∀ y z, W.PolynomialRingsNs1928 y a z → ∃ y' u, C.SchemesCurvesNs244 σ y y' u ∧ MatrixLinearNs774 M (u M) u₀ ∧ W.PolynomialRingsNs1928 y' a' (σ z)) : W.CoreArithmeticNs3204 σ M u₀ a a' := fun y _ _ z k c e => by
  obtain ⟨_, _, k', c', e'⟩ := h y z e
  obtain ⟨γ, g, rfl⟩ := polynomial_rings_exists_lem_152 k' k l (core_arithmetic_dvd_lem_168 c' (matrix_eq_lem_450 c))
  exact A.schemes_curves_mem_lem_206 g m e'
theorem polynomial_rings_lt_lem_22 (l : 0 < M) (m : a ∈ W.ConvexMeasureSitesNs M) : W.CoreArithmeticNs3204 (.refl ℂ) M 1 a a := A.matrix_linear_exists_lem_382 l m fun _ _ e => ⟨_, _, polynomial_rings_eq_lem_7142 e.1, artin_galois_eq_lem_6518, e⟩
theorem polynomial_rings_eq_lem_4798 (k : ConvexMeasureConeNs2 K σ) (m : C.SchemesCurvesNs244 σ y y' u) (l : 0 < M) (h : W.CoreArithmeticNs3204 σ M (u M) a a') (h' : W.CoreArithmeticNs3204 σ M (u M) a a'') : a' = a'' := by
  classical
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  obtain ⟨L, q, e⟩ := A.polynomial_rings_prop_lem_952 (Ψ.symm (a' - a''))
  obtain ⟨x, r, t⟩ := A.den {a, Ψ.symm (a' - a'')}
  obtain ⟨z, e1, -⟩ := t a (by simp)
  obtain ⟨z', e2, matrix_linear_eq_lem_9940⟩ := t (Ψ.symm (a' - a'')) (by simp)
  obtain ⟨x', w, n, g⟩ := core_arithmetic_exists_lem_286 m (mul_pos l q.1) (q.2.mul_left M) r
  have cg : ∀ Q, Q ∣ M * L → MatrixLinearNs774 Q (w Q) (u Q) := fun Q d =>
    core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_17568 n (mul_pos l q.1) d) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 d g) (matrix_eq_lem_450 (core_arithmetic_eq_lem_17568 m (mul_pos l q.1) d)))
  have := (c.lv L q _).2 e x x' w z' n (cg _ (dvd_mul_left _ _)) e2
  rw [Ψ.apply_symm_apply] at this
  have := this.matrix_linear_eq_of_mvpoly_poly_lem_8 ((h x x' w z n (cg _ (dvd_mul_right _ _)) e1).core_arithmetic_prop_lem_12 (h' x x' w z n (cg _ (dvd_mul_right _ _)) e1))
  exact sub_eq_zero.1 ((map_eq_zero Ψ.symm).1 (matrix_linear_eq_lem_9940 (by simpa using this)))
theorem polynomial_rings_iff_lem_76 (k : ConvexMeasureConeNs2 K σ) (l : ConvexMeasureNs412 M) (m : MatrixLinearNs2044 C σ M) : ∃ u Ψ, W.ConvexMeasureNs1594 σ u Ψ ∧ ∀ a ∈ W.ConvexMeasureSitesNs M, ∀ a', W.CoreArithmeticNs3204 σ M 1 a a' ↔ Ψ a = a' := by
  obtain ⟨_, _, u, m, g⟩ := m
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  exact ⟨u, Ψ, c, fun a e a' => ⟨fun h => A.polynomial_rings_eq_lem_4798 k m l.1 ((c.lv M l a).2 e) (h.polynomial_rings_eq_lem_78 g), fun h => h ▸ ((c.lv M l a).2 e).polynomial_rings_eq_lem_78 (matrix_eq_lem_450 g)⟩⟩
theorem polynomial_rings_iff_lem_444 (k : ConvexMeasureConeNs2 K σ) (l : ConvexMeasureNs412 M) : ∃ T : Subring W.F, ∀ a ∈ W.ConvexMeasureSitesNs M, a ∈ T ↔ W.CoreArithmeticNs3204 σ M 1 a a := by
  by_cases m : MatrixLinearNs2044 C σ M
  · obtain ⟨_, Ψ, -, h⟩ := A.polynomial_rings_iff_lem_76 k l m
    exact ⟨Ψ.toRingHom.eqLocus (.id _), fun a e => (h a e a).symm⟩
  · exact ⟨⊤, fun a _ => ⟨fun _ y y' u _ q c => (m ⟨y, y', u, q, c⟩).elim, fun _ => trivial⟩⟩
theorem polynomial_rings_eq_lem_5708 (k : ConvexMeasureConeNs2 K σ) (l : ConvexMeasureNs412 M) (m : a ∈ W.S j) : W.CoreArithmeticNs3204 σ M u₀ a a := fun y y' u z q _ e => by
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k q
  exact A.polynomial_rings_eq_lem_358 c k m ▸ (c.lv M l a).2 (A.schemes_curves_le_lem_446 l.2 m) y y' u z q artin_galois_eq_lem_6518 e
theorem polynomial_rings_prop_lem_216 (l : ConvexMeasureNs412 M) (m : MatrixLinearNs2044 C σ M) (m' : MatrixLinearNs2044 C τ M) (e : a'' ∈ W.ConvexMeasureSitesNs M) (h : W.CoreArithmeticNs3204 σ M 1 a a') (h' : W.CoreArithmeticNs3204 τ M 1 a' a'') :
    W.CoreArithmeticNs3204 (σ.trans τ) M 1 a a'' := A.matrix_linear_exists_lem_382 l.1 e fun y z q =>
  let ⟨_, _, b, c⟩ := m.at l q.1; let ⟨_, _, b', c'⟩ := m'.at l (C.wf _ _ _ _ b).2.1
  ⟨_, _, C.mul _ _ _ _ _ _ _ b b', by simpa using artin_galois_prop_lem_720 c' c, h' _ _ _ _ b' c' (h _ _ _ _ b c q)⟩
theorem artin_galois_eq_lem_822 (k : ConvexMeasureConeNs2 K σ) (l : ConvexMeasureNs412 M) (m : MatrixLinearNs2044 C σ M) (e : a' ∈ W.ConvexMeasureSitesNs M) (h : W.CoreArithmeticNs3204 σ M 1 a a') : W.CoreArithmeticNs3204 σ.symm M 1 a' a := by
  obtain ⟨_, Ψ, c, w⟩ := A.polynomial_rings_iff_lem_76 k.symm l (m.symm l)
  have := A.polynomial_rings_prop_lem_216 l m (m.symm l) ((c.lv M l _).1.2 e) h ((w _ e _).2 rfl)
  rw [RingEquiv.self_trans_symm] at this
  exact (w _ e _).2 (A.ext fun y z q => this _ _ _ _ (polynomial_rings_eq_lem_7142 q.1) artin_galois_eq_lem_6518 q).symm
theorem polynomial_rings_prop_of_val_lem_6 (n : V.valuation N = 1) (l : ConvexMeasureNs412 M) (h : W.S j ≤ S) (h' : S ≤ W.S j ⊔ W.B V.toSubring M (W.i j)) :
    W.CoreArithmeticNs112 V.toSubring M (W.i j) S := by
  refine ⟨l, h'.trans (sup_le (A.schemes_curves_le_lem_446 l.2) inf_le_left), _, A.schemes_curves_le_lem_446 l.2 (A.schemes_curves_mem_lem_284 j), (A.gen j).2.1,
    schemes_curves_le_lem_326 (le_sup_left (a := S) (h (A.convex_measure_le_lem_3748.1 le_rfl).2.2)), fun a m => ?_⟩
  obtain ⟨n, u⟩ := (sup_le ((le_sup_left.trans (A.schemes_curves_eq_of_val_lem V n).le).trans fun _ ⟨n, u⟩ => ⟨n, schemes_curves_le_lem_326 u⟩) (inf_le_right.trans (schemes_curves_le_lem_84 _)) :
    W.S j ⊔ W.B V.toSubring M (W.i j) ≤ matrix_linear_iff_lem_906 _ _ (schemes_curves_le_lem_326 (A.schemes_curves_le_lem_366 V))) (h' m)
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem (schemes_curves_le_lem_326 (A.schemes_curves_le_lem_366 V)) u⟩
theorem convex_measure_eq_of_zmod_lem_456 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, IsUnit (⟨_, A.schemes_curves_mem_lem_286 l⟩ : W.S j) := by
  obtain ⟨T, m, q⟩ := A.schemes_curves_exists_lem_312 j
  refine ⟨T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  refine .of_mul_eq_one (⟨_, core_arithmetic_le_lem_10 A.schemes_curves_mem_lem_20 A.schemes_curves_mem_lem_286 P⟩ * ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.2⟩) (Subtype.ext ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [ArtinGaloisNs530.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
theorem polynomial_rings_nonempty_lem (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.CoreArithmeticNs112 O M (W.i j) S) : ∃ (σ : ℂ ≃+* ℂ) (y : _), W.ArtinGaloisNs1088 y (σ.symm.toRingHom.comp ε) := by
  obtain ⟨lv, sl, h, hl, h0, hi, k⟩ := o
  obtain ⟨ε, rfl⟩ := polynomial_rings_eq_lem_7132 ε
  have b : W.B ⊤ M (W.i j) ≤ W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F ⊤) := inf_le_right.trans (schemes_curves_le_lem_360 (A.schemes_curves_le_lem_56.trans (sup_le_sup_right l _)))
  obtain ⟨σ, e⟩ := inj_exists_lem_4 (ε.comp ((algebraMap AlgebraicNumbers W.F).codRestrict _ fun c => schemes_curves_le_lem_326 (le_sup_right (a := S) (matrix_linear_mem_lem_932 trivial))))
  obtain ⟨T, m, q⟩ := A.convex_measure_eq_of_zmod_lem_456 j
  obtain ⟨y, u⟩ := A.matrix_linear_nonempty_lem_12 M _ (σ.symm.toRingHom.comp (ε.comp (inclusion b))) lv (fun a c w => σ.symm_apply_eq.2
    ((congrArg ε (Subtype.ext w)).trans (e c).symm)) (A.prod_ne_zero_lem_6 j) ⟨T, m, fun r t a w => (congrArg (fun x => σ.symm (ε x)) (Subtype.ext w)).trans_ne
      ((q r t).map (σ.symm.toRingHom.comp (ε.comp (inclusion (l.trans (le_sup_left.trans schemes_curves_le_lem_326)))))).ne_zero⟩
  have hb : h ∈ W.B ⊤ M (W.i j) := let ⟨n, w⟩ := k 1 (one_mem _)
    ⟨hl, schemes_curves_le_lem_360 (schemes_curves_ne_zero_lem_72 le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w))⟩
  have n : σ.symm (ε ⟨h, b hb⟩) ≠ 0 := ((IsUnit.of_mul_eq_one ⟨h⁻¹, schemes_curves_le_lem_360 (sup_le_sup_left (schemes_curves_le_lem_304 le_top) _) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map (σ.symm.toRingHom.comp ε)).ne_zero
  refine ⟨σ, y, fun a => ?_⟩
  obtain ⟨r, w⟩ := k a a.2
  convert A.core_arithmetic_eq_lem_300 (u ⟨_, mul_mem (pow_mem hl _) (sl a.2), schemes_curves_le_lem_360 (schemes_curves_ne_zero_lem_72 le_top) w⟩) ((u ⟨h, hb⟩).pow (r + 1)) (pow_ne_zero _ n) using 1
  · simp [h0]
  · refine eq_div_of_mul_eq (pow_ne_zero _ n) ?_
    rw [mul_comm, ← map_pow]
    exact (map_mul (σ.symm.toRingHom.comp ε) _ _).symm
theorem artin_galois_prop_lem_2418 (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.CoreArithmeticNs112 O M (W.i j) S) (h : ∀ (σ : ℂ ≃+* ℂ) y, W.ArtinGaloisNs1088 y (σ.symm.toRingHom.comp ε) →
    MatrixLinearNs2044 C σ M ∧ ∀ a ∈ S, W.CoreArithmeticNs3204 σ M 1 a a) : ∃ y, W.ArtinGaloisNs1088 y ε := by
  obtain ⟨σ, y, u⟩ := A.polynomial_rings_nonempty_lem ε l o
  obtain ⟨y', w, m, c⟩ := (h σ y u).1.at o.1 u.convex_measure_mem_lem_12
  exact ⟨y', fun a => σ.apply_symm_apply (ε a) ▸ (h σ y u).2 a a.2 y y' w _ m c (u a)⟩
theorem polynomial_rings_eq_lem_3964 {ε : S →+* ℂ} (h : W.ArtinGaloisNs1088 y ε) : ∃ ε' : ↥(S ⊔ IsAbelianHeightsLePred24 W.F O) →+* ℂ, ∀ y', W.ArtinGaloisNs1088 y' ε → W.ArtinGaloisNs1088 y' ε' := by
  have k := artin_galois_eq_of_prime_lem_122 h.convex_measure_mem_lem_12 (sup_le h.le (abelian_heights_le_lem_778 (O := O) fun c _ => (A.polynomial_rings_iff_lem_382 h.convex_measure_mem_lem_12 c).convex_measure_mem_lem_12))
  refine ⟨_, fun y' h' => .abs_eq_lem_14 (((k.tensor_liouville_le_lem_2 _).matrix_linear_eq_of_mvpoly_poly_lem_8 h).symm ▸ h') fun ⟨_, c, m, rfl⟩ => ?_⟩
  exact (A.polynomial_rings_iff_lem_382 h.convex_measure_mem_lem_12 c).matrix_linear_eq_of_mvpoly_poly_lem_8 (k.tensor_liouville_le_lem_2 le_sup_right ⟨_, c, m, rfl⟩) ▸ A.polynomial_rings_iff_lem_382 h'.convex_measure_mem_lem_12 c
theorem polynomial_rings_iff_lem_396 {ε : S →+* ℂ} (lv : ConvexMeasureNs412 M) (l : S ≤ W.ConvexMeasureSitesNs M) (f : W.B O M (W.i j) ≤ S ⊔ IsAbelianHeightsLePred24 W.F O) (h : W.ArtinGaloisNs1088 y ε) :
    W.ArtinGaloisNs1088 y' ε ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = PureShimura.arithmeticAction γ y := by
  obtain ⟨ε', k⟩ := A.polynomial_rings_eq_lem_3964 (O := ⊤) h
  exact ⟨fun h' => A.sep M _ _ y y' lv (A.prod_ne_zero_lem_6 j) ((k y h).tensor_liouville_le_lem_2 (polynomial_rings_le_lem_1616.trans (polynomial_rings_le_lem_1898 f))) ((k y' h').tensor_liouville_le_lem_2 _),
    fun ⟨γ, m, e⟩ a => e ▸ A.schemes_curves_mem_lem_206 m (l a.2) (h a)⟩
end SchemesCurvesNs726
end ArtinGaloisNs530

theorem IsConvexMeasureExistsPred2 : ArtinGaloisNs26 := fun D C s K W l H N A j => by
  haveI := A.fin.1
  refine ⟨fun O M S ε => A.polynomial_rings_nonempty_lem ε, fun ε => ⟨⟨fun ⟨y, h⟩ b a e => (h b).matrix_linear_eq_of_mvpoly_poly_lem_8 (e ▸ A.convex_measure_eventually_lem_58 h.convex_measure_mem_lem_12 a), fun h => A.artin_galois_prop_lem_2418 ε le_rfl
    (A.polynomial_rings_prop_of_val_lem_6 (val_eq_lem_86 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) val_le_lem_48 le_rfl le_sup_left) fun σ y u => ?_⟩, fun y y' =>
      A.polynomial_rings_iff_lem_396 val_le_lem_48 (A.schemes_curves_le_lem_446 dvd_rfl) ((A.norm_integral_eq_of_measurable_lem _).trans A.schemes_curves_le_lem_56)⟩, fun V M S ε r => ⟨fun h => A.artin_galois_prop_lem_2418 ε r.le r.val_lt_lem_294 fun σ y u => ?_,
    fun y y' => A.polynomial_rings_iff_lem_396 r.val_lt_lem_294.1 r.val_lt_lem_294.2.1 r.full⟩⟩
  · have k : ConvexMeasureConeNs2 K σ := artin_galois_prop_lem_1174 fun a => (σ.symm_apply_eq.1 ((u ⟨_, A.schemes_curves_mem_lem_20 a⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.convex_measure_eventually_lem_58 u.convex_measure_mem_lem_12 a))).symm.trans (h _ a rfl)
    exact ⟨A.matrix_linear_exists_lem_880 k, fun a => A.polynomial_rings_eq_lem_5708 k val_le_lem_48⟩
  · have k : W.mvpolyPolyDef_48 S σ := fun c m => (σ.symm_apply_eq.1 ((u ⟨_, m⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.polynomial_rings_iff_lem_382 u.convex_measure_mem_lem_12 c))).symm.trans (h _ c rfl)
    exact ⟨(r.convex_measure_eq_lem_4656 σ).1 k, (r.convex_measure_eq_lem_4656 σ).2 (.inl k)⟩

end PureShimura.PolynomialRingsNs526
