import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.AbelianHeights.CoreArithmeticNs2522MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticUnitPart3

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField MvPolynomial CoreArithmeticNs1168.K PolynomialRingsNs410

variable {K : AlgClosureLoc10} {B : SchemesCurvesNs602 K} {ι F : Type} [Field F] {c : WittSubspaceNs1084 B.X ι} {R : Subring F}

theorem WittSubspaceNs1084.SchemesCurvesNs414.artin_galois_iff_lem_26 {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.SchemesCurvesNs414 P x) : c.SchemesCurvesNs414 P y ↔ ∃ a : Fˣ, y = a • x :=
  SchemesCurvesNs6.ArtinGaloisNs1958.smul ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem WittSubspaceNs1084.SchemesCurvesNs414.core_arithmetic_prop_lem_28 {e : AlgebraicNumbers →+* ℂ} {P : ArtinGaloisNs1088 B (e.comp (algebraMap K AlgebraicNumbers))} {x : ι → ℂ} {y : ι → AlgebraicNumbers}
    (h : c.SchemesCurvesNs414 P.artinGaloisDef_16 x) (hy : ∀ i, e (y i) = x i) : ∃ Q : CoreArithmeticNs1034 B, c.SchemesCurvesNs414 Q.artinGaloisDef_16 y := by
  obtain rfl := funext hy
  exact (SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (algebraMap K AlgebraicNumbers) e (P := P.hom) h).imp
    fun _ => And.left

theorem norm_iff_lem_94 [NumberField K] {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (z : K) : z ∈ localRing w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = ArtinGaloisNs790.ArtinGaloisNs2322.prime_eventually_lem (E.e.comp (algebraMap K AlgebraicNumbers)) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ localRing ·) this).to_iff.trans (ArtinGaloisNs790.ArtinGaloisNs2322.val_norm_iff_lem_12 _)

private theorem norm_lt_of_mvpoly_poly_lem {p : ℕ} [Fact p.Prime] {ε : AlgebraicNumbers →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K AlgebraicNumbers z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι → AlgebraicNumbers}
    (int : ∀ i, y i ∈ valPrimeDef ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K AlgebraicNumbers).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K AlgebraicNumbers π)‖ < 1 := not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z => hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (ideal_prime_norm_iff_lem.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (ideal_prime_norm_iff_lem.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ => pow_mem (int i) _)

theorem polynomial_rings_iff_lem_390 {x : ι → F} {a : Fˣ} : CoreArithmeticNs18 R (a • x) 1 ↔ CoreArithmeticNs18 R x (a⁻¹ : Fˣ) := by
  simp [CoreArithmeticNs18, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {ψ : ι → V (Fin g) → ℂ} {S : Type} [CommRing S]

private theorem matrix_linear_iff_lem_10 {q : ℕ} {F : V (Fin g) → ℂ} (h : MatrixLinearNs1424 X.Ω X.lattice q F) :
    AbelianHeightsNs520 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : PolynomialRingsStruct384 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ MatrixLinearNs2444 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = linear_recurrence_eq_of_computable_lem (2 • k • m) := by
    ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_532 {q : ℕ} (h : ∀ l, MatrixLinearNs1424 X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : MatrixLinearNs1424 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(AbelianHeightsNs520.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => matrix_linear_iff_lem_10 (h l)) fun d hd => ?_).artin_galois_prop_lem_1672,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (linear_recurrence_eq_of_computable_lem l) a) • (ψ · (a + linear_recurrence_eq_of_computable_lem l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, mvpoly_poly_eq_lem_864 hQ, mvpoly_poly_eq_lem_4, ← zpow_natCast, ← matrix_exists_lem_124]
    push_cast
    rw [mul_assoc]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_382 {q n : ℕ} (h : ∀ i, MatrixLinearNs1424 X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) : MatrixLinearNs1424 X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, MatrixLinearNs1424 X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := polynomial_rings_eq_of_mvpoly_poly_lem_532 h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (submoduleMatrixDef_4 X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_344 {σ : Γ} (h : ∀ i, CoreArithmeticNs1308 σ.1 (X.action σ) (ψ i) (ψ i)) {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    CoreArithmeticNs1308 σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.core_arithmetic_prop_lem_2156 hp (h i)

end

theorem polynomial_rings_ne_of_prime_lem {r : ℕ} (hr : r.Prime) (scheme : IsIrredEqPred2) (regular : IsPolynomialRingsEqPred872)
    (iso : IsMatrixEqPred10) (h_step_hyp_16324 : IsMatrixExistsPred108 r) (retract : IsMatrixPrimeExistsPred r) (basis : IsIrredExistsPred2)
    (bounded : IsPrimeExistsPred210 r) (model : IsSubmodulePrimeExistsPred2) : IsPolynomialRingsEqPred1554 (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, polynomial_rings_eq_zero_of_inj_lem_4, model⟩ := model K A e
  replace polynomial_rings_eq_zero_of_inj_lem_4 := polynomial_rings_eq_zero_of_inj_lem_4 w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, complex_analytic_eq_lem_252, bal⟩ := retract K e _ k X E.p E.e nd polynomial_rings_eq_zero_of_inj_lem_4 cont
  obtain ⟨inf_place_fld_8, -, -, low⟩ := bounded K e _ k X E.p E.e nd polynomial_rings_eq_zero_of_inj_lem_4 cont
  obtain ⟨π, hπ⟩ : ∃ π : (localRing w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (localRing w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) complex_analytic_eq_lem_252.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ polynomial_rings_eq_zero_of_inj_lem_4 cont
    ⟨inf_place_fld_8, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : MatrixLinearNs1568 (Fin (dim A)) r := (low 0).2.2.choose
      simpa using (low (a - polynomialRingsDef_1072 b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, combinatorics_graph_eq_lem_462, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.matrix_linear_eq_zero_of_matrix_sum_lem F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := h_step_hyp_16324 _ _ k _ X W N Q' Q q n κ _ R m ψ complex_analytic_eq_lem_252 bal (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy convexMeasureDef_464 gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx convexMeasureDef_464 => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (combinatorics_graph_eq_lem_462 P) (combinatorics_graph_eq_lem_462 P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).artin_galois_iff_lem_26.1 hx) ((co a').artin_galois_iff_lem_26.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (polynomial_rings_iff_lem_390.1 convexMeasureDef_464)).1 a' _ (polynomial_rings_iff_lem_390.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).artin_galois_iff_lem_26.2 ⟨_, rfl⟩, polynomial_rings_iff_lem_390.2 h⟩
  obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 P
  obtain ⟨μ, rfl⟩ := (co a).artin_galois_iff_lem_26.1 hx
  let f := (e.comp (algebraMap K AlgebraicNumbers)).comp (localRing w).toSubring.subtype
  have form := polynomial_rings_eq_of_mvpoly_poly_lem_382 b.form f hΦ
  have low : X.IntegralAt r ((valPrimeDef E.e).toSubring.map e) ((f π)⁻¹ • fun a => eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (linear_recurrence_eq_of_computable_lem t)).core_arithmetic_prop_lem_28 hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)) s, σ.1 (f s) = f s := fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (linear_recurrence_eq_of_computable_lem t)) Φ = e (eval₂ ((algebraMap K AlgebraicNumbers).comp (localRing w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (linear_recurrence_eq_of_computable_lem t)) from funext hy, ← RingHom.comp_assoc]
    have lt := norm_lt_of_mvpoly_poly_lem (O := (localRing w).toSubring) (norm_iff_lem_94 E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => polynomial_rings_eq_of_mvpoly_poly_lem_344 (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (polynomial_rings_iff_lem_390.1 convexMeasureDef_464)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, witt_subspace_eq_of_mvpoly_poly_lem_324 _ hΦ]

end CoreArithmeticNs2522
