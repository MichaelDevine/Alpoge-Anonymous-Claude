import Proofs.ArtinGalois.PolynomialRingsNs856PolynomialRings528
import Proofs.ArtinGalois.ZArtinGaloisLe
import Proofs.MatrixLinear.PolynomialRingsNs804SumLe616
import Proofs.AbelianHeights.ZSchemesCurvesExists

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs856
open Matrix MvPolynomial Function Filter Topology
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma abelian_heights_prop_lem_462 {κ : Type} [Finite κ] (e : κ → K) (I : Fin s → κ) (h : AlgebraicIndependent ℚ (e ∘ I)) :
    ∃ δ : Fin s → Derivation ℚ K K, AbelianHeightsNs16 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) := by
  classical
  choose δ hδ using fun a => OptimalSubvarieties.K.schemes_curves_eq_of_separable_lem ℚ K _ _ h ((1 : Matrix (Fin s) (Fin s) K) a)
  exact ⟨δ, (Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
lemma ArtinGaloisNs1088.prod_eq_lem_2 {F : Type} [Field F] [CharZero F] {y : L → F} (h : ArtinGaloisNs1088 y) (a b c : L) (k e m : ℕ) :
    ev y (a.1 ^ k * b.1 ^ e * c.1 ^ m) = y a ^ k * y b ^ e * y c ^ m := by
  have := h.matrix_linear_eq_of_mvpoly_poly_lem_274 (X a ^ k * X b ^ e * X c ^ m)
  rwa [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, aeval_X,
    aeval_X, aeval_X] at this
variable [Fintype L] {ι : Type} [Fintype ι] (j : K →+* ℂ)
lemma abelian_heights_prop_of_mvpoly_poly_lem_10 (p1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (mvpoly_poly_tot_deg_exists_lem_18 : MvpolyPolyIdealStruct98) (ib : MvpolyPolyIdealStruct8) (S : AbelianHeightsNs16 δ L₀ w) (hL : CoreArithmeticNs428 δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (matrixLinearDef_936 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers fun a : L => j a, ∃ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ IsArtinGaloisLtPred22 (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (polynomial_rings_eq_lem_2610 y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ polynomial_rings_eq_lem_2610 y (x₁ a) ≤ B) →
        ‖f y‖ * polynomial_rings_eq_lem_2610 y (u c) ^ k * polynomial_rings_eq_lem_2610 y (derivCoeffNatDegDef δ x₁) ^ e ≤ C * B ^ e' * polynomial_rings_eq_lem_2610 y (derivCoeffNatDegDef δ x) ^ a) :
    ∃ A ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers fun a : L => j a, ∃ b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers fun a : L => j a,
      (∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y b ≠ 0 → ‖eval y A / eval y b‖ ≤ C * (1 + ‖y‖) ^ (e' + a)) ∧
      ∀ (R : Set L) (x x₁ : Fin s → L) c (p q : L), ConvexMeasureSitesNs2 δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) → p.1 = derivCoeffNatDegDef δ (x₁ ·) →
        q.1 = (derivCoeffNatDegDef δ (x ·))⁻¹ → ∃ Q, PureShimuraBounds.Z.PolynomialRingsNs1006 (fun a : L => j a) (A * (X (u c) ^ k * X p ^ e * X q ^ a)) b R Q := by
  classical
  have pr := (p1 L AlgebraicNumbers fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ CoreArithmeticNs428 δ L₀ (n + 1), q ∈ PolynomialRingsNs1660 L := fun q c => mvpoly_poly_eq_lem_1820 (hL c)
  have le : ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, ∀ q ∈ L, polynomial_rings_eq_lem_2610 y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((artin_galois_eq_of_prime_lem_122 j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  have matrixLinearDef_1292 : ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y g ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ (e' + a) := fun y hy g1 => by
    obtain ⟨x, t, IsMvpolyPolyCardExistsPred10⟩ := (H y hy g1).2
    have V := (artin_galois_eq_of_prime_lem_122 j hy).polynomial_rings_eq_lem_1228 (NormedField.toAbsoluteValue ℂ)
    have := IsMvpolyPolyCardExistsPred10 c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.mvpoly_poly_eq_lem, show polynomial_rings_eq_lem_2610 y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.ideal_prime_eq_zero_lem_2 fun a => (t.1 a).1))) a)
      (by positivity))
  obtain ⟨A, b, matrix_linear_eq_lem_4104, hb⟩ := mvpoly_poly_tot_deg_exists_lem_18 L _ g f (e' + a) C pr (matrix_linear_eventually_of_mvpoly_poly_lem_4 artin_galois_eq_lem_7946 matrixLinearDef_936) fun y hy g1 => ⟨matrixLinearDef_1292 y hy g1, (H y hy g1).1⟩
  refine ⟨A, ?_, b, matrix_linear_eq_lem_4104, fun y hy mvpoly_poly_eq_lem_1986 => (hb y hy mvpoly_poly_eq_lem_1986).2 ▸ matrixLinearDef_1292 y hy (hb y hy mvpoly_poly_eq_lem_1986).1, fun R x' x₁ c p q o hp hq =>
    ib L _ _ b R pr matrix_linear_eq_lem_4104 fun B => ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy mvpoly_poly_eq_lem_1986 hB => ?_⟩⟩
  · obtain ⟨y, hy, mvpoly_poly_eq_lem_1986, f1⟩ := nz b matrix_linear_eq_lem_4104
    exact matrix_linear_eventually_of_mvpoly_poly_lem_4 hy fun c => f1 (by rw [(hb y hy mvpoly_poly_eq_lem_1986).2, c, zero_div])
  obtain ⟨x, core_arithmetic_eq_lem_9912, IsMvpolyPolyCardExistsPred10⟩ := (H y hy (hb y hy mvpoly_poly_eq_lem_1986).1).2
  have pt := artin_galois_eq_of_prime_lem_122 j hy
  have V := pt.polynomial_rings_eq_lem_1228 (NormedField.toAbsoluteValue ℂ)
  have hB' : ∀ q ∈ Subtype.val '' R, polynomial_rings_eq_lem_2610 y q ≤ max 1 B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg norm (pt.val q)).trans_le ((hB q hq).trans (le_max_right _ _))
  obtain ⟨f1, f2⟩ := S.prod_mem_lem_56 V r1 (fun a => x a ∉ Subtype.val '' R) fun a => (core_arithmetic_eq_lem_9912.1 a).1
  have linear_recurrence_eq_lem_228 := hB' _ (o.IsMatrixLinearLePred76 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, o.sg _ (core_arithmetic_eq_lem_9912.1 a).1 c]⟩)
  rw [div_eq_mul_inv, show polynomial_rings_eq_lem_2610 y _ = _ from V.mul _ (r1 _ (S.ideal_prime_eq_zero_lem_2 f1)) _ (r1 _ (S.inv' _ _ (S.ideal_prime_eq_zero_lem_2 fun a => (o.m a).1)))] at linear_recurrence_eq_lem_228
  have linear_recurrence_eq_lem_836 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
    (fun a _ => by split_ifs <;> positivity) fun a _ => by
      split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (core_arithmetic_eq_lem_9912.1 a).2]))) (V.nn _)).trans linear_recurrence_eq_lem_228
  rw [map_mul, mul_div_right_comm, ← (hb y hy mvpoly_poly_eq_lem_1986).2]
  simp only [map_mul, map_pow, eval_X, norm_mul, norm_pow, ← mul_assoc]
  rw [← pt.val p, ← pt.val q, ← pt.val (u c), hp, hq]
  refine (mul_le_mul_of_nonneg_right (IsMvpolyPolyCardExistsPred10 c _ _ (le_max_left 1 B) fun a => ⟨(o.m a).2.1, hB' _ (o.m a).2.2⟩)
    (pow_nonneg (norm_nonneg _) a)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (norm_nonneg _)) linear_recurrence_eq_lem_836 a) (by positivity)
end PureShimura.Z.PolynomialRingsNs856

namespace PureShimuraBounds.Z.AbelianHeightsNs190
open PureShimura PureShimura.Z PureShimura.H MvPolynomial
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
variable {κ σ : Type} {η : κ → ℂ} {R : ℕ}
theorem mvpoly_poly_eq_lem_4 [Finite κ] (pr : (IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η).IsPrime) {a b a' b' : MvPolynomial κ ℂ} {S Q} (n : b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η)
    (e : a * b' - a' * b ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η) (h : PolynomialRingsNs1006 η a b S Q) : PolynomialRingsNs1006 η a' b' S Q := by
  refine ⟨h.1, fun y hy mvpoly_poly_eq_lem_1986 => ?_⟩
  obtain ⟨W, N, k⟩ : ∃ (W : MvPolynomial κ ℂ) (N : ℕ), ∀ x : κ → ℂ, eval x b' ≠ 0 →
      eval x W = eval x b' ^ N * Q.eval₂ (eval fun j : S => x j) (eval x a' / eval x b') := by
    refine ⟨((Q.map (rename Subtype.val).toRingHom).scaleRoots b').eval a', (Q.map (rename Subtype.val).toRingHom).natDegree, fun x u => ?_⟩
    have := Polynomial.scaleRoots_eval₂_mul (p := Q.map (rename (Subtype.val : S → κ)).toRingHom) (eval x) (eval x a' / eval x b') b'
    rw [mul_div_cancel₀ _ u, Polynomial.eval₂_hom, Polynomial.eval₂_map] at this
    exact this.trans (congrArg (_ * Q.eval₂ · _) (RingHom.ext fun P => eval_rename _ _ P))
  have m : b * (b' * W) ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η := by
    rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.2 fun x hx => show eval x _ = 0 from by_contra fun c => ?_
    rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero, not_or, not_or] at c
    have v : eval x (a * b' - a' * b) = 0 := hx _ e
    rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff c.1 c.2.1] at v
    exact c.2.2 (by rw [k x c.2.1, ← v, h.2 x hx c.1, mul_zero])
  have v : eval y (b' * W) = 0 := hy _ ((pr.mem_or_mem m).resolve_left n)
  rw [map_mul, k y mvpoly_poly_eq_lem_1986] at v
  exact (mul_eq_zero.1 ((mul_eq_zero.1 v).resolve_left mvpoly_poly_eq_lem_1986)).resolve_left (pow_ne_zero _ mvpoly_poly_eq_lem_1986)
theorem mvpoly_poly_coeff_mem_lem (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (map (algebraMap ℤ ℂ) P) = aeval x P := eval_map _ _ _
theorem supp_coeff_iff_of_mvpoly_poly_lem_6 {P : MvPolynomial σ ℤ} (h : PolynomialRingsNs8 R P) : PolynomialRingsNs8 R (map (algebraMap ℤ ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) h.1, fun m => by rw [coeff_map]; exact K.P.coeff_ne_zero_lem_18 _ (h.2 m)⟩
theorem abs_mem_lem_412 {k : AlgClosureLoc10} (x : σ → k) (P : MvPolynomial σ ℤ) : ((aeval x P : k) : ℂ) = aeval (fun i => (x i : ℂ)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
attribute [local irreducible] A
variable (b : ContainsSpecialLinear R)
include b
theorem abelian_heights_le_lem_14 {m i e s t E : ℕ} (l : m + i + e ≤ R) (l' : s ≤ R) (hE : E = 3 ^ i * e) (ht : t = 2 * E * s + s + 1) :
    t * i + 1 + (2 * s * E + (m * t + E)) + (t + E + (m * t + E)) ≤ A 1 R := by
  subst ht hE
  have : K.CoreArithmeticNs1070 (K.witt_subspace_le_lem_560 b) m 0 := ⟨show m ≤ R by omega⟩
  have : K.CoreArithmeticNs1070 (K.witt_subspace_le_lem_560 b) i 0 := ⟨show i ≤ R by omega⟩
  have : K.CoreArithmeticNs1070 (K.witt_subspace_le_lem_560 b) e 0 := ⟨show e ≤ R by omega⟩
  have : K.CoreArithmeticNs1070 (K.witt_subspace_le_lem_560 b) s 0 := ⟨l'⟩
  exact K.polynomial_rings_le_of_abs_lem_2 b _
theorem card_prod_ne_zero_lem : R + R + R + R ≤ A 1 R := K.polynomial_rings_le_of_abs_lem_2 b _
variable [Fintype σ]
theorem mvpolyPolySuppDef_10 (n : Fintype.card σ ≤ R) {p : Set σ × σ × σ × σ → Prop} [Fintype {u // p u}] : Fintype.card {u // p u} ≤ A 1 R := by
  classical
  have : K.CoreArithmeticNs1070 (K.witt_subspace_le_lem_560 b) (Fintype.card σ) 0 := ⟨n⟩
  refine (Fintype.card_subtype_le p).trans ?_
  simp only [Fintype.card_prod, Fintype.card_set]
  exact K.polynomial_rings_le_of_abs_lem_2 b _
variable (s1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244)
include s1
theorem abelian_heights_eq_of_mvpoly_poly_lem_66 {P : MvPolynomial σ ℤ} {D B : ℕ} (h : MatrixLinearNs1270 P D B) (d : D ≤ R) (l : B ≤ R) : PolynomialRingsNs8 R (map (algebraMap ℤ ℂ) P) :=
  supp_coeff_iff_of_mvpoly_poly_lem_6 ⟨(s1 σ P D B h).1.trans d, fun m => PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (K := ℤ) (c := P.coeff m)
    (by exact_mod_cast ((s1 σ P D B h).2 m).trans (Nat.cast_le.2 l)) (K.P.IsCoreArithmeticEqPred2 b)⟩
theorem mvpoly_poly_le_of_deg_lem (x y z : σ) {i j k : ℕ} (l : i + j + k ≤ R) : PolynomialRingsNs8 R (X x ^ i * X y ^ j * X z ^ k : MvPolynomial σ ℂ) := by
  have := abelian_heights_eq_of_mvpoly_poly_lem_66 b s1 (P := X x ^ i * X y ^ j * X z ^ k) (B := 1) (fun t ρ p u => by
    have : 0 ≤ ρ := zero_le_one.trans p
    simp only [map_mul, map_pow, aeval_X, norm_mul, norm_pow, pow_add, Nat.cast_one, one_mul]
    gcongr <;> exact u _) l (K.P.IsCoreArithmeticEqPred2 b)
  simpa only [map_mul, map_pow, map_X] using this
theorem deriv_prod_le_lem (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1854) {Q : MvPolynomial κ ℤ} (h : MatrixLinearNs1270 Q R (2 ^ R)) (f : κ → σ) (c : κ) :
    PolynomialRingsNs8 (A 1 R) (map (algebraMap ℤ ℂ) (rename f (pderiv c Q))) :=
  abelian_heights_eq_of_mvpoly_poly_lem_66 (polynomial_rings_le_lem_736 b (matrix_linear_le_lem_576 1 R)) s1 (B := 2 ^ R * 2 ^ R) (fun t ρ p u => by
    rw [aeval_rename]; push_cast; exact (witt_subspace_eq_lem_2272 _ _ _ _ c).1 h _ ρ p fun i => u _) (matrix_linear_le_lem_576 1 R) (K.polynomial_rings_le_of_abs_lem_2 b _)
end PureShimuraBounds.Z.AbelianHeightsNs190

namespace PureShimuraBounds.Z.AbelianHeightsNs190
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 Indep)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)
open Height (logHeight logHeight₁)
open PolynomialRingsNs856 (AbelianHeightsNs16 CoreArithmeticNs428 derivCoeffNatDegDef matrix_exists_lem_38)
attribute [local irreducible] A
theorem top (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (convexMeasureDef_662 : IsSchemesCurvesExistsPred116) {k : AlgClosureLoc10} [NumberField k] {ι : Type} [Fintype ι] {s n R t E a m : ℕ}
    {δ : Fin s → Derivation ℚ ℂ ℂ} {L L₀ : Set ℂ} [Fintype L] {I : Fin s → L} (S : AbelianHeightsNs16 δ L₀ (Subtype.val ∘ I)) (hL : CoreArithmeticNs428 δ L₀ (n + 1) ⊆ L)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) {Y : L → k} (hx : (fun q => (Y q : ℂ)) ∈ IsArtinGaloisLtPred22 fun a : L => RingHom.id ℂ a)
    (hI : ∀ a, I a ∈ Set.range u) {Q : L → MvPolynomial (Option (Fin s)) ℤ} (hQ : ∀ q, MatrixLinearNs1270 (Q q) R (2 ^ R) ∧
      aeval (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q) = 0 ∧ aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv none (Q q)) ≠ 0)
    {z : k} (z0 : z ≠ 0) (ht : t = 2 * E * s + s + 1) (b : ContainsSpecialLinear R) (l : s + Fintype.card L + a + m ≤ R) (ind : Indep (Y ∘ I) (A 4 R))
    (H : ∀ (v : AbsoluteValue k ℝ) (τ : ℝ), 0 ≤ τ → (∀ p q, v (p + q) ≤ Real.exp τ * max (v p) (v q)) → ∀ (x x₁ : Fin s → L) c (p q : L),
      PolynomialRingsNs856.ConvexMeasureSitesNs2 δ L₀ n (Subtype.val '' {q | v (Y q) ≤ 1}) (x ·) (x₁ ·) → p.1 = derivCoeffNatDegDef δ (x₁ ·) → q.1 = (derivCoeffNatDegDef δ (x ·))⁻¹ →
        v (z * (Y (u c) ^ t * Y p ^ E * Y q ^ a)) ≤ Real.exp (m * τ)) :
    absDef_560 (fun c => (Y (u c) : ℂ)) ≤ A 4 R * (discrFinrankLogDef_6 k + finrank ℚ k) := by
  classical
  have pt : PolynomialRingsNs856.ArtinGaloisNs1088 Y := fun P hP => k.val.injective ((OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_supp_le_lem_98 k.val Y P).symm.trans (PolynomialRingsNs856.artin_galois_eq_of_prime_lem_122 (RingHom.id ℂ) hx P hP))
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ P : MvPolynomial L ℤ, aeval Subtype.val P = 0 → aeval Y P = 0 := fun P e => Subtype.ext ((abs_mem_lem_412 Y P).trans (mvpoly_poly_eq_zero_lem_34 hx P e))
  let D : Option (Fin s) → L → k := fun c q => aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv c (Q q))
  have de : ∀ c (q : L), q.1 ∈ CoreArithmeticNs428 δ L₀ n → PolynomialRingsNs856.ev Y (δ c q) = -D (some c) q / D none q := fun c q h => by
    have := core_arithmetic_eq_of_matrix_lem_184 (X ⟨_, hL (S.artin_galois_mem_lem_792 h c)⟩ * rename (fun o : Option _ => o.elim q I) (pderiv none (Q q)) +
      rename (fun o : Option _ => o.elim q I) (pderiv (some c) (Q q))) (by
        have := PolynomialRingsNs804.log_card_sum_le_lem (d := δ c) (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q)
        have e : ∀ b, δ c ((Subtype.val ∘ I) b) = if c = b then 1 else 0 := fun b => (congrFun₂ S.dual c b).trans one_apply
        rw [(hQ q).2.1, map_zero, Fintype.sum_option] at this
        simp only [Option.elim_some, Option.elim_none, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        rw [map_add, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1084, polynomial_rings_eq_of_mvpoly_poly_lem_1084, aeval_X, mul_comm]; exact this.symm)
    rw [map_add, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1084, polynomial_rings_eq_of_mvpoly_poly_lem_1084, aeval_X] at this
    exact (pt.val ⟨_, hL (S.artin_galois_mem_lem_792 h c)⟩).trans (eq_div_of_mul_eq (hQ q).2.2 (eq_neg_of_add_eq_zero_left this))
  let x : ∀ b, matrix_exists_lem_38 ι (s := s) b → k := Option.rec (fun c => Y (u c)) fun b => ![b.elim z fun a => Y (I a), b.elim z fun _ => 1]
  have core_arithmetic_le_lem_1694 : Y (u c₀) = 1 := by rw [← pt.val, u0]; simpa using pt.matrix_linear_eq_of_mvpoly_poly_lem_274 1
  have polynomial_rings_exists_lem_116 : ∀ b, x b ≠ 0 := by
    rintro (_ | _ | a) c
    exacts [one_ne_zero (core_arithmetic_le_lem_1694.symm.trans (congrFun c c₀)), z0 (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := convexMeasureDef_662 k s R a m L _ (matrix_exists_lem_38 ι) (Y ∘ I) Y (fun c q => -D (some c) q / D none q) Q x
    (fun b => b.elim t fun b => b.elim 1 fun _ => -(2 * E)) b l
    (fun q => ⟨(hQ q).1, (polynomial_rings_eq_of_mvpoly_poly_lem_1084 Y q _).symm.trans (core_arithmetic_eq_of_matrix_lem_184 _ ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 _ q _).trans (hQ q).2.1)), (hQ q).2.2, fun c =>
      (congrArg (· + _) (div_mul_cancel₀ _ (hQ q).2.2)).trans (neg_add_cancel _)⟩) ind polynomial_rings_exists_lem_116 fun v τ t0 core_arithmetic_eq_lem_15176 => by
      obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := PolynomialRingsNs856.artin_galois_ne_zero_of_exp_abs_lem S hL pt u u0 v z0 (E := m * τ) (t := t) (e := E) (a := a) (r := 1) fun y y₁ c o => by
        have := H v τ t0 core_arithmetic_eq_lem_15176 y y₁ c ⟨_, hL (S.ideal_prime_eq_zero_lem_2 fun a => PolynomialRingsNs856.mono (Nat.zero_le _) (o.m a).2.1)⟩
          ⟨_, hL (S.inv' _ _ (S.ideal_prime_eq_zero_lem_2 fun a => (o.m a).1))⟩ o rfl rfl
        rw [← pt.prod_eq_lem_2] at this
        rwa [pow_one]
      have e : PolynomialRingsNs856.ev Y (derivCoeffNatDegDef δ (y ·)) = (of fun a b => -D (some a) (y b) / D none (y b)).det :=
        (pt.det fun a b => PolynomialRingsNs856.mvpoly_poly_eq_lem_1820 (hL (S.artin_galois_mem_lem_792 (core_arithmetic_le_lem_1694 b).1 a))).trans (congrArg det (Matrix.ext fun a b => de a _ (core_arithmetic_le_lem_1694 b).1))
      have matrix_linear_mem_lem_1776 : ∀ b, Real.posLog (v (Y (y b))) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (core_arithmetic_le_lem_1694 b).2)
      have s1 : ∀ b, ⨆ c, v (x (some b) c) = _ := fun b => PolynomialRingsNs856.witt_subspace_eq_of_fin_place_val_lem_2 v _ _
      refine ⟨y, e ▸ y2, ?_⟩
      simp only [e, Function.comp_apply, pt.val, Nat.cast_one, one_mul, mul_one] at h_val_hyp_172
      simp only [Fintype.sum_option, s1, matrix_linear_mem_lem_1776, Option.elim_some, Option.elim_none, max_self, map_one, mul_zero, Finset.sum_const_zero, sub_zero]
      push_cast
      rw [one_mul]
      exact h_val_hyp_172
  have a1 := Height.logHeight_nonneg (x (some none))
  have a2 : ∀ a, logHeight (x (some (some a))) ≤ logHeight (x none) := fun a => by
    obtain ⟨c, hc⟩ := hI a
    exact (congrArg (logHeight (ι := Fin 2)) (funext (Fin.forall_fin_two.2 ⟨congrArg Y hc.symm, core_arithmetic_le_lem_1694.symm⟩))).trans_le
      (Height.logHeight_comp_le ![c, c₀] fun c => Y (u c))
  have a3 : ∑ a, logHeight (x (some (some a))) ≤ s * logHeight (x none) :=
    (Finset.sum_le_card_nsmul _ _ _ fun a _ => a2 a).trans_eq (by simp)
  have polynomial_rings_le_lem_1128 : ∑ c, logHeight₁ ((Y ∘ I) c) = ∑ a, logHeight (x (some (some a))) :=
    Finset.sum_congr rfl fun a _ => Height.logHeight₁_eq_logHeight _
  rw [polynomial_rings_le_lem_1128, ht] at key
  simp only [Fintype.sum_option, Option.elim_some, Option.elim_none, ← Finset.mul_sum] at key
  push_cast at key
  refine (OptimalSubvarieties.MatrixLinearNs1842.log_height_finrank_ne_zero_lem_2 h0 (polynomial_rings_exists_lem_116 none)).trans_le ((div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2 ?_)
  linarith [mul_le_mul_of_nonneg_left a3 E.cast_nonneg]
end PureShimuraBounds.Z.AbelianHeightsNs190
