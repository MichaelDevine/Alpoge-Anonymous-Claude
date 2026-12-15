import Proofs.MatrixLinear.MatrixLinearNs1644IdealCoeffMem
import Proofs.ArtinGalois.TSumMemCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644
open PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ} {x x' : T.X}

theorem artin_galois_mem_lem_678 (a : f ∈ T.polynomial_rings_exists_lem A) : f ∈ m.B ⊤ A := m.val_exists_lem_148.2 ⟨a, m.artin_galois_mem_lem_254 f⟩
theorem ArtinGaloisNs1088.smul (h : m.ArtinGaloisNs1088 V x) (a : g ∈ m.Γ) : m.ArtinGaloisNs1088 V (g • x) := by
  have : ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.matrix_linear_eq_lem_3452 g f x, k g a]
  simpa only [ArtinGaloisNs1088, this _ (m.core_arithmetic_mem_lem_118 _), this _ (m.artin_galois_mem_lem_1256 (m.matrix_linear_mem_lem_1684 V (K := ⊤) _))] using h
theorem val_lt_lem_84 (h : ∀ i, T.ev x (m.z i) ∈ V) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) V (m.artin_galois_mem_lem_456 h) (m.val_exists_lem_148.1 a).2
theorem mvpoly_poly_nat_deg_le_lem_56 (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.coreArithmeticDef_62 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨y, -, e⟩ := polynomial_rings_prop_lem_22 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun b => m.artin_galois_mem_lem_456 h _ b.2
  exact (e a).1 ((show m.coreArithmeticDef_62 V ⊤ ≤ y from Ideal.span_le.2 fun b ⟨c, l, q⟩ =>
    (e b).2 ((congrArg _ ((congrArg (T.ev x) q).trans ((T.ev x).commutes c))).trans_lt l)) k)
theorem artin_galois_eq_lem_9266 (h : m.WittSubspaceNs42 AlgebraicNumbers x) (f : T.R) : IsAlgebraic ℚ (T.ev x f) :=
  ((m.artin_galois_mem_lem_254 f).map_of_comp_eq (T := AlgebraicNumbers) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbers fun a => m.core_arithmetic_le_lem_2526
    (S := AlgebraicNumbers.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => show T.ev x _ ∈ AlgebraicNumbers by rw [AlgHom.commutes]; exact c.2) h a.2)
    (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ
theorem ConvexMeasureSitesNs.ncard_supp_eq_zero_of_lin_indep_lem (l : m.ConvexMeasureSitesNs A) (a : g ∈ m.Γ) (n : g ∉ A) {c : m.κ →₀ ℕ} (k : c ∈ m.χ) (Q : Ideal T.R) [i : Q.IsPrime]
    (e : ∀ b ∈ T.polynomial_rings_exists_lem A, T.ρ g b - b ∈ Q) : m.prod_eq_lem_2 c ∈ Q := by
  have := m.sum_mem_of_ideal_lem_10 l.op ((fun b => T.ρ g b - b) '' T.polynomial_rings_exists_lem A) (Set.image_subset_iff.2 fun b r => (SchemesCurvesNs450 A).sub_mem
    (m.val_exists_lem_148.1 (l.artin_galois_exists_of_submodule_lem ⊤ a (artin_galois_mem_lem_678 r))).1 r) (SchemesCurvesNs450 A).one_mem (fun x q => absurd (A.inv_mem_iff.1 (m.core_arithmetic_eq_lem_24706 l.op l.le (inv_mem a)
      fun b r => (artin_galois_eq_lem_146 g x b).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (q _ ⟨b, r, rfl⟩))))) n) k
  rw [mul_one] at this
  exact i.radical_le_iff.2 (Ideal.span_le.2 (Set.image_subset_iff.2 e)) this
@[reducible] def mvpoly_poly_exists_of_ideal_prime_lem (V : ValuationSubring ℂ) (le : A ≤ m.Γ) : Algebra (m.A V ⊤) (m.B V A) := (Subring.inclusion (m.artin_galois_le_lem_568 le)).toAlgebra
theorem convex_measure_eq_lem_2054 {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : Subring.inclusion l a = ⟨a.1, l a.2⟩ := rfl
theorem artin_galois_eq_lem_5530 (le : A ≤ m.Γ) (a : m.A V ⊤) : letI := mvpoly_poly_exists_of_ideal_prime_lem V le; algebraMap (m.A V ⊤) (m.B V A) a = ⟨a.1, m.artin_galois_le_lem_568 le a.2⟩ := convex_measure_eq_lem_2054 _ a
theorem artin_galois_iff_of_ideal_lem_6 (le : A ≤ m.Γ) {q : Ideal (m.B V A)} {a : m.A V ⊤} : letI := mvpoly_poly_exists_of_ideal_prime_lem V le
    a ∈ q.under (m.A V ⊤) ↔ ⟨a.1, m.artin_galois_le_lem_568 le a.2⟩ ∈ q := Ideal.mem_comap
theorem ConvexMeasureSitesNs.galois_mem_lem_4 (l : m.ConvexMeasureSitesNs A) (i : ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) : letI := mvpoly_poly_exists_of_ideal_prime_lem V l.le
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (_ : Algebra.IsInvariant (m.A V ⊤) (m.B V A) G)
      (_ : SMulCommClass G (m.A V ⊤) (m.B V A)) (_ : FaithfulSMul (m.A V ⊤) (m.B V A)) (q : m.Γ →* G), Function.Surjective q ∧
      (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧ ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.artin_galois_exists_of_submodule_lem V g.2 b.2⟩ := by
  letI := mvpoly_poly_exists_of_ideal_prime_lem V l.le
  obtain ⟨G, _, _, _, q, mvpoly_poly_ideal_mem_lem_34, k, cd, matrix_linear_le_lem_2338⟩ := l.SchemesCurvesNs32 V
  refine ⟨G, inferInstance, inferInstance, inferInstance, ⟨fun b k => ⟨⟨_, i _ (fun g a => congrArg Subtype.val ((matrix_linear_le_lem_2338 ⟨g, a⟩ b).symm.trans (k _))) (m.val_exists_lem_148.1 b.2).2⟩, rfl⟩⟩,
    ⟨mvpoly_poly_ideal_mem_lem_34.forall.2 fun g a b => ?_⟩, (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _), q, mvpoly_poly_ideal_mem_lem_34, k, cd, matrix_linear_le_lem_2338⟩
  have e : q g • algebraMap (m.A V ⊤) (m.B V A) a = algebraMap (m.A V ⊤) (m.B V A) a := by
    rw [artin_galois_eq_lem_5530]; exact (matrix_linear_le_lem_2338 g _).trans (Subtype.ext (m.artin_galois_mem_lem_1256 a.2 g g.2))
  rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul', e]
theorem ConvexMeasureSitesNs.matrixLinearDef_4 (l : m.ConvexMeasureSitesNs A) (i : ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) (a : m.A V ⊤)
    (k : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.artin_galois_exists_of_submodule_lem V r b.2⟩ - b ∈ q) → ⟨_, m.artin_galois_le_lem_568 l.le a.2⟩ ∈ q) :
    (Localization.awayMap (Subring.inclusion (m.artin_galois_le_lem_568 l.le)) a).Etale ∧ (Localization.awayMap (Subring.inclusion (m.artin_galois_le_lem_568 l.le)) a).Finite := by
  letI := mvpoly_poly_exists_of_ideal_prime_lem V l.le
  obtain ⟨G, _, _, _, _, _, _, q, mvpoly_poly_ideal_mem_lem_34, o, -, matrix_linear_le_lem_2338⟩ := l.galois_mem_lem_4 i
  exact artin_galois_finite_of_ideal_prime_lem (G := G) a (mvpoly_poly_ideal_mem_lem_34.forall.2 fun g n r j e => k g g.2 (mt (o g).2 n) r j fun b => matrix_linear_le_lem_2338 g b ▸ e b)
theorem val_iff_of_ideal_prime_lem_4 (q : Ideal (m.B V A)) [q.IsPrime] : ∃ w : ValuationSubring T.Ω, ∀ b : m.B V A, T.ι b.1 ∈ w ∧
    (w.valuation (T.ι b.1) < 1 ↔ b ∈ q) := norm_iff_lem (f := T.ι.comp (m.B V A).subtype) (inj_eq_lem_352.comp Subtype.val_injective) q
theorem ConvexMeasureSitesNs.artin_galois_eq_lem_10162 (l : m.ConvexMeasureSitesNs A) : m.SchemesCurvesNs856 ⊤ A := ⟨m.artin_galois_le_lem_568 l.le, fun c k a e => l.matrixLinearDef_4 (fun _ r _ => m.submodule_ne_zero_lem_26 r) a fun g r n q _ i => by
  obtain ⟨w, u⟩ := val_iff_of_ideal_prime_lem_4 q
  obtain ⟨Q, _, j⟩ := polynomial_rings_prop_lem_22 T.ι w fun f => m.matrix_linear_mem_lem_264 T.ι w (fun a b => (u ⟨a, m.artin_galois_le_lem_568 l.le b⟩).1) (m.artin_galois_mem_lem_254 f)
  exact (u _).2.1 ((j _).1 (e ▸ l.ncard_supp_eq_zero_of_lin_indep_lem r n k Q fun b t => (j _).2 ((u _).2.2 (i ⟨b, artin_galois_mem_lem_678 t⟩))))⟩

namespace CoreArithmeticNs3170
variable (h : m.CoreArithmeticNs3170 V K π s p) (hp : p.Prime)
include h
theorem ideal_val_ne_lem : (p : m.A V ⊤) ∈ m.coreArithmeticDef_62 V ⊤ := ideal_coeff_mem_of_val_lem (c := p) (by simpa using h.polynomial_rings_eq_zero_of_inj_lem_4.1) _ (by simp)
theorem val_lt_of_ideal_lem_2 (c : AlgebraicNumbers) (r) (q : Ideal (m.A V ⊤)) (n : q ≠ ⊤) (a : ⟨algebraMap AlgebraicNumbers T.R c, m.matrix_linear_mem_lem_932 r⟩ ∈ q) : V.valuation (c : ℂ) < 1 :=
  by_contra fun z => n (q.eq_top_of_isUnit_mem a (.of_mul_eq_one ⟨_, m.matrix_linear_mem_lem_932 (c := c⁻¹) (by simpa using inv_mem' V z)⟩
    (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ fun e => z (by simp [e]), map_one]; rfl)))))
theorem artin_galois_exists_lem_712 (l : m.ConvexMeasureSitesNs A) (c : m.MatrixLinearNs774 V m.Γ x x') : ∃ g ∈ m.Γ, m.MatrixLinearNs774 V A (g • x) x' := by
  let e (x : T.X) (a : m.ArtinGaloisNs1088 V x) := (IsLocalRing.residue V).comp (((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V
    fun b => val_lt_lem_84 a.1 b.2)
  have k : ∀ a b : V, IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)
  obtain ⟨g, a, r⟩ := l.conj V (.id _) (e x c.1) (e x' c.2.1) (by rintro _ rfl; simp) fun b r =>
    ⟨b, rfl, ((k _ _).2 (c.2.2 b.1 (m.val_exists_lem_148.2 ⟨r, (m.val_exists_lem_148.1 b.2).2⟩))).symm⟩
  exact ⟨_, inv_mem a, c.1.smul (inv_mem a), c.2.1, fun b t => artin_galois_eq_lem_146 g x b ▸ (k _ _).1 (r ⟨b, t⟩).symm⟩
include hp
theorem ideal_prime_le_lem_8 (a : f ∈ T.polynomial_rings_exists_lem A) : ∃ n : ℕ, (p : T.R) ^ n * f ∈ m.B V A :=
  (h.den hp f).imp fun _ i => m.val_exists_lem_148.2 ⟨(SchemesCurvesNs450 A).mul_mem (pow_mem (natCast_mem _ p) _) a, i⟩
theorem matrix_linear_le_of_card_lem_2 (q : Ideal (m.A V ⊤)) [i : q.IsPrime] (a : (p : m.A V ⊤) ∈ q) : m.coreArithmeticDef_62 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, e⟩ => by
  have p0 : (p : AlgebraicNumbers) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n, r⟩ := artin_galois_le_lem_16 hp V h.polynomial_rings_eq_zero_of_inj_lem_4.1 (isAlgebraic_nat p) (mem_algebraicClosure_iff.1 c.2) (Nat.cast_ne_zero.2 hp.ne_zero) l
  refine i.mem_of_pow_mem n (q.mem_of_dvd ⟨⟨_, m.matrix_linear_mem_lem_932 (c := c ^ n / p) ((V.valuation_le_one_iff _).1 (by
    simpa using div_le_one_of_le₀ r.le zero_le))⟩, Subtype.ext ?_⟩ a)
  rw [Subring.coe_pow, e, ← map_pow, ← congrArg (algebraMap AlgebraicNumbers T.R) (mul_div_cancel₀ (c ^ n) p0), map_mul, map_natCast]; rfl
theorem ncard_supp_eq_zero_of_lin_indep_lem (o : A ∈ T.Op) (le : A ≤ m.Γ) (e : m.SchemesCurvesNs856 V A) (a : g ∈ m.Γ) (c : m.MatrixLinearNs774 V A (g • x) x) : g ∈ A := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.2.1.2
  have z : ∀ f ∈ m.A V ⊤, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.matrix_linear_eq_lem_3452 g f x, m.artin_galois_mem_lem_1256 k g a]
  let φ (x : T.X) (a : m.ArtinGaloisNs1088 V x) := ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V fun b => val_lt_lem_84 a.1 b.2
  let t := Subring.inclusion l ⟨_, m.matrix_linear_mem_lem_1684 V d⟩
  have u1 : IsUnit (φ x c.2.1 t) := (V.valuation_eq_one_iff _).2 u
  have core_arithmetic_eq_lem_20322 : IsUnit (φ _ c.1 t) := (V.valuation_eq_one_iff _).2 ((congrArg _ (z _ (m.matrix_linear_mem_lem_1684 V d))).trans u)
  have := artin_galois_eq_of_ideal_lem_34 (artin_galois_prop_lem_650 (e d k ⟨_, m.matrix_linear_mem_lem_1684 V d⟩ rfl).1) _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    (IsLocalization.Away.lift t core_arithmetic_eq_lem_20322) (IsLocalization.Away.lift t u1) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Subtype.ext (z (Subring.inclusion l b).1 (by rw [convex_measure_eq_lem_2054]; exact b.2))) fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers t) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (c.2.2 b.1 b.2)))) b)
  refine m.core_arithmetic_eq_lem_24706 (x := x) o le a fun f r => ?_
  obtain ⟨n, q⟩ := h.ideal_prime_le_lem_8 hp r
  have := RingHom.congr_fun this (algebraMap (m.B V A) _ ⟨_, q⟩)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  replace this : T.ev (g • x) (p ^ n * f) = T.ev x (p ^ n * f) := congrArg Subtype.val this
  simpa [hp.ne_zero] using this
theorem artin_galois_prop_of_val_lem_38 (l : m.ConvexMeasureSitesNs A) (u : ∀ g ∈ m.Γ, ∀ w, m.PolynomialRingsNs106 V w → (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A) :
    m.SchemesCurvesNs856 V A := by
  letI := mvpoly_poly_exists_of_ideal_prime_lem V l.le
  haveI := h.mvpoly_poly_ideal_eq_zero_lem_18
  obtain ⟨G, _, _, _, _, _, _, κ, mvpoly_poly_ideal_mem_lem_34, matrix_linear_le_lem_2040, -, matrix_linear_le_lem_2338⟩ := l.galois_mem_lem_4 fun _ => h.core_arithmetic_eq_lem_90
  haveI := Algebra.IsInvariant.isIntegral (m.A V ⊤) (m.B V A) G
  have u' : ∀ (g : m.Γ) (r : Ideal (m.B V A)), r.IsPrime → r.under (m.A V ⊤) = m.coreArithmeticDef_62 V ⊤ →
      (∀ b, κ g • b - b ∈ r) → g.1 ∈ A := fun g r _ e i => by
    obtain ⟨w, k⟩ := val_iff_of_ideal_prime_lem_4 r
    exact u g g.2 w (fun a => ⟨(k ⟨_, m.artin_galois_le_lem_568 l.le a.2⟩).1, (k ⟨_, m.artin_galois_le_lem_568 l.le a.2⟩).2.trans (by rw [← e, artin_galois_iff_of_ideal_lem_6])⟩) fun b t =>
      (k _).2.2 (matrix_linear_le_lem_2338 g _ ▸ i ⟨b, t⟩ :)
  choose t t1 t2 using fun g : G => show ∃ t ∉ m.coreArithmeticDef_62 V ⊤, g ≠ 1 →
      t ∈ (Ideal.span (Set.range fun b : m.B V A => g • b - b)).under (m.A V ⊤) by
    by_contra! k
    obtain ⟨g, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 g
    obtain ⟨r, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (m.coreArithmeticDef_62 V ⊤) _ fun t z => by_contra fun n => (k t n).2 z
    exact (k 1 ((Ideal.ne_top_iff_one _).1 h.mvpoly_poly_ideal_eq_zero_lem_18.ne_top)).1 ((matrix_linear_le_lem_2040 g).2
      (u' g r b c fun b => a (Ideal.subset_span ⟨b, rfl⟩)))
  have matrix_linear_le_lem_2088 : ∏ g, t g ∉ m.coreArithmeticDef_62 V ⊤ := fun z => let ⟨g, _, z⟩ := h.mvpoly_poly_ideal_eq_zero_lem_18.prod_mem_iff.1 z; t1 g z
  refine ⟨m.artin_galois_le_lem_568 l.le, fun c k a e => l.matrixLinearDef_4 (fun _ => h.core_arithmetic_eq_lem_90) a fun g r n q hq i => by_contra fun z => ?_⟩
  have matrixLinearDef_936 : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.artin_galois_exists_of_submodule_lem V r b.2⟩ - b ∈ q) →
      (p : m.A V ⊤) ∈ q.under _ ∨ a ∈ q.under _ := fun g r n q _ i => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, v⟩ := val_iff_of_ideal_prime_lem_4 q
    have p1 : w.valuation (T.ι p) = 1 := (mvpoly_poly_tot_deg_iff_lem_10 w (v p).1).2 (mt (v p).2.1 (by simpa [Ideal.mem_comap] using z))
    obtain ⟨Q, j, o⟩ := polynomial_rings_prop_lem_22 T.ι w fun f => by
      obtain ⟨N, d⟩ := h.den hp f
      have := (w.valuation_le_one_iff _).2 (m.matrix_linear_mem_lem_264 T.ι w (fun a b => (v ⟨a, m.artin_galois_le_lem_568 l.le b⟩).1) d)
      rwa [map_mul, map_mul, map_pow, map_pow, p1, one_pow, one_mul, w.valuation_le_one_iff] at this
    refine (artin_galois_iff_of_ideal_lem_6 l.le).2 <| (v ⟨_, m.artin_galois_le_lem_568 l.le a.2⟩).2.1 ((o _).1 (e.symm.subst (motive := (· ∈ Q)) (l.ncard_supp_eq_zero_of_lin_indep_lem r n k Q fun b t => ?_)))
    obtain ⟨N, d⟩ := h.ideal_prime_le_lem_8 hp t
    refine (j.mem_or_mem ?_).resolve_left fun z : (p : T.R) ^ N ∈ Q => ((o _).1 (j.mem_of_pow_mem N z)).ne p1
    simpa [mul_sub] using (o _).2 ((v _).2.2 (i ⟨_, d⟩))
  have sq := h.matrix_linear_le_of_card_lem_2 hp (q.under (m.A V ⊤)) ((matrixLinearDef_936 g r n q hq i).resolve_right (mt (artin_galois_iff_of_ideal_lem_6 l.le).1 z))
  obtain ⟨N, b, artin_galois_le_lem_2990⟩ := h.gen.2 c k
  let J (I : Fin (T.n + 1) → m.κ) : m.A V ⊤ := ⟨_, mul_mem (m.core_arithmetic_mem_lem_880 V (I 0)) (m.artin_galois_le_lem_876 (h.gen.1 I))⟩
  obtain ⟨I, hI⟩ : ∃ I, algebraMap _ (m.B V A) (J I) ∉ q := by
    by_contra! w
    refine z ((artin_galois_iff_of_ideal_lem_6 l.le).1 ((Ideal.IsPrime.under (m.A V ⊤) q).mem_of_pow_mem (r := a) N ?_))
    rw [show a ^ N = ∑ I, ⟨_, m.artin_galois_le_lem_876 (b I).2⟩ * J I from Subtype.ext (by simp [J, e, artin_galois_le_lem_2990])]
    exact sum_mem fun I _ => Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (w I))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := schemes_curves_prop_of_mvpoly_poly_lem_122 (B := m.B V A) (Subring.inclusion (m.core_arithmetic_le_lem_1066 V)) (fun b => ⟨_, m.core_arithmetic_mem_lem_880 V (I b)⟩) (a * J I) p (∏ g, t g)
    (m.coreArithmeticDef_62 V ⊤) q (h.measurableDef_2 ⊤ le_top c k I _ _ _ (congrArg (· * _) e) fun _ => rfl)
    (l.matrixLinearDef_4 (fun _ => h.core_arithmetic_eq_lem_90) _ fun g r n q hq i => (artin_galois_iff_of_ideal_lem_6 l.le).1 <| (matrixLinearDef_936 g r n q hq i).elim (Ideal.mul_mem_right _ _)
      fun z => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ z)).1
    (l.matrixLinearDef_4 (fun _ => h.core_arithmetic_eq_lem_90) _ fun g r n q _ i => (artin_galois_iff_of_ideal_lem_6 l.le).1 <| (q.under (m.A V ⊤)).mul_mem_right _ (Ideal.prod_mem _ (Finset.mem_univ _)
      (Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun b => by rw [matrix_linear_le_lem_2338]; exact i b)) (t2 (κ ⟨g, r⟩) (mt (matrix_linear_le_lem_2040 _).1 n))))).1
    (Nat.cast_ne_zero.2 hp.ne_zero) (fun z => matrix_linear_le_lem_2088 (z ▸ zero_mem _)) (fun w => (hq.mem_or_mem ((map_mul _ _ _).subst (motive := (· ∈ q)) w)).elim z hI)
    (fun n j b ⟨d, w⟩ => by
      have p0 : (p : T.R) ^ n * ((p ^ n : AlgebraicNumbers)⁻¹ • b.1) = b.1 := by
        rw [← map_natCast (algebraMap AlgebraicNumbers T.R), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ (by simp [hp.ne_zero])]
      refine ⟨⟨_, m.val_exists_lem_148.2 ⟨(SchemesCurvesNs450 A).smul_mem (m.val_exists_lem_148.1 b.2).1 _, h.matrixDef_726 fun v o => ?_⟩⟩, Subtype.ext (by simpa using p0.symm)⟩
      have : (∏ g, t g).1 ^ j * ((p ^ n : AlgebraicNumbers)⁻¹ • b.1) = d.1 := mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) (by
        rw [artin_galois_eq_lem_5530, map_natCast] at w; rw [mul_left_comm, p0]; exact congrArg Subtype.val w)
      have := (v.valuation_le_one_iff _).2 (this ▸ o.int (m.val_exists_lem_148.1 d.2).2)
      rwa [map_mul, map_mul, map_pow, map_pow, o.tensor_liouville_prop_lem_2 matrix_linear_le_lem_2088, one_pow, one_mul, v.valuation_le_one_iff] at this)
    (Ideal.span_mono fun b ⟨d, v, w⟩ => ⟨⟨b.1, d, ⟨(V.valuation_le_one_iff _).1 v.le, trivial⟩, w.symm⟩, Ideal.mem_comap.1 (sq (ideal_coeff_mem_of_val_lem v b w)), rfl⟩) (by
      rintro ⟨_, d, v, rfl⟩ w
      exact ideal_coeff_mem_of_val_lem (h.val_lt_of_ideal_lem_2 d v.1 (q.under _) (Ideal.comap_ne_top _ hq.ne_top) (Ideal.mem_comap.2 w)) _ rfl)
  exact n (u' ⟨g, r⟩ y core_arithmetic_le_lem_1694 y2 (h_val_hyp_172 (MulSemiringAction.toAlgEquiv _ _ (κ ⟨g, r⟩)) fun b => by
    rw [MulSemiringAction.toAlgEquiv_apply, matrix_linear_le_lem_2338]; exact i b))
theorem artin_galois_mem_lem_1026 (l : m.ConvexMeasureSitesNs A) (a : g ∈ m.Γ) (e : ∀ b ∈ m.B V A, T.ρ g b = b) : g ∈ A := by_contra fun n => by
  obtain ⟨x, -, c, k, u⟩ := h.polynomial_rings_prop_of_mvpoly_poly_lem_412
  have := l.ncard_supp_eq_zero_of_lin_indep_lem a n k ⊥ fun b t => by
    obtain ⟨N, d⟩ := h.ideal_prime_le_lem_8 hp t
    simpa [hp.ne_zero, sub_eq_zero] using e _ d
  simp [show m.prod_eq_lem_2 c = 0 from this] at u
theorem split (le : A ≤ m.Γ) (u : m.PolynomialRingsNs106 V w) (b : f ∈ m.B V A) (n : f ≠ 0) : ∃ c : AlgebraicNumbers, (c : ℂ) ∈ V ∧ ∃ s ∈ m.B V A, ∃ r ∈ m.B V A,
    w.valuation (T.ι s) = 1 ∧ w.valuation (T.ι r) = 1 ∧ s * f = algebraMap AlgebraicNumbers T.R c * r := by
  obtain ⟨c, e⟩ := h.val u (T.ι f)
  have c0 := e ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ inj_eq_lem_352).2 n)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.core_arithmetic_eq_lem_236 le u (m.val_exists_lem_148.1 b).1 ((SchemesCurvesNs450 A).algebraMap_mem c) (fun z => c0 (by simp [z]))
    ((w.valuation_le_one_iff _).1 (by rw [map_div₀, e, div_self c0]))
  refine ⟨c, (u.IsAbelianHeightsLePred24 c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 (u.int (m.val_exists_lem_148.1 b).2))), s, s1, r, r1, v,
    mul_right_cancel₀ c0 ?_, q.trans (mul_comm _ _)⟩
  rw [← map_mul, ← map_mul, ← q, map_mul, map_mul, v, e]
theorem core_arithmetic_prop_of_prime_lem_8 (l : m.ConvexMeasureSitesNs A) (n : ¬ p ∣ A.relIndex m.Γ) : m.SchemesCurvesNs856 V A := h.artin_galois_prop_of_val_lem_38 hp l fun g a w u i => h.artin_galois_mem_lem_1026 hp l a fun b t => by
  letI := mvpoly_poly_exists_of_ideal_prime_lem V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, -, -, cd, matrix_linear_le_lem_2338⟩ := l.galois_mem_lem_4 fun _ => h.core_arithmetic_eq_lem_90
  obtain ⟨q, _, e⟩ := u.cen A
  refine congrArg Subtype.val ((matrix_linear_le_lem_2338 ⟨g, a⟩ ⟨b, t⟩).symm.trans <| TensorLiouvilleNs16.T.core_arithmetic_prop_of_prime_lem_8 (G := q.inertia G) q (fun g b => g.2 b) (fun z => ((e _).1 z).ne
    ((congrArg _ (map_natCast (T.ι.comp (m.B V A).subtype) _)).trans (combinatorics_graph_eq_lem_1820 w hp (by simpa using (u p).2.2 h.ideal_val_ne_lem)
      fun d => n (cd ▸ d.trans (Subgroup.card_subgroup_dvd_card _))))) (fun b z => ?_)
    ⟨κ ⟨g, a⟩, fun b => by rw [matrix_linear_le_lem_2338]; exact (e _).2 (i b.1 b.2)⟩ ⟨b, t⟩)
  obtain ⟨c, v, s, s1, r, r1, s2, r2, k⟩ := h.split hp l.le u b.2 fun q => z (Subtype.ext q)
  exact ⟨algebraMap (m.A V ⊤) _ ⟨_, m.matrix_linear_mem_lem_932 v⟩, ⟨s, s1⟩, ⟨r, r1⟩, fun g => smul_algebraMap g.1 _, fun z => ((e _).1 z).ne s2,
    fun z => ((e _).1 z).ne r2, Subtype.ext k⟩
theorem star (l : m.ConvexMeasureSitesNs A) (measurableDef_2 : m.SchemesCurvesNs856 V A) {σ : ℂ ≃+* ℂ} {Φ : T.R ≃+* T.R} (polynomial_rings_eq_lem_2330 : T.CoreArithmeticNs3736 σ Φ) (polynomial_rings_eq_lem_5384 : MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1728 V σ)
    (z : ∀ i, Φ (m.z i) = m.z i) (co : ∀ f ∈ T.polynomial_rings_exists_lem A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) (c : m.ArtinGaloisNs1088 V x) (r : m.WittSubspaceNs42 AlgebraicNumbers x)
    (mv : T.CombinatoricsGraphNs820 σ Φ A x x) (b : f ∈ m.B V A) : Φ f ∈ m.B V A ∧ (∀ w, m.PolynomialRingsNs106 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧
      ∀ x, m.ArtinGaloisNs1088 V x → V.valuation (T.ev x (Φ f - f)) < 1 := by
  letI := mvpoly_poly_exists_of_ideal_prime_lem V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, mvpoly_poly_ideal_mem_lem_34, o, -, matrix_linear_le_lem_2338⟩ := l.galois_mem_lem_4 fun _ => h.core_arithmetic_eq_lem_90
  have k : ∀ a : AlgebraicNumbers, (a : ℂ) ∈ V → ∃ d : AlgebraicNumbers, V.valuation (d : ℂ) < 1 ∧ Φ (algebraMap AlgebraicNumbers T.R a) = algebraMap AlgebraicNumbers T.R (a + d) := fun a v =>
    ⟨⟨σ a, mem_algebraicClosure_iff.2 (MatrixLinearNs2372.CoreArithmeticInjNs.witt_subspace_exists_lem_18 σ.toRingHom (mem_algebraicClosure_iff.1 a.2))⟩ - a,
      polynomial_rings_eq_lem_5384 _ (mem_algebraicClosure_iff.1 a.2) v, polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by rw [polynomial_rings_eq_lem_2330.1, add_sub_cancel, AlgHom.commutes]; rfl⟩
  have polynomial_rings_eq_lem_3802 : ∀ a ∈ m.A V ⊤, Φ a ∈ m.A V ⊤ := m.core_arithmetic_le_lem_2526 (S := (m.A V ⊤).comap Φ.toRingHom) (fun a v => show Φ _ ∈ m.A V ⊤ by
    obtain ⟨d, l, e⟩ := k a v
    rw [e]; exact m.matrix_linear_mem_lem_932 (add_mem v ((V.valuation_le_one_iff _).1 l.le))) fun i => show Φ _ ∈ m.A V ⊤ by rw [z]; exact m.core_arithmetic_mem_lem_880 V i
  have polynomial_rings_eq_lem_418 : ∀ f ∈ m.B V A, Φ f ∈ m.B V A := fun f b => m.val_exists_lem_148.2 ⟨fun g a => by
    rw [← co f (m.val_exists_lem_148.1 b).1 g (l.le a), (m.val_exists_lem_148.1 b).1 g a], m.polynomial_rings_prop_lem_774 Φ.toRingHom (fun a t =>
      isIntegral_algebraMap (x := (⟨_, polynomial_rings_eq_lem_3802 a t⟩ : m.A V ⊤))) (m.val_exists_lem_148.1 b).2⟩
  obtain ⟨Ψ, h_eq_hyp_3796⟩ : ∃ Ψ : m.B V A →+* m.B V A, ∀ b, (Ψ b).1 = Φ b := ⟨Φ.toRingHom.restrict _ _ polynomial_rings_eq_lem_418, fun _ => rfl⟩
  obtain ⟨w, u⟩ := h.matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨q, _, e⟩ := u.cen A
  obtain ⟨d, _, e'⟩ := ideal_prime_val_iff_lem_4 (A := A) c.1
  have linear_recurrence_eq_lem_486 : ∀ (g : G) b, Ψ (g • b) = g • Ψ b := mvpoly_poly_ideal_mem_lem_34.forall.2 fun g b => Subtype.ext (by
    simp only [matrix_linear_le_lem_2338, h_eq_hyp_3796]; exact co _ (m.val_exists_lem_148.1 b.2).1 g g.2)
  have linear_recurrence_eq_lem_500 : ∀ a : m.A V ⊤, Ψ (algebraMap _ _ a) - algebraMap _ _ a ∈ q := fun a => by
    obtain ⟨a', t, v⟩ := m.core_arithmetic_le_lem_2526 (S := (((Ideal.Quotient.mk q).comp Ψ).eqLocus (Ideal.Quotient.mk q)).map (m.B V A).subtype)
      (fun a v => ⟨⟨_, m.artin_galois_le_lem_568 l.le (m.matrix_linear_mem_lem_932 v)⟩, Ideal.Quotient.eq.2 ((e _).2 (by
        obtain ⟨d, l, e⟩ := k a v
        simpa [h_eq_hyp_3796, e] using (u.val_iff_lem_138 d).2 l)), rfl⟩)
      (fun i => ⟨⟨_, m.artin_galois_le_lem_568 l.le (m.core_arithmetic_mem_lem_880 V i)⟩, congrArg (Ideal.Quotient.mk q) (Subtype.ext ((h_eq_hyp_3796 _).trans (z i))), rfl⟩) a.2
    rw [← (Subtype.ext v : a' = algebraMap _ _ a)]
    exact Ideal.Quotient.eq.1 t
  have linear_recurrence_eq_lem_320 : ∀ g : G, (∀ b, g • b - b ∈ d) → g = 1 := mvpoly_poly_ideal_mem_lem_34.forall.2 fun g i => (o g).2 (A.inv_mem_iff.1 (h.ncard_supp_eq_zero_of_lin_indep_lem hp l.op l.le measurableDef_2
    (inv_mem g.2) ⟨c.smul (inv_mem g.2), c, fun b t => by simpa [matrix_linear_le_lem_2338, artin_galois_eq_lem_146] using (e' _).1 (i ⟨b, t⟩)⟩))
  have linear_recurrence_eq_lem_844 : ∀ b, Ψ b - b ∈ d := fun b => (e' _).2 (by
    simpa [h_eq_hyp_3796, mv _ (m.val_exists_lem_148.1 b.2).1] using polynomial_rings_eq_lem_5384 _ (artin_galois_eq_lem_9266 r _) (val_lt_lem_84 c.1 b.2))
  have key : ∀ y : Ideal (m.B V A), y.IsPrime → m.coreArithmeticDef_62 V ⊤ ≤ y.under _ → ⟨_, sub_mem (polynomial_rings_eq_lem_418 f b) b⟩ ∈ y := fun y _ t => by
    rw [show (⟨_, sub_mem (polynomial_rings_eq_lem_418 f b) b⟩ : m.B V A) = Ψ ⟨f, b⟩ - ⟨f, b⟩ from Subtype.ext (by simp [h_eq_hyp_3796])]
    exact TensorLiouvilleNs16.T.star (A := m.A V ⊤) q d y (fun a t => (artin_galois_iff_of_ideal_lem_6 l.le).2 ((e' _).2 (mvpoly_poly_nat_deg_le_lem_56 c.1 ((u a).2.1 ((e _).1 ((artin_galois_iff_of_ideal_lem_6 l.le).1 t))))))
      (fun a v => t ((u a).2.1 ((e _).1 ((artin_galois_iff_of_ideal_lem_6 l.le).1 v)))) Ψ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 ⟨f, b⟩
  refine ⟨polynomial_rings_eq_lem_418 f b, fun w u => ?_, fun x c => ?_⟩
  · obtain ⟨y, i, e⟩ := u.cen A
    exact (e _).1 (key y i fun a t => (artin_galois_iff_of_ideal_lem_6 l.le).2 ((e _).2 ((u a).2.2 t)))
  · obtain ⟨y, i, e⟩ := ideal_prime_val_iff_lem_4 (A := A) c.1
    exact (e _).1 (key y i fun a t => (artin_galois_iff_of_ideal_lem_6 l.le).2 ((e _).2 (mvpoly_poly_nat_deg_le_lem_56 c.1 t)))
end CoreArithmeticNs3170

end PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644
