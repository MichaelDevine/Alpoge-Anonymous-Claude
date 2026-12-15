import Proofs.CoreArithmetic.PConvexMeasureLe
import Proofs.CoreArithmetic.PCoreArithmeticIffPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}

theorem matrix_linear_mem_lem_1216 (inj : AbsStruct34) : IsArtinGaloisExistsPred192 := by
  intro T m V p G x I τ c
  haveI := NoZeroDivisors.to_isDomain (PolynomialRingsNs8 T (IsLocalRing.ResidueField V))
  let r := (zmodZmodDef V _).comp (τ.toRingHom.restrict ((IsCoreArithmeticIffPred80 V _).comap τ.toRingHom) (IsCoreArithmeticIffPred80 V _) fun _ h => h)
  haveI := RingHom.ker_isPrime r
  obtain ⟨w, h⟩ := norm_iff_lem (f := T.ι.comp (Subring.subtype _)) (inj_eq_lem_352.comp Subtype.val_injective) (RingHom.ker r)
  have k : ∀ f, PolynomialRingsNs1006 V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ CoreArithmeticNs3798 V (τ f)) := fun f a =>
    (h ⟨f, coeff_iff_lem_94.2 a⟩).imp_right fun e => e.trans (schemes_curves_finite_of_scheme_lem _)
  exact ⟨w, fun a => have := (inj T m V p G x).2 I τ c a; (k _ this.1).imp_right fun e => e.trans this.2, k⟩
section
variable {R B L : Type} [CommRing R] [CommRing B] [CommRing L] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
include h
theorem artin_galois_mem_lem_154 (W : Subring L) (φ : B →+* L) (k : ∀ b, φ b ∈ W) (δ : B →+ L) (l : ∀ x y, δ (x * y) - (φ x * δ y + φ y * δ x) ∈ W)
    (z : ∀ x, δ (f x) ∈ W) (b : B) : ∃ N : ℕ, φ (f s ^ N) * δ b ∈ W := by
  let := Module.compHom (L ⧸ (1 : Submodule W L)) (φ.codRestrict W k)
  have e : ∀ y : L, y ∈ (1 : Submodule W L) ↔ y ∈ W := fun y => Submodule.mem_one.trans ⟨fun ⟨t, q⟩ => q ▸ t.2, fun q => ⟨⟨y, q⟩, rfl⟩⟩
  exact (polynomial_rings_eq_zero_of_inj_lem_4 f _ (artin_galois_prop_lem_650 h).formallyUnramified ((1 : Submodule W L).mkQ.toAddMonoidHom.comp δ)
    (fun x y => (Submodule.Quotient.eq _).2 ((e _).2 (l x y))) (fun x => (Submodule.Quotient.mk_eq_zero _).2 ((e _).2 (z x))) b).imp
    fun N q => (e _).1 ((Submodule.Quotient.mk_eq_zero _).1 q)
theorem schemes_curves_eq_of_ideal_lem_264 [IsDomain L] {𝔪 : Ideal L} (n : 𝔪 ≠ ⊤) {a b : B →+* L} (e : ∀ y, a (f y) = b (f y)) (u1 : IsUnit (a (f s)))
    (d : ∀ y, a y - b y ∈ 𝔪) : a = b := by
  have core_arithmetic_eq_lem_20322 : IsUnit (b (f s)) := e s ▸ u1
  have := artin_galois_eq_of_ideal_lem_34 (artin_galois_prop_lem_650 h) _ n (IsLocalization.Away.lift (f s) u1) (IsLocalization.Away.lift (f s) core_arithmetic_eq_lem_20322) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext e) fun y => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers (f s)) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun y => Ideal.Quotient.eq.2 (d y))) y)
  rw [← IsLocalization.Away.lift_comp (S := Localization.Away (f s)) (f s) u1, this, IsLocalization.Away.lift_comp]
end
theorem coeff_mem_of_val_lem_2 {R B σ : Type} [CommRing R] [CommRing B] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
    (τ : B →+* MvPowerSeries σ ℂ) (k : ∀ b, constantCoeff (τ b) ∈ V) (u : V.valuation (constantCoeff (τ (f s))) = 1)
    (z : ∀ a, PolynomialRingsNs1006 V (τ (f a))) (b : B) (μ : σ →₀ ℕ) : coeff μ (τ b) ∈ V := by
  induction μ using WellFoundedLT.induction generalizing b with
  | ind μ ih =>
    obtain rfl | core_arithmetic_ne_zero_lem_264 := eq_or_ne μ 0
    · exact k b
    obtain ⟨N, q⟩ := artin_galois_mem_lem_154 h V.toSubring (constantCoeff.comp τ) k (.mk' (fun f => coeff μ (τ f)) fun f g => by rw [map_add, map_add])
      (fun f g => by
        have := matrix_det_eq_zero_lem_2 V.toSubring.toAddSubgroup (τ f) (τ g) core_arithmetic_ne_zero_lem_264 fun a s b t => V.toSubring.mul_mem (ih a s f) (ih b t g)
        rwa [← map_mul, sub_sub] at this) (fun a => z a μ) b
    rw [map_pow] at q
    replace q : constantCoeff (τ (f s)) ^ N * coeff μ (τ b) ∈ V := q
    rwa [← V.valuation_le_one_iff, map_mul, map_pow, u, one_pow, one_mul, V.valuation_le_one_iff] at q
theorem convex_measure_eq_lem_2054 {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : (Subring.inclusion l a).1 = a.1 := rfl
theorem schemes_curves_eq_lem_2722 (inj : AbsStruct34) (G : ArtinGaloisNs636 m V p) (e : m.SchemesCurvesNs856 V A) (c : IsMvpolyPolyPropPred34 m V x I τ) {f : T.R} (r : f ∈ m.B V A) : PolynomialRingsNs1006 V (τ f) := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.1.2
  obtain ⟨θ, q⟩ : ∃ θ : m.B V A →+* PolynomialRingsNs8 T ℂ, ∀ b, θ b = τ b.1 := ⟨τ.toRingHom.comp (m.B V A).subtype, fun _ => rfl⟩
  have := coeff_mem_of_val_lem_2 (e d k ⟨_, m.matrix_linear_mem_lem_1684 V d⟩ rfl).1 θ (fun b => by rw [q, c.2.2.1]; exact val_lt_lem_84 c.1.1 b.2)
    (by rw [q, c.2.2.1, convex_measure_eq_lem_2054]; exact u) (fun a => by rw [q, convex_measure_eq_lem_2054]; exact ((inj T m V p G x).2 I τ c a).1) ⟨f, r⟩
  rwa [q] at this
theorem schemes_curves_eq_lem_2736 (inj : AbsStruct34) : IsIdealExistsPred8 := by
  refine fun T m V p G A _ _ e => ⟨fun x I τ c f r => schemes_curves_eq_lem_2722 inj G e c r, ?_⟩
  rintro L _ _ 𝔪 a b n h ⟨c, k, u⟩ d
  obtain ⟨l, e⟩ := e
  exact schemes_curves_eq_of_ideal_lem_264 (e c k ⟨_, m.matrix_linear_mem_lem_1684 V c⟩ rfl).1 n (fun y => h _ (by rw [convex_measure_eq_lem_2054]; exact y.2)) (u _ (convex_measure_eq_lem_2054 l _)) d
def matrix_det_eq_lem (A : Subgroup T.G) : Subring (T.G → T.R) where
  carrier := {φ | ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (a b : ι → T.R), (∀ i, a i ∈ T.polynomial_rings_exists_lem A ∧ b i ∈ T.polynomial_rings_exists_lem A ∧ T.PolynomialRingsNs64 (d i) (a i)) ∧
    ∀ γ, ∑ i, a i * T.ρ γ (b i) = φ γ}
  mul_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι × ι', inferInstance, fun i => d i.1 + d' i.2,
    fun i => a i.1 * a' i.2, fun i => b i.1 * b' i.2, fun i => ⟨(SchemesCurvesNs450 A).mul_mem (h _).1 (h' _).1, (SchemesCurvesNs450 A).mul_mem (h _).2.1 (h' _).2.1,
      zmod_eq_lem_358 (h _).2.2 (h' _).2.2⟩, fun γ => by
      rw [Pi.mul_apply, ← e, ← e', Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp only [map_mul, mul_mul_mul_comm]⟩
  one_mem' := ⟨Unit, inferInstance, 0, 1, 1, fun _ => ⟨(SchemesCurvesNs450 A).one_mem, (SchemesCurvesNs450 A).one_mem, fun _ _ => by simp⟩, by simp⟩
  add_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι ⊕ ι', inferInstance, Sum.elim d d', Sum.elim a a',
    Sum.elim b b', Sum.forall.2 ⟨h, h'⟩, fun γ => by simp [e, e']⟩
  zero_mem' := ⟨Empty, inferInstance, 0, 0, 0, (·.elim), by simp⟩
  neg_mem' := fun ⟨ι, _, d, a, b, h, e⟩ => ⟨ι, inferInstance, d, a, -b, fun i => ⟨(h i).1, (SchemesCurvesNs450 A).neg_mem (h i).2.1, (h i).2.2⟩,
    fun γ => by simp [← e]⟩
theorem galois_finrank_card_le_lem_4 : IsSumExistsPred110 := by
  intro T m A l c k
  replace l := convex_measure_le_lem_54 l
  have c1 : ∀ a ∈ T.polynomial_rings_exists_lem A, (fun _ => a) ∈ matrix_det_eq_lem A := fun a h => ⟨Fin ((T.artinGaloisDef_1432 a).natDegree + 1), inferInstance, (·.1), ((T.artinGaloisDef_1432 a).coeff ·.1),
    1, fun i => ⟨coeff_mem_lem_214 h _, (SchemesCurvesNs450 A).one_mem, coeff_eq_lem_306 _ _⟩, fun γ => by
      simp only [Pi.one_apply, map_one, mul_one]; rw [Fin.sum_univ_eq_sum_range, ← poly_coeff_nat_deg_mem_lem_2]⟩
  have c2 : ∀ b ∈ T.polynomial_rings_exists_lem A, (T.ρ · b) ∈ matrix_det_eq_lem A := fun b h =>
    ⟨Unit, inferInstance, 0, 1, fun _ => b, fun _ => ⟨(SchemesCurvesNs450 A).one_mem, h, fun _ _ => by simp⟩, by simp⟩
  have key : ∀ g : m.Γ, ∃ t ∈ matrix_det_eq_lem A, ∃ N : ℕ, t 1 = m.prod_eq_lem_2 c ^ N ∧ (g.1 ∉ A → t g = 0) := fun g => by
    by_cases n : g.1 ∈ A
    · exact ⟨1, one_mem _, 0, by simp, fun h => absurd n h⟩
    let J : Ideal (m.B ⊤ A) := ⟨⟨⟨{b | ∃ t ∈ matrix_det_eq_lem A, t 1 = b.1 ∧ t g = 0}, fun ⟨t, a, b, c⟩ ⟨t', a', b', c'⟩ =>
      ⟨t + t', add_mem a a', by simp [b, b'], by simp [c, c']⟩⟩, 0, zero_mem _, rfl, rfl⟩, fun y _ ⟨t, a, b, c⟩ =>
      ⟨_, mul_mem (c1 _ (m.val_exists_lem_148.1 y.2).1) a, by simp [b], by simp [c]⟩⟩
    obtain ⟨N, t, a, b, d⟩ : ⟨_, m.artin_galois_le_lem_568 l.le (m.matrix_linear_mem_lem_1684 ⊤ c)⟩ ∈ J.radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun {q} ⟨i, _⟩ => ?_
      obtain ⟨w, u⟩ := val_iff_of_ideal_prime_lem_4 q
      obtain ⟨Q, _, j⟩ := polynomial_rings_prop_lem_22 T.ι w fun f => m.matrix_linear_mem_lem_264 T.ι w (fun a b => (u ⟨a, m.artin_galois_le_lem_568 l.le b⟩).1) (m.artin_galois_mem_lem_254 f)
      refine (u _).2.1 ((j _).1 (l.ncard_supp_eq_zero_of_lin_indep_lem g.2 n k Q fun b r => (j _).2 ((u ((⟨_, l.artin_galois_exists_of_submodule_lem ⊤ g.2 (artin_galois_mem_lem_678 r)⟩ : m.B ⊤ A) - ⟨b, artin_galois_mem_lem_678 r⟩)).2.2 (i
        ⟨_, sub_mem (c1 _ (m.val_exists_lem_148.1 (l.artin_galois_exists_of_submodule_lem ⊤ g.2 (artin_galois_mem_lem_678 r))).1) (c2 b r), by simp, by simp⟩))))
    exact ⟨t, a, N, b, fun _ => d⟩
  choose t t0 N t1 t2 using key
  haveI := m.artin_galois_eq_lem_8906 l.op
  haveI := Fintype.ofFinite (m.IsSubmoduleCardProdLePred A)
  have inv : ∀ s ∈ matrix_det_eq_lem A, ∀ γ, ∀ a ∈ A, s (γ * a) = s γ := fun s ⟨_, _, _, _, _, h, e⟩ γ a r => by
    rw [← e, ← e]; exact Finset.sum_congr rfl fun i _ => by rw [artin_galois_exists_lem_764, (h i).2.1 a r]
  obtain ⟨ι, _, d, a, b, h, e⟩ := prod_mem (t := Finset.univ) fun (q : m.IsSubmoduleCardProdLePred A) _ => t0 q.out
  let E := (Fintype.equivFin ι).symm
  refine ⟨∑ q : m.IsSubmoduleCardProdLePred A, N q.out, _, d ∘ E, a ∘ E, b ∘ E, fun i => h _, fun γ r => (E.sum_comp fun i => a i * T.ρ γ (b i)).trans ?_⟩
  rw [e, Finset.prod_apply]
  split_ifs with s
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun q _ => by rw [← t1, ← inv _ (t0 _) 1 γ s, one_mul]
  · obtain ⟨y, q⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
    refine Finset.prod_eq_zero (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : m.IsSubmoduleCardProdLePred A)) ?_
    rw [q, ← inv _ (t0 _) γ y.1.1 y.2]
    exact t2 _ fun z => s ((A.mul_mem_cancel_right y.2).1 z)

end PureShimura.MatrixLinearNs832.P
