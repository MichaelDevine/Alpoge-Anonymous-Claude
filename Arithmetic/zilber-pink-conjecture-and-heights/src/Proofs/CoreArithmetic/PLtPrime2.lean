import Proofs.ArtinGalois.PArtinGaloisMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}
variable {w : ValuationSubring T.Ω} {y : T.X}

theorem val_lt_of_prime_lem_2 {L : Type} [Field L] (O : ValuationSubring L) (hp : p.Prime) (lt : O.valuation p < 1) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    {e : ℕ} (h : O.valuation (a ^ p ^ e - b ^ p ^ e) < 1) : O.valuation (a - b) < 1 := by
  have k : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  haveI : CharP (IsLocalRing.ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue O), k]; simpa using lt)
  haveI := Fact.mk hp
  have := (k ((⟨a, ha⟩ : O) ^ p ^ e - (⟨b, hb⟩ : O) ^ p ^ e)).2 h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub] at this
  exact (k ((⟨a, ha⟩ : O) - ⟨b, hb⟩)).1 (pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 this)
theorem core_arithmetic_prop_lem_2660 (W : ConvexMeasureNs1494 m V τ w) {f : T.R} (h : PolynomialRingsNs1006 V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  (mvpoly_poly_tot_deg_iff_lem_10 w (W.2 f h).1).2 fun l => u.not_lt ((W.2 f h).2.1 l 0)
theorem combinatorics_graph_lt_lem_394 (W : ConvexMeasureNs1494 m V τ w) {f : T.R} (h : CoreArithmeticNs3798 V (τ f)) : w.valuation (T.ι f) < 1 := (W.2 f (polynomial_rings_eq_lem_7288 h)).2.2 h
theorem abs_sum_ne_zero_lem {L : Type} [Field L] (O : ValuationSubring L) (a : T.R →+ L) (h : ∀ j, ∀ f ∈ m.B V A, T.PolynomialRingsNs64 j f → O.valuation (a f) < 1) :
    ∀ f ∈ m.B V A, O.valuation (a f) < 1 := fun f r => by
  rw [poly_coeff_nat_deg_mem_lem_2 f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun j _ => h j _ (coeff_mem_lem_16 r j) (coeff_eq_lem_306 f j)
theorem artin_galois_le_lem_1594 (cn : IsConvexMeasureExistsPred152) (inj : AbsStruct34) : IsMatrixLinearEqPred140 := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l measurableDef_2 cp γ hγ
  obtain ⟨artin_galois_le_lem_2234, cg⟩ := artin_galois_lt_lem_750 inj T m V p G e s g Φ x I τ σ Ψ A B F S l measurableDef_2
  obtain ⟨c, -⟩ := B.matrix_linear_eq_lem_3254
  obtain ⟨w, W⟩ := matrix_linear_mem_lem_1216 inj T m V p G x I τ c
  obtain ⟨hp, K, π, s', polynomial_rings_prop_lem_664, tac_step_4⟩ := id G
  obtain ⟨A', le, l'⟩ := m.matrix_le_lem_144 ((T.up A l.1).2.1 _ (core_arithmetic_le_lem_1346 l.1 g))
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := card_le_lem_14 (m := m) l.2.1 l'.op
  have cm : ∀ d f, (w.comap (T.ext (T.ρ d).toRingEquiv).toRingHom).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (T.ρ d f)) < 1 := fun d f =>
    (val_iff_lem_178 _ _ _).trans (by rw [show (T.ext (T.ρ d).toRingEquiv).toRingHom (T.ι f) = T.ι (T.ρ d f) from matrix_linear_eq_lem_8470 _ _])
  obtain ⟨Q, _, hQ⟩ := W.1.cen A'
  choose R ArtinGaloisNs1956 ArtinGaloisNs2232 using fun i => (W.1.tensorLiouvilleDef_10 (mul_mem hγ (l.2.1 (a1 i)))).cen A'
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => ArtinGaloisNs1956 i) (I := Q)).1 fun b hb => by
    have n := (hQ (∏ i, ⟨_, l'.artin_galois_exists_of_submodule_lem V (l.2.1 (a1 i)) b.2⟩)).1 (Q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((congrArg (· ∈ Q) (Subtype.ext ((m.val_exists_lem_148.1 b.2).1 _ a2) : ⟨_, l'.artin_galois_exists_of_submodule_lem V (l.2.1 (a1 i₀)) b.2⟩ = b)).mpr hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    have := (cm _ _).1 (cn T m V K π s' p hp polynomial_rings_prop_lem_664 tac_step_4 cp A l.1 l.2.1 measurableDef_2 w _ W.1 (W.1.tensorLiouvilleDef_10 hγ) _ (m.val_exists_lem_148.2 ⟨(a3 _ (m.val_exists_lem_148.1 b.2).1).2.2,
      (m.val_exists_lem_148.1 (prod_mem fun i _ => l'.artin_galois_exists_of_submodule_lem V (l.2.1 (a1 i)) b.2)).2⟩) n)
    by_contra z
    refine this.ne ?_
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_eq_one fun i t => (mvpoly_poly_tot_deg_iff_lem_10 w (W.1.int (m.val_exists_lem_148.1 (l'.artin_galois_exists_of_submodule_lem V hγ (l'.artin_galois_exists_of_submodule_lem V (l.2.1 (a1 i)) b.2))).2)).2 fun v =>
      z (Set.mem_biUnion t ((ArtinGaloisNs2232 i b).2 ((cm _ _).2 (artin_galois_exists_lem_764 γ (a i) b.1 ▸ v))))
  have d0 := mul_mem hγ (l.2.1 (a1 i))
  have st : ∀ n : ℕ, ∀ b ∈ m.B V A', w.valuation (T.ι b) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ n) b)) < 1 := fun n b r v => by
    induction n with
    | zero => simpa using v
    | succ n k => rw [pow_succ', artin_galois_exists_lem_764]; exact (cm _ _).1 ((ArtinGaloisNs2232 i _).1 (hi ((hQ ⟨_, l'.artin_galois_exists_of_submodule_lem V (pow_mem d0 n) r⟩).2 k)))
  have d1 := Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (m.op.2 _ (core_arithmetic_le_lem_1346 m.op.1 g)) d0 (n := (primeDef_258 m m g).factorial)
    fun _ => Nat.dvd_factorial
  have d2 : ((γ * a i) ^ (primeDef_258 m m g).factorial)⁻¹ * γ ^ (primeDef_258 m m g).factorial ∈ A := by
    haveI := l.2.2
    refine (QuotientGroup.eq (s := A.subgroupOf m.Γ) (a := (⟨_, d0⟩ : m.Γ) ^ (primeDef_258 m m g).factorial) (b := (⟨γ, hγ⟩ : m.Γ) ^ (primeDef_258 m m g).factorial)).1 ?_
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 (show (⟨_, d0⟩ : m.Γ)⁻¹ * ⟨γ, hγ⟩ ∈ A.subgroupOf m.Γ by
      simpa [Subgroup.mem_subgroupOf] using a1 i)]
  have sf : ∀ f ∈ T.polynomial_rings_exists_lem A', w.valuation (T.ι f) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ (primeDef_258 m m g).factorial) f)) < 1 := fun f r v => by
    obtain ⟨t, t1, u, u1, t2, matrix_linear_le_lem_2088⟩ := tac_step_4.core_arithmetic_eq_lem_236 l'.le W.1 r (SchemesCurvesNs450 _).one_mem one_ne_zero (by simpa using (w.valuation_le_one_iff _).1 v.le)
    obtain ⟨M, M0, -, hM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (m.op.2 _ l'.op) d1.2
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero M0.ne'
    rw [mul_one] at matrix_linear_le_lem_2088
    have := st (primeDef_258 m m g).factorial u u1 (by rwa [← matrix_linear_le_lem_2088, map_mul, map_mul, t2, one_mul])
    rwa [← matrix_linear_le_lem_2088, map_mul, map_mul, map_mul, (mvpoly_poly_tot_deg_iff_lem_10 w (W.1.int (m.val_exists_lem_148.1 (l'.artin_galois_exists_of_submodule_lem V d1.2 t1)).2)).2 fun z => t2.not_lt (by
      have := st ((primeDef_258 m m g).factorial * M) _ (l'.artin_galois_exists_of_submodule_lem V d1.2 t1) z
      rwa [← artin_galois_exists_lem_764, pow_mul, ← pow_succ, (m.val_exists_lem_148.1 t1).1 _ hM.1] at this), one_mul] at this
  refine ⟨_, ⟨d1.2, d1.1⟩, d2, ?_⟩
  generalize (γ * a i) ^ (primeDef_258 m m g).factorial = d at d1 sf
  obtain ⟨γ', r, k⟩ := (core_arithmetic_eq_lem_24986 T m A l.1).1 T.R ((T.ρ (g * d * g⁻¹) : T.R →+* T.R).comp Ψ.toRingHom) Ψ.toRingHom _ le_rfl fun f t =>
    m.artin_galois_mem_lem_1256 (V := ⊤) (K := ⊤) (m.core_arithmetic_le_lem_2526 (S := (m.A ⊤ ⊤).comap Ψ.toRingHom) (fun c _ => let ⟨_, _, e⟩ := core_arithmetic_eq_lem_4546 S.1.1 c
      e.symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.matrix_linear_mem_lem_932 trivial)) (fun j => (S.2.1 j).symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.core_arithmetic_mem_lem_880 ⊤ j))
      (m.submodule_ne_zero_lem_26 t)) _ d1.1
  replace k : ∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ (g * d * g⁻¹) (Ψ f) = Ψ (T.ρ γ' f) := k
  have submodule_eq_lem_196 : ∀ {d}, d ∈ m.Γ → ∀ f ∈ m.B V A, T.ι (T.ρ d f) ∈ w := fun r f t => W.1.int (m.val_exists_lem_148.1 ((convex_measure_le_lem_54 l).artin_galois_exists_of_submodule_lem V r t)).2
  let φ (d : T.G) (r : d ∈ m.Γ) := (T.ι.comp ((T.ρ d : T.R →+* T.R).comp (m.B V A).subtype)).codRestrict w fun f => submodule_eq_lem_196 r f.1 f.2
  have := (schemes_curves_eq_lem_2736 inj T m V p G A l.1 l.2.1 measurableDef_2).2 w _ (φ d d1.2) (φ γ' r) (IsLocalRing.maximalIdeal.isMaximal w).ne_top
    (fun f t => Subtype.ext (congrArg T.ι ((m.artin_galois_mem_lem_1256 t _ d1.2).trans (m.artin_galois_mem_lem_1256 t _ r).symm)))
    (c.1.2.imp fun n v => ⟨v.1, fun f t => (w.valuation_eq_one_iff _).2 (by
      change w.valuation (T.ι (T.ρ d f.1)) = 1
      rw [t, m.artin_galois_mem_lem_1256 (m.matrix_linear_mem_lem_1684 V (K := ⊤) n) _ d1.2]
      exact core_arithmetic_prop_lem_2660 W (core_arithmetic_eq_zero_lem_306 inj G c (m.matrix_linear_mem_lem_1684 V n)) (by rw [c.2.2.1, v.2]))⟩) fun f => (w.valuation_lt_one_iff _).2
    (abs_sum_ne_zero_lem w ((T.ι.comp (T.ρ d : T.R →+* T.R)).toAddMonoidHom - (T.ι.comp (T.ρ γ' : T.R →+* T.R)).toAddMonoidHom) (fun j f t h => by
      have f1 := (m.val_exists_lem_148.1 t).1
      have schemesCurvesDef_654 := m.core_arithmetic_mem_lem_118 (I 0)
      have u := w.valuation.map_sub_lt (combinatorics_graph_lt_lem_394 W ((cg j _ ((convex_measure_le_lem_54 l).artin_galois_exists_of_submodule_lem V r t) (artin_galois_eq_lem_2514 h)).2 (I 0))) (sf _ (submodule_matrix_exists_lem_4 le ((SchemesCurvesNs450 _).sub_mem
        ((SchemesCurvesNs450 _).mul_mem ((SchemesCurvesNs450 _).pow_mem (submodule_matrix_exists_lem_4 (inf_le_left.trans l.2.1) schemesCurvesDef_654) _) (submodule_matrix_exists_lem_4 inf_le_right
          (core_arithmetic_eq_lem_25726 B.pb.1 ((S.2.2.1 f).2 f1)))) ((SchemesCurvesNs450 _).mul_mem ((SchemesCurvesNs450 _).pow_mem (submodule_matrix_exists_lem_4 inf_le_right (core_arithmetic_eq_lem_25726 B.pb.1 (submodule_matrix_exists_lem_4 l.2.1 schemesCurvesDef_654))) _)
          ((SchemesCurvesNs450 _).pow_mem (submodule_matrix_exists_lem_4 inf_le_left f1) _)))) (combinatorics_graph_lt_lem_394 W ((cg j f t h).2 (I 0))))
      simp only [map_sub, map_mul, map_pow, (matrix_linear_eq_lem_6188 B.pb.1 d _).trans (congrArg Φ (k f f1)), core_arithmetic_eq_lem_25726 B.pb.1 schemesCurvesDef_654 d d1.1, schemesCurvesDef_654 _ d1.2] at u
      rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, map_pow, core_arithmetic_prop_lem_2660 W (B.fr _).1 (by rw [c.2.2.1, artin_galois_eq_lem_7716 B, (val_eq_lem_326 G c).2]), one_pow,
        one_mul] at u
      exact val_lt_of_prime_lem_2 w hp (by simpa using (W.1.val_iff_lem_138 p).2 (by simpa using tac_step_4.polynomial_rings_eq_zero_of_inj_lem_4.1)) (submodule_eq_lem_196 d1.2 f t) (submodule_eq_lem_196 r f t) u) f.1 f.2)
  intro f t
  obtain ⟨n, v⟩ := tac_step_4.ideal_prime_le_lem_8 hp t
  have := inj_eq_lem_352 (congrArg Subtype.val (RingHom.congr_fun this ⟨_, v⟩))
  rw [k f t, show T.ρ d f = T.ρ γ' f by simpa [hp.ne_zero] using this]
theorem matrix_linear_eq_of_zmod_lem_140 (h : m.ArtinGaloisNs1088 V y) : ∃ i, V.valuation (T.ev y (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.deg_lt_fld_2.1.ne (by simpa using m.deg_lt_fld_2.2 _ k))
  obtain ⟨a, e⟩ := (dvd_pow_self (zmodZmodDef_140 m V i) (Finsupp.mem_support_iff.1 r)).trans (Finset.dvd_prod_of_mem (fun i => zmodZmodDef_140 m V i ^ c i) r)
  have e' : m.prod_eq_lem_2 c = m.z i * a.1 := by simpa [zmodZmodDef_140, prod_eq_lem_2, Finsupp.prod] using congrArg Subtype.val e
  rw [e', map_mul, map_mul] at u
  exact ⟨i, eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (h.1 i)) ((V.valuation_le_one_iff _).2 (m.artin_galois_mem_lem_456 h.1 _ a.2)) u.ge⟩
theorem core_arithmetic_eq_of_val_lem_8 (h : m.ArtinGaloisNs1088 V y) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.ArtinGaloisNs1088 V (t • y) :=
  ⟨fun i => (m.matrix_linear_mem_lem_1776 i t y).symm.subst (motive := (· ∈ V)) (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i)),
    h.2.imp fun c k => ⟨k.1, (congrArg _ (m.deg_eq_lem c t y)).trans (by rw [map_mul, map_pow, u, one_pow, one_mul, k.2])⟩⟩
theorem core_arithmetic_eq_lem_3584 (inj : AbsStruct34) : IsMatrixDetExistsPred54 := by
  rintro T m V p G e s g Φ x I τ σ Ψ A B F S l measurableDef_2 w A' y y' W le on pt ⟨ε, e1, e2, matrix_linear_eq_lem_9940⟩ mv fr
  obtain ⟨artin_galois_le_lem_2234, cg⟩ := artin_galois_lt_lem_750 inj T m V p G e s g Φ x I τ σ Ψ A B F S l measurableDef_2
  have abelianHeightsDef_64 := le.trans inf_le_left
  have zmodZmodDef_114 := fun i => m.artin_galois_le_lem_568 l.2.1 (m.core_arithmetic_mem_lem_880 V i)
  obtain ⟨θ, t1⟩ := submodule_eq_lem_242 (Φ : T.R →ₐ[AlgebraicNumbers] T.R) ε
  replace t1 : ∀ j f, T.PolynomialRingsNs64 j f → θ f = Φ f * ε ^ j := t1
  obtain ⟨i, u⟩ := matrix_linear_eq_of_zmod_lem_140 on.1
  have key : ∀ j, ∀ f ∈ m.B V A, T.PolynomialRingsNs64 j f → V.valuation (T.ev y (m.z i) ^ (p ^ e * j) * T.ev (s • g • y) (Ψ f) -
      T.ev (s • g • y) (m.z i) ^ j * T.ev y f ^ p ^ e) < 1 := fun j f t h => by
    have b : Φ (Ψ f) * ε ^ j ∈ m.B V A' := m.val_exists_lem_148.2 ⟨(SchemesCurvesNs450 _).mul_mem (submodule_matrix_exists_lem_4 (le.trans inf_le_right) (core_arithmetic_eq_lem_25726 B.pb.1
      (m.val_exists_lem_148.1 ((artin_galois_le_lem_2234 f).2 t)).1)) ((SchemesCurvesNs450 _).pow_mem (m.val_exists_lem_148.1 e1).1 j), t1 j _ (S.1.2.1 j f h) ▸ m.polynomial_rings_prop_lem_774 (θ : T.R →+* T.R)
      (fun a r => (m.val_exists_lem_148.1 (m.core_arithmetic_le_lem_2526 (S := (m.B V A').comap (θ : T.R →+* T.R)) (fun c v => (θ.commutes c).symm.subst
        (motive := (· ∈ m.B V A')) (m.artin_galois_le_lem_568 (abelianHeightsDef_64.trans l.2.1) (m.matrix_linear_mem_lem_932 v))) (fun k => ((t1 1 _ (m.matrix_linear_mem_lem_1776 k)).trans (by ring)).symm.subst
        (motive := (· ∈ m.B V A')) (matrix_linear_eq_lem_9940 k)) r)).2) (m.val_exists_lem_148.1 ((artin_galois_le_lem_2234 f).2 t)).2⟩
    have := on.2 (ε ^ j * (m.z i ^ (p ^ e * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p ^ e)) (by
      convert sub_mem (mul_mem (pow_mem (val_iff_lem_46 abelianHeightsDef_64 (zmodZmodDef_114 i)) (p ^ e * j)) b) (mul_mem (pow_mem (matrix_linear_eq_lem_9940 i) j) (pow_mem (val_iff_lem_46 abelianHeightsDef_64 t) (p ^ e))) using 1
      ring) (by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (W.1.int (m.val_exists_lem_148.1 (pow_mem e1 j)).2)))
        (combinatorics_graph_lt_lem_394 W ((cg j f t h).2 i)))
    rwa [map_mul, map_mul, map_pow, map_pow, e2, one_pow, one_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, B.pb.1,
      B.pb.1] at this
  have u' : V.valuation (T.ev (s • g • y) (m.z i)) = 1 := by
    obtain ⟨k, v⟩ := matrix_linear_eq_of_zmod_lem_140 pt
    have := key 1 _ (zmodZmodDef_114 k) (m.matrix_linear_mem_lem_1776 k)
    rw [Valuation.map_sub_swap, S.2.1, pow_one] at this
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (pt.1 i)) ((V.valuation_le_one_iff _).2 (pow_mem (on.1.1 k) (p ^ e)))
      (by rw [← map_mul, val_eq_lem_10 this (by rw [map_mul, map_pow, u, v, one_pow, one_mul])])
  have n0 : T.ev (s • g • y) (m.z i) ≠ 0 := fun z => by simp [z] at u'
  have absMeasurableDef : V.valuation (T.ev y (m.z i) ^ p ^ e / T.ev (s • g • y) (m.z i)) = 1 := by rw [map_div₀, map_pow, u, u', one_pow, div_one]
  let t := Units.mk0 _ fun z => zero_ne_one ((map_zero V.valuation).symm.trans (z ▸ absMeasurableDef))
  have mvpoly_poly_eq_zero_lem_82 := core_arithmetic_eq_of_val_lem_8 pt (t := t) absMeasurableDef
  have c : ∀ f ∈ m.B V A, V.valuation (T.ev (t • s • g • y) f - T.ev y' f) < 1 := fun f r => by
    obtain ⟨f, rfl⟩ := Ψ.surjective f
    refine abs_sum_ne_zero_lem V (((T.ev (t • s • g • y) : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom -
      ((T.ev y' : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom) (fun j f r h => ?_) f ((artin_galois_le_lem_2234 f).1 r)
    change V.valuation (T.ev (t • s • g • y) (Ψ f) - T.ev y' (Ψ f)) < 1
    rw [mv f (m.val_exists_lem_148.1 r).1, ← sub_sub_sub_cancel_right _ _ (T.ev y f ^ p ^ e)]
    refine V.valuation.map_sub_lt (lt_of_eq_of_lt ?_ (key j f r h)) (fr f r)
    rw [← one_mul (V.valuation _), ← one_pow j, ← u', ← map_pow, ← map_mul, show T.ev (t • s • g • y) (Ψ f) = _ from S.1.2.1 j f h t _,
      mul_sub, ← mul_assoc, ← mul_pow, show _ * t.1 = _ from mul_div_cancel₀ _ n0, pow_mul]
  have c' := fun f r => (Valuation.map_sub_swap _ _ _).trans_lt (c f r)
  exact ⟨t * s, mul_smul t s (g • y) ▸ ⟨mvpoly_poly_eq_zero_lem_82, ⟨fun k => val_lt_lem_222 (c' _ (zmodZmodDef_114 k)) (mvpoly_poly_eq_zero_lem_82.1 k), mvpoly_poly_eq_zero_lem_82.2.imp fun d k =>
    ⟨k.1, val_eq_lem_10 (c' _ (m.artin_galois_le_lem_568 l.2.1 (m.matrix_linear_mem_lem_1684 V d))) k.2⟩⟩, c⟩⟩

end PureShimura.MatrixLinearNs832.P
