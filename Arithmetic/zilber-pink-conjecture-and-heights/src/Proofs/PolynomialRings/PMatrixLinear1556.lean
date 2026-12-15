import Proofs.SchemesCurves.PCoeffEq396
import Proofs.MatrixLinear.SchemesCurvesNsPrime258

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 IsLocalRing
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

section
variable {σ : Type} (V : ValuationSubring ℂ) {F G : MvPowerSeries σ ℂ}
def matrixLinearDef_1556 (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
def IsBijCoeffIffPred : matrixLinearDef_1556 V σ →+* MvPowerSeries σ (ResidueField V) := (map (residue V)).comp (RingEquiv.ofBijective (map V.subtype).rangeRestrict
  ⟨fun _ _ e => ext fun a => Subtype.ext (congrArg (coeff a) (congrArg Subtype.val e)), RingHom.rangeRestrict_surjective _⟩).symm.toRingHom
variable {V}
theorem coeff_iff_lem_66 : PolynomialRingsNs1006 V F ↔ F ∈ matrixLinearDef_1556 V σ := ⟨fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩, fun ⟨G, e⟩ a => e ▸ (coeff a G).2⟩
theorem polynomial_rings_iff_lem_372 (F : MvPowerSeries σ V) : IsBijCoeffIffPred V ⟨map V.subtype F, F, rfl⟩ = map (residue V) F :=
  congrArg (map (residue V)) (RingEquiv.symm_apply_apply _ F)
theorem schemes_curves_iff_lem_200 (F : matrixLinearDef_1556 V σ) : CoreArithmeticNs3798 V F.1 ↔ IsBijCoeffIffPred V F = 0 := by
  obtain ⟨_, F, rfl⟩ := F
  rw [polynomial_rings_iff_lem_372, MvPowerSeries.ext_iff]
  exact forall_congr' fun a => (mvpoly_poly_val_iff_lem_6 (coeff a F)).symm
theorem polynomial_rings_eq_lem_476 (h : PolynomialRingsNs1006 V F) (h' : PolynomialRingsNs1006 V G) : PolynomialRingsNs1006 V (F * G) := coeff_iff_lem_66.2 (mul_mem (coeff_iff_lem_66.1 h) (coeff_iff_lem_66.1 h'))
theorem polynomial_rings_mem_lem_66 (h : PolynomialRingsNs1006 V F) (h' : PolynomialRingsNs1006 V G) : PolynomialRingsNs1006 V (F - G) := fun a => sub_mem (h a) (h' a)
theorem polynomial_rings_eq_lem_674 {c : ℂ} (h : c ∈ V) : PolynomialRingsNs1006 V (C c : MvPowerSeries σ ℂ) := coeff_iff_lem_66.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem polynomial_rings_eq_lem_7288 (h : CoreArithmeticNs3798 V F) : PolynomialRingsNs1006 V F := fun a => val_ne_zero_lem_46 (h a)
theorem convex_measure_eq_lem_1662 (h : CoreArithmeticNs3798 V F) (h' : CoreArithmeticNs3798 V G) : CoreArithmeticNs3798 V (F + G) := fun a => V.valuation.map_add_lt (h a) (h' a)
theorem val_iff_lem_398 (h : CoreArithmeticNs3798 V F) (h' : CoreArithmeticNs3798 V G) : CoreArithmeticNs3798 V (F - G) := fun a => V.valuation.map_sub_lt (h a) (h' a)
theorem polynomial_rings_iff_lem_142 (h : PolynomialRingsNs1006 V F) (h' : PolynomialRingsNs1006 V G) : CoreArithmeticNs3798 V (F * G) ↔ CoreArithmeticNs3798 V F ∨ CoreArithmeticNs3798 V G := by
  have := schemes_curves_iff_lem_200 ((⟨F, coeff_iff_lem_66.1 h⟩ : matrixLinearDef_1556 V σ) * ⟨G, coeff_iff_lem_66.1 h'⟩)
  rwa [map_mul, mul_eq_zero, ← schemes_curves_iff_lem_200, ← schemes_curves_iff_lem_200] at this
theorem coeff_exists_lem_14 (h : CoreArithmeticNs3798 V F) (h' : PolynomialRingsNs1006 V G) : CoreArithmeticNs3798 V (F * G) := (polynomial_rings_iff_lem_142 (polynomial_rings_eq_lem_7288 h) h').2 (.inl h)
theorem polynomial_rings_prop_lem_1916 {σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, PolynomialRingsNs1006 V (a i)) :
    (PolynomialRingsNs1006 V F → PolynomialRingsNs1006 V (subst a F)) ∧ (CoreArithmeticNs3798 V F → CoreArithmeticNs3798 V (subst a F)) := by
  have k : ∀ d : σ →₀ ℕ, PolynomialRingsNs1006 V (d.prod fun s e => a s ^ e) := fun d => coeff_iff_lem_66.2 (prod_mem fun i _ => pow_mem (coeff_iff_lem_66.1 (h i)) _)
  refine ⟨fun f μ => ?_, fun f μ => ?_⟩ <;> rw [coeff_subst s]
  · exact finsum_induction (· ∈ V) (zero_mem _) (fun _ _ => add_mem) fun d => mul_mem (f d) (k d μ)
  · exact finsum_induction (V.valuation · < 1) (by simp) (fun _ _ => V.valuation.map_add_lt) fun d => small (f d) (k d μ)
end

variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : MatrixLinearNs1568 m} {x : T.X}
theorem deriv_eq_lem_610 {σ R : Type} [CommRing R] [DecidableEq σ] (i b : σ) (a : R) :
    pderiv i (C a + X b : MvPowerSeries σ R) = if b = i then 1 else 0 := by
  obtain rfl | n := eq_or_ne b i
  · simp
  · first | simp [n, n.symm] | simp [n, pderiv_X_of_ne n] | simp [n, pderiv_X_of_ne n.symm]
theorem matrix_lt_lem_42 {L ι : Type} [Field L] {O : ValuationSubring L} {s : Finset ι} {a b : ι → L} (h : ∀ i, a i ∈ O ∧ b i ∈ O)
    (e : O.valuation (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, O.valuation (b i) = 1 := by_contra fun n =>
  (O.valuation.map_sum_lt one_ne_zero fun i k => mul_comm (b i) _ ▸ small (mvpoly_poly_val_lt_lem_4 (h i).2 fun z => n ⟨i, k, z⟩) (h i).1).ne e
theorem artin_galois_eq_lem_7100 (G : ArtinGaloisNs636 m V p) {L : Type} [Field L] (ψ : m.A V ⊤ →+* L) {O : ValuationSubring L} (h : ∀ a, ψ a ∈ O) :
    (∀ c ∈ m.χ, O.valuation (ψ ⟨_, m.matrix_linear_mem_lem_1684 V c⟩) = 1 → ∃ I, O.valuation (ψ ⟨_, combinatorics_graph_mem_lem_292 G c I⟩) = 1) ∧
    ∀ i, m.IsDiffMatrixExistsPred6 V → O.valuation (ψ (zmodZmodDef_140 m V i)) = 1 → ∃ c ∈ m.χ, O.valuation (ψ ⟨_, m.matrix_linear_mem_lem_1684 V c⟩) = 1 := by
  refine ⟨fun c hc e => ?_, fun i k e => ?_⟩
  · obtain ⟨K, π, s, -, g⟩ := G.2
    obtain ⟨N, a, q⟩ := g.gen.2 c hc
    obtain ⟨I, -, u⟩ := matrix_lt_lem_42 (s := .univ) (a := fun I => ψ ⟨_, m.artin_galois_le_lem_876 (a I).2⟩)
      (b := fun I => ψ ⟨_, mul_mem (m.core_arithmetic_mem_lem_880 V (I 0)) (schemes_curves_mem_lem_16 G I)⟩) (fun _ => ⟨h _, h _⟩) (by
        simp only [← map_mul, ← map_sum]
        exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa using q.symm)))).trans
          (show O.valuation (ψ (⟨_, m.matrix_linear_mem_lem_1684 V c⟩ ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))
    exact ⟨I, (congrArg O.valuation (map_mul ψ ⟨_, m.matrix_linear_mem_lem_1684 V c⟩ ⟨_, mul_mem (m.core_arithmetic_mem_lem_880 V (I 0)) (schemes_curves_mem_lem_16 G I)⟩)).trans (by
      rw [map_mul, e, u, mul_one])⟩
  · obtain ⟨N, a, q⟩ := k i
    exact matrix_lt_lem_42 (a := fun c => ψ (a c)) (fun _ => ⟨h _, h _⟩) (by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa [zmodZmodDef_140] using q.symm)))).trans
        (show O.valuation (ψ (zmodZmodDef_140 m V i ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))

theorem coeff_ne_zero_of_val_lem (h : V.valuation (T.ev x (complexAnalyticDef_2 m c I)) = 1) : T.ev x (complexAnalyticDef_2 m c I) ≠ 0 ∧ complexAnalyticDef_2 m c I ≠ 0 :=
  ⟨(mvpoly_poly_tot_deg_iff_lem_10.1 h).1, fun e => (mvpoly_poly_tot_deg_iff_lem_10.1 h).1 (by rw [e, map_zero])⟩

theorem coeff_eq_lem_238 (G : ArtinGaloisNs636 m V p) (hc : c ∈ m.χ) (h : T.ev x (complexAnalyticDef_2 m c I) ≠ 0) {Θ τ} (t : CoreArithmeticNs1748 m V c I Θ) (k : sumDef_210 m x I τ) (f : T.R) (a) (h' g : T.R)
    (e : T.ι h' * coeff a (Θ (T.ι f)) = T.ι g) : T.ev x h' * coeff a (τ f) = T.ev x g := by
  obtain ⟨τ', k', q⟩ := t.ev x h
  rw [schemes_curves_eq_lem_2204 G hc h τ τ' k.1 k'.1 fun b => (k.2 b).trans (k'.2 b).symm]
  exact q f a h' g e

theorem inj (ge : PolynomialRingsNs1888) : AbsStruct34 := by
  intro T m V p G x
  refine ⟨fun h => ?_, fun I τ ⟨h, ⟨c, hc, u⟩, t⟩ => ?_⟩
  · obtain ⟨c, hc, u⟩ := h.2
    obtain ⟨I, u⟩ := (artin_galois_eq_lem_7100 G ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) fun a => m.artin_galois_mem_lem_456 h.1 a a.2).1 c hc u
    obtain ⟨Θ, t⟩ := mvpolyPolyDef_720 T m V p G c hc I (coeff_ne_zero_of_val_lem u).2
    exact ⟨I, (t.ev x (coeff_ne_zero_of_val_lem u).1).imp fun τ a => ⟨h, ⟨c, hc, u⟩, a.1⟩⟩
  obtain ⟨Θ, θ⟩ := mvpolyPolyDef_720 T m V p G c hc I (coeff_ne_zero_of_val_lem u).2
  have polynomial_rings_eq_lem_4404 : ∀ a : m.A V ⊤, PolynomialRingsNs1006 V (τ a.1) := fun a μ => by
    obtain ⟨N, g, e, b⟩ := θ.reg a μ
    have := congrArg V.valuation (coeff_eq_lem_238 G hc (coeff_ne_zero_of_val_lem u).1 θ t _ _ _ _ e)
    rw [map_mul, map_pow, map_pow, u, one_pow, one_mul] at this
    exact (V.valuation_le_one_iff _).1 (this ▸ witt_subspace_le_of_fin_place_ideal_lem_2 (m.artin_galois_mem_lem_456 h.1 g (b a.2)))
  let ρ := (IsBijCoeffIffPred V).comp (((τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (m.A V ⊤).subtype).codRestrict _ fun a => coeff_iff_lem_66.1 (polynomial_rings_eq_lem_4404 a))
  have e : ∀ a, CoreArithmeticNs3798 V (τ a.1) ↔ ρ a = 0 := fun a => schemes_curves_iff_lem_200 ⟨_, coeff_iff_lem_66.1 (polynomial_rings_eq_lem_4404 a)⟩
  have sp : m.coreArithmeticDef_62 V ⊤ ≤ RingHom.ker ρ := Ideal.span_le.2 fun a ⟨b, l, q⟩ => (e a).1 fun μ => by
    classical
    rw [q, AlgHom.commutes, schemes_curves_mem_lem_30, coeff_C]
    split_ifs
    exacts [l, by simp]
  have i := IsFractionRing.injective (PolynomialRingsNs8 T (ResidueField V)) (FractionRing (PolynomialRingsNs8 T (ResidueField V)))
  refine fun a => ⟨polynomial_rings_eq_lem_4404 a, (e a).trans ⟨fun z => ge T m V p G _ ((algebraMap _ (FractionRing (PolynomialRingsNs8 T (ResidueField V)))).comp ρ)
    (zmodZmodDef_140 m V ∘ I) I (fun _ => rfl)
    (fun a b => (congrArg _ (sp b)).trans (map_zero _)) (fun P q μ => ?_) a ((congrArg _ z).trans (map_zero _)), fun b => sp b⟩⟩
  obtain ⟨hp, K, π, s, -, g⟩ := G
  have := Fact.mk hp
  have := val_lt_of_mvpoly_poly_lem_10 hp g.polynomial_rings_eq_zero_of_inj_lem_4.1
  let χ := MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp (ZMod.castHom dvd_rfl (ResidueField V))) fun b => ρ (zmodZmodDef_140 m V (I b))
  have y : ∀ b, ρ (zmodZmodDef_140 m V (I b)) = C (residue V ⟨_, h.1 (I b)⟩) + X b := fun b =>
    (congrArg (IsBijCoeffIffPred V) (Subtype.ext ((t.2 b).trans (by simp)))).trans ((polynomial_rings_iff_lem_372 (C ⟨_, h.1 (I b)⟩ + X b)).trans (by simp))
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      have : χ (MvPolynomial.pderiv j (.X l)) = pderiv j (χ (.X l)) := by
        rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite χ, map_one, map_zero, MvPolynomial.eval₂Hom_X', y, deriv_eq_lem_610]
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a, this]
  have := MvPolynomial.ext_iff.1 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_14 (RingHom.ker χ) ⟨RingHom.ker_ne_top χ, fun h => mul_eq_zero.1
    ((map_mul χ _ _).symm.trans h)⟩ (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun
      (f := χ.comp (MvPolynomial.map _)) (g := ρ.comp (MvPolynomial.aeval (zmodZmodDef_140 m V ∘ I)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) (i (q.trans (map_zero _).symm)))) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem mvpoly_poly_exists_lem_126 {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} (h : ConvexMeasureNs1340 r) (b : κ) : ∃ a a', r a' ≠ 0 ∧ b * r a' = r a := by
  obtain ⟨a, a', rfl⟩ := h.2 b
  by_cases z : r a' = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨a, a', z, div_mul_cancel₀ _ z⟩

theorem log_card_sum_le_lem (G : ArtinGaloisNs636 m' V p) {s g Φ I' τ'} {τ : T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ} (b : PolynomialRingsNs1260 s g Φ) (t : ∀ f, constantCoeff (τ f) = T.ev x f)
    (k : IsMvpolyPolyPropPred34 m' V (s • g • x) I' τ') (h : ∀ j, PolynomialRingsNs1006 V (τ (Φ (m'.z j)))) (f : T.R) :
    (PolynomialRingsNs1006 V (τ' f) → PolynomialRingsNs1006 V (τ (Φ f))) ∧ (CoreArithmeticNs3798 V (τ' f) → CoreArithmeticNs3798 V (τ (Φ f))) := by
  obtain ⟨k, ⟨c, hc, u⟩, t'⟩ := k
  have e : ∀ f, constantCoeff (τ (Φ f)) = T.ev (s • g • x) f := fun f => (t _).trans (b x f)
  rw [show τ (Φ f) = _ from core_arithmetic_prop_lem_12 T m' V p G c hc _ I' τ' (coeff_ne_zero_of_val_lem u).1 t' _ (τ.comp Φ) e f]
  exact polynomial_rings_prop_lem_1916 (hasSubst_of_constantCoeff_zero fun j => by simp [e]) fun j => polynomial_rings_mem_lem_66 (h _) (polynomial_rings_eq_lem_674 (k.1 _))

theorem val_mem_lem (mvpolyPolyAbsDef_78 : AbsStruct34) : IsMatrixLinearEqPred1446 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' m'' h_step_hyp_61990 _ r'' s g Φ φ x I τ Φ' φ' I' τ' b k c k' c' a''
  have ch := log_card_sum_le_lem G' b k.2.2.1 k' fun j => (c (zmodZmodDef_140 m' V j)).1
  have i := (mvpolyPolyAbsDef_78 T m V p G x).2 I τ k
  have u := (ch _).1 (c' a'').1
  refine ⟨u, fun a b e => ?_⟩
  obtain ⟨a₁, b₁, z₁, e₁⟩ := mvpoly_poly_exists_lem_126 R' (φ' (r'' a''))
  obtain ⟨a₂, d, z₂, e₂⟩ := mvpoly_poly_exists_lem_126 R (φ (r' a₁))
  obtain ⟨b₂, d', z₃, e₃⟩ := mvpoly_poly_exists_lem_126 R (φ (r' b₁))
  have s0 := (i (a₂ * b * d' - a * b₂ * d)).2.2 ((R.1 _).1 (by
    simp only [map_sub, map_mul, ← e₂, ← e₃, ← e₁, ← e, RingHom.comp_apply]; ring))
  refine ((polynomial_rings_iff_lem_142 (i (b₂ * d)).1 (by rw [map_sub, map_mul]; exact polynomial_rings_mem_lem_66 (polynomial_rings_eq_lem_476 u (i b).1) (i a).1)).1 ?_).resolve_left
    fun z => mul_ne_zero (e₃ ▸ mul_ne_zero ((map_ne_zero φ).2 z₁) z₃) z₂ ((map_mul r _ _).symm.trans ((R.1 _).2 ((i _).2.1 z)))
  convert convex_measure_eq_lem_1662 (val_iff_lem_398 (convex_measure_eq_lem_1662 (coeff_exists_lem_14 ((ch _).2 ((c' a'').2 _ _ e₁)) (i (d * d' * b)).1) (coeff_exists_lem_14 ((c a₁).2 _ _ e₂) (i (d' * b)).1))
    (coeff_exists_lem_14 ((c b₁).2 _ _ e₃) (polynomial_rings_eq_lem_476 u (i (d * b)).1))) s0 using 1
  simp only [map_sub, map_mul, Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.trans_apply]
  ring

end PureShimura.SchemesCurvesNs.P
