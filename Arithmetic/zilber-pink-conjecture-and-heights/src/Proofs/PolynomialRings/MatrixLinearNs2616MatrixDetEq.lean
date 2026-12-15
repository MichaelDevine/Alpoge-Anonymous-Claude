import Proofs.MatrixLinear.MatrixLinearNs2616ConvexMeasure662

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open MvPowerSeries IsLocalRing PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open PolynomialRingsNs1434 (CoreArithmeticNs3880)

theorem matrix_det_eq_lem_20 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (map f F) = map f (pderiv i F) := MvPowerSeries.ext fun a => by simp [coeff_pderiv]
theorem coeff_dvd_of_mvpoly_poly_lem_8 {σ k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] (c : σ → k) (P : MvPolynomial σ ℤ)
    (h : MvPolynomial.aeval (fun b => (C (c b) + X b : MvPowerSeries σ k)) P = 0) (μ : σ →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  classical
  have := Fact.mk hp
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  let χ := MvPolynomial.eval₂Hom ((C (σ := σ)).comp (ZMod.castHom (dvd_refl p) k)) fun b => C (c b) + X b
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a]
      congr 2
      by_cases e : l = j <;> simp [χ, e]
  have := MvPolynomial.ext_iff.1 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_14 (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun (f := χ.comp (MvPolynomial.map _))
      (g := (MvPolynomial.aeval fun b => (C (c b) + X b : MvPowerSeries σ k)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) h)) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s s' : ℂˣ} {Φ Φ' : LinearRecurrenceNs94 T} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}
theorem submodule_eq_lem_158 {σ : Type} (F : MvPowerSeries σ V) : CoreArithmeticNs3798 V (map V.subtype F) ↔ map (residue V) F = 0 :=
  (schemes_curves_iff_lem_200 ⟨_, F, rfl⟩).trans (by rw [polynomial_rings_iff_lem_372])
theorem deriv_coeff_eq_lem_62 {σ : Type} {F : MvPowerSeries σ ℂ} (h : PolynomialRingsNs1006 V F) (i : σ) : PolynomialRingsNs1006 V (pderiv i F) := fun a => by
  rw [coeff_pderiv]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))
theorem convex_measure_eq_zero_lem_678 {σ : Type} : CoreArithmeticNs3798 V (0 : MvPowerSeries σ ℂ) := fun a => by simp
theorem coeff_eq_of_val_lem_2 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : CoreArithmeticNs3798 V (C c : MvPowerSeries σ ℂ) := fun a => by
  classical
  rw [coeff_C]; split_ifs; exacts [h, by simp]
variable (V) in
def IsMvpolyPolyExistsPred176 (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {F | PolynomialRingsNs1006 V F ∧ ∀ b, CoreArithmeticNs3798 V (pderiv b F)}
  mul_mem' a b := ⟨polynomial_rings_eq_lem_476 a.1 b.1, fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact convex_measure_eq_lem_1662 (by rw [mul_comm]; exact coeff_exists_lem_14 (b.2 i) a.1) (by rw [mul_comm]; exact coeff_exists_lem_14 (a.2 i) b.1)⟩
  one_mem' := ⟨coeff_iff_lem_66.2 (one_mem _), fun i => by simpa using convex_measure_eq_zero_lem_678⟩
  add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun i => by rw [map_add]; exact convex_measure_eq_lem_1662 (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨coeff_iff_lem_66.2 (zero_mem _), fun i => by simpa using convex_measure_eq_zero_lem_678⟩
  neg_mem' a := ⟨fun i => neg_mem (a.1 i), fun i => by simpa using val_iff_lem_398 convex_measure_eq_zero_lem_678 (a.2 i)⟩
theorem polynomial_rings_mem_lem_252 {σ : Type} {c : ℂ} (h : c ∈ V) : C c ∈ IsMvpolyPolyExistsPred176 V σ := ⟨polynomial_rings_eq_lem_674 h, fun i => by simpa using convex_measure_eq_zero_lem_678⟩
theorem deriv_coeff_val_lt_lem_2 {σ : Type} {F : MvPowerSeries σ ℂ} (h : CoreArithmeticNs3798 V F) : F ∈ IsMvpolyPolyExistsPred176 V σ := ⟨polynomial_rings_eq_lem_7288 h, fun i a => by
  rw [coeff_pderiv]; exact small (h _) (add_mem (natCast_mem _ _) (one_mem _))⟩
theorem val_lt_lem_178 {σ : Type} {F : MvPowerSeries σ ℂ} (l : V.valuation p < 1) (h : PolynomialRingsNs1006 V F) : F ^ p ∈ IsMvpolyPolyExistsPred176 V σ :=
  ⟨coeff_iff_lem_66.2 (pow_mem (coeff_iff_lem_66.1 h) p), fun i => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← map_natCast C]
    exact coeff_exists_lem_14 (coeff_eq_of_val_lem_2 l) (polynomial_rings_eq_lem_476 (coeff_iff_lem_66.2 (pow_mem (coeff_iff_lem_66.1 h) _)) (deriv_coeff_eq_lem_62 h i))⟩
theorem val_ne_zero_lem_112 (G : ArtinGaloisNs636 m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.polynomial_rings_eq_zero_of_inj_lem_4.1
theorem matrixLinearDef_10 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) : V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨a, -, u⟩ := c.2.1
  have e := m.artin_galois_mem_lem_456 (K := ⊤) c.1.1
  simp only [complexAnalyticDef_2, map_mul (T.ev x)] at u
  exact (schemes_curves_eq_lem_1120 (c.1.1 _) (e _ (schemes_curves_mem_lem_16 G I)) (schemes_curves_eq_lem_1120 (e _ (m.matrix_linear_mem_lem_1684 V a)) (mul_mem (c.1.1 _) (e _ (schemes_curves_mem_lem_16 G I))) u).2).1
def mvpolyPolySumDef_62 (I : MatrixLinearNs1568 m) (a : Fin T.n → Fin p) : T.R := ∏ b, m.z (I 0) ^ (p - a b) * m.z (I b.succ) ^ (a b).1
theorem sum_mem_lem_478 (a : Fin T.n → Fin p) : mvpolyPolySumDef_62 I a ∈ m.A V ⊤ ∧ T.PolynomialRingsNs64 (∑ _ : Fin T.n, p) (mvpolyPolySumDef_62 I a) :=
  ⟨prod_mem fun _ _ => mul_mem (pow_mem (m.core_arithmetic_mem_lem_880 V _) _) (pow_mem (m.core_arithmetic_mem_lem_880 V _) _), sum_prod_mem_lem_208 _ fun b _ => by
    simpa using zmod_eq_lem_358 (core_arithmetic_ne_zero_lem_506 (I 0) (p - a b)) (core_arithmetic_ne_zero_lem_506 (I b.succ) (a b))⟩
theorem polynomial_rings_prop_of_sum_lem_14 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (F : (Fin T.n → Fin p) → PolynomialRingsNs8 T ℂ) (h : ∀ a, F a ∈ IsMvpolyPolyExistsPred176 V _)
    (e : CoreArithmeticNs3798 V (∑ a, F a * τ (mvpolyPolySumDef_62 I a))) (a) : CoreArithmeticNs3798 V (F a) := by
  have := val_lt_of_mvpoly_poly_lem_10 G.1 (val_ne_zero_lem_112 G)
  choose F' r using fun a => coeff_iff_lem_66.1 (h a).1
  let t : Fin (T.n + 1) → PolynomialRingsNs8 T (ResidueField V) := fun b => C (residue V ⟨_, c.1.1 (I b)⟩) + X b
  have e : ∑ a, map (residue V) (F' a) * (∏ b, t 0 ^ (p - a b)) * ∏ b, t b.succ ^ (a b).1 = 0 := by
    have := (submodule_eq_lem_158 (∑ a, F' a * ∏ b, (C ⟨_, c.1.1 (I 0)⟩ + X 0) ^ (p - a b) * (C ⟨_, c.1.1 (I b.succ)⟩ + X b.succ) ^ (a b).1)).1
      (by simpa [mvpolyPolySumDef_62, r, c.2.2.2] using e)
    simpa [t, Finset.prod_mul_distrib, mul_assoc] using this
  have := matrix_linear_eq_zero_of_sum_prod_lem p (fun k l n => by
    rw [← map_natCast C]
    exact (IsUnit.mk0 _ fun z => l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ((CharP.cast_eq_zero_iff _ p k).1 z))).map _) T.n
    (fun i => pderiv i.succ) (fun i => t i.succ) (fun i l => by simp [t, pderiv_X, Pi.single_apply, eq_comm]) _ (fun i a => by
      rw [Derivation.leibniz, matrix_det_eq_lem_20, (submodule_eq_lem_158 (pderiv _ _)).1 (by rw [← matrix_det_eq_lem_20, r]; exact (h a).2 _), Finset.prod_pow_eq_pow_sum, Derivation.leibniz_pow]
      simp [t, pderiv_X, Pi.single_apply, (Fin.succ_ne_zero i).symm]) e a
  rw [← r, submodule_eq_lem_158]
  refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ fun z => ?_)
  exact ((mvpoly_poly_val_iff_lem_6 ⟨_, c.1.1 (I 0)⟩).1 (by simpa [t] using congrArg constantCoeff z)).ne (matrixLinearDef_10 G c)

variable (m V p) in
def CoreArithmeticNs1380 (Φ : LinearRecurrenceNs94 T) (w : ValuationSubring T.Ω) : Prop := m.PolynomialRingsNs106 V w ∧ m.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) ∧ ∃ (d : ℕ) (μ : (Fin T.n → Fin p) → T.R), (∀ a, μ a ∈ m.A V ⊤ ∧ T.PolynomialRingsNs64 d (μ a)) ∧
  ∀ k (c : _ → m.A V ⊤), (∀ a, T.PolynomialRingsNs64 k (c a).1) → w.valuation (T.ι (∑ a, Φ (c a).1 * μ a)) < 1 → ∀ a, c a ∈ m.coreArithmeticDef_62 V ⊤
variable (p Φ) in
abbrev polynomial_rings_eq_lem_78 (i l : m.κ) : T.R := Φ (m.z i) * m.z l ^ p - Φ (m.z l) * m.z i ^ p
variable (m V p) in
structure SchemesCurvesNs286 (Φ : LinearRecurrenceNs94 T) (w : ValuationSubring T.Ω) : Prop where
  subsetLogPrice : m.PolynomialRingsNs106 V w
  mem : ∀ i, T.ι (Φ (m.z i)) ∈ w
  one : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1
  fr : ∀ i l : m.κ, w.valuation (T.ι (polynomial_rings_eq_lem_78 p Φ i l)) < 1
variable (m V A w) in
def CoreArithmeticNs518 : Prop := ∀ γ ∈ m.Γ, (∀ j, ∀ f ∈ m.B V A, T.PolynomialRingsNs64 j f → w.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1) → γ ∈ A
theorem val_iff_lem_326 : T.ι f ∈ matrixLinearDef_962 Φ w ↔ T.ι (Φ f) ∈ w := iff_of_eq (congrArg (· ∈ w) (matrix_linear_eq_lem_8470 _ f))
theorem val_iff_lem_276 : (matrixLinearDef_962 Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 :=
  (TensorLiouvilleNs16.T.val_iff_lem_178 _ _ _).trans (iff_of_eq (congrArg (w.valuation · < 1) (matrix_linear_eq_lem_8470 _ f)))
theorem polynomial_rings_mem_lem_330 (u : m.PolynomialRingsNs106 V w) (a : γ ∈ m.Γ) : m.PolynomialRingsNs106 V (matrixLinearDef_962 (T.ρ γ) w) := u.tensorLiouvilleDef_10 a
theorem polynomial_rings_mem_lem_574 (b : PolynomialRingsNs1260 s g Φ) (i l : m.κ) : T.PolynomialRingsNs64 (1 + p) (polynomial_rings_eq_lem_78 p Φ i l) ∧ polynomial_rings_eq_lem_78 p Φ i l ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ) :=
  have z := fun i => submodule_matrix_exists_lem_4 (H := m.Γ) (A := m.Γ ⊓ val_lt_lem_128 g m.Γ) inf_le_left (m.core_arithmetic_mem_lem_118 i)
  ⟨tot_deg_le_of_mvpoly_poly_lem_356 (zmod_eq_lem_358 ((core_arithmetic_eq_lem_19954 b).2 (m.matrix_linear_mem_lem_1776 i)) (core_arithmetic_ne_zero_lem_506 l p)) (zmod_eq_lem_358 ((core_arithmetic_eq_lem_19954 b).2 (m.matrix_linear_mem_lem_1776 l)) (core_arithmetic_ne_zero_lem_506 i p)), (SchemesCurvesNs450 _).sub_mem
    ((SchemesCurvesNs450 _).mul_mem (core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 i)) ((SchemesCurvesNs450 _).pow_mem (z l) p)) ((SchemesCurvesNs450 _).mul_mem (core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 l)) ((SchemesCurvesNs450 _).pow_mem (z i) p))⟩
theorem coreArithmeticDef_610 (u : m.PolynomialRingsNs106 V w) (i : m.κ) : T.ι (m.z i) ∈ w := (u (zmodZmodDef_140 m V i)).1
theorem val_exists_lem_120 (G : ArtinGaloisNs636 m V p) (u : m.PolynomialRingsNs106 V w) : ∃ i, w.valuation (T.ι (m.z i)) = 1 := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, k, e⟩ := G.val_exists_lem_72 u
  exact (MatrixLinearNs1644.coreArithmeticDef_100 k).imp fun i => (MatrixLinearNs1644.supp_val_iff_lem_2 T.ι w (coreArithmeticDef_610 u) c).1 e i
theorem SchemesCurvesNs286.val_eq_lem_462 (F : SchemesCurvesNs286 m V p Φ w) {l : m.κ} (h : w.valuation (T.ι (m.z l)) = 1) : w.valuation (T.ι (Φ (m.z l))) = 1 := by
  obtain ⟨i, e⟩ := F.one
  have := F.fr l i
  simp only [map_sub, map_mul T.ι, map_pow T.ι] at this
  exact (schemes_curves_eq_lem_1120 (F.mem l) (pow_mem (coreArithmeticDef_610 F.subsetLogPrice i) p) (sum_ne_zero_of_abs_lem (by simp [e, h]) this)).1
theorem SchemesCurvesNs286.polynomial_rings_le_lem_1280 (F : SchemesCurvesNs286 m V p Φ w) : ∀ a ∈ m.A V ⊤, T.ι (Φ a) ∈ w := m.core_arithmetic_le_lem_2526 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
  (fun c a => show T.ι (Φ _) ∈ w by rw [AlgEquiv.commutes]; exact (F.subsetLogPrice.IsAbelianHeightsLePred24 c).2 a) F.mem
theorem SchemesCurvesNs286.matrix_linear_eq_lem_220 (ge : PolynomialRingsNs1888) (mvpolyPolyAbsDef_78 : AbsStruct34) (G : ArtinGaloisNs636 m V p) (b : PolynomialRingsNs1260 s g Φ) (F : SchemesCurvesNs286 m V p Φ w) : CoreArithmeticNs1380 m V p Φ w := by
  obtain ⟨x, k⟩ : ∃ x, m.ArtinGaloisNs1088 V x := G.2.elim fun _ ⟨_, _, h⟩ => h.2.polynomial_rings_prop_of_mvpoly_poly_lem_412
  obtain ⟨I, τ, c⟩ := (mvpolyPolyAbsDef_78 T m V p G x).1 k
  replace mvpolyPolyAbsDef_78 := (mvpolyPolyAbsDef_78 T m V p G x).2 I τ c
  have u0 : w.valuation (T.ι (m.z (I 0))) = 1 := F.subsetLogPrice.tensor_liouville_prop_lem_2 (a := zmodZmodDef_140 m V _) fun h => (MatrixLinearNs1644.mvpoly_poly_nat_deg_le_lem_56 k.1 h).ne (matrixLinearDef_10 G c)
  have u1 := F.val_eq_lem_462 u0
  let ν := T.ι (m.z (I 0)) ^ p / T.ι (Φ (m.z (I 0)))
  have core_arithmetic_eq_lem_20322 : w.valuation ν = 1 := by simp [ν, u0, u1]
  let ψ := absDef_436 (T.ι.comp (Φ : T.R →+* T.R)) ν
  have d : ∀ j f, T.PolynomialRingsNs64 j f → ψ f = ν ^ j * T.ι (Φ f) := fun j f d => (matrix_linear_iff_lem_500 _ _ d).trans (mul_comm _ _)
  have z : ∀ i, w.valuation (ψ (m.z i) - T.ι (m.z i ^ p)) < 1 := fun i => by
    have : T.ι (Φ (m.z (I 0))) ≠ 0 := (mvpoly_poly_tot_deg_iff_lem_10.1 u1).1
    rw [← val_mem_lem_64 u1, d 1 _ (m.matrix_linear_mem_lem_1776 i)]
    convert F.fr i (I 0) using 2
    simp only [ν, map_sub, map_mul, map_pow]; field_simp
  have h_mem_hyp_3870 : ∀ a ∈ m.A V ⊤, ψ a ∈ w := m.core_arithmetic_le_lem_2526 (S := w.toSubring.comap ψ) (fun c a => show ψ _ ∈ w by
    rw [d 0 _ (matrix_linear_mem_lem_526 c)]; exact mul_mem (pow_mem (val_mem_lem_6 core_arithmetic_eq_lem_20322) 0) (F.polynomial_rings_le_lem_1280 _ (m.matrix_linear_mem_lem_932 a))) fun i => show ψ _ ∈ w by
    rw [d 1 _ (m.matrix_linear_mem_lem_1776 i)]; exact mul_mem (pow_mem (val_mem_lem_6 core_arithmetic_eq_lem_20322) 1) (F.mem i)
  let r : ∀ φ : T.R →+* T.Ω, (∀ a ∈ m.A V ⊤, φ a ∈ w) → m.A V ⊤ →+* ResidueField w := fun φ h =>
    (residue w).comp ((φ.comp (m.A V ⊤).subtype).codRestrict w fun a => h a a.2)
  have abelianHeightsDef_526 : ∀ φ h a, r φ h a = 0 ↔ w.valuation (φ a.1) < 1 := fun φ h a => mvpoly_poly_val_iff_lem_6 _
  have r1 : ∀ a a', r ψ h_mem_hyp_3870 a = r T.ι (fun a h => (F.subsetLogPrice ⟨a, h⟩).1) a' ↔ w.valuation (ψ a.1 - T.ι a'.1) < 1 := fun a a' =>
    sub_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (map_sub (residue w) _ _).symm)).trans (mvpoly_poly_val_iff_lem_6 _))
  have sp : m.coreArithmeticDef_62 V ⊤ ≤ RingHom.ker (r (T.ι.comp (Φ : T.R →+* T.R)) F.polynomial_rings_le_lem_1280) := Ideal.span_le.2 fun a ⟨e, l, q⟩ => (abelianHeightsDef_526 _ _ a).2 (by
    rw [q]; show w.valuation (T.ι (Φ _)) < 1; rw [AlgEquiv.commutes]; exact (F.subsetLogPrice.val_iff_lem_138 e).2 l)
  have gb : m.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) := fun a => ⟨val_iff_lem_326.2 (F.polynomial_rings_le_lem_1280 a a.2), val_iff_lem_276.trans ((abelianHeightsDef_526 _ F.polynomial_rings_le_lem_1280 a).symm.trans ⟨ge T m V p G _ _ (zmodZmodDef_140 m V ∘ I) I
      (fun _ => rfl) sp (fun P q => ?_) a, fun h => sp h⟩)⟩
  · let S := (((IsMvpolyPolyExistsPred176 V _).comap ((τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (m.A V ⊤).subtype)).map (r T.ι fun a h => (F.subsetLogPrice ⟨a, h⟩).1)).comap (r ψ h_mem_hyp_3870)
    have S1 : m.A V ⊤ ≤ S.map (m.A V ⊤).subtype := m.core_arithmetic_le_lem_2526 (fun e a => ⟨⟨_, m.matrix_linear_mem_lem_932 a⟩, ⟨⟨_, m.matrix_linear_mem_lem_932 a⟩, show τ (algebraMap _ _ e) ∈ IsMvpolyPolyExistsPred176 V _ by
      rw [AlgHom.commutes]; exact polynomial_rings_mem_lem_252 a, ((r1 _ _).2 (by simp [d 0 _ (matrix_linear_mem_lem_526 e)])).symm⟩, rfl⟩) fun i => ⟨zmodZmodDef_140 m V i, ⟨zmodZmodDef_140 m V i ^ p,
        show τ (m.z i ^ p) ∈ IsMvpolyPolyExistsPred176 V _ by rw [map_pow]; exact val_lt_lem_178 (val_ne_zero_lem_112 G) (mvpolyPolyAbsDef_78 (zmodZmodDef_140 m V i)).1, ((r1 _ _).2 (z i)).symm⟩, rfl⟩
    refine ⟨F.subsetLogPrice, gb, _, mvpolyPolySumDef_62 I, sum_mem_lem_478, fun j a h e i => (gb _).2.1 (val_iff_lem_276.2 ?_)⟩
    choose a' a1 a2 using fun i => show ∃ a' : m.A V ⊤, τ a'.1 ∈ IsMvpolyPolyExistsPred176 V _ ∧ w.valuation (ψ (a i).1 - T.ι a'.1) < 1 by
      obtain ⟨_, ⟨a', a1, a2⟩, a3⟩ := S1 (a i).2
      exact ⟨a', a1, (r1 _ _).1 (Subtype.ext a3 ▸ a2.symm)⟩
    have wittMvpolyPolyDef_84 : w.valuation (ν ^ j) = 1 := by simp [core_arithmetic_eq_lem_20322]
    have := polynomial_rings_prop_of_sum_lem_14 G c _ a1 (by
      have := (mvpolyPolyAbsDef_78 _).2.2 ((F.subsetLogPrice (∑ i, a' i * ⟨_, (sum_mem_lem_478 (I := I) i).1⟩)).2.1 (by
        rw [← val_mem_lem_64 wittMvpolyPolyDef_84] at e
        convert w.valuation.map_sub_lt e (w.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun i _ =>
          small (a2 i) (F.subsetLogPrice ⟨_, (sum_mem_lem_478 (I := I) i).1⟩).1) using 2
        simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, d j _ (h _)]
        exact Finset.sum_congr rfl fun _ _ => by ring))
      simpa using this) i
    rw [← val_mem_lem_64 wittMvpolyPolyDef_84, ← d j _ (h i), ← sub_add_cancel (ψ _) (T.ι (a' i).1)]
    exact w.valuation.map_add_lt (a2 i) ((F.subsetLogPrice _).2.2 ((mvpolyPolyAbsDef_78 _).2.1 this))
  have := Fact.mk G.1
  have := val_lt_of_mvpoly_poly_lem_10 G.1 (show w.valuation p < 1 by simpa using (F.subsetLogPrice.val_iff_lem_138 p).2 (by simpa using val_ne_zero_lem_112 G))
  have := val_lt_of_mvpoly_poly_lem_10 G.1 (val_ne_zero_lem_112 G)
  set a := MvPolynomial.aeval (zmodZmodDef_140 m V ∘ I) P with ha
  have e : r ψ h_mem_hyp_3870 a = 0 := (abelianHeightsDef_526 _ _ a).2 (val_lt_lem_162 ψ fun k => by
    rw [d k _ (coeff_eq_lem_306 _ k), ← coeff_eq_lem_962 b]
    exact artin_galois_le_of_matrix_prime_lem (pow_mem (val_mem_lem_6 core_arithmetic_eq_lem_20322) k) (val_lt_lem_250 (f := Φ a.1) G F.subsetLogPrice (fun k => by rw [coeff_eq_lem_962 b]; exact F.polynomial_rings_le_lem_1280 _ (m.coeff_mem_lem_6 a.2 k)) ((abelianHeightsDef_526 _ F.polynomial_rings_le_lem_1280 a).1 q) k))
  have := RingHom.congr_fun (f := (r ψ h_mem_hyp_3870).comp (MvPolynomial.aeval (zmodZmodDef_140 m V ∘ I)).toRingHom) (g := (frobenius _ p).comp
    ((r T.ι fun a h => (F.subsetLogPrice ⟨a, h⟩).1).comp (MvPolynomial.aeval (zmodZmodDef_140 m V ∘ I)).toRingHom)) (MvPolynomial.ringHom_ext (by simp) fun i => by
      simpa [frobenius_def] using (r1 (zmodZmodDef_140 m V (I i)) (zmodZmodDef_140 m V (I i) ^ p)).2 (z _)) P
  have := (mvpolyPolyAbsDef_78 a).2.2 ((F.subsetLogPrice a).2.1 ((abelianHeightsDef_526 T.ι (fun a h => (F.subsetLogPrice ⟨a, h⟩).1) a).1 (frobenius_inj _ p ((this.symm.trans e).trans (map_zero _).symm))))
  refine coeff_dvd_of_mvpoly_poly_lem_8 G.1 (fun i => residue V ⟨_, k.1 (I i)⟩) P (.trans ?_ ((submodule_eq_lem_158 (MvPolynomial.aeval (fun i => C ⟨_, k.1 (I i)⟩ + X i) P)).1 ?_))
  · exact RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom) (g := (map (residue V)).comp (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) (by simp)) P
  · exact RingHom.congr_fun (f := ((τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (m.A V ⊤).subtype).comp (MvPolynomial.aeval (zmodZmodDef_140 m V ∘ I)).toRingHom)
      (g := (map V.subtype).comp (MvPolynomial.aeval fun i => C ⟨_, k.1 (I i)⟩ + X i).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) fun i => by simpa [zmodZmodDef_140] using c.2.2.2 i) P ▸ this

end PureShimura.MatrixLinearNs2616
