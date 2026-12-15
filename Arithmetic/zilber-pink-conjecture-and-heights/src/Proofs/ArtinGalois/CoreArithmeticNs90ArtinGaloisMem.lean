import Proofs.ArtinGalois.CoreArithmeticNs90SubmoduleAbs2
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.CoreArithmeticNs90
open Matrix MvPolynomial IntermediateField
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 ComplexAnalyticNs64 MatrixDetStruct4 CoreArithmeticNs226 WittSubspaceNs8 Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {u u' : CoreArithmeticNs3786 p} {w : CoreArithmeticNs226 p} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6}

omit hp in
theorem artin_galois_mem_lem_390 {R : Type} [CommRing R] (f : R →+* ℂ) {r : R} (h : IsAlgebraic ℤ r) : IsAlgebraic ℚ (f r) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom f.toIntAlgHom)
theorem artin_galois_mem_lem_444 {e : PowerSeries u.W →+* ℂ} {V : ValuationSubring ℂ} (h : ∀ f, e f ∈ V) (i : (p : ℂ)⁻¹ ∈ V) (q : ℚ) : (q : ℂ) ∈ V := by
  obtain ⟨n, t, ht⟩ := (PureShimura.MatrixLinearNs1454.G.matrix_linear_lt_of_irred_lem u).2 (x := (q.den : u.W)) (Nat.cast_ne_zero.2 q.den_nz)
  have a := congrArg (e.comp PowerSeries.C) ht
  rw [map_mul, map_pow, map_natCast, map_natCast] at a
  rw [Rat.cast_def, ← a, div_eq_mul_inv, mul_inv, ← _root_.inv_pow, ← map_units_inv]
  exact mul_mem (intCast_mem V _) (mul_mem (pow_mem i n) (h _))
theorem artin_galois_eq_lem_3092 {e : PowerSeries u.W →+* ℂ} (h : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1) {s : ℂ →+* ℂ}
    (g : PolynomialRingsNs234 u e u' s) (f : ∀ a, IsAlgebraic ℚ a → s a = a) : IsCombinatoricsGraphIffPred22 u u' := by
  have k : ∀ b : ℤ_[p], IsAlgebraic ℚ (u.j b) → u'.j b = u.j b := fun b a => by
    have t := IsAbelianHeightsLePred24 (ideal_eq_lem_36 u') (injDef_42 u') (fun n => dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (b.appr_spec n)))
      ((s.comp ((e.comp PowerSeries.C).comp (injDef_42 u))).codRestrict u'.W fun _ => (g _).1)
    have c : e (PowerSeries.C (injDef_42 u b)) = u.j b := (h _ (artin_galois_mem_lem_390 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
    exact (congrArg Subtype.val t).symm.trans ((congrArg s c).trans (f _ a))
  intro b a
  rcases le_total ‖b‖ 1 with l | l
  · exact k ⟨b, l⟩ a
  · have := k ⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩ ((map_inv₀ u.j b).symm ▸ a.inv)
    exact inv_injective ((map_inv₀ _ b).symm.trans (this.trans (map_inv₀ _ b)))
def ConvexMeasureGenNs (D : PolynomialRingsNs280) (g : CoreArithmeticNs1920 D.n ℤ_[p]) : Prop := ∀ j, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])
omit hp in
theorem abs_eq_lem_974 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : L.MatrixLinearNs2814 D.L (L.artinGaloisDef_1108 ℂ γ) := by
  induction h using Subgroup.closure_induction with
  | mem γ h => exact L.matrix_linear_eq_lem_11240 h.1
  | one => exact fun x => by rw [L.matrix_eq_lem_1670, one_mul, mul_one, one_mulVec]
  | mul a b _ _ s t => exact L.matrix_eq_lem_940 (R := ℂ) a b ▸ s.mul t
  | inv a _ s => exact s.core_arithmetic_eq_lem_90 (L.matrix_linear_eq_lem_8980 a).1
variable {S : CoreArithmeticNs3786 p → (LinearRecurrenceNs94 → CoreArithmeticNs1920 D.n ℤ_[p]) → CoreArithmeticNs1920 D.n ℂ} {Q : MvPolynomial (Fin D.n) ℚ}
theorem val_lt_lem_128 (hS : MatrixLinearNs1454 S) (i : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ArtinGaloisNs846 Q (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1)) (q : ℚ_[p]) : ∃ P, ∀ (u : CoreArithmeticNs3786 p) g y θ, ConvexMeasureGenNs D g → Val C S u y θ →
    ∃ ρ, u.CoreArithmeticNs42 ∅ ρ ∧ (∀ σ ∈ u.G ∅, ∃ a, MatrixLinearNs2044 C σ y y a ∧ ∀ b, a * g = g * b → ρ σ = b) ∧ ev u.j P (S u ρ) = aeval θ Q - u.j q := by
  obtain ⟨P, hP⟩ := lam D.L.c (L.matrix_inj_exists_lem (R := ℚ) D.mem) Q q
  refine ⟨P, fun u g y θ c ⟨_, ρ, m, r, e⟩ => ?_⟩
  have k := tendsto_eq_lem_112 u.v.ν u.j (fun a => (u.hj a).2) D.L.c Q g fun k => let ⟨γ, h, d⟩ := c k; ⟨γ.1, fun x => ⟨abs_eq_lem_974 h x, by
    have := i γ h ℂ (algebraMap ℚ ℂ) x
    rwa [show (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1).map (algebraMap ℚ ℂ) = γ.1.map (Int.cast : ℤ → ℂ) by ext; simp] at this⟩, d⟩
  obtain ⟨g, rfl⟩ := (c 1).elim fun _ h => tensor_liouville_prop_lem_2 h.2
  have r' : u.CoreArithmeticNs42 ∅ fun σ => g⁻¹.1 * ρ σ * g.1 := ⟨r.1, by simp [r.2.1], fun σ a τ b => by simp [r.2.2.1 σ a τ b, mul_assoc],
    fun ε h => (r.2.2.2 _ (half_pos h)).imp fun b t => ⟨t.1, fun σ a f i i' => by
      have := small g⁻¹.1 g.1 (half_pos h).le (fun i j => (t.2 σ a f i j).le) i i'
      rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
      exact this.trans_lt (half_lt_self h)⟩⟩
  refine ⟨_, r', fun σ a => ⟨_, m σ a, fun b t => by rw [mul_assoc, t, g.inv_mul_cancel_left]⟩, hP u.j _ _ θ k
    ((g.isUnit.map PadicInt.Coe.ringHom.mapMatrix).map u.j.mapMatrix) ((hS.val_exists_lem_92 u ∅ _ ρ (matrix_linear_prop_lem_28 g.1) r' r fun σ _ => ?_).trans
      (congrArg (· * _) e))⟩
  refine (map_mul PadicInt.Coe.ringHom.mapMatrix _ _).symm.trans (.trans (congrArg _ ?_) (map_mul PadicInt.Coe.ringHom.mapMatrix _ _))
  rw [mul_assoc, g.mul_inv_cancel_left]
variable {s : WittSubspaceNs8} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem artin_galois_prop_lem_526 (matrixLinearDef_1320 : IsSubmoduleProdEventuallyPred2) {g : MatrixDetStruct4 C s K N} {x : g.R →+* ℂ} {y E} (o : g.ArtinGaloisNs2186 x y E) (V : ValuationSubring ℂ) (m : ∀ r, x r ∈ V.toSubring)
    (t : V.toSubring →+* ℂ) (f : IsPrimeEqPred80 t) (q : ∀ q : ℚ, (q : ℂ) ∈ V) : (∃ y' E', g.ArtinGaloisNs2186 (t.comp (x.codRestrict _ m)) y' E') ∧
    ∀ y' E', g.ArtinGaloisNs2186 (t.comp (x.codRestrict _ m)) y' E' → ∃ c : CoreArithmeticNs1920 D.n ℤ_[p], ConvexMeasureGenNs D c ∧ ∀ (σ σ' : LinearRecurrenceNs94) a a', (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (t z) = t z') → MatrixLinearNs2044 C σ y y a → MatrixLinearNs2044 C σ' y' y' a' → a' * c = c * a :=
  ⟨(g.all _).2 fun a => (f ⟨_, m _⟩ (artin_galois_mem_lem_390 (x.comp g.o) a.isIntegral.isAlgebraic)).trans ((g.all x).1 ⟨y, E, o⟩ a),
    fun y' _ o' => matrixLinearDef_1320 D C p V t y y' g.i (fun j => ⟨_, m (g.f j)⟩) f q (artin_galois_ne_zero_lem_762 o).1 (artin_galois_ne_zero_lem_762 o').1 fun j =>
      ⟨((g.fr _ _ _ o).2.2.1 j).symm, ((g.fr _ _ _ o').2.2.1 j).symm⟩⟩
variable {𝒢 : Set (MatrixDetStruct4 C s K N)} {𝔱 : MatrixLinearNs1520 D.n} {𝒜 : Set (ComplexAnalyticNs64 w C s 3)}
theorem ArtinGaloisNs142.abs_ne_zero_of_mvpoly_poly_lem_22 (A : ArtinGaloisNs142 𝒢 𝔱 𝒜) (tensorPower : PolynomialRingsNs922 u w) (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (polynomial_rings_eq_lem_6198 : IsMatrixLinearEqPred2020) (ideal_surj_exists_lem : IsMvpolyPolyIdealExistsPred36) (rep : IsPolynomialRingsEqPred18) (matrixLinearDef_1320 : IsSubmoduleProdEventuallyPred2) (hS : MatrixLinearNs1454 S)
    (i : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ArtinGaloisNs846 Q (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1)) {α : ℤ_[p]} (X : CoreArithmeticNs2664 C S Q (u.j α)) {b} (hb : b ∈ 𝒜) {i₀ f₀} (c₀ : CoreArithmeticNs3762.SchemesCurvesNs6 b i₀ f₀)
    {e O} (ar : ArtinGaloisNs2220 u e O) {V : ValuationSubring ℂ} (l : O ≤ V.toSubring) {t : V.toSubring →+* ℂ} (scheme_eq_lem_284 : IsPrimeEqPred80 t)
    (core_arithmetic_eq_lem_17194 : ∀ f (a : V.toSubring), a.1 = e f → t a = (PowerSeries.constantCoeff f : u.W).1)
    (hV : ∀ a, a ∈ V ↔ ∃ b c : O, t (Subring.inclusion l c) ≠ 0 ∧ a * c = b) {q : ℚ_[p]}
    (hq : ∀ (u' : CoreArithmeticNs3786 p) s' (x : b.R →+* u'.W) q', PolynomialRingsNs234 u e u' s' → IsCombinatoricsGraphIffPred22 u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) →
      MatrixLinearNs1510 C S Q u' (fun l => x (f₀ l)) q' → q' = u'.j q) {y θ} (h_step_hyp_48574 : CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w C y) (v : Val C S u y θ) : aeval θ Q = u.j q := by
  obtain ⟨a, ha, g, -, j, x, E, matrixLinearDef_1624, o⟩ := A.cont_mem_lem_26 y h_step_hyp_48574
  have schemesCurvesDef_372 : ∀ r, (x r : ℂ) ∈ u.W := fun r => (u.hW _).2 ⟨(X.matrixDef_332 u _).1 fun σ h => congrArg Subtype.val (DFunLike.congr_fun
    (A.polynomial_rings_exists_lem ha matrixLinearDef_1624.mvpolyPolySuppDef_10 o (σ.restrict w.V w.V fun z => by rw [tensorPower, tensorPower, h.1]).toRingHom (fun z => (ArtinGaloisNs880.A.core_arithmetic_le_lem_36 tensorPower).2 (by
      obtain ⟨c, m, n⟩ := u.polynomial_rings_eq_zero_of_inj_lem_4.2 z ((tensorPower _).1 z.2)
      have := u.v.sum_le_lem_288 (z - c) (-σ (z - c))
      rw [AbsoluteValue.map_neg, h.1, max_self, map_sub, h.2.1 c m, neg_sub, sub_add_sub_cancel] at this
      exact this.trans_lt n)) fun l => Subtype.ext (h.2.1 _ ((congrArg (· ∈ u.K) ((matrixLinearDef_1624.mvpolyPolySuppDef_10 x y E o).2 l)).mpr (v.1.2.2 _ _)))) r), (tensorPower _).1 (x r).2⟩
  obtain ⟨F, artinGaloisDef_144, hF⟩ := (ideal_surj_exists_lem p u w tensorPower _ a.R a.t ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (A.dom a ha) a.measurableDef_2).2 ((w.V.subtype.comp x).codRestrict u.W schemesCurvesDef_372)
  have coreArithmeticDef_2818 : ∀ f, e f ∈ V.toSubring := fun f => l ((ar.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))))
  have matrix_linear_eq_lem_13958 : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1 := fun f h =>
    (scheme_eq_lem_284 ⟨_, coreArithmeticDef_2818 f⟩ h).symm.trans (core_arithmetic_eq_lem_17194 f _ rfl)
  have x0 : t.comp (((e.comp F).comp j).codRestrict _ fun _ => coreArithmeticDef_2818 _) = w.V.subtype.comp (x.comp j) := RingHom.ext fun r =>
    (core_arithmetic_eq_lem_17194 (F (j r)) _ rfl).trans (congrArg Subtype.val (DFunLike.congr_fun artinGaloisDef_144 (j r)))
  obtain ⟨E₀, h_eq_hyp_7248⟩ := matrixLinearDef_1624 x y E o
  obtain ⟨y₁, E₁, o₁⟩ := (g.all ((e.comp F).comp j)).2 fun c => (scheme_eq_lem_284 ⟨_, coreArithmeticDef_2818 _⟩ (artin_galois_mem_lem_390 (((e.comp F).comp j).comp g.o)
    c.isIntegral.isAlgebraic)).symm.trans ((DFunLike.congr_fun x0 (g.o c)).trans ((g.all _).1 ⟨y, E₀, h_eq_hyp_7248⟩ c))
  let 𝔽 : Subfield ℂ := ⨅ σ : matrix_linear_eq_of_sum_lem_48 e, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
  have mF : ∀ z, z ∈ 𝔽 ↔ ∀ σ ∈ matrix_linear_eq_of_sum_lem_48 e, σ z = z := fun z => Subfield.mem_iInf.trans Subtype.forall
  have IsArtinGaloisLtPred82 : ∀ f, e f ∈ 𝔽 := fun f => (mF _).2 fun σ h => h f
  have sF : {σ : LinearRecurrenceNs94 | ∀ z ∈ 𝔽, σ z = z} = matrix_linear_eq_of_sum_lem_48 e := Set.ext fun σ => ⟨fun h f => h _ (IsArtinGaloisLtPred82 f), fun h z m => (mF z).1 m σ h⟩
  have complexAnalyticDef_58 : e (PowerSeries.C (injDef_42 u α)) = u.j α := (matrix_linear_eq_lem_13958 _ (artin_galois_mem_lem_390 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 X.al)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
  obtain ⟨ρ, h_le_hyp_11018, h_step_hyp_48976⟩ := (rep D C p).2.2 𝔽 y₁ ⟨(artin_galois_ne_zero_lem_762 o₁).1, X.matrixDef_896 _ (complexAnalyticDef_58 ▸ IsArtinGaloisLtPred82 _), fun k k' => by
    have := (IdealPrimeStruct50 o₁).core_arithmetic_eq_lem_300 k' k
    rw [IsMvpolyPolyCoeffNeZeroPred] at this
    rw [this]; exact div_mem (IsArtinGaloisLtPred82 _) (IsArtinGaloisLtPred82 _)⟩
  rw [sF] at h_step_hyp_48976
  replace h_le_hyp_11018 : ∀ σ ∈ matrix_linear_eq_of_sum_lem_48 e, MatrixLinearNs2044 C σ y₁ y₁ (ρ σ) := fun σ h => h_le_hyp_11018 σ (sF.ge h)
  obtain ⟨P, hP⟩ := val_lt_lem_128 (C := C) hS i q
  obtain ⟨c, cc, hc⟩ := (artin_galois_prop_lem_526 (p := p) matrixLinearDef_1320 o₁ V (fun _ => coreArithmeticDef_2818 _) t scheme_eq_lem_284 fun r => (hV r).2 ⟨r.num, r.den, by
    rw [map_natCast, map_natCast]; exact Nat.cast_ne_zero.2 r.den_nz, by
      rw [SubringClass.coe_natCast, SubringClass.coe_intCast]; exact_mod_cast r.mul_den_eq_num⟩).2 y E₀ (x0.symm ▸ h_eq_hyp_7248)
  obtain ⟨ρ₀, r₀, m₀, e₀⟩ := hP u c y θ cc v
  rw [← sub_eq_zero, ← e₀]
  refine hS.abs_ne_zero_of_mvpoly_poly_lem_22 u e O (t.comp (Subring.inclusion l)) ρ ρ₀ P ar ⟨h_step_hyp_48976.1, h_step_hyp_48976.2.1, fun ε h => (h_step_hyp_48976.2.2 ε h).imp fun _ h => ⟨trivial, h.2⟩⟩
    (fun V' m pi σ h n => ?_) (fun f a h => core_arithmetic_eq_lem_17194 f _ h) r₀ (fun σ h σ' h' k => ?_) fun u' s' ρ' g' r' k' => ?_
  · obtain ⟨t', ft', z⟩ := polynomial_rings_eq_lem_6198.2.2.2 V' (artin_galois_mem_lem_444 m pi)
    obtain ⟨⟨y', E', o'⟩, H⟩ := artin_galois_prop_lem_526 (p := p) matrixLinearDef_1320 o₁ V' (fun _ => m _) t' ft' (artin_galois_mem_lem_444 m pi)
    obtain ⟨c, cc, hc⟩ := H y' E' o'
    have := hc σ (RingEquiv.refl ℂ) _ 1 (artin_galois_exists_of_submodule_lem V' n) (fun a a' q => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((z (a' - a)).2
      (by rw [AddSubgroupClass.coe_sub, ← q]; exact n _ a.2)))).symm) (h_le_hyp_11018 σ h) ⟨fun _ => 1, (C.one y' (artin_galois_ne_zero_lem_762 o').1 _ _).2
        ⟨1, one_mem _, by simp [arithmeticAction], fun _ _ _ _ => by simp⟩, fun _ k k' => by
          by_cases d : k = k' <;> simp [one_apply, d]⟩
    exact ((cc 1).elim fun _ h => tensor_liouville_prop_lem_2 h.2).mul_left_cancel (by rw [← this, one_mul, mul_one])
  · obtain ⟨a', m', z⟩ := m₀ σ' h'
    have fx : ∀ a ∈ e.range, σ a = a := fun _ ⟨f, q⟩ => q ▸ h f
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := polynomial_rings_eq_lem_2594 l t hV (fun a m => (ar.int _).2 (polynomial_rings_eq_of_inj_lem_26 _ fx ((ar.int _).1 m)))
      (fun a m => (ar.int _).2 (polynomial_rings_eq_of_inj_lem_26 _ (fun a m => σ.symm_apply_eq.2 (fx a m).symm) ((ar.int _).1 m))) k
    exact z _ (hc σ σ' _ _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (h_le_hyp_11018 σ h) m')
  obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_6198.2.2.1 s'
  obtain ⟨tensorLiouvilleDef_56, iso⟩ := (polynomial_rings_eq_lem_6198.2.1 p u').1 τ
  obtain ⟨s₂, rfl⟩ : ∃ s₂ : ℂ →+* ℂ, s' = τ.toRingHom.comp s₂ := ⟨τ.symm.toRingHom.comp s', RingHom.ext fun a => by simp⟩
  have f₂ : ∀ a, IsAlgebraic ℚ a → s₂ a = a := fun a h => τ.injective (hτ a h).symm
  have g₂ : PolynomialRingsNs234 u e tensorLiouvilleDef_56 s₂ := fun f => by
    rw [tensorLiouvilleDef_56.hW, ← iso.1, ← iso.2, ← u'.hW]; exact g' f
  have complex_analytic_eq_lem_432 := artin_galois_eq_lem_3092 matrix_linear_eq_lem_13958 g₂ f₂
  obtain ⟨w₂, p₂, -⟩ := (polynomial_rings_eq_lem_6198.2.1 p tensorLiouvilleDef_56).2
  obtain ⟨matrixLinearDef_666⟩ := ideal_surj_eq_lem p₂
  haveI := sum_eq_lem_12 w₂.V
  obtain ⟨x₂, i₂, q₂⟩ := A.matrix_linear_eq_lem_120 ha mvpoly_poly_tot_deg_exists_lem_44 hb matrixLinearDef_1624.mvpolyPolySuppDef_10 c₀ (ideal_eq_lem_36 tensorLiouvilleDef_56) matrixLinearDef_666 (((s₂.comp e).comp F).codRestrict tensorLiouvilleDef_56.W fun _ => (g₂ _).1)
    fun r d => hF r ((g₂ _).2.1 ((abelianHeightsDef_260 tensorLiouvilleDef_56).1 d))
  obtain ⟨⟨y₂, E₂, o₂⟩, H⟩ := artin_galois_prop_lem_526 (p := p) matrixLinearDef_1320 o₁ ⊤ (fun _ => trivial) (s₂.comp (Subring.subtype _)) (fun a => f₂ a) fun _ => trivial
  obtain ⟨c₂, h_step_hyp_734, hc₂⟩ := H y₂ E₂ o₂
  have pt : ArtinGaloisNs1088 C y₂ fun l => x₂ (f₀ l) := (IdealPrimeStruct50 o₂).matrix_linear_le_lem_2338 fun l => congrArg Subtype.val (q₂ l)
  obtain ⟨θ₂, v₂⟩ := X.val (u := tensorLiouvilleDef_56) (complex_analytic_eq_lem_432 _ X.al ▸ (tensorLiouvilleDef_56.hj _).1) pt fun l => ((tensorLiouvilleDef_56.hW _).1 (x₂ _).2).1
  obtain ⟨ρ₂, r₂, m₂, e₂⟩ := hP tensorLiouvilleDef_56 c₂ y₂ θ₂ h_step_hyp_734 v₂
  rw [hq tensorLiouvilleDef_56 s₂ x₂ _ g₂ complex_analytic_eq_lem_432 i₂ ⟨y₂, θ₂, pt, v₂, rfl⟩, sub_self] at e₂
  rw [hS.nat tensorLiouvilleDef_56 u' τ.toRingHom ∅ ∅ ρ₂ ρ' iso.1 (fun a => (iso.2 a).2) r₂ r' fun σ₂ h₂ σ' h' k => ?_,
    ← show τ.toRingHom.comp tensorLiouvilleDef_56.j = u'.j from RingHom.ext fun b => ArtinGaloisNs880.A.artin_galois_eq_lem_62 tensorLiouvilleDef_56 u' τ.toRingHom iso.1 b]
  · exact (hom_eval₂ P tensorLiouvilleDef_56.j τ.toRingHom _).symm.trans ((congrArg _ e₂).trans (map_zero _))
  have fx : ∀ f, σ₂ (s₂ (e f)) = s₂ (e f) := fun f => h₂.2.1 _ ((tensorLiouvilleDef_56.hW _).1 (g₂ f).1).1
  obtain ⟨σ, hσ⟩ := ideal_prime_eq_zero_lem s₂ e.range ar.alg σ₂ fun _ ⟨f, q⟩ => q ▸ fx f
  have h : σ ∈ matrix_linear_eq_of_sum_lem_48 e := fun f => s₂.injective ((hσ _).trans (fx f))
  obtain ⟨a', m', z⟩ := m₂ σ₂ h₂
  exact (k' σ h σ' h' fun a a' q => k ⟨s₂ a, trivial⟩ ⟨s₂ a', trivial⟩ ((hσ a).symm.trans (congrArg s₂ q))).trans
    (z _ (hc₂ σ σ₂ _ _ (fun _ => Iff.rfl) (fun a a' q => (hσ a).symm.trans (congrArg s₂ q)) (h_le_hyp_11018 σ h) m')).symm
omit hp in
theorem convex_measure_le_lem_46 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (fn : IsZetaLseriesExistsPred2) (good : TensorLiouvilleNs180.IsAbelianHeightsLtPred4) (prime_eq_lem_34 : IsMvpolyPolyPrimeLtPred2) (polynomial_rings_eq_lem_6198 : IsMatrixLinearEqPred2020) (core_arithmetic_eq_lem_3562 : IsSchemesCurvesIffPred18) (mvpoly_poly_eq_lem_1512 : IsMvpolyPolyIffPred8)
    (ideal_surj_exists_lem : IsMvpolyPolyIdealExistsPred36) (rep : IsPolynomialRingsEqPred18) (inr : IsLinearRecurrenceMemPred14) (matrixLinearDef_1320 : IsSubmoduleProdEventuallyPred2) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (S : WittSubspaceNs1120) (env : CoreArithmeticNs1734.IsPrimeExistsPred6 S) : IsNcardExistsPred28 S := fun D IsCoreArithmeticExistsPred526 => by
  obtain ⟨G, c, ζ, al, ev⟩ := env D IsCoreArithmeticExistsPred526
  obtain ⟨ad, cn, -⟩ := G.matrix_linear_mem_of_mvpoly_poly_lem_134
  have le : D.submoduleDef_14 D.y₀ ≤ G.𝔱 := sInf_le ad.2
  obtain ⟨k, ⟨-, fd, matrix_linear_mem_lem_616, rk⟩, -⟩ := (good D (S.C D)).2 D.y₀ ⟨ad.1, Submodule.span_eq_bot.2 fun _ ⟨x, m, x', m', e⟩ =>
    e.trans ((cn x).1 (le m) x' (le m'))⟩
  haveI := G.tac_step_26.2.2.2.fin.2.1
  haveI := adjoin.finiteDimensional al.isIntegral
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ArtinGaloisNs880.A.deriv_val_exists_of_mvpoly_poly_lem (k ⊔ (G.K₁ ⊔ ℚ⟮ζ⟯))
  refine ⟨c + 2, z, matrix_linear_mem_lem_1776, fun p hp u w IsMatrixExistsPred86 Q y y' θ θ' hc cp hz tensorPower hS hQ i i' v v' => ?_⟩
  have hK := fun a (h : a ∈ G.K₁ ⊔ ℚ⟮ζ⟯) => matrix_linear_ne_zero_lem_38 u.j.fieldRange hz a ((le_sup_right : _ ≤ k ⊔ _) h)
  obtain ⟨e, e1, rfl⟩ := ev p u.v (by omega) cp (by
    obtain ⟨b, rfl⟩ := hK ζ ((le_sup_right : _ ≤ G.K₁ ⊔ _) (mem_adjoin_simple_self ℚ ζ))
    exact ArtinGaloisNs880.A.artin_galois_eq_lem_62 u u u.v.σ.toRingHom (fun a => (u.v.fr a).1) b)
  obtain rfl : w = e.w := by
    have : w.V = e.w.V := ValuationSubring.ext _ _ fun x => (tensorPower x).trans (e1 ▸ (e.matrixDetDef_36 x).symm)
    generalize e.w = w' at this
    cases w; cases w'; cases this; rfl
  obtain ⟨α, a1, a2⟩ : ∃ α : ℤ_[p], IsAlgebraic ℚ (u.j α) ∧ ∀ F : Subfield ℂ, u.j α ∈ F → z ∈ F := by
    obtain ⟨b, rfl⟩ := hz
    rcases le_total ‖b‖ 1 with l | l
    · exact ⟨⟨b, l⟩, matrix_linear_mem_lem_1776, fun _ => id⟩
    · exact ⟨⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩, (map_inv₀ u.j b).symm ▸ matrix_linear_mem_lem_1776.inv,
        fun F h => inv_mem_iff.1 (map_inv₀ u.j b ▸ h)⟩
  have a3 := fun F h a (m : a ∈ k) => matrix_linear_ne_zero_lem_38 F (a2 F h) a ((le_sup_left : k ≤ _) m)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := inr D (S.C D) p
  obtain ⟨polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := polynomial_rings_not_lem_24 _ _ ad cn
  obtain ⟨m0, m1⟩ := polynomial_rings_eq_lem_5700 D (S.C D) p IsMatrixExistsPred86 hS
  have X : CoreArithmeticNs2664 (S.C D) IsMatrixExistsPred86 Q (u.j α) := ⟨a1, fun F h => a3 F h _ matrix_linear_mem_lem_616, fun τ y y' v h m => by
    obtain ⟨a, k, -⟩ := (rep D (S.C D) p).1 τ y y' v m
    obtain ⟨i, n⟩ := Function.ne_iff.1 (((S.C D).base 3 three_pos dvd_rfl).1.model.ne _ ad.1)
    have f := a3 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h
    obtain ⟨v₀, m₀⟩ := (ArtinGaloisNs1088.convexMeasureDef_16 ad.1 n).core_arithmetic_eq_lem_14220 (ArtinGaloisNs1088.convexMeasureDef_16 ad.1 n) (f _ matrix_linear_mem_lem_616) fun j => f _ (rk j i)
    exact ⟨a, k, ((rep D (S.C D) p).2.1 τ y y' a k).1.map PadicInt.Coe.ringHom.mapMatrix, convexMeasureDef_106 τ v₀ y y' a m₀ k⟩,
    m0, (m1 Q hQ).1, (m1 Q hQ).2.1, (m1 Q hQ).2.2, fun u a => prime_eq_lem_34 p u a (by omega)⟩
  have A := core_arithmetic_eq_lem_4136 mvpoly_poly_tot_deg_exists_lem_44 e fun a ha x => ((ideal_surj_exists_lem p u _ tensorPower _ a.R a.t ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (e.val_fld_2590.phi _ a ha).1 a.measurableDef_2).1 x).imp fun _ => And.right
  obtain ⟨b, hb, g, -, ι, φ, δ, n, matrixLinearDef_1624, mvpoly_poly_le_of_submodule_lem, hk, fx, IsPolynomialRingsIffPred48⟩ := A.ord
  obtain ⟨f, O, V, l, t, ar, scheme_eq_lem_284, core_arithmetic_eq_lem_17194, hV⟩ := core_arithmetic_eq_lem_3562 p u
  obtain ⟨q, hq⟩ := A.threeSiteGhzOrWittVar tensorPower (fun a h => hK a ((le_sup_left : _ ≤ _ ⊔ ℚ⟮ζ⟯) h)) hb matrixLinearDef_1624 aut ideal_surj_exists_lem fn X mvpoly_poly_le_of_submodule_lem hk (polynomial_rings_not_lem_24 δ ⟨hk.2.2.elim fun β h =>
    (rank_of_isUnit δ (IsUnit.of_mul_eq_one β h.2.2.1)).trans (Fintype.card_fin _), rfl, hk.2.1⟩ fx) IsPolynomialRingsIffPred48 mvpoly_poly_eq_lem_1512 f
  have := fun y θ => A.abs_ne_zero_of_mvpoly_poly_lem_22 tensorPower mvpoly_poly_tot_deg_exists_lem_44 polynomial_rings_eq_lem_6198 ideal_surj_exists_lem rep matrixLinearDef_1320 hS (fun γ h => n1 γ h Q hQ) X hb matrixLinearDef_1624.mvpolyPolySuppDef_10 ar l scheme_eq_lem_284 core_arithmetic_eq_lem_17194 hV hq (y := y) (θ := θ)
  exact (this y' θ' i' v').trans (this y θ i v).symm

end PureShimura.ArtinGaloisNs880.CoreArithmeticNs90
