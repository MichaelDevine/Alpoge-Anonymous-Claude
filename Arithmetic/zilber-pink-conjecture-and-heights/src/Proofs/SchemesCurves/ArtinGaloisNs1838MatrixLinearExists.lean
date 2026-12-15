import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 MvPolynomial
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]

theorem matrix_linear_exists_lem_22 (h : MatrixLinearNs1720 p O) (k : (polynomial_rings_eq_lem_4420 p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ i u, IsUnit u ∧ a = p ^ i * u := by
  classical
  have e : ∃ i, ¬ (p : O) ^ (i + 1) ∣ a := not_forall.1 fun u => n (witt_subspace_eq_zero_lem_8 h fun i => (pow_dvd_pow _ i.le_succ).trans (u i))
  obtain ⟨u, r⟩ : (p : O) ^ Nat.find e ∣ a := by
    cases z : Nat.find e with
    | zero => simp
    | succ i => exact not_not.1 (Nat.find_min e (z ▸ i.lt_succ_self))
  exact ⟨_, u, schemes_curves_eq_lem_502 h k fun ⟨c, q⟩ => Nat.find_spec e ⟨c, r.trans (by rw [q]; ring)⟩, r⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (h : MatrixLinearNs1720 p O) (k : (polynomial_rings_eq_lem_4420 p O).IsMaximal) : IsDomain O :=
  have : Nontrivial O := ⟨0, 1, fun u => k.ne_top ((Ideal.eq_top_iff_one _).2 (u ▸ zero_mem _))⟩
  have : NoZeroDivisors O := ⟨fun {a b} u => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, c, v, rfl⟩ := matrix_linear_exists_lem_22 h k n
    exact ((h.1.pow i).mul v.isRegular).1 (u.trans (mul_zero _).symm)⟩
  NoZeroDivisors.to_isDomain O
theorem schemes_curves_eq_of_coprime_lem_2 (h : IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A) {n : ℕ} (c : n.Coprime p) : IsUnit (n : A) := by
  obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom A)
  exact isUnit_of_mul_isUnit_right (schemes_curves_eq_lem_1380 h isUnit_one (b := r * n) ⟨-s, by simp only [eq_intCast, Int.cast_natCast] at t; linear_combination t⟩)
abbrev hasDerivDef_8 (t : Fin m → R) : MvPolynomial (Fin m) ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem schemes_curves_exists_lem_50 {t : Fin m → R} {t' : Fin m → B} {x : R →+* A} {y : B →+* A} (h : ∀ i, x (t i) = y (t' i)) : x.comp (hasDerivDef_8 t) = y.comp (hasDerivDef_8 t') :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simpa using h i
theorem coreArithmeticDef_8 (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (w : SchemesCurvesNs410 p W) (h : MatrixLinearNs1720 p R) {t : Fin m → R} (measurableDef_2 : SchemesCurvesNs418 p (hasDerivDef_8 t)) : ∃ (U : SchemesCurvesNs794 p W m) (x : R →+* U.S),
    (∀ i, x (t i) = U.t i) ∧ ∀ (A : Type) [CommRing A] (j : W →+* A) (ξ : R →+* A), IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A →
      ∃ y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j := by
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 w.2.1 w.2.2.1
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := complexAnalyticDef_134 p _ R (MvPolynomial (Fin m) W) _ w.1 h measurableDef_2 (hasDerivDef_8 X) (IsRegular.of_ne_zero (by
    rw [← map_natCast C, Ne, C_eq_zero]; exact w.2.1.1.ne_zero))
  refine ⟨⟨B, i.comp C, fun l => i (X l), h1, (show i = eval₂Hom (i.comp C) fun l => i (X l) from
    ringHom_ext (by simp) (by simp)) ▸ h2⟩, y,
    fun l => by simpa using DFunLike.congr_fun h3 (X l), fun A _ j ξ c => ?_⟩
  obtain ⟨z, ⟨a, b⟩, -⟩ := h4 A (eval₂Hom j (ξ ∘ t)) ξ c (schemes_curves_exists_lem_50 (by simp))
  exact ⟨z, b, RingHom.ext fun r => (DFunLike.congr_fun a _).trans (eval₂Hom_C _ _ r)⟩
theorem schemes_curves_prop_of_mvpoly_poly_lem_68 (el : IsIdealExistsPred70) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (w : SchemesCurvesNs410 p W) (h : MatrixLinearNs1720 p R) {t : Fin m → R} (measurableDef_2 : SchemesCurvesNs418 p (hasDerivDef_8 t)) {U : SchemesCurvesNs794 p W m} {x : R →+* U.S}
    (coreArithmeticDef_1672 : ∀ i, x (t i) = U.t i) (o : MatrixLinearNs1720 p O) (k : (polynomial_rings_eq_lem_4420 p O).IsMaximal) (y : U.S →+* O) (v : κ' → O) (𝒪 : Set ((R →+* W) × (κ' → W))) (i : ℕ)
    (H : ∀ f : MvPolynomial (R ⊕ κ') W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ f.eval₂ (.id W) (Sum.elim o.1 o.2)) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ' U.S)
    (hF : ∀ o ∈ 𝒪, ∀ z ∈ U.CoreArithmeticStepNs2, z.comp x = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := id measurableDef_2
  obtain ⟨n, a, b, e1, e2⟩ := tensor_liouville_eq_lem _ _ f f1
  choose s hs using mk_surjective (I := polynomial_rings_eq_lem_4420 p R)
  have ev : ∀ (T : Type) [CommRing T] (z : U.S →+* T) (ξ : R → T) (u : κ' → T),
      ((∑ l, C (x (s (a l))) * X (.inl (s (b l)))) ^ i * rename Sum.inr F).eval₂ z (Sum.elim ξ u) =
        (∑ l, z (x (s (a l))) * ξ (s (b l))) ^ i * F.eval₂ z u := fun T _ z ξ u => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ') O y (Sum.elim (y.comp x) v) ((fun o => (o.1 ∘ t, Sum.elim o.1 o.2)) '' 𝒪) i k (fun g u => by
    have := H (rename (Sum.elim (Sum.inl ∘ t) id) g) fun o q => (u _ ⟨o, q, rfl⟩).trans (dvd_of_eq (by
      rw [eval₂_rename]; exact congrArg (g.eval₂ _) (funext (by rintro (_ | _) <;> rfl))))
    rw [eval₂_rename] at this
    exact this.trans (dvd_of_eq (congrArg (g.eval₂ _) (funext (by rintro (l | _); exacts [congrArg y (coreArithmeticDef_1672 l), rfl]))))) _ (by
    rintro _ ⟨⟨ξ, u⟩, q, rfl⟩ z r c
    refine Dvd.dvd.trans ?_ (ev W z ξ u).symm.dvd
    by_cases d : (p : W) ∣ ∑ l, z (x (s (a l))) * ξ (s (b l))
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    have c' : (z.comp x).comp (hasDerivDef_8 t) = ξ.comp (hasDerivDef_8 t) := schemes_curves_exists_lem_50 fun l => (congrArg z (coreArithmeticDef_1672 l)).trans (congrFun c l)
    have g : ∀ (ξ : R →+* W) r, Ideal.quotientMap _ ξ (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem ξ) r = mk (polynomial_rings_eq_lem_4420 p W) (ξ (s r)) := fun ξ r => by
      rw [← Ideal.quotientMap_mk (H := PureShimura.SchemesCurvesNs588.matrix_linear_le_lem ξ), hs]
    refine (hF _ q z r ((el p _ R W _ w.1 h measurableDef_2 _ w.2.1.2 (Ideal.mem_span_singleton_self _) _ ((mk _).comp ξ) rfl).unique
      ⟨RingHom.ext fun r => ?_, c'⟩ ⟨rfl, rfl⟩)).mul_left _
    have := e2 _ (Ideal.quotientMap _ _ (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem (z.comp x))) (Ideal.quotientMap _ ξ (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem ξ))
      (Ideal.Quotient.ringHom_ext (by
        rw [RingHom.comp_assoc, RingHom.comp_assoc _ f, f2]
        exact congrArg (mk _).comp c')) (mk _ r)
    simp only [g _ (a _), g _ (b _), ← map_mul, ← map_sum] at this
    exact sub_eq_zero.1 (((schemes_curves_eq_lem_502 w.2.1 w.2.2.1 d).map (mk _)).mul_right_eq_zero.1 this))
  rw [ev] at this
  refine (IsUnit.pow i (schemes_curves_eq_lem_1380 o.2 isUnit_one ?_)).dvd_mul_left.1 this
  simpa using schemes_curves_dvd_lem_12 (y.comp x) (a := ∑ l, s (a l) * s (b l) - 1) (mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [hs] using e1)))

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N M : ℕ} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
theorem artin_galois_eq_lem_10162 (a : CoreArithmeticNs3552 e L) : SchemesCurvesNs418 p (hasDerivDef_8 a.t) := by
  obtain ⟨f, f1, f2⟩ := a.measurableDef_2
  have k : RingHom.ker (map (σ := Fin e.s.m) (Int.castRingHom (ZMod p))) = polynomial_rings_eq_lem_4420 p _ := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨f.comp (Ideal.Quotient.lift _ _ fun _ h => k.ge h), RingHom.Etale.stableUnderComposition _ f (.of_bijective
    ⟨RingHom.lift_injective_of_ker_le_ideal _ _ k.le, Ideal.Quotient.lift_surjective_of_surjective _ _
      (map_surjective _ (ZMod.ringHom_surjective _))⟩) f1, ringHom_ext' (RingHom.ext_int _ _) fun i =>
        (congrArg f (map_X _ i)).trans ((f2 i).trans (congrArg _ (eval₂Hom_X' _ _ i).symm))⟩
theorem schemes_curves_dvd_of_coprime_lem_2 {E₀} {a a' : CoreArithmeticNs3552 e (3 * M)} (r : ArtinGaloisNs2632 e E₀) (c : M.Coprime p) (h : a ∈ e.𝒜 _) (h' : a' ∈ e.𝒜 _) {j : e.W →+* A} {x x' Γ}
    (P : ArtinGaloisNs2456 e N a a' κ j x x' Γ) (i : ℕ) (f) (k : ∀ α y ξ val_fld_48 Γ', AbsVariant e N α y → CoreArithmeticNs1322 e N a a' κ α y (e.ι.comp ξ) (e.ι.comp val_fld_48) (Γ'.map e.ι) →
      (p : e.W) ^ i ∣ val e a a' (.id _) ξ val_fld_48 Γ' f) : (p : A) ^ i ∣ val e a a' j x x' Γ f := P i f fun α y _ _ _ o t => by
  obtain ⟨-, ξ, val_fld_48, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := IsMatrixLinearMemPred30 r c h h' o t
  exact (computable_dvd_lem_2 e.ι (k α y _ _ _ o t)).trans (artin_galois_eq_lem_8756 _ _ _ _ _ f).dvd
theorem abs_lt_lem_178 (w : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (IsMvpolyPolyCoeffNeZeroPred : IsLogSumNeZeroPred6) (measurableDef_2 : IsCoreArithmeticEqPred1964) (up : IsMatrixLinearEqPred2020) : IsCoreArithmeticMemPred56 :=
  schemes_curves_eq_lem_2998 IsMvpolyPolyCoeffNeZeroPred <| schemes_curves_eq_lem_2998 measurableDef_2 <| schemes_curves_eq_lem_2998 up <| abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 _ up _ measurableDef_2 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ M matrixDef_390 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c polynomial_rings_eq_of_matrix_lem_166 η g κ x _ x' Γ matrix_linear_eventually_lem_124 _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := coreArithmeticDef_8 complexAnalyticDef_134 (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a')
  obtain ⟨y₀, core_arithmetic_le_lem_1694, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := complexAnalyticDef_134 p _ _ U.S η combinatorics_graph_prop_lem_2 ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ (measurableDef_2 M matrixDef_390 c polynomial_rings_eq_of_matrix_lem_166 M matrixDef_390 a' m' η g 1 core_arithmetic_mem_lem_76 matrix_linear_eventually_lem_124) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 core_arithmetic_le_lem_1694.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : CoreArithmeticNs1920 e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        CoreArithmeticNs1920 e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have core_arithmetic_iff_lem_206 : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : CoreArithmeticNs1920 e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := schemes_curves_prop_of_mvpoly_poly_lem_68 el tensor_liouville_eq_lem cl (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : CoreArithmeticNs1920 e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ AbsVariant e N α r ∧
      CoreArithmeticNs1322 e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := schemes_curves_dvd_of_coprime_lem_2 IsMvpolyPolyCoeffNeZeroPred matrixDef_390 m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ val_fld_48 Δ s t =>
        (q (val_fld_48, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨val_fld_48, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = val_fld_48)
      refine Dvd.dvd.trans (schemes_curves_dvd_lem_10 e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c polynomial_rings_eq_of_matrix_lem_166 η g (e.ι.comp (z.comp ζ)) _ _ matrix_linear_eventually_lem_124 t.2.1
      rw [map_pow, map_natCast, artin_galois_eq_lem_8756, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (core_arithmetic_prop_lem_2022 h3 (dvd_mul_right _ _) matrix_linear_eventually_lem_124 n ?_)
      rwa [← core_arithmetic_iff_lem_206 _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, core_arithmetic_iff_lem_206] at this

def IsSchemesCurvesMemPred : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  MatrixLinearNs1720 p O → (polynomial_rings_eq_lem_4420 p O).IsMaximal → ArtinGaloisNs2456 e N a a' κ j x x' Γ → CoreArithmeticInjNs2 e a j x
theorem abs_lt_lem_214 (w : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsAbsSumLePred38) (IsMvpolyPolyCoeffNeZeroPred : IsLogSumNeZeroPred6) (nb : ConvexMeasureNs918) : IsSchemesCurvesMemPred :=
  schemes_curves_eq_lem_2998 IsMvpolyPolyCoeffNeZeroPred <| schemes_curves_eq_lem_2998 nb <| abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ M matrixDef_390 a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := coreArithmeticDef_8 complexAnalyticDef_134 (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := val_mem_lem (core_arithmetic_eq_lem_20546 w e.toLoc) sum_eq_lem_1098 o.2 k.isPrime y₀
  rw [h1.combinatoricsGraphDef_306] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using schemes_curves_prop_of_mvpoly_poly_lem_68 el tensor_liouville_eq_lem cl (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.ArtinGaloisNs2186 (e.ι.comp s.1) r E} 1 (fun F q => schemes_curves_dvd_of_coprime_lem_2 IsMvpolyPolyCoeffNeZeroPred matrixDef_390 m m' P 1 F fun α r ξ val_fld_48 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M matrixDef_390 a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim
def IsSchemesCurvesExistsPred58 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => IsPrimePrimeLtPred e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, SchemesCurvesNs752 p φ φ (RingHom.id O) →
  CoreArithmeticInjNs2 e a j x → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → ∃ (J : mvpolyPolySuppDef_14 e) (φ₀ : _) (I : matrixLinearDef_1556 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), CoreArithmeticNs3762.Lift a φ₀ ∧ CoreArithmeticNs1070 a J I.x ∧ SchemesCurvesNs752 p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem toj (w : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (un : IsPolyValExistsPred2) (nb : ConvexMeasureNs918) (hf : IsSumExistsPred8) : IsSchemesCurvesExistsPred58 :=
  schemes_curves_eq_lem_2998 nb <| schemes_curves_eq_lem_2998 hf <| abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 _ hf _ nb M matrixDef_390 a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M matrixDef_390 a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (sum_eq_lem_1098 p _ _ U (core_arithmetic_eq_lem_20546 w e.toLoc)).2.2.2.2.1 (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (det_abs_le_lem_6 y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (det_abs_le_lem_6 π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := matrix_linear_le_lem_2088
  have := o.2.1.isPrime
  obtain ⟨Q, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((polynomial_rings_eq_lem_4420 p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (schemes_curves_dvd_lem_12 v (matrix_linear_lt_lem_352 r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' combinatorics_graph_prop_lem_2 J.pad ((matrix_linear_eq_lem_9940 p _ _ V (core_arithmetic_eq_lem_20546 w e.toLoc)).1 _ _ t1) φ v Q o witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.combinatoricsGraphDef_306, ← t1.combinatoricsGraphDef_306, r2]; rfl⟩

end PureShimura.ArtinGaloisNs1838
