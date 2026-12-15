import Proofs.SchemesCurves.MatrixLinearNs1010SubmodulePred4
import Proofs.CoreArithmetic.AMatrixZmodIff
import Proofs.CoreArithmetic.CoreArithmeticNs3984PolynomialRingsEq
import Proofs.CoreArithmetic.BDetNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.A PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}

theorem convexMeasureDef_4 (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) : IsSchemesCurvesMemPred28 := fun _ _ H s => (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_260 s).elim fun c g => ⟨c + 1, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ MatrixLinearNs1452.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ MatrixLinearNs1452.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ MatrixLinearNs1452.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ MatrixLinearNs1452.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (polynomial_rings_prop_lem_392 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          MatrixLinearNs1452.matrix_surj_le_lem (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
theorem propIndicator (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : AbelianHeightsStruct196) (combinatoricsGraphDef_234 : CoreArithmeticNs3962) : ComplexAnalyticStruct := fun D s _ H p _ _ _ _ e σ hp h3 h q ⟨f1, f2, _⟩ => by
  have := Fact.mk hp
  obtain ⟨S, s1, -⟩ := B.SchemesCurvesStruct118 (L.det_ne_zero_lem_14 D.mem) (e ▸ σ.matrix_linear_mem_lem_2370) f1 f2
  exact (B.matrix_linear_exists_of_matrix_lem_22 s1 f2 (B.submodule_iff_of_lin_indep_lem.1 (B.core_arithmetic_mem_lem_1298 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (coprime_lt_lem_4 h q)))).imp fun _ v => ⟨B.polynomial_rings_le_lem_1670 combinatoricsGraphDef_234 σ (e ▸ v.1), v.2⟩
theorem core_arithmetic_eq_lem_21380 (h : ∀ A, (∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y (submoduleDef_248 A)) → α *ᵥ submoduleDef_248 A = submoduleDef_248 A) : zmodDef_386 D α := fun a t => by
  obtain ⟨b, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose A e using e
  have e' : submoduleDef_248 A = (b.1 : ℚ) • a := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  have := h A fun y m => by
    rw [MatrixLinearNs806.CoreArithmeticNs3214, e', show matrix_linear_prop_of_prime_lem_26 ((b.1 : ℚ) • a) = (b.1 : ℝ) • matrix_linear_prop_of_prime_lem_26 a from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26], mulVec_smul, t y m, smul_zero]
  rw [e', mulVec_smul] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)) this
theorem coreArithmeticDef_1202 {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : y ∈ D.X) : C.SchemesCurvesNs244 (.refl ℂ) y (arithmeticAction γ y) fun _ => γ.1 :=
  (C.one y h _ _).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩
theorem core_arithmetic_eq_lem_13380 : IsSchemesCurvesMemPred24 := fun D C => have X := mem_connectedComponentIn D.mem
  ⟨fun γ g => core_arithmetic_eq_lem_21380 fun A t => funext fun i => ((Int.castRingHom ℚ).map_mulVec _ A i).symm.trans (congrArg Int.cast (sub_eq_zero.1
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((C.wf _ _ _ _ (coreArithmeticDef_1202 g X)).2.2.2.2 _ (Nat.succ_pos _) A).2 t i) (Nat.lt_succ_self _)))),
  fun s y E d d' α β f h h' t t' q => mulVec_injective (funext fun x => by
    by_contra n
    rw [← sub_eq_zero] at n
    set w := α *ᵥ x - β *ᵥ x with hw
    have m : ∀ α : CoreArithmeticNs1920 D.n ℚ, Rat.castHom ℂ ∘ (α *ᵥ x) = coeff_deg_sum_mem_lem α *ᵥ (Rat.castHom ℂ ∘ x) := fun α => (linear_recurrence_eq_lem_50 _ α x).symm
    have z : ∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y w := fun y c => funext fun i => Complex.ofReal_injective (by
      have := congrFun ((f.2.2.1 (Rat.castHom ℂ ∘ (α *ᵥ x) - Rat.castHom ℂ ∘ (β *ᵥ x))).1 (by
        rw [m, m, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show E * coeff_deg_sum_mem_lem α = E * coeff_deg_sum_mem_lem β from q, sub_self]) y c) i
      simpa [PolynomialRingsNs280.artinGaloisDef_152, ad, mulVec, dotProduct, Matrix.sum_apply, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, w] using this)
    have k : ∀ {d α}, ArtinGaloisNs3002 D D d α → zmodDef_386 D α → (α *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w := fun {_ α} h t => by
      conv_lhs => rw [← t w z, ← vecMul_transpose α x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.2.1.1 (core_arithmetic_eq_lem_13728 h)]
    have o : w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w = 0 := (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((k h t).trans (k h' t').symm))
    have := D.mem.2.dotProduct_mulVec_pos (x := matrix_linear_prop_of_prime_lem_26 w) fun c => n (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ X, mulVec_zero, smul_zero, add_zero, one_mulVec,
      dotProduct_neg, neg_pos] at this
    exact this.ne (by simpa [mulVec, dotProduct, matrix_linear_mem_lem_2370, matrix_linear_prop_of_prime_lem_26] using congrArg (Rat.cast : ℚ → ℝ) o))⟩
theorem core_arithmetic_mem_lem_86 : IsSchemesCurvesMemPred14 := fun D C p v α y X γ g h σ y' u f m M j c => by
  have x : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, arithmeticAction γ y ∈ D.X := fun γ g y X => core_arithmetic_eq_lem_4192 γ y ▸ (matrix_linear_mem_lem_924 g).2.1.2 y X
  obtain ⟨γ₁, g₁, a, ⟨k, A, b⟩, o⟩ := h σ y' _ f (C.mul _ _ _ _ _ _ _ (coreArithmeticDef_1202 (inv_mem g) (x γ g y X)) ((matrix_linear_eq_lem_4446 γ y).symm ▸ m)) M j c
  have e : ∀ U, matrixMatrixDef_106 γ₁.1 * (α * matrixMatrixDef_106 γ.1) - matrixMatrixDef_106 U = (matrixMatrixDef_106 γ₁.1 * α - matrixMatrixDef_106 (U * γ⁻¹.1)) * matrixMatrixDef_106 γ.1 := fun U => by
    rw [sub_mul, ← matrix_eq_lem_1324, Units.inv_mul_cancel_right, mul_assoc]
  refine ⟨γ₁, g₁, ((core_arithmetic_eq_lem_9512 α _ y).trans (congrArg _ (core_arithmetic_eq_lem_4192 γ y))).symm ▸ a, ⟨k, A * γ.1, (congrArg _ (e _)).trans ?_⟩, fun z i t => ?_⟩
  · exact (smul_mul_assoc _ _ _).symm.trans ((congrArg (· * _) b).trans ((smul_mul_assoc _ _ _).trans (congrArg _ (matrix_eq_lem_1324 _ _).symm)))
  · rw [show CoreArithmeticNs3762.matrixMatrixDef_106 γ₁.1 * (α * CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) - CoreArithmeticNs3762.matrixMatrixDef_106 (u _) = _ from e _, matrix_eq_lem_2252, ← mulVec_mulVec]
    refine o _ (fun i' => show ∑ l, coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1) i' l * z l ∈ v.V from sum_mem fun l _ => mul_mem (by simp [matrixMatrixDef_106]) (i l)) fun y X => ?_
    have := congrArg (· *ᵥ z) (B.artin_galois_eq_lem_9362 (Rat.castHom ℂ) (matrix_linear_mem_lem_924 g).2.1.1 (mvpoly_poly_eq_lem_10 (arithmeticAction γ⁻¹ y)))
    simp only [← mulVec_mulVec, show ad D.L ℂ _ *ᵥ z = 0 from t _ (x _ (inv_mem g) y X), mulVec_zero] at this
    rw [← matrix_linear_eq_lem_4446 γ⁻¹ y, inv_inv, PolynomialRingsNs280.artinGaloisDef_152]
    refine (congrArg (ad D.L ℂ · *ᵥ _) (funext fun i => ?_)).trans this.symm
    simp [mvpoly_poly_eq_lem_10, arithmeticAction, submoduleDef_162, mulVec, dotProduct]
variable [Fact p.Prime] (h3 : 3 < p)
include h3
omit h3 in
theorem core_arithmetic_eq_lem_20182 (m : C.SchemesCurvesNs244 σ y y' u) : ∃ a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), MatrixLinearNs2860 u a :=
  convexMeasureDef_2 combinatorics_graph_prop_lem_2 (fun M => matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (u M))) fun M M' c _ d => core_arithmetic_eq_lem_21358 ((C.wf _ _ _ _ m).2.2.2.1 M M' c d)
theorem core_arithmetic_eq_lem_12128 (m : C.SchemesCurvesNs244 σ y y' u) (l : MatrixLinearNs2860 u (matrix_linear_prop_lem_860 p β)) : zmodDef_386 D β := core_arithmetic_eq_lem_21380 fun A t => funext fun i =>
  have k : MatrixLinearNs2860 (fun _ => of fun i _ => A i) (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (of fun i _ => A i))) := fun _ _ _ => artin_galois_eq_lem_6518
  congrFun₂ (core_arithmetic_eq_lem_23236 ((matrix_eq_lem_1392 _ _).trans (core_arithmetic_eq_lem_17914 h3 (core_arithmetic_eq_lem_13356 l k)
    (core_arithmetic_eq_lem_5414 k fun N n i _ => ((C.wf _ _ _ _ m).2.2.2.2 N n A).2 t i)))) i i
omit h3 in
theorem core_arithmetic_exists_of_coprime_lem (c : d.Coprime p) (l : MatrixLinearNs2860 u (matrix_linear_prop_lem_860 p β)) (h : ∃ A, matrixMatrixDef_106 A = ((d * p * d : ℕ) : ℚ) • β) : ∃ A, matrixMatrixDef_106 A = (p : ℚ) • β := by
  obtain ⟨k, A, e⟩ := polynomial_rings_prop_of_abs_lem_30 one_pos (l 1 one_pos (Nat.coprime_one_left p))
  obtain ⟨B, b⟩ := h
  obtain ⟨s, t, q⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right k)
  refine ⟨s • B + (t * p) • ((p : ℤ) ^ k • u 1 - A), Matrix.ext fun i j => ?_⟩
  have e := congrFun₂ e i j
  have b := congrFun₂ b i j
  have q := congrArg (Int.cast : ℤ → ℚ) q
  simp only [matrixMatrixDef_106, map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e b ⊢
  push_cast at e b q ⊢
  linear_combination s * b + t * p * e + p * β i j * q
omit h3
omit [Fact p.Prime] in
theorem abelian_heights_le_lem_94 (fn : IsZetaLseriesExistsPred2) : IsAbsExistsPred366 := fun D C p v r m c 𝔱 δ σ u hp h3 s hd f fx mk => by
  have := Fact.mk hp
  have l : MatrixLinearNs2860 u (matrix_linear_prop_lem_860 p δ) := fun M M0 k => by
    obtain ⟨γ, g, a, b, -⟩ := s.polynomial_rings_prop_of_mvpoly_poly_lem_702.1 σ c u f mk M 0 k
    rw [fx] at a
    have t := matrix_linear_eq_lem_278 (fun _ => core_arithmetic_eq_lem_18032 (u (3 * M))) (matrix_eq_of_prime_lem_30 (inv_mem (((s.tower M 0 k).1 c c (matrix_linear_eq_lem_13062 (matrix_linear_mem_lem_586 (matrix_linear_eq_lem_13726 a)))).2 γ g a).1) hp)
    have t' := matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ⁻¹) (core_arithmetic_eq_of_prime_lem_62 hp b)
    rw [← matrix_eq_lem_1392, ← mul_assoc, ← show submoduleDef_162 _ = _ * CoreArithmeticNs3762.matrixMatrixDef_106 _ from core_arithmetic_eq_lem_18252 _ γ, inv_mul_cancel, coprime_exists_lem_22, one_mul] at t'
    rw [one_mul] at t
    exact core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21358 ((C.wf _ _ _ _ mk).2.2.2.1 M (3 * M) (by omega) (Dvd.intro_left 3 rfl)))
      (matrix_linear_eq_lem_3248 (Dvd.intro_left 3 rfl) (matrix_eq_lem_450 (core_arithmetic_dvd_lem_168 t' t)))
  refine ⟨core_arithmetic_eq_lem_12128 h3 mk l, fun d α k hk => ?_⟩
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := complex_analytic_iff_lem_66.1 hk
  obtain ⟨z, u', m', -⟩ := (C.ex 3 σ three_pos dvd_rfl (s.fix σ (.inl f)).1).1 _ (h1.2 c (C.wf _ _ _ _ mk).1)
  obtain ⟨a, l'⟩ := core_arithmetic_eq_lem_20182 (p := p) m'
  obtain ⟨α', g, t, rfl⟩ := fn D D C C σ α c c z u u' h1 mk m'
  obtain ⟨β', g', t', -⟩ := fn D D C C σ α⁻¹ _ _ c u' u h2 m' (show C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α⁻¹ (mvpoly_poly_eq_lem_4 α c)) c u by
    rwa [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 hk, matrix_linear_ne_zero_lem_240])
  have q := core_arithmetic_eq_lem_12478 h3 t l l'
  have i : β' * α' = 1 := core_arithmetic_eq_lem_23236 (matrix_linear_exists_lem_978 h3 (prime_mem_lem_40 hd) (by
    rw [matrix_eq_lem_1392, mul_assoc, q, ← mul_assoc, core_arithmetic_eq_lem_12478 h3 t' l' l, mul_assoc, core_arithmetic_eq_lem_19636 hk, convex_measure_eq_lem_3208, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  have hk' := complex_analytic_iff_lem_66.2 ⟨d0, mul_eq_one_comm.1 i, g, g', matrix_linear_exists_lem_1246 t mk h4, matrix_linear_exists_lem_1246 t' m' h5⟩
  obtain rfl : matrix_linear_prop_lem_860 p (α' * δ * α⁻¹) = a := by rw [matrix_eq_lem_1392, matrix_eq_lem_1392, q, mul_assoc, core_arithmetic_eq_lem_19198 hk, mul_one]
  have hb := complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 hk' hd) (core_arithmetic_eq_lem_25606 hk)
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := complex_analytic_iff_lem_66.1 hb
  obtain ⟨w, submodule_eq_lem_196, hw⟩ := C.inv _ _ _ _ m'
  obtain ⟨b, lb⟩ := core_arithmetic_eq_lem_20182 (p := p) submodule_eq_lem_196
  obtain rfl : b = _ := (inv_eq_left_inv (core_arithmetic_eq_lem_17914 h3 (core_arithmetic_eq_lem_13356 lb l') fun M M0 _ => by
    rw [← convex_measure_eq_lem_3208, ← matrix_eq_lem_350]; exact core_arithmetic_eq_lem_21358 (hw M M0))).symm.trans (norm_lt_lem_98 hb)
  have e : α' * δ * α⁻¹ * α = α' * δ := by rw [mul_assoc, core_arithmetic_eq_lem_21856 hk, mul_one]
  exact ⟨α', _, u', hk', m', t, e, ⟨complex_analytic_iff_lem_66.2 ⟨hp.pos, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, core_arithmetic_exists_of_coprime_lem k l' polynomial_rings_exists_lem_690, core_arithmetic_exists_of_coprime_lem k lb core_arithmetic_le_lem_4402⟩, matrix_eq_lem_350 ▸ polynomial_rings_prop_of_abs_lem_30 three_pos
    (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (l' 3 three_pos (matrix_linear_eq_lem_12938 h3))) (core_arithmetic_eq_lem_21358 (C.wf _ _ _ _ m').2.2.1)), d, α, α', k, hk, hk', e⟩, core_arithmetic_eq_lem_12128 h3 m' l'⟩

end PureShimura.MatrixLinearNs1010
