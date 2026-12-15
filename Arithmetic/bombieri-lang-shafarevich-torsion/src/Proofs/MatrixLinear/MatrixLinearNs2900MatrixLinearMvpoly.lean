import Proofs.WittSubspace.ArtinGaloisNs928ArtinGaloisNs2818
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.PolynomialRingsNs818Matrix8
import Proofs.MatrixLinear.ArtinGaloisNs1114PolynomialRingsMvpoly
import Proofs.MatrixLinear.ValProdEq308
set_option autoImplicit false

namespace ArtinGaloisNs928.MatrixLinearNs2900
open MvPolynomial IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J MatrixLinearNs2160.Val ArtinGaloisNs3042 UniformBounds UniformBounds.MatrixLinearNs176
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem matrix_linear_prop_of_mvpoly_poly_lem_398 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : UniformBounds.ArtinGaloisNs1316 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (matrixLinearDef_936 : g ≠ 0)
    {ι : Type} [Fintype ι] {τ : ι → K} (G : ∀ O, MatrixLinearRingNs4 k O → ∃ i, ArtinGaloisNs1958 D O m g (O.valuation (τ i))) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (matrix_det_prod_eq_lem_42 D' u) ^ m * valDef_34 U (algebraMap K L ∘ τ) := by
  obtain ⟨R, artinGaloisDef_1580, submodule_iff_lem_122⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, submodule_iff_lem_122 i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : ArtinGaloisNs k R := fg_top_iff.2 (.comp k K R)
  have e := PolynomialRingsNs818.val_mem_lem_58 (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := PolynomialRingsNs818.propIndicator (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨IsConvexMeasureLePred102, -, -, -, j, -⟩ := val_abs_ne_zero_lem_4 k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (matrixLinearDef_1116 k R fg _ v tb).1.exists
  obtain ⟨i, w, h_mem_hyp_434, h⟩ := G _ ⟨GT.MatrixLinearNs1344.val_exists_of_mvpoly_poly_lem (K := K) _ IsConvexMeasureLePred102.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ IsConvexMeasureLePred102.2 c⟩
  rw [← map_pow, ← map_mul] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (τ i * IsDerivExistsPred14 D w ^ m)) := (e _ _).1 ((PolynomialRingsNs818.val_mem_lem_58 (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 h_mem_hyp_434)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (IsDerivExistsPred14 D w)) = U.valuation (matrix_det_prod_eq_lem_42 D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(schemes_curves_eq_lem_1144 c w).symm.trans (matrix_det_eq_lem_118 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), PolynomialRingsNs818.matrix_det_prod_ne_zero_lem (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_mul, map_mul, map_pow, map_pow, t] at h'
  have z0 := ((matrix_linear_iff_lem_1166 ((map_ne_zero _).2 matrixLinearDef_936)).trans_le h').ne'
  exact h'.trans_lt ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    (right_ne_zero_of_mul z0)))) l) zero_le m0.ne') (zero_lt_iff.2 (left_ne_zero_of_mul z0))).trans_le
      ((mul_comm _ _).trans_le (mul_le_mul' le_rfl (UniformBounds.val_le_lem_300 U (algebraMap K L ∘ τ) i))))

theorem matrix_linear_eq_lem_4280 (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_exists_lem_172 : IsCardValIffPred) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : UniformBounds.ArtinGaloisNs1316 z D) (m0 : 0 < m) (O : ValuationSubring K) (o : Over k O)
    (G : ∀ V, O ≤ V → MatrixLinearRingNs4 k V → ArtinGaloisNs1958 D V m g 1) (st : g ≠ 0 → ∀ V, O ≤ V → V ≠ ⊤ → ∃ h, V.valuation g < V.valuation (matrix_det_prod_eq_lem_42 D h ^ m)) : ArtinGaloisNs1958 D O m g 1 := by
  by_cases matrixLinearDef_936 : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [matrixLinearDef_936]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show IsDerivExistsPred14 D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := matrix_linear_exists_lem_8 f.tb o ne
  obtain ⟨V, le, mvpoly_poly_eq_lem_1152, submoduleDef_184⟩ := t.matrix_linear_exists_lem_612
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * matrix_det_prod_eq_lem_42 D h) ^ m from h.elim fun a h => h.elim fun h l => PolynomialRingsNs818.coreArithmeticDef_826 submoduleDef_184 m0 matrixLinearDef_936 l.1 l.2
  by_cases c : ∃ π, MatrixLinearNs1134 V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have IsConvexMeasureLePred102 : MatrixLinearRingNs4 k V := ⟨PolynomialRingsNs818.val_exists_of_mvpoly_poly_lem V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((submoduleDef_184 π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        PolynomialRingsNs818.tensorPower V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((val_le_lem_4 V fun e => x0 (Subtype.ext e)).2 (le ((val_le_lem_4 O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, val_iff_lem_160, un⟩ := val_iff_lem_404 k K f.fg _ z D f V IsConvexMeasureLePred102
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, artinGaloisDef_1218, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (matrix_linear_iff_lem_1166 p0)] at h
      rw [PolynomialRingsNs818.matrix_det_prod_ne_zero_lem (PolynomialRingsNs818.tendstoDef_18 ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => artinGaloisDef_1218 i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((val_exists_lem_172 k K f.fg _ z D f V IsConvexMeasureLePred102).2.1 u i m g 1 val_iff_lem_160 un).1 (G V le IsConvexMeasureLePred102)
      rw [one_mul, PolynomialRingsNs818.matrix_det_prod_ne_zero_lem val_iff_lem_160.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le val_iff_lem_160.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (val_abs_ne_zero_lem_4 k K f.fg _ V u i val_iff_lem_160).2.1 j))
  · obtain ⟨h, l⟩ := st matrixLinearDef_936 V le mvpoly_poly_eq_lem_1152
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := PolynomialRingsNs818.artin_galois_exists_lem_8 V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero matrixLinearDef_936 ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem val_exists_lem_158 [IsAlgClosed L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {O : ValuationSubring K} {D : Fin n → Derivation k K K}
    {D' : Fin n → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (h : ∀ U : ValuationSubring L, (U.valuation.comap (algebraMap K L)).IsEquiv O.valuation → Over k U → U ≠ ⊤ →
      ∃ ζ, matrix_det_prod_eq_lem_42 D' ζ ≠ 0 ∧ U.valuation (algebraMap K L g) < U.valuation (matrix_det_prod_eq_lem_42 D' ζ) ^ m) (o : Over k O) (ne : O ≠ ⊤) :
    ∃ h, O.valuation g < O.valuation (matrix_det_prod_eq_lem_42 D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨U, e⟩ := val_eq_lem_228 (algebraMap K L) O.valuation
  have polynomial_rings_mem_lem_312 : ∀ x, algebraMap K L x ∈ U ↔ x ∈ O := fun x => (U.valuation_le_one_iff _).symm.trans (e.le_one_iff_le_one.trans (O.valuation_le_one_iff _))
  have o' : ∀ c, algebraMap k L c ∈ U := fun c => IsScalarTower.algebraMap_apply k K L c ▸ (polynomial_rings_mem_lem_312 _).2 (o c)
  obtain ⟨ζ, z, l⟩ := h U e o' fun t => ne (eq_top_iff.2 fun x _ => (polynomial_rings_mem_lem_312 x).1 (t.ge (ValuationSubring.mem_top _)))
  obtain ⟨h, -, l'⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 (O := U) (T := (univ : Set K)) (fun a => matrixDef_2 D' (algebraMap K L a)) (matrixDef_2 D' ∘ ζ) (fun i => core_arithmetic_prop_of_prime_lem_8 (K := K)
    (fun m => by simpa using o' (m : k)⁻¹) (fun a => Submodule.subset_span ⟨a, trivial, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic (ζ i))) z
  refine ⟨h, e.lt_iff_lt.1 (l.trans_le ((pow_le_pow_left' (l'.trans_eq (congrArg _ ?_)) m).trans_eq (map_pow (U.valuation.comap (algebraMap K L)) _ m).symm))⟩
  exact (congrArg _ (Matrix.ext fun i a => (congrArg (· / _) (c a _)).trans (map_div₀ _ _ _).symm)).trans ((algebraMap K L).map_det _).symm

theorem val_exists_lem_6 {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K} (f : UniformBounds.ArtinGaloisNs1316 z D) (m0 : 0 < m) {ι : Type} [Fintype ι] (τ : ι → K)
    (r : ∀ D' : Fin (n + 1) → Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ b a, D' b (algebraMap K _ a) = algebraMap K _ (D b a)) →
      ∀ U u, MatrixLinearNs2160.ArtinGaloisNs1114 k U u → U.valuation (algebraMap K _ g) < U.valuation (matrix_det_prod_eq_lem_42 D' u) ^ m * valDef_34 U (algebraMap K _ ∘ τ))
    {O : ValuationSubring K} (o : Over k O) (ne : O ≠ ⊤) {b : K} (hb : ∀ i, O.valuation (τ i) ≤ O.valuation b) :
    ∃ h, O.valuation (g / b) < O.valuation (matrix_det_prod_eq_lem_42 D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose D' c using fun b => schemes_curves_eq_of_separable_lem (L := AlgebraicClosure K) (D b)
  obtain ⟨l, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine val_exists_lem_158 c (fun U e coreArithmeticDef_426 wittSubspaceDef_592 => ?_) o ne
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) g) m0
  have cr : MatrixLinearNs2160.SchemesCurvesNs954 k D' (algebraMap K _ ∘ z) := ⟨f.tb.algebraMap_comp, fun a b => (c a _).trans (by rw [f.dual]; split_ifs <;> simp)⟩
  obtain ⟨ζ, hz, w⟩ := MatrixLinearNs2160.ArtinGaloisNs1114.polynomial_rings_prop_of_mvpoly_poly_lem_814 k _ n D' _ cr γ m l (algebraMap K _ ∘ τ ∘ ε.symm) m0 (fun W u a => by
    rw [← map_pow, hγ, prod_eq_lem_308]
    exact (r D' c W u a).trans_le (mul_le_mul' le_rfl (Finset.sup_le fun i _ => by simpa using UniformBounds.val_le_lem_300 W (algebraMap K _ ∘ τ ∘ ε.symm) (ε i)))) U coreArithmeticDef_426 wittSubspaceDef_592
  have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
  refine ⟨ζ, (prod_eq_lem_22 cr hz).trans_ne (inv_ne_zero p), ?_⟩
  replace w : _ < U.valuation (algebraMap K _ b) := w.trans_le (Finset.sup_le fun i _ => (e _ _).2 (hb _))
  rw [map_mul, mul_pow, ← map_pow, hγ] at w
  rwa [prod_eq_lem_22 cr hz, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (matrix_linear_iff_lem_1166 p) m), map_div₀, map_div₀, div_mul_eq_mul_div, div_lt_one₀ (zero_le.trans_lt w)]

theorem matrix_linear_eq_lem_3268 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : ArtinGaloisNs928.IsWittSubspaceMemPred8 := by
  intro k K _ _ _ _ n z D cd m m0 ι _ s c g G O o matrix_linear_le_lem_1054
  have f : UniformBounds.ArtinGaloisNs1316 z D := ⟨cd.1, cd.2.1, fun a b => (congrFun₂ cd.2.2 a b).trans Matrix.one_apply⟩
  refine matrix_linear_eq_lem_4280 val_abs_ne_zero_lem_4 val_iff_lem_404 val_exists_lem_172 f m0 O o (fun V le d => (G V d).mono (pow_le_one' (val_iff_lem_104 le_rfl fun i => (V.valuation_le_one_iff _).2 (le (matrix_linear_le_lem_1054 i))) c)) fun matrixLinearDef_936 V le ne => ?_
  have o' : Over k V := fun c => le (o c)
  cases n with
  | zero => exact (ne (eq_top_iff.2 fun x _ => PolynomialRingsNs818.mvpoly_poly_exists_of_ideal_prime_lem V o' ((f.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
  | succ n =>
    rw [← div_one g]
    refine val_exists_lem_6 f m0 (fun i : Option ι => i.elim 1 s ^ c) (fun D' e U u a => matrix_linear_prop_of_mvpoly_poly_lem_398 matrixLinearDef_1116 val_abs_ne_zero_lem_4 f e m0 matrixLinearDef_936 (fun W d => ?_) U u a.2.1 a.2.2.1 a.2.2.2) o' ne fun i => ?_
    · obtain ⟨β, h, -, e⟩ := val_exists_lem_122 s W
      obtain ⟨i, rfl⟩ : ∃ i : Option ι, i.elim 1 s = β := h.elim (fun h => ⟨none, h.symm⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
      exact ⟨i, (G W d).mono (by rw [map_pow, e])⟩
    · rw [map_one, V.valuation_le_one_iff]
      exact pow_mem (by cases i; exacts [one_mem V, le (matrix_linear_le_lem_1054 _)]) c

end ArtinGaloisNs928.MatrixLinearNs2900
