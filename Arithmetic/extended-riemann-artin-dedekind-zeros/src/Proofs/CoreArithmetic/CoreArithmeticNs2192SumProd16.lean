module

public import Proofs.ConvexMeasure.FieldSumExists126
public import Proofs.CoreArithmetic.FieldZmodEqInj

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinDedekindLSeries.CoreArithmeticNs2870.CoreArithmeticNs2192
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def sumProdDef_16 : ℕ := ∑ k ∈ Finset.range G.n, (G.q₀ : ℕ) ^ ((2 * G.e - 1) * k)

def mvpolyPolyMvpolyDef_106 : ℕ := 2 * G.e * G.n - G.n

theorem inj_le_lem_42 : G.n ≤ 2 * G.e * G.n := by
  have := G.abs_le_lem_1178
  nlinarith

theorem core_arithmetic_eq_lem_18940 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    G.artinGaloisDef_44 = (((G.q₀ : ℕ) ^ G.n * sumProdDef_16 G : ℕ) : 𝓞 L) := by
  unfold CoreArithmeticNs3528.artinGaloisDef_44 CoreArithmeticNs3528.prodDef_2 sumProdDef_16
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hπ, Finset.prod_const, Nat.card_Ico]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (2 * G.e - 1) * k = 2 * G.e * k - k := by rw [Nat.sub_mul, one_mul]
  have h2 : k ≤ 2 * G.e * k := by have := G.abs_le_lem_1178; nlinarith
  rw [h1]
  generalize 2 * G.e * k = A at *
  omega

theorem coprime_exists_lem_24 (hn : 0 < G.n) : Nat.Coprime (sumProdDef_16 G) (G.q₀ : ℕ) := by
  unfold sumProdDef_16
  obtain ⟨n', hn'⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', mul_zero, pow_zero]
  have hd : ∀ k ∈ Finset.range n', (G.q₀ : ℕ) ∣ (G.q₀ : ℕ) ^ ((2 * G.e - 1) * (k + 1)) := fun k _ => by
    have : 1 ≤ (2 * G.e - 1) * (k + 1) := by
      have := G.abs_le_lem_1178
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_pow_self _ (by omega)
  obtain ⟨Y, hY⟩ := Finset.dvd_sum hd
  rw [hY, add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem convex_measure_iff_lem_252 : G.S = (G.q₀ : ℕ) ^ G.n * (G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G := by
  unfold CoreArithmeticNs3528.S mvpolyPolyMvpolyDef_106
  rw [← pow_add]
  congr 1
  have := inj_le_lem_42 G
  omega

theorem core_arithmetic_eq_lem_19106 : G.M 0 = (G.q₀ : ℕ) ^ G.n * ((G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G * G.B₀) := by
  unfold CoreArithmeticNs3528.M
  rw [Nat.sub_zero, ← mul_assoc, ← pow_add]
  congr 2
  have := inj_le_lem_42 G
  unfold mvpolyPolyMvpolyDef_106
  omega

theorem core_arithmetic_eq_lem_6778 {M' : ℕ} (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') : M' = (G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G * G.B₀ := by
  have h := (core_arithmetic_eq_lem_19106 G).symm.trans hM
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos G.q₀.2.pos _) h).symm

def sumDef_628 (x : ∀ k : ℕ, convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) (d : D) : ℕ :=
  ∑ k ∈ Finset.range G.n, G.s ^ k * (x k d).val

theorem core_arithmetic_eq_lem_18410 (ω : towerBound) (d : D) :
    b.repr (CoreArithmeticNs562.lam G ω) d = (sumDef_628 G (fun k => G.X k ω) d : ℤ) := by
  unfold CoreArithmeticNs562.lam sumDef_628
  rw [map_sum, Nat.cast_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (G.s : 𝓞 L) ^ k * core_arithmetic_iff_lem_206 b (G.X k ω) = ((G.s ^ k : ℕ) : ℤ) • core_arithmetic_iff_lem_206 b (G.X k ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, artin_galois_eq_lem_6138]
  push_cast
  ring

theorem zmod_eq_lem_2 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (j : ℕ) (ω : towerBound) (d : D) :
    CoreArithmeticNs562.top G j ω d = ((sumDef_628 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * sumProdDef_16 G * (G.CoreArithmeticNs286 j ω d).val +
      G.S * (G.MatrixLinearNs332 j ω d).val : ℕ) : ZMod (G.M 0)) := by
  unfold CoreArithmeticNs562.top zmodDef_370
  rw [core_arithmetic_eq_lem_18940 G hπ]
  have e1 : (((G.q₀ : ℕ) ^ G.n * sumProdDef_16 G : ℕ) : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω) =
      (((G.q₀ : ℕ) ^ G.n * sumProdDef_16 G : ℕ) : ℤ) • core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have e2 : (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω) = ((G.S : ℕ) : ℤ) • core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, e2, map_add, map_add, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, artin_galois_eq_lem_6138, core_arithmetic_eq_lem_18410]
  push_cast
  ring

def polynomialRingsDef_244 (x : ∀ k : ℕ, convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n) :=
  fun d => (sumDef_628 G x d : ZMod ((G.q₀ : ℕ) ^ G.n))

def mvpoly_poly_coeff_le_lem_92 (M' : ℕ) (x : ∀ k : ℕ, convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) : convexMeasureDef_696 D M' :=
  fun d => ((sumDef_628 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')

def coreArithmeticDef_2404 (M' : ℕ) (r : convexMeasureDef_696 D G.PolynomialRingsNs134) (z : convexMeasureDef_696 D G.B₀) : convexMeasureDef_696 D M' :=
  fun d => ((sumProdDef_16 G * (r d).val + (G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G * (z d).val : ℕ) : ZMod M')

theorem zmod_eq_lem_168 (Q B x w : ℕ) :
    (((x % Q + Q * (w % B)) : ℕ) : ZMod (Q * B)) = ((x % Q + Q * w : ℕ) : ZMod (Q * B)) := by
  have hw := Nat.mod_add_div w B
  conv_rhs => rw [← hw]
  push_cast
  rw [show (Q : ZMod (Q * B)) * ((w % B : ℕ) + (B : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B))) =
      (Q : ZMod (Q * B)) * ((w % B : ℕ) : ZMod (Q * B)) + ((Q * B : ℕ) : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

theorem core_arithmetic_eq_lem_15472 (hn : 0 < G.n) {M' : ℕ} [NeZero M'] (hM' : (G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G * G.B₀ = M')
    {R : towerBound → convexMeasureDef_696 D G.PolynomialRingsNs134} {Z : towerBound → convexMeasureDef_696 D G.B₀} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 R Z)) :
    MatrixLinearNs1134 (fun ω => coreArithmeticDef_2404 G M' (R ω) (Z ω)) := by
  classical
  obtain ⟨hR, IsConvexMeasureExistsPred82, h_step_hyp_47912⟩ := convex_measure_iff_lem_102.mp h
  haveI : NeZero ((G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  set Q := (G.q₀ : ℕ) ^ mvpolyPolyMvpolyDef_106 G with hQ
  have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 h_step_hyp_47912.symm fun r : convexMeasureDef_696 D G.PolynomialRingsNs134 =>
    Equiv.addRight (fun d => ((sumProdDef_16 G * (r d).val / Q : ℕ) : ZMod G.B₀))
  have hdvd : Q ∣ G.PolynomialRingsNs134 := by
    unfold CoreArithmeticNs3528.PolynomialRingsNs134
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by unfold mvpolyPolyMvpolyDef_106; omega)) _
  have hcop : Nat.Coprime (sumProdDef_16 G) Q := (coprime_exists_lem_24 G hn).pow_right _
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime (sumProdDef_16 G) hcop
  let φ : convexMeasureDef_696 D G.PolynomialRingsNs134 →+ convexMeasureDef_696 D Q :=
    { toFun := fun r d => (sumProdDef_16 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (r d)
      map_zero' := by funext d; simp
      map_add' := fun r r' => by funext d; simp only [Pi.add_apply, map_add, mul_add] }
  have h_surj_hyp_32 : Function.Surjective φ := by
    intro y
    have hs : Function.Surjective (ZMod.castHom hdvd (ZMod Q)) := ZMod.ringHom_surjective _
    refine ⟨fun d => (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose, funext fun d => ?_⟩
    show (sumProdDef_16 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose = y d
    rw [(hs _).choose_spec, ← mul_assoc]
    have hu : (u : ZMod Q) = (sumProdDef_16 G : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    rw [← hu, Units.mul_inv, one_mul]
  have hlo : MatrixLinearNs1134 (fun ω => φ (R ω)) := hR.comp (convex_measure_prop_of_surj_lem_8 φ h_surj_hyp_32)
  have hind : Indep (fun ω => φ (R ω)) (fun ω => Equiv.addRight
      (fun d => ((sumProdDef_16 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) :=
    h_coeff_eq_hyp_48.2.symm.mono (fun ω ω' e => congrArg φ e) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_18170 := convex_measure_iff_lem_102.mpr ⟨hlo, h_coeff_eq_hyp_48.1, hind⟩
  have hu := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 (CoreArithmeticNs1058.coreArithmeticDef_788 Q G.B₀ M' hM')
  have heq : (fun ω => coreArithmeticDef_2404 G M' (R ω) (Z ω)) = fun ω => CoreArithmeticNs1058.coreArithmeticDef_788 Q G.B₀ M' hM'
      (φ (R ω), Equiv.addRight (fun d => ((sumProdDef_16 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) := by
    funext ω
    funext d
    rw [CoreArithmeticNs1058.zmod_eq_lem_994]
    dsimp only
    have h1 : φ (R ω) d = ((sumProdDef_16 G * (R ω d).val : ℕ) : ZMod Q) := by
      show (sumProdDef_16 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (R ω d) = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      push_cast
      ring
    have h2 : (Equiv.addRight (fun d => ((sumProdDef_16 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) d =
        (((Z ω d).val + sumProdDef_16 G * (R ω d).val / Q : ℕ) : ZMod G.B₀) := by
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold coreArithmeticDef_2404
    subst hM'
    rw [zmod_eq_lem_168]
    simp only [← hQ]
    congr 1
    have h := Nat.mod_add_div (sumProdDef_16 G * (R ω d).val) Q
    zify at h ⊢
    linear_combination -h
  rw [heq]
  exact hu

theorem core_arithmetic_dvd_lem_174 (k : ℕ) (hk : k < G.n) : (G.q₀ : ℕ) ^ G.n ∣ G.s ^ k * G.CoreArithmeticNs3984 k := by
  unfold CoreArithmeticNs3528.s CoreArithmeticNs3528.CoreArithmeticNs3984
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  have he := G.abs_le_lem_1178
  have h1 : 2 * G.e * k + 2 * G.e * (G.n - k - 1) = 2 * G.e * (G.n - 1) := by
    rw [← mul_add]
    congr 1
    omega
  have h3 : 2 * (G.n - 1) ≤ 2 * G.e * (G.n - 1) := by nlinarith
  generalize 2 * G.e * k = A at h1 ⊢
  generalize 2 * G.e * (G.n - k - 1) = B at h1 ⊢
  generalize 2 * G.e * (G.n - 1) = C at h1 h3
  omega

def derivAbsDef_4 (x : ∀ k : Fin G.n, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) (d : D) : ℕ := ∑ k : Fin G.n, G.s ^ (k : ℕ) * (x k d).val

def IsTensorLiouvillePropPred : (∀ k : Fin G.n, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) →+
    convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k.1)) where
  toFun x := (fun d => (derivAbsDef_4 G x d : ZMod ((G.q₀ : ℕ) ^ G.n)), fun k => x k.1)
  map_zero' := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp [derivAbsDef_4]
  map_add' x y := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp only [derivAbsDef_4, Pi.add_apply, Prod.fst_add]
    rw [← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ZMod.val_add]
    have hz : ((G.s ^ (k : ℕ) * G.CoreArithmeticNs3984 k : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (core_arithmetic_dvd_lem_174 G k k.2)
    have core_arithmetic_prop_lem_2390 : ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.CoreArithmeticNs3984 k) +
        G.s ^ (k : ℕ) * G.CoreArithmeticNs3984 k * (((x k d).val + (y k d).val) / G.CoreArithmeticNs3984 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.CoreArithmeticNs3984 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
      rw [Nat.cast_add, Nat.cast_mul (G.s ^ (k : ℕ) * G.CoreArithmeticNs3984 k), hz, zero_mul, add_zero]
    have core_arithmetic_prop_lem_2588 : G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.CoreArithmeticNs3984 k) +
        G.s ^ (k : ℕ) * G.CoreArithmeticNs3984 k * (((x k d).val + (y k d).val) / G.CoreArithmeticNs3984 k) =
        G.s ^ (k : ℕ) * (x k d).val + G.s ^ (k : ℕ) * (y k d).val := by
      rw [mul_assoc, ← mul_add, Nat.mod_add_div, mul_add]
    rw [← core_arithmetic_prop_lem_2390, core_arithmetic_prop_lem_2588, Nat.cast_add]

theorem surj_eq_lem_56 (hn : 0 < G.n) : Function.Surjective (IsTensorLiouvillePropPred G) := by
  classical
  haveI : NeZero ((G.q₀ : ℕ) ^ G.n) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  rintro ⟨e, matrixLinearDef_1328⟩
  let i0 : Fin G.n := ⟨0, hn⟩
  let IsCombinatoricsGraphLtPred14 : convexMeasureDef_696 D ((G.q₀ : ℕ) ^ G.n) := fun d => ∑ k ∈ Finset.univ.erase i0,
    (if h : 1 ≤ k.1 then ((G.s ^ (k : ℕ) * (matrixLinearDef_1328 ⟨k, h⟩ d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) else 0)
  let x : ∀ k : Fin G.n, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) := fun k =>
    if h : 1 ≤ k.1 then matrixLinearDef_1328 ⟨k, h⟩ else fun d => (((e d - IsCombinatoricsGraphLtPred14 d).val : ℕ) : ZMod (G.CoreArithmeticNs3984 k))
  refine ⟨x, Prod.ext (funext fun d => ?_) (funext fun IsCoreArithmeticLePred110 => ?_)⟩
  · show ((derivAbsDef_4 G x d : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d
    unfold derivAbsDef_4
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ((G.s ^ (i0 : ℕ) * (x i0 d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d - IsCombinatoricsGraphLtPred14 d := by
      have hx0 : x i0 = fun d => (((e d - IsCombinatoricsGraphLtPred14 d).val : ℕ) : ZMod (G.CoreArithmeticNs3984 i0)) := dif_neg (by simp [i0])
      rw [hx0]
      have hlt : (e d - IsCombinatoricsGraphLtPred14 d).val < G.CoreArithmeticNs3984 i0 := lt_of_lt_of_le (ZMod.val_lt _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (by simpa [i0] using core_arithmetic_dvd_lem_174 G 0 hn))
      simp only [i0, pow_zero, one_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
    have hr : ∑ k ∈ Finset.univ.erase i0, ((G.s ^ (k : ℕ) * (x k d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        IsCombinatoricsGraphLtPred14 d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h_eq_hyp_4966 : 1 ≤ k.1 := by
        have coeff_ne_zero_of_val_lem : k ≠ i0 := Finset.ne_of_mem_erase hk
        by_contra h
        apply coeff_ne_zero_of_val_lem
        ext
        simp only [i0]
        omega
      simp only [x, dif_pos h_eq_hyp_4966]
    rw [h0, hr, sub_add_cancel]
  · show x IsCoreArithmeticLePred110.1 = matrixLinearDef_1328 IsCoreArithmeticLePred110
    simp only [x, dif_pos IsCoreArithmeticLePred110.2]

theorem core_arithmetic_eq_lem_7120 (ω : towerBound) (d : D) : sumDef_628 G (fun k => G.X k ω) d = derivAbsDef_4 G (fun k => G.X k ω) d :=
  (Fin.sum_univ_eq_sum_range (fun k => G.s ^ k * (G.X k ω d).val) G.n).symm

end ArtinDedekindLSeries.CoreArithmeticNs2870.CoreArithmeticNs2192
