import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComplexAnalyticNs156
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 Matrix

def matrixLinearDef_1114 {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S, (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : V (Fin g) → ℂ}

theorem AbelianHeightsNs520.tensorLiouvilleDef_6 (h : AbelianHeightsNs520 N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    AbelianHeightsNs520 (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.artin_galois_prop_lem_1672
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [mvpoly_poly_eq_lem_4, smul_add, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem AbelianHeightsNs520.matrix_linear_eq_lem_4538 (h : MatrixLinearNs1282 Ω) (hF : AbelianHeightsNs520 N Ω q F) (hG : AbelianHeightsNs520 N Ω q G) (x : V (Fin g)) :
    AbelianHeightsNs520 N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : ComplexAnalyticNs154 Ω q F) : AbelianHeightsNs520 0 Ω q F := ⟨hF, fun l => funext fun a => by simp [mvpoly_poly_eq_lem_4, sym, ex]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h x)).mul (zero (hG.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (-x)))).artin_galois_prop_lem_1672 using 2 with a
    simp only [Pi.mul_apply, mvpoly_poly_eq_lem_4, add_comm a]
    rw [mul_mul_mul_comm, ← artin_galois_eq_lem_10166, matrix_linear_eq_lem_13944]
    simp [torus_fourier_ne_zero_lem]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [mvpoly_poly_eq_lem_4, add_assoc]
    rw [mul_mul_mul_comm, ← artin_galois_eq_lem_10166, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_9632, matrix_linear_eq_zero_lem_214 _ (-x), matrix_linear_eq_lem_13944, matrix_linear_eq_zero_lem_214 x]
    push_cast
    congr 2
    ring

theorem AbelianHeightsNs520.deriv_exists_of_mvpoly_poly_lem_14 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : AbelianHeightsNs520 N Ω 1 F) (x y : V (Fin g)) :
    ∃ u : V (Fin g) → ℂ, u y ≠ 0 ∧ AbelianHeightsNs520 (2 * N) Ω 1 fun a => F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => core_arithmetic_nonempty_lem N Ω (-x + (2 : ℝ)⁻¹ • a) b * core_arithmetic_nonempty_lem N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using AbelianHeightsNs520.tensorLiouvilleDef_6 (r := 2)
    ((hF.matrix_linear_eq_lem_4538 h (witt_subspace_eq_lem_2652 h hN b) x).mul ((witt_subspace_eq_lem_2652 h hN c).pow 2)) two_ne_zero

def matrixLinearDef_536 : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] V (Fin g) where
  toFun := linear_recurrence_eq_of_computable_lem
  map_add' a b := by ext <;> simp [linear_recurrence_eq_of_computable_lem]
  map_smul' t a := by ext <;> simp [linear_recurrence_eq_of_computable_lem, Rat.smul_def]

theorem matrix_linear_eq_zero_of_submodule_lem_10 {e : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l, IsRat (e (polynomial_rings_ne_zero_of_matrix_abs_lem l))) :
    ∃ p : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g), ∀ a, linear_recurrence_eq_of_computable_lem (p a) = e (linear_recurrence_eq_of_computable_lem a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ matrixLinearDef_536) a ∈ LinearMap.range matrixLinearDef_536 := by
    obtain ⟨m, m₀, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨l, hl⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 hm
    obtain ⟨b, hb⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul, Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective matrixLinearDef_536 CoreArithmeticNs2794.inj_eq_lem_52).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := matrixLinearDef_536) (h := CoreArithmeticNs2794.inj_eq_lem_52) _⟩

variable {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))}

theorem MatrixLinearNs1424.matrix_linear_eq_lem_158 (h : MatrixLinearNs1424 Ω L q F) : MatrixLinearNs1424 Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · simp only [f₂, matrix_linear_eq_lem_3146, Prod.fst_neg, matrix_linear_eq_lem_13724, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _, show linear_recurrence_eq_of_computable_lem (-l) = -linear_recurrence_eq_of_computable_lem l from map_neg matrixLinearDef_536 l]
    simp only [mvpoly_poly_eq_lem_4, neg_add, matrix_linear_eq_lem_13944, matrix_linear_eq_zero_lem_214 _ (-a), ← matrix_linear_eq_zero_lem_214]

namespace PolynomialRingsNs1366

variable {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ : Γ} {a a' : PolynomialRingsStruct384 (Fin g)}

theorem matrix_linear_iff_lem_1122 (h' : MatrixLinearNs1424 X.Ω X.lattice q F') (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F')
    (e : X.action σ a = a') : F' (linear_recurrence_eq_of_computable_lem a') = 0 ↔ F (linear_recurrence_eq_of_computable_lem a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.polynomial_rings_exists_lem_268 σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [ConvexMeasureNs1152, e, eq_comm] using ConvexMeasureNs1152.polynomial_rings_eq_lem_88 n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (linear_recurrence_eq_of_computable_lem b), mvpoly_poly_eq_lem_4, mul_eq_zero, or_iff_right (torus_fourier_ne_zero_lem_4 _),
    ← show linear_recurrence_eq_of_computable_lem _ = linear_recurrence_eq_of_computable_lem _ + linear_recurrence_eq_of_computable_lem _ from map_add matrixLinearDef_536 _ _, add_neg_cancel_left]

variable (X) in
def matrixLinearDef_1618 : AddSubgroup (PolynomialRingsStruct384 (Fin g)) where
  carrier := {a | (a : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def coreArithmeticDef_690 : AddSubgroup (PolynomialRingsStruct384 (Fin g)) :=
  matrixLinearDef_1114 (S := (· ∘ linear_recurrence_eq_of_computable_lem) '' {F | MatrixLinearNs1424 X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.matrix_linear_eq_lem_158, funext fun a => e ▸ congrArg F (map_neg matrixLinearDef_536 a).symm⟩) X.matrixLinearDef_1618

variable (X q) in
noncomputable def matrixLinearDef_1112 : AddSubgroup (V (Fin g)) :=
  matrixLinearDef_1114 (S := {F | MatrixLinearNs1424 X.Ω X.lattice q F}) (fun _ h => h.matrix_linear_eq_lem_158)
    ((X.coreArithmeticDef_690 q).map matrixLinearDef_536.toAddMonoidHom)

theorem matrix_linear_iff_lem_344 : linear_recurrence_eq_of_computable_lem a ∈ X.matrixLinearDef_1112 q ↔ a ∈ X.coreArithmeticDef_690 q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add matrixLinearDef_536 x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add matrixLinearDef_536 x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem matrix_linear_mem_lem_2730 (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.coreArithmeticDef_690 (r ^ 2)) (e : X.action σ a = a') :
    a' ∈ X.coreArithmeticDef_690 (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.matrix_linear_eq_lem_12966 r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : PolynomialRingsStruct384 (Fin g)} (e : X.action σ⁻¹ b' = b) := matrix_linear_iff_lem_1122 (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' := x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem matrix_linear_iff_lem_10 (h : MatrixLinearNs1424 X.Ω X.lattice q F) : AbelianHeightsNs520 k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
  have e := h.2 _ (X.exponent a (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, ha⟩))
  rwa [show linear_recurrence_eq_of_computable_lem (k • a) = k • linear_recurrence_eq_of_computable_lem a from map_nsmul matrixLinearDef_536 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end PolynomialRingsNs1366

theorem matrix_linear_ne_zero_lem_424 (cut : IsMatrixIffPred18) : IsPrimeSuppAbsExistsPred := by
  refine ⟨fun t => wittSubspaceDef_174 t (2 * (t * t)) ^ 2, by unfold wittSubspaceDef_174; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.matrixLinearDef_1112 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.matrixLinearDef_1112 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.matrixLinearDef_1112 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := cut g (2 * (r * k)) X.Ω H {G | AbelianHeightsNs520 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.absDef_314
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.matrix_linear_iff_lem_10 hF).tensorLiouvilleDef_6 r₀).deriv_exists_of_mvpoly_poly_lem_14 X.absDef_314 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show wittSubspaceDef_174 g (2 * (r * k)) ^ 2 ≤
      wittSubspaceDef_174 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold wittSubspaceDef_174
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (wittSubspaceDef_174 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (wittSubspaceDef_174 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.matrixLinearDef_1618) : a ∈ X.coreArithmeticDef_690 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.coreArithmeticDef_690 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.coreArithmeticDef_690 (r ^ 2)) : ∃ l, (c : ℝ) • (linear_recurrence_eq_of_computable_lem a - e (linear_recurrence_eq_of_computable_lem a)) = (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.matrix_linear_iff_lem_344.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, matrix_linear_eq_zero_lem_1018, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := matrix_linear_eq_zero_of_submodule_lem_10 (e := e) fun l => by
    obtain ⟨a, ha⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, ha⟩)))
    rw [show linear_recurrence_eq_of_computable_lem (k • a) = k • linear_recurrence_eq_of_computable_lem a from map_nsmul matrixLinearDef_536 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.coreArithmeticDef_690 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
    convert X.exponent b (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, hb⟩) using 1
    refine CoreArithmeticNs2794.inj_eq_lem_52 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrixLinearDef_536 c _).trans (((congrArg _ (map_sub matrixLinearDef_536 _ _)).trans hl).trans
      (map_nsmul matrixLinearDef_536 k b).symm)
  replace range (a) : p a ∈ X.coreArithmeticDef_690 (r ^ 2) := by
    rw [← X.matrix_linear_iff_lem_344, ← mem, hp, ← map_smul]
    exact range _
  have core_arithmetic_eq_lem_15624 (a b : PolynomialRingsStruct384 (Fin g)) : sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) = IsMatrixSumEqPred2 a b := by simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => CoreArithmeticNs2794.inj_eq_lem_52 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← core_arithmetic_eq_lem_15624, ← core_arithmetic_eq_lem_15624, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => matrix_linear_ne_zero_lem_384 X.absDef_314 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.matrix_linear_mem_lem_2730 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end CoreArithmeticNs2522
