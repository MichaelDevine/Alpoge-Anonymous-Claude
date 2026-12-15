import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188
import Proofs.CoreArithmetic.CoreArithmeticUnitPart7

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem PolynomialRingsNs1366.matrixLinearDef_40 (X : PolynomialRingsNs1366 g k Γ) {W : Matrix (Fin h) (Fin h) ℂ} (hW : MatrixLinearNs1282 W) {ι : Type} [Fintype ι]
    {φ : ι → PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (linear : ∀ i, ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem (φ i a)) = N *ᵥ convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem a)) (isometry : ∀ a b, ∑ i, IsMatrixSumEqPred2 (φ i a) (φ i b) = IsMatrixSumEqPred2 a b)
    {L : AddSubgroup (PolynomialRingsStruct384 (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i, l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (PolynomialRingsStruct384 (Fin h) ⧸ L)} (h_subset_hyp_244 : ∀ a a' : PolynomialRingsStruct384 (Fin h), u a = a' → ∀ i,
      X.action σ (l • φ i a : PolynomialRingsStruct384 (Fin g)) = (l • φ i a' : PolynomialRingsStruct384 (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', ConvexMeasureNs1152 u n a a' → ConvexMeasureNs1152 u n b b' → σ.1 (ex (IsMatrixSumEqPred2 a b : ℚ)) = ex (IsMatrixSumEqPred2 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', MatrixLinearNs1424 W L (r ^ 2) F ∧ MatrixLinearNs1424 W L (r ^ 2) F' ∧ CoreArithmeticNs1308 σ.1 u F F' := by
  have power (f : ι → ℂ) : ex (∑ i, f i) = ∏ i, ex (f i) := by
    rw [ex, Finset.mul_sum, Complex.exp_sum]
    rfl
  have core_arithmetic_exists_lem_1016 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : ConvexMeasureNs1152 u ((∏ i, n i) * l) a a') (i) :
      ConvexMeasureNs1152 (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine ConvexMeasureNs1152.polynomial_rings_eq_lem_88 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul, _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [ConvexMeasureNs1152, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_subset_hyp_244 _ _ m, QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using core_arithmetic_exists_lem_1016 n n₀ 1 ha i) (by simpa using core_arithmetic_exists_lem_1016 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (matrix_linear_ne_zero_lem_384 X.absDef_314 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice := (CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.polynomial_rings_exists_lem_268 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := ConvexMeasureNs1152.polynomial_rings_eq_lem_88 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [ConvexMeasureNs1152, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => combinatorics_graph_eq_lem_60 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) : ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y :=
    core_arithmetic_exists_lem_1374.induction_on₂ (p := fun x y => ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
        simp only [hT, core_arithmetic_eq_lem_3842]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [core_arithmetic_exists_lem_688, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      MatrixLinearNs1424 W L ((r * (m * l)) ^ 2) fun a => ∏ i, mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem x) G (T i a) := by
    have small := MatrixLinearNs1424.matrix_linear_prop_lem_16 (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.absDef_314
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, core_arithmetic_exists_lem_688, nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.absDef_314) (fun _ => small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => core_arithmetic_exists_lem_1374.induction_on (p := fun x => convex_measure_exists_lem_240 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ convex_measure_exists_lem_240 W x) x (isClosed_eq (by unfold convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop) (by unfold convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' linear_recurrence_eq_of_computable_lem core_arithmetic_lt_lem_658) _ _)
    rw [mvpoly_poly_eq_lem_4, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0, Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (matrix_linear_ne_zero_lem_362 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm', fun a => ?_⟩
  choose n n₀ hn using fun i => core_arithmetic_prop_lem_3394 hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha => ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (core_arithmetic_exists_lem_1016 n n₀ _ ha i)

end CoreArithmeticNs2522
