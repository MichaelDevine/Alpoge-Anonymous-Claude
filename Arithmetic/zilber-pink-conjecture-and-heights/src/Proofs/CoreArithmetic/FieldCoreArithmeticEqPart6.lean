module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs3528
namespace CoreArithmeticNs2550
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem core_arithmetic_eq_lem_782 (s : ℕ) (t : 𝓞 L) (j : D) : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem core_arithmetic_le_lem_1268 (f : D → ℤ) (j : D) : b.repr (b.equivFun.symm f) j = f j := by
  simpa [Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply f) j

theorem core_arithmetic_eq_lem_13102 {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    core_arithmetic_iff_lem_206 b (zmodDef_370 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [artin_galois_eq_lem_6138 b]
  simp only [zmodDef_370]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem zmod_eq_lem_66 {q m : ℕ} (x : convexMeasureDef_696 D q) (j : D) :
    zmodDef_370 b m (core_arithmetic_iff_lem_206 b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp only [zmodDef_370]
  rw [artin_galois_eq_lem_6138 b, Int.cast_natCast]

variable {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem core_arithmetic_lt_lem_890 (ω : towerBound) : G.matrix_linear_mem_of_mvpoly_poly_lem_134 G.n ω = core_arithmetic_iff_lem_206 b (G.Z ω) := by
  simp [CoreArithmeticNs3528.matrix_linear_mem_of_mvpoly_poly_lem_134, CoreArithmeticNs3528.absDef_414]

theorem core_arithmetic_eq_lem_18042 {k : ℕ} (hk : k < G.n) (ω : towerBound) :
    G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω = core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M k) (core_arithmetic_iff_lem_206 b (G.X k ω) + (G.s : 𝓞 L) * G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [CoreArithmeticNs3528.matrix_linear_mem_of_mvpoly_poly_lem_134, h, CoreArithmeticNs3528.absDef_414]
  rw [h']

theorem core_arithmetic_lt_lem_198 (top : towerBound → 𝓞 L) : G.small top G.n = top := by
  simp [CoreArithmeticNs3528.small, CoreArithmeticNs3528.absDef_412]

theorem core_arithmetic_eq_lem_214 (top : towerBound → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : towerBound) :
    G.small top k ω = core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 k) (core_arithmetic_iff_lem_206 b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [CoreArithmeticNs3528.small, h, CoreArithmeticNs3528.absDef_412]
  rw [h']

theorem core_arithmetic_lt_lem_310 : G.M G.n = G.B₀ := by
  simp [CoreArithmeticNs3528.M]

theorem norm_sum_le_lem_102 {k : ℕ} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  simp only [CoreArithmeticNs3528.M, CoreArithmeticNs3528.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k = G.n - (k + 1) + 1 := by omega
  rw [this]
  ring_nf

theorem core_arithmetic_lt_lem_46 (k : ℕ) : G.CoreArithmeticNs3984 k = G.u * G.M (k + 1) := by
  simp only [CoreArithmeticNs3528.CoreArithmeticNs3984, CoreArithmeticNs3528.M, CoreArithmeticNs3528.u]
  rw [← mul_assoc, ← pow_add, Nat.sub_sub]

theorem core_arithmetic_eq_lem_14102 {k : ℕ} (hk : k + 1 < G.n) : G.CoreArithmeticNs3984 k = G.s * G.CoreArithmeticNs3984 (k + 1) := by
  simp only [CoreArithmeticNs3528.CoreArithmeticNs3984, CoreArithmeticNs3528.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem core_arithmetic_eq_zero_lem_472 {k : ℕ} (hk : k + 1 = G.n) : G.CoreArithmeticNs3984 k = G.u * G.B₀ := by
  simp only [CoreArithmeticNs3528.CoreArithmeticNs3984, CoreArithmeticNs3528.u]
  rw [show G.n - k - 1 = 0 by omega]
  simp

theorem core_arithmetic_dvd_lem_176 : G.s = G.u * G.u := by
  simp only [CoreArithmeticNs3528.s, CoreArithmeticNs3528.u]
  ring

theorem core_arithmetic_dvd_lem_138 (k : ℕ) : G.u ∣ G.M k := Dvd.dvd.mul_left G.val_fld_4676 _

theorem core_arithmetic_lt_lem_14 (k : ℕ) : G.s ∣ G.CoreArithmeticNs3984 k := by
  rw [core_arithmetic_lt_lem_46 G k, core_arithmetic_dvd_lem_176 G]
  exact mul_dvd_mul_left _ (core_arithmetic_dvd_lem_138 G _)

theorem core_arithmetic_lt_lem_168 : 0 < G.u := pow_pos G.q₀.2.pos _

theorem sqrt_lt_lem_12 : 0 < G.s := pow_pos G.q₀.2.pos _

theorem core_arithmetic_le_lem_472 {k : ℕ} (hk : k ≤ G.n) (ω : towerBound) (j : D) :
    0 ≤ b.repr (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω) j ∧ b.repr (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [core_arithmetic_eq_lem_18042 G h ω, artin_galois_eq_lem_6138 b]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = G.n := le_antisymm hk h
    subst hk'
    rw [core_arithmetic_lt_lem_890 G ω, artin_galois_eq_lem_6138 b, core_arithmetic_lt_lem_310 G]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem core_arithmetic_le_lem_5326 {k : ℕ} (hk : k ≤ G.n) (ω : towerBound) : core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω)) = G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω :=
  core_arithmetic_eq_lem_13102 fun j => core_arithmetic_le_lem_472 G hk ω j

theorem core_arithmetic_eq_lem_24704 {k : ℕ} (hk : k ≤ G.n) (ω : towerBound) (j : D) :
    b.repr (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω) j = ((zmodDef_370 b (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω) j).val : ℤ) := by
  conv_lhs => rw [← core_arithmetic_le_lem_5326 G hk ω]
  rw [artin_galois_eq_lem_6138 b]

theorem core_arithmetic_le_lem_5022 (top : towerBound → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : towerBound) (j : D) :
    0 ≤ b.repr (G.small top k ω) j ∧ b.repr (G.small top k ω) j < G.CoreArithmeticNs3984 k := by
  rw [core_arithmetic_eq_lem_214 G top hk ω, artin_galois_eq_lem_6138 b]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem core_arithmetic_eq_lem_1426 {j : ℕ} (hj : j ≤ G.n) {ω ω' : towerBound}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (IsConvexMeasureExistsPred82 : G.Z ω = G.Z ω') :
    G.absDef_414 j ω = G.absDef_414 j ω' := by
  induction j with
  | zero => simp [CoreArithmeticNs3528.absDef_414, IsConvexMeasureExistsPred82]
  | succ j ih =>
    simp only [CoreArithmeticNs3528.absDef_414]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem core_arithmetic_eq_lem_21854 (top : towerBound → 𝓞 L) {j : ℕ} (hj : j ≤ G.n) {ω ω' : towerBound}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.absDef_412 top j ω = G.absDef_412 top j ω' := by
  induction j with
  | zero => simp [CoreArithmeticNs3528.absDef_412, ht]
  | succ j ih =>
    simp only [CoreArithmeticNs3528.absDef_412]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem core_arithmetic_le_lem_1174 {k : ℕ} (hk : k ≤ G.n) :
    IsConvexMeasureEqPred184 (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  exact core_arithmetic_eq_lem_1426 G (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem core_arithmetic_le_lem_1280 (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    IsConvexMeasureEqPred184 (G.small (G.coreArithmeticDef_1846 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine core_arithmetic_eq_lem_21854 G _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [CoreArithmeticNs3528.coreArithmeticDef_1846, hR]

def IsCoreArithmeticEqPred2496 {k : ℕ} (hk : k < G.n) :=
  fun ω : towerBound => ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} => G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω))

theorem core_arithmetic_eq_lem_11834 {k : ℕ} (hk : k < G.n) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (G.X k) (IsCoreArithmeticEqPred2496 G hk)) := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 G.deriv_norm_eventually_lem
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n =>
      convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem core_arithmetic_lt_lem_724 {k : ℕ} (hk : k < G.n) : MatrixLinearNs1134 (G.X k) := (convex_measure_iff_lem_102.1 (core_arithmetic_eq_lem_11834 G hk)).1

theorem core_arithmetic_eq_lem_13138 {k : ℕ} (hk : k < G.n) : Indep (G.X k) (IsCoreArithmeticEqPred2496 G hk) :=
  (convex_measure_iff_lem_102.1 (core_arithmetic_eq_lem_11834 G hk)).2.2

theorem core_arithmetic_eq_lem_2504 : MatrixLinearNs1134 G.Z :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (convex_measure_iff_lem_102.1 G.deriv_norm_eventually_lem).2.1

theorem core_arithmetic_eq_lem_18450 : MatrixLinearNs1134 G.R :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (convex_measure_iff_lem_102.1 G.deriv_norm_eventually_lem).2.1)

theorem convex_measure_eq_lem_1398 {Γ Δ Θ : Type} {A : towerBound → Γ} {B : towerBound → Δ} {C : towerBound → Θ} (h : IsConvexMeasureEqPred184 A B) (h' : IsConvexMeasureEqPred184 B C) :
    IsConvexMeasureEqPred184 A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem core_arithmetic_le_lem_628 {k : ℕ} (hk : k < G.n) :
    IsConvexMeasureEqPred184 (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.Z ω)) (IsCoreArithmeticEqPred2496 G hk) := by
  intro ω ω' h
  simp only [IsCoreArithmeticEqPred2496, Prod.mk.injEq] at h
  obtain ⟨hX, IsConvexMeasureExistsPred82, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) IsConvexMeasureExistsPred82
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem core_arithmetic_le_lem_582 {k : ℕ} (hk : k < G.n) :
    IsConvexMeasureEqPred184 (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.R ω)) (IsCoreArithmeticEqPred2496 G hk) := by
  intro ω ω' h
  simp only [IsCoreArithmeticEqPred2496, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem core_arithmetic_eq_lem_11698 {k : ℕ} (hk : k < G.n) :
    Indep (G.X k) (fun ω => zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω)) :=
  (core_arithmetic_eq_lem_13138 G hk).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    (convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1)) (zmodDef_370 b (G.M (k + 1))))
      (convex_measure_eq_lem_1398 (core_arithmetic_le_lem_1174 G (by omega)) (core_arithmetic_le_lem_628 G hk)))

theorem core_arithmetic_eq_lem_11054 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) : Indep (G.X k) (G.small (G.coreArithmeticDef_1846 c₀) (k + 1)) :=
  (core_arithmetic_eq_lem_13138 G hk).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    (convex_measure_eq_lem_1398 (core_arithmetic_le_lem_1280 G c₀ (by omega)) (core_arithmetic_le_lem_582 G hk))

end CoreArithmeticNs2550
end CoreArithmeticNs3528
end AnalyticZeroFree.Field
