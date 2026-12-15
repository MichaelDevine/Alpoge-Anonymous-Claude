import Proofs.ComplexAnalytic.TorusFourierNs22AbsNeZero

namespace CoreArithmeticNs2522

open Matrix

theorem det_ne_zero_of_lin_indep_matrix_lem_2 {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end CoreArithmeticNs2522

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def TorusFourierNs6 (Λ : AddSubgroup (MatrixStruct42 ν)) (b : MatrixStruct42 ν) : Prop :=
  ∀ l ∈ Λ, ∃ n : ℤ, wittSubspaceDef_82 b l = n

theorem torus_fourier_exists_lem {x : MatrixStruct42 ν} (h : ∀ l, ∃ n : ℤ,
    wittSubspaceDef_82 (wittSubspaceDef_170 l) x = n) : ∃ l, x = wittSubspaceDef_170 l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [wittSubspaceDef_82, wittSubspaceDef_170, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn
      (0, Pi.single i 1)
  · simpa [wittSubspaceDef_82, wittSubspaceDef_170, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem torus_fourier_mem_lem {Λ : AddSubgroup (MatrixStruct42 ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = wittSubspaceDef_170 l) {x : MatrixStruct42 ν}
    (h : ∀ b, TorusFourierNs6 Λ b → ∃ n : ℤ, wittSubspaceDef_82 b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ :=
    torus_fourier_exists_lem fun l => h _ fun y hy => (hΛ y hy).elim fun l' e =>
    ⟨_, e ▸ core_arithmetic_eq_lem_18276 l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' wittSubspaceDef_170 core_arithmetic_lt_lem_298)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) :
    (∃ n : ℤ, wittSubspaceDef_82 (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (wittSubspaceDef_170 l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i,
      l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1,
      0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [wittSubspaceDef_82, wittSubspaceDef_170, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem torus_fourier_prop_lem {Λ : AddSubgroup (MatrixStruct42 ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = wittSubspaceDef_170 l) (b : CoreArithmeticStruct10 ν 2) :
    TorusFourierNs6 Λ ((16 : ℝ) • matrixDef_680 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [core_arithmetic_eq_lem_22874, smul_smul, core_arithmetic_eq_lem_12668,
    core_arithmetic_eq_lem_18276]
  generalize (coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem TorusFourierNs6.add {Λ : AddSubgroup (MatrixStruct42 ν)} {b b' : MatrixStruct42 ν} (h : TorusFourierNs6 Λ b)
    (h' : TorusFourierNs6 Λ b') : TorusFourierNs6 Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [core_arithmetic_eq_lem_16490, e, e', Int.cast_add]⟩

theorem torus_fourier_mem_of_matrix_lem {Ω : Matrix ν ν ℂ} (h : ComplexAnalyticNs12 Ω) {Λ : AddSubgroup (MatrixStruct42 ν)}
    (hΛ : ∀ y ∈ Λ, ∃ l, y = wittSubspaceDef_170 l)
    {a a' : MatrixStruct42 ν} {c : ℂ} (k : ∀ t, TorusFourierNs6 Λ ((16 : ℝ) • t) →
      complex_analytic_prop_lem_48 1 t (matrixDef_518 Ω) ((16 : ℝ) • a) = c * complex_analytic_prop_lem_48 1 t (matrixDef_518 Ω)
        ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : MatrixStruct42 ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.complex_analytic_exists_lem_4 (a := (8 : ℝ) • a) (a' :=
    (8 : ℝ) • a') (c := c)
    (funext fun b => by
      simpa only [combinatoricsGraphDef_348, e, Pi.smul_apply,
        smul_eq_mul] using k _ (torus_fourier_prop_lem hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + wittSubspaceDef_170 ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, core_arithmetic_eq_zero_lem_986]
    norm_num
  have key (t) (ht : TorusFourierNs6 Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      wittSubspaceDef_304 (-(wittSubspaceDef_82 (wittSubspaceDef_170 ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * wittSubspaceDef_304
        ((2 * wittSubspaceDef_82 t (wittSubspaceDef_170 ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.complex_analytic_ne_zero_lem_2 even_two two_ne_zero
      ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + matrixDef_680 b) (smul_add (16 : ℝ) t _ ▸ ht.add
      (torus_fourier_prop_lem hΛ b))
    have h₂ : complex_analytic_prop_lem_48 1 (t + matrixDef_680 b) (matrixDef_518 Ω) ((16 : ℝ) • a') ≠ 0 :=
      mul_ne_zero (matrix_linear_ne_zero_lem_250 _) fun z => hb (by
      simp [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, smul_smul, add_assoc, z])
    rw [e', complex_analytic_eq_lem_72 h, mul_left_inj' h₂] at h₁
    rw [← h₁, core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_22874,
      core_arithmetic_eq_lem_12668 _ _ (_⁻¹), core_arithmetic_eq_zero_lem_986,
      core_arithmetic_eq_lem_21946 (wittSubspaceDef_170 _), core_arithmetic_eq_lem_18276]
    generalize (coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (core_arithmetic_eq_lem_5658 n ?_).symm
    push_cast
    ring
  refine torus_fourier_mem_lem hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [wittSubspaceDef_82]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (matrix_linear_ne_zero_lem_250 _))] at h₁
  obtain ⟨n, hn⟩ := complex_analytic_eq_lem_766 (h₁.trans (by simp [wittSubspaceDef_82, wittSubspaceDef_304]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946,
    inv_mul_cancel_left₀ (by norm_num)]

end CoreArithmeticNs2522

end
