module
public import Proofs.CoreArithmetic.CoreArithmeticNs562Lam
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem core_arithmetic_eq_lem_12070 {q q' : ℕ} (s : ℕ) (hq : q' = s * q) {y y' : 𝓞 L}
    (h : zmodDef_370 b q y = zmodDef_370 b q y') : zmodDef_370 b q' ((s : 𝓞 L) * y) = zmodDef_370 b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp only [zmodDef_370] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem core_arithmetic_eq_lem_12688 {p q : ℕ} [NeZero p] (h : p = q) (x : convexMeasureDef_696 D p) :
    core_arithmetic_iff_lem_206 b (zmodDef_370 b q (core_arithmetic_iff_lem_206 b x)) = core_arithmetic_iff_lem_206 b x := by
  subst h
  rw [zmod_eq_lem_198]

theorem core_arithmetic_eq_lem_22010 (ω : towerBound) (m : ℕ) :
    G.absDef_414 m ω = core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M (G.n - m)) (G.absDef_414 m ω)) := by
  cases m with
  | zero => exact (core_arithmetic_eq_lem_12688 (by simp [CoreArithmeticNs3528.M]) (G.Z ω)).symm
  | succ m =>
    simp only [CoreArithmeticNs3528.absDef_414]
    rw [zmod_eq_lem_198]

theorem sum_mem_lem_1908 (ω : towerBound) {m : ℕ} (hm : m ≤ G.n) :
    zmodDef_370 b (G.M (G.n - m)) (G.absDef_414 m ω) =
      zmodDef_370 b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * core_arithmetic_iff_lem_206 b (G.X k ω) + (G.s : 𝓞 L) ^ m * core_arithmetic_iff_lem_206 b (G.Z ω)) := by
  induction m with
  | zero => simp [CoreArithmeticNs3528.absDef_414]
  | succ m ih =>
    have ih := ih (by omega)
    have hM : G.M (G.n - (m + 1)) = G.s * G.M (G.n - m) := by
      simp only [CoreArithmeticNs3528.M, CoreArithmeticNs3528.s]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [CoreArithmeticNs3528.absDef_414]
    rw [zmod_eq_lem_198, combinatorics_graph_eq_lem_3650, core_arithmetic_eq_lem_12070 G.s hM ih, ← combinatorics_graph_eq_lem_3650,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (core_arithmetic_iff_lem_206 b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

theorem core_arithmetic_eq_lem_10658 (ω : towerBound) :
    G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω = core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M k₁) t) = core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M k₂) t) := by
    rintro k₁ k₂ rfl t
    rfl
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    simp only [CoreArithmeticNs3528.S, CoreArithmeticNs3528.s]
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * core_arithmetic_iff_lem_206 b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * core_arithmetic_iff_lem_206 b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.Z ω) := by
    simp only [Nat.sub_self, Nat.sub_zero, lam, ← Finset.range_eq_Ico, hS]
  show G.absDef_414 (G.n - 0) ω = _
  rw [Nat.sub_zero, core_arithmetic_eq_lem_22010 G ω G.n, sum_mem_lem_1908 G ω le_rfl, hsum]
  exact hM (Nat.sub_self _) _

end AnalyticZeroFree.Field.CoreArithmeticNs562
