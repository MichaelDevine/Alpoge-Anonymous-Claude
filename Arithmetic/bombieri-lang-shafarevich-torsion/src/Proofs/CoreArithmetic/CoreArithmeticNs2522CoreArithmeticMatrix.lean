import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix428
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExists6
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists
import Proofs.ArtinGalois.CoreArithmeticNs2796SumExists54
import Proofs.CoreArithmetic.ArtinGaloisNs2628FinrankNeZero
import Proofs.CoreArithmetic.KCoreArithmeticEq

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField

theorem core_arithmetic_prop_of_matrix_lem_16 {K M : AlgClosureLoc10} [NumberField K] [NumberField M] {A : SchemesCurvesNs602 K} {e ε g l h}
    {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : CoreArithmeticNs1252 X π W φ l) : ∃ ψ : Fin 4 × Fin 8 → _, CoreArithmeticNs1252 X π (matrixMatrixDef_58 W) ψ l ∧ ∀ γ, SchemesCurvesNs922 ε π φ γ → SchemesCurvesNs922 ε π ψ γ := by
  let q := matrixDef_428 h
  have rr : ∀ a, coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q a) = a := core_arithmetic_lt_lem_486 q.symm
  have l₁ : IsMatrixMatrixExistsPred6 (matrixMatrixDef_58 W) (blockDiagonal' fun _ : Fin 4 => W) (coreArithmeticDef_224 q.symm) := by
    simpa [matrixMatrixDef_58, q] using matrix_exists_lem_286 q.symm (matrixMatrixDef_58 W)
  have mem : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, ∀ k, matrix_linear_iff_of_submodule_lem_24 k (coreArithmeticDef_224 q.symm a) ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := fun a o => core_arithmetic_iff_lem_370.1 (core_arithmetic_mem_lem_488 q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ matrix_linear_iff_of_submodule_lem_24 x.1 ∘ₗ coreArithmeticDef_224 q.symm, ⟨z.abs_lt_lem_418, core_arithmetic_eq_lem_10964 q (core_arithmetic_eq_lem_17372 fun _ => z.sg), ⟨fun x => core_arithmetic_prop_of_matrix_lem_56
    (core_arithmetic_prop_of_matrix_lem_56 l₁ (matrix_eq_lem_2846 x.1)) (z.iso.lin x.2), fun a b => ?_, z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ => ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← matrix_eq_lem_194 q.symm a b, sum_iff_lem_24]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.combinatorics_graph_eq_lem_462 fun i => x (k, i)
    exact ⟨coreArithmeticDef_224 q (core_arithmetic_exists_of_log_surj_lem a), fun y => (congrArg (fun b => φ y.2 (matrix_linear_iff_of_submodule_lem_24 y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [core_arithmetic_lt_lem_486] using core_arithmetic_mem_lem_488 q (core_arithmetic_iff_lem_370.2 fun k => z.low (matrix_linear_iff_of_submodule_lem_24 k (coreArithmeticDef_224 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, tensorLiouvilleDef_56⟩ := k N U d u
  refine ⟨coreArithmeticDef_224 q ∘ₗ coreArithmeticDef_856 (fun _ => U') ∘ₗ coreArithmeticDef_224 q.symm, fun x a => ?_, fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, core_arithmetic_eq_lem_15634, u₁]
  · have := core_arithmetic_mem_lem_488 q ((core_arithmetic_iff_lem_370 (a := coreArithmeticDef_856 (fun _ => U') (coreArithmeticDef_224 q.symm a) - coreArithmeticDef_224 q.symm a)).2 fun k => by
      rw [map_sub, core_arithmetic_eq_lem_15634]
      exact tensorLiouvilleDef_56 _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, core_arithmetic_lt_lem_486] at this

theorem core_arithmetic_le_of_log_abs_lem_4 {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧ a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) : b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

theorem core_arithmetic_exists_of_discr_finrank_lem {K L : AlgClosureLoc10} [NumberField K] [NumberField L] {e ε g n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : CoreArithmeticNs92 L, core_arithmetic_prop_lem_394 Y.Φ (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ n)
    (polynomial_rings_eq_zero_of_inj_lem_4 : ∀ (w : ArtinGaloisNs2550 L) (E : CoreArithmeticNs40 w) (γ : CoreArithmeticNs92 L), n < E.p → IsNormAbsPrimeLePred E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      core_arithmetic_prop_lem_394 Y.Φ (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : IsSchemesCurvesPropPred70 n P) :
    ∃ Λ, P Λ ∧ IsPolynomialRingsIffPred28 Λ (matrixMatrixDef_12 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := CoreArithmeticNs896.witt_subspace_exists_lem_108 (Φ := Y.Φ.comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le)) Y.finrankDef_12 fun γ a _ o => by
    obtain ⟨c, q⟩ := CoreArithmeticNs2796.core_arithmetic_eq_lem_2910 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := CoreArithmeticNs896.witt_subspace_eq_of_matrix_lem_138 Y.finrankDef_12 a
    refine ⟨c, fun c0 => (CoreArithmeticNs896.tor Y.finrankDef_12).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : SchemesCurvesNs36.dim B = g := (b₁.dim (CoreArithmeticNs896.tor Y.finrankDef_12)).trans (by simp)
  obtain ⟨a⟩ := schemes_curves_eq_lem_2772 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L AlgebraicNumbers))
  obtain ⟨T, hT⟩ := b₁.exp (CoreArithmeticNs896.tor Y.finrankDef_12) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hL hg (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : CoreArithmeticNs40 w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.val_iff_lem_74 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.val_iff_lem_74 _).1 ((CoreArithmeticNs40.val_iff_lem_74 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (polynomial_rings_eq_zero_of_inj_lem_4 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]; rfl) o⟩⟩

def coreArithmeticDef_1242 (n : ℕ) : ℕ := (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

theorem computable_eq_lem_1186 : IsMatrixComputableExistsPred6 := by
  have hc : Computable coreArithmeticDef_1242 := by
    unfold coreArithmeticDef_1242
    fun_prop
  have ht := computable_eq_lem_782
  refine ⟨fun n => coreArithmeticDef_1242 n + 3 ^ (towerConst (coreArithmeticDef_1242 n) * (n * n.factorial + n + 1)), by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  beta_reduce
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, π, k⟩ := schemes_curves_exists_lem_18 (g := SchemesCurvesGaloisNs4.dim A) (IsNormLePred22 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_hyp_1426, h_le_hyp_2404, h_step_hyp_12990⟩ := factor_zeros_in_closed_ball (n := Fin (8 * SchemesCurvesGaloisNs4.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := artin_galois_prop_of_matrix_lem_14 k z.sg z₂ z₃ h_le_hyp_2404 h_le_hyp_1426 h_step_hyp_12990 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (schemes_curves_eq_lem_1756 K (IsNormLePred22 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have card_le_of_mvpoly_poly_lem_20 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have artin_galois_mem_lem_156 : Q * N = 1 := matrix_linear_eq_of_matrix_lem_1436 (Λ := u.ker) card_le_of_mvpoly_poly_lem_20 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, artin_galois_mem_lem_156, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun P hP => ?_⟩
  obtain ⟨φ', z', mvpoly_poly_le_of_submodule_lem⟩ := core_arithmetic_prop_of_matrix_lem_16 z
  have matrix_linear_le_lem_796 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logDef_28, h_step_hyp_52016⟩ := artin_galois_mem_of_finrank_lem (K := K) (by norm_num) matrix_linear_le_lem_796
  have h_dvd_hyp_98 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (IsNormLePred22 A) h_dvd_hyp_98
  obtain ⟨K₂, _, le₂, logDef_44, h_step_hyp_42250⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin
    ((PolynomialRingsNs410.sumDef_10 _ (IsNormLePred22 A) _ h_dvd_hyp_98).2.le.trans (Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  obtain ⟨Y, h_step_hyp_61992, hY⟩ := abelian_heights_exists_lem_34 z' (le₁.trans le₂) fun γ =>
    mvpoly_poly_le_of_submodule_lem _ (z₁ _ ⟨(h_step_hyp_42250 (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_step_hyp_32924, h_step_hyp_62380, h_le_hyp_4024⟩ := artin_galois_iff_of_finrank_ncard_lem Y.Φ (ncard_abs_eq_zero_lem_18 h32).1 ((ncard_abs_eq_zero_lem_18 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * n) by omega))) (Y.IsIntegralExistsPred.cont _ h32)
  have deg : finrank ℚ L ≤ coreArithmeticDef_1242 n := (h_step_hyp_62380.trans (Nat.mul_le_mul_left _ (logDef_44.trans
    (Nat.mul_le_mul_left _ (logDef_28.trans (Nat.mul_le_mul_right _ hK.1)))))).trans le_self_add
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 32 * n + 2 ≤ coreArithmeticDef_1242 n := le_add_self
  have IsMatrixMatrixExistsPred12 {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (lt : n < E.p) {γ : CoreArithmeticNs92 K} (h : IsNormAbsPrimeLePred E.e 1 γ.1) (a : ℕ) (R : SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := coprime_exists_of_sum_lem K n
  have matrix_linear_eq_lem_10600 := ideal_norm_ideal_le_of_finrank_lem_2 deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : CoreArithmeticNs40 w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.val_iff_lem_74 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := h_step_hyp_52016 γ (EuclideanPlaneR2.core_arithmetic_eq_lem_6888 E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 d))) h matrix_linear_le_lem_796)
    have h₂ := (h_step_hyp_42250 ⟨γ.1, h₁⟩).2 fun R => IsMatrixMatrixExistsPred12 E (s₁ w hw F) h _ R (odd 3)
    exact (h_le_hyp_4024 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (IsMatrixMatrixExistsPred12 E (s₁ w hw F) h) _ (odd 5))
  exact h_step_hyp_61992 ▸ core_arithmetic_exists_of_discr_finrank_lem Y h_step_hyp_32924 (fun γ => (h_le_hyp_4024 (ArtinGaloisNs790.tensor_liouville_le_lem_2 h_step_hyp_32924 γ)).1 γ.2) ⟨deg.trans le_self_add,
    le_add_left (core_arithmetic_le_of_log_abs_lem_4 hK s₂ matrix_linear_eq_lem_10600)⟩ (le_add_right (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134)) (fun w E γ lt h =>
      hY (ArtinGaloisNs790.tensor_liouville_le_lem_2 h_step_hyp_32924 γ) _ E.prime.out (IsMatrixMatrixExistsPred12 (w := ArtinGaloisNs2322.prime_eventually_lem (E.e.comp (algebraMap K AlgebraicNumbers))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134)) lt) h)) hP

end CoreArithmeticNs2522
