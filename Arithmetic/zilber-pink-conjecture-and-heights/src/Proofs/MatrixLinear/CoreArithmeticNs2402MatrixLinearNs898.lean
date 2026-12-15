import Proofs.MatrixLinear.CoreArithmeticNs2402MatrixLinearNs730
import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402
open Matrix Set PureShimura.MatrixLinearNs1452.MatrixLinearNs1444
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : CoreArithmeticNs632 n K} {g g' ω ω' ε : CoreArithmeticNs1920 n K} {h s : IsPolynomialRingsEqPred490 n K} {c d : Fin n → ℤ}
variable (A ε) in
def MatrixLinearNs898 : Set (CoreArithmeticNs1920 n K) := {x | x ∈ PolynomialRingsNs654 A ∧ (1 - ε) * x = 1 - ε}
variable (K d) in
abbrev TensorLiouvilleNs94 : CoreArithmeticNs1920 n K := propIndicator K fun a => d a ≠ 0
theorem core_arithmetic_eq_lem_7956 (t : K) (g : CoreArithmeticNs1920 n K) : matrix_eq_lem_36 (TensorLiouvilleNs94 K d) (t • g) = t ^ (Finset.univ.filter fun a => d a ≠ 0).card * matrix_eq_lem_36 (TensorLiouvilleNs94 K d) g := by
  rw [← one_mul g, ← smul_mul_assoc, deriv_eq_zero_lem_112 matrix_lt_lem_82 (Or.inl (by rw [mul_smul_comm, mul_one, smul_mul_assoc, matrix_lt_lem_82])), one_mul, matrix_eq_lem_36,
    mul_smul_comm, mul_one, smul_mul_assoc, matrix_lt_lem_82, show t • TensorLiouvilleNs94 K d + (1 - TensorLiouvilleNs94 K d) = diagonal fun a => if d a ≠ 0 then t else 1 by
      ext a b; by_cases e : a = b <;> by_cases f : d b = 0 <;> simp [propIndicator, e, f], det_diagonal, Finset.prod_ite]
  simp
variable (A) in
def WittSubspaceNs282 {t : K} (t0 : t ≠ 0) : AddSubgroup (Fin n → ℤ) where
  carrier := {c | tau_2 t c ∈ PolynomialRingsNs654 A}
  zero_mem' := show tau_2 t 0 ∈ PolynomialRingsNs654 A from matrix_linear_eq_lem_5600 (n := n) t ▸ one_mem _
  add_mem' := fun {a b} p q => show tau_2 t (a + b) ∈ PolynomialRingsNs654 A from abs_exists_lem_250 t0 a b ▸ mul_mem p q
  neg_mem' := fun {a} p => by
    obtain ⟨g, q, r⟩ := linear_recurrence_ne_zero_lem_20 p
    rwa [← left_inv_eq_right_inv (by rw [abs_exists_lem_250 t0, neg_add_cancel, matrix_linear_eq_lem_5600] : tau_2 t (-a) * tau_2 t a = 1) r] at q
variable (σ : IsMultiplicativeSpectrumPoint A ε h d)
include σ
theorem IsMultiplicativeSpectrumPoint.eq : ε * TensorLiouvilleNs94 K d = TensorLiouvilleNs94 K d := Matrix.ext_of_mulVec_single fun b => by
  rw [← mulVec_mulVec, TensorLiouvilleNs94, propIndicator, matrix_linear_eq_lem_9580]
  split_ifs with f
  · rw [one_smul, σ.expDef_4 (matrix_linear_mem_lem_1236 b) f]
  · rw [zero_smul, mulVec_zero]
theorem IsMultiplicativeSpectrumPoint.core_arithmetic_eq_lem_218 (w : ω ∈ MatrixLinearNs730 A) : TensorLiouvilleNs94 K d * ω = TensorLiouvilleNs94 K d * ω * TensorLiouvilleNs94 K d :=
  matrix_eq_zero_lem_288 fun a b p q => σ.toMatrixLinearNs2444.matrix_linear_mem_lem_470 w σ.mvpoly_poly_det_exists_lem_2.1 a b (by rwa [not_not.1 q, sub_zero])
theorem IsMultiplicativeSpectrumPoint.submoduleMatrixMatrixDef_2 (w : ω ∈ MatrixLinearNs730 A) : ω * TensorLiouvilleNs94 K d = TensorLiouvilleNs94 K d * ω * TensorLiouvilleNs94 K d :=
  matrix_lt_lem_102 fun a b p q => σ.toMatrixLinearNs2444.matrix_linear_mem_lem_470 w σ.mvpoly_poly_det_exists_lem_2.1 a b (by rwa [not_not.1 p, zero_sub, mem_singleton_iff, neg_eq_zero])
theorem IsMultiplicativeSpectrumPoint.witt_subspace_eq_lem_6 (k : g ∈ PolynomialRingsNs654 A) (z : ∀ a b, d a = 0 → d b = 0 → (g - 1) a b = 0) : g ∈ MatrixLinearNs898 A ε := by
  have e1 : (1 - ε) * (1 - TensorLiouvilleNs94 K d) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.eq, one_mul, sub_self, sub_zero]
  have e2 : (1 - TensorLiouvilleNs94 K d) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, σ.core_arithmetic_eq_lem_218 σ.cen, ← σ.submoduleMatrixMatrixDef_2 σ.cen, σ.eq, mul_one, sub_self, sub_zero]
  have matrix_linear_eq_lem_9940 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.idem, one_mul, sub_self, sub_zero]
  have matrix_linear_eq_lem_662 : (1 - TensorLiouvilleNs94 K d) * (g - 1) * (1 - TensorLiouvilleNs94 K d) = 0 := Matrix.ext fun a b => by
    rw [TensorLiouvilleNs94, propIndicator, ← diagonal_one, diagonal_sub, mul_diagonal, diagonal_mul, diagonal_one]
    by_cases p : d a = 0 <;> by_cases q : d b = 0 <;> simp [p, q, z, -Matrix.sub_apply]
  refine ⟨k, sub_eq_zero.1 ?_⟩
  rw [← mul_sub_one, ← matrix_linear_eq_lem_9940, mul_assoc, ((matrix_linear_mem_lem_1672 k (sub_mem (one_mem _) σ.cen)).sub_right (.one_right _)).eq]
  calc _ = (1 - ε) * (1 - TensorLiouvilleNs94 K d) * ((g - 1) * ((1 - TensorLiouvilleNs94 K d) * (1 - ε))) := by rw [e1, e2]
    _ = (1 - ε) * ((1 - TensorLiouvilleNs94 K d) * (g - 1) * (1 - TensorLiouvilleNs94 K d)) * (1 - ε) := by simp only [mul_assoc]
    _ = 0 := by rw [matrix_linear_eq_lem_662, mul_zero, zero_mul]
theorem IsMultiplicativeSpectrumPoint.matrix_linear_ne_zero_lem_132 (w : ω ∈ MatrixLinearNs730 A) (z : ω * TensorLiouvilleNs94 K d ≠ 0) : matrix_eq_lem_36 (TensorLiouvilleNs94 K d) ω ≠ 0 := fun e => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have e1 := congrArg (TensorLiouvilleNs94 K d *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, matrix_lt_lem_82, mul_one, sub_self, add_zero, mulVec_zero] at e1
  rw [add_mulVec, e1, zero_add, sub_mulVec, one_mulVec, sub_eq_zero] at e
  rw [← σ.submoduleMatrixMatrixDef_2 w, ← mulVec_mulVec, ← e] at e1
  exact z (by rw [← σ.eq, ← mul_assoc, σ.polynomialRingsDef_528 ω w v (by rw [e, mulVec_mulVec, σ.eq]) v0 e1, zero_mul])
theorem IsMultiplicativeSpectrumPoint.matrix_linear_mem_lem_1522 (a : MatrixLinearNs2814 A g) (f : ∀ s, PolynomialRingsNs1066 A h s → g *ᵥ s = s) (p : c ∈ PolynomialRingsNs64 A d) : g ∈ CoreArithmeticNs3798 K c {0} := by
  obtain ⟨s, k, e⟩ := σ.subsetLogPrice p
  exact matrix_linear_mem_lem_2044 (by rw [← e, a, f s k])
theorem IsMultiplicativeSpectrumPoint.matrix_eq_lem_1402 (ex : CoreArithmeticNs3740.ConvexMeasureStruct90) (a1 : MatrixLinearNs2814 A g) (e : g * g' = 1) (a2 : ∀ ω ∈ MatrixLinearNs730 A, Commute ω g) (f : ∀ s, PolynomialRingsNs1066 A h s → g *ᵥ s = s) :
    ∃ ω : Fin n → CoreArithmeticNs1920 n K, (∀ a, ω a ∈ MatrixLinearNs730 A ∧ matrix_eq_lem_36 (TensorLiouvilleNs94 K d) (ω a) ≠ 0 ∧ (d a = 0 → ω a = 1) ∧ g *ᵥ ε *ᵥ Pi.single a 1 = ω a *ᵥ ε *ᵥ Pi.single a 1) ∧
      ∀ i a b, A (Pi.single i 1) a b ≠ 0 → matrix_eq_lem_36 (TensorLiouvilleNs94 K d) (ω a) = matrix_eq_lem_36 (TensorLiouvilleNs94 K d) (ω i) * matrix_eq_lem_36 (TensorLiouvilleNs94 K d) (ω b) := by
  have l := σ.toMatrixLinearNs2444
  have IsNormLePred22 : ∀ ω ∈ MatrixLinearNs730 A, ∀ y, g *ᵥ ω *ᵥ y = ω *ᵥ g *ᵥ y := fun ω w y => by rw [mulVec_mulVec, ← (a2 ω w).eq, mulVec_mulVec]
  have complexAnalyticDef_42 : ∀ y, ε *ᵥ ε *ᵥ y = ε *ᵥ y := fun y => by rw [mulVec_mulVec, σ.idem]
  have : ∀ a, ∃ ω ∈ MatrixLinearNs730 A, matrix_eq_lem_36 (TensorLiouvilleNs94 K d) ω ≠ 0 ∧ (d a = 0 → ω = 1) ∧ ∀ y ∈ ConvexMeasureNs1494 A d (· a), g *ᵥ ε *ᵥ y = ω *ᵥ ε *ᵥ y := fun a => by
    by_cases z : d a = 0
    · refine ⟨1, one_mem _, by rw [matrix_det_eq_lem_68 matrix_lt_lem_82]; exact one_ne_zero, fun _ => rfl, fun y p => ?_⟩
      rw [one_mulVec]
      exact Submodule.span_induction (p := fun v _ => g *ᵥ v = v) (by rintro _ ⟨ω, w, s, k, rfl⟩; rw [IsNormLePred22 ω w, f s k]) (mulVec_zero _)
        (fun _ _ _ _ p q => by rw [mulVec_add, p, q]) (fun _ _ _ p => by rw [mulVec_smul, p])
        (σ.prod_mem_of_submodule_lem_12 _ (complexAnalyticDef_42 y) (by rw [matrix_eq_lem_1010 σ.cen, σ.mvpoly_poly_eq_lem_20.2 (z ▸ coeff_iff_lem_68.1 p d σ.mvpoly_poly_det_exists_lem_2), mulVec_zero]))
    have r := (σ.matrix_linear_exists_of_poly_lem ex one_ne_zero z).1
    obtain ⟨ω, w, q⟩ := r _ (matrix_linear_mem_lem_2230 (fun c => σ.matrix_linear_mem_lem_1522 a1 f) (matrix_linear_mem_lem_1236 a))
    refine ⟨ω, w, σ.matrix_linear_ne_zero_lem_132 w fun y => ?_, fun y => (z y).elim, fun y p => ?_⟩
    · have := congrArg (fun B => g' *ᵥ B *ᵥ Pi.single a 1) y
      simp only [← mulVec_mulVec, propIndicator, matrix_linear_eq_lem_9580, if_pos z, one_smul, ← q, zero_mulVec, mulVec_zero] at this
      rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec] at this
      simpa using this
    · obtain ⟨φ, u, v⟩ := r y p
      rw [σ.expDef_4 p z, v, IsNormLePred22 φ u, q, l.matrix_linear_eq_lem_2360 u w]
  choose ω abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 using this
  refine ⟨ω, fun a => ⟨abelianHeightsDef_260 a, complexAnalyticDef_38 a, complexAnalyticDef_128 a, complexAnalyticDef_66 a _ (matrix_linear_mem_lem_1236 a)⟩, fun i a b z => ?_⟩
  by_cases k : d i = 0 ∧ d b = 0
  · rw [complexAnalyticDef_128 i k.1, complexAnalyticDef_128 b k.2, complexAnalyticDef_128 a (by rw [σ.mvpoly_poly_det_exists_lem_2.1 i a b z, k.1, k.2, add_zero]), matrix_det_eq_lem_68 matrix_lt_lem_82, one_mul]
  have core_arithmetic_le_lem_1694 : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ ConvexMeasureNs1494 A d (· a) := matrix_linear_ne_zero_lem_444 (matrix_linear_mem_lem_1236 i) (matrix_linear_mem_lem_1236 b) fun c p => (p.1 i a b z).symm
  have y2 : ε *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := (not_and_or.1 k).elim
    (fun k => by rw [mulVec_mulVec, ← l.submodule_matrix_mem_lem_6 σ.cen, σ.expDef_4 (matrix_linear_mem_lem_1236 i) k]) fun k => by rw [← matrix_eq_lem_1010 σ.cen, σ.expDef_4 (matrix_linear_mem_lem_1236 b) k]
  have h_val_hyp_172 : A (ε *ᵥ Pi.single i 1) *ᵥ ε *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := by
    rw [l.submodule_matrix_mem_lem_6 σ.cen, ← mulVec_mulVec, matrix_eq_lem_1010 σ.cen, y2, y2]
  have IsWittSubspaceLtPred50 := a1.matrix_linear_le_of_matrix_lem_2 (ε *ᵥ Pi.single i 1) (ε *ᵥ Pi.single b 1)
  rw [complexAnalyticDef_66 i _ (matrix_linear_mem_lem_1236 i), complexAnalyticDef_66 b _ (matrix_linear_mem_lem_1236 b), l.submodule_matrix_mem_lem_6 (abelianHeightsDef_260 i), ← mulVec_mulVec, matrix_eq_lem_1010 (abelianHeightsDef_260 b), h_val_hyp_172, ← y2, complexAnalyticDef_66 a _ core_arithmetic_le_lem_1694, y2, mulVec_mulVec _ (ω i),
    ← sub_eq_zero, ← sub_mulVec] at IsWittSubspaceLtPred50
  have := σ.polynomialRingsDef_528 _ (sub_mem (abelianHeightsDef_260 a) (mul_mem (abelianHeightsDef_260 i) (abelianHeightsDef_260 b))) _ y2 (fun y => z (by simpa using congrFun y a)) IsWittSubspaceLtPred50
  rw [sub_mul, sub_eq_zero] at this
  have q : ∀ ω, matrix_eq_lem_36 (TensorLiouvilleNs94 K d) (ω * ε) = matrix_eq_lem_36 (TensorLiouvilleNs94 K d) ω := fun ω => by rw [matrix_eq_lem_36, mul_assoc, mul_assoc, σ.eq, matrix_eq_lem_36, mul_assoc]
  rw [← q, this, q, deriv_eq_zero_lem_112 matrix_lt_lem_82 (Or.inl (σ.core_arithmetic_eq_lem_218 (abelianHeightsDef_260 i)))]
theorem IsMultiplicativeSpectrumPoint.combinatoricsGraphDef_24 (a : MatrixLinearNs2814 A g) (e : g * g' = 1) (z : g *ᵥ h = h) {f : Fin n → Fin n} (p : ∀ a, g a (f a) ≠ 0) (k : PolynomialRingsNs1066 A h s)
    (q : A s = mvpoly_poly_tot_deg_le_lem_236 K c) : A (g *ᵥ s) = mvpoly_poly_tot_deg_le_lem_236 K (c ∘ f) := by
  have r := a s
  rw [q] at r
  obtain ⟨c', q'⟩ := σ.matrix_eq_lem_1490 _ ⟨submodule_eq_lem_30 e r, fun b y => by
    have : A h *ᵥ g' *ᵥ b = 0 := by
      rw [← one_mulVec (A h *ᵥ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a.matrix_linear_le_of_matrix_lem_2, z, mulVec_mulVec b, e, one_mulVec, y, mulVec_zero]
    rw [← one_mulVec b, ← e, ← mulVec_mulVec, ← a.matrix_linear_le_of_matrix_lem_2, k.2 _ this, mulVec_zero]⟩
  rw [q'] at r ⊢
  refine congrArg _ (funext fun s => ?_)
  have := artinGaloisDef_934 r s (f s)
  rw [mvpoly_poly_tot_deg_le_lem_236, mvpoly_poly_tot_deg_le_lem_236, mul_diagonal, diagonal_mul, mul_comm] at this
  exact (Int.cast_injective (mul_right_cancel₀ (p s) this)).symm
end
theorem core_arithmetic_eq_lem_25378 {K : Type} [NormedField K] {a b : CoreArithmeticNs1920 n K} {c c' : ℝ} (p : ArtinGaloisNs2372 c a) (q : ArtinGaloisNs2372 c' b) : ArtinGaloisNs2372 (n * (c * c')) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  simpa using norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (p i k) (q k j)

variable {p : ℕ} [Fact p.Prime] {A : CoreArithmeticNs632 n ℚ_[p]} {ε : CoreArithmeticNs1920 n ℚ_[p]} {h : IsPolynomialRingsEqPred490 n ℚ_[p]} {d : Fin n → ℤ} (σ : IsMultiplicativeSpectrumPoint A ε h d) (ex : CoreArithmeticNs3740.ConvexMeasureStruct90)
include σ ex
theorem IsMultiplicativeSpectrumPoint.tor {ι : Type} {m m' : ι → CoreArithmeticNs1920 n ℚ_[p]} (a : ∀ i, MatrixLinearNs2814 A (m i) ∧ m i * m' i = 1 ∧ (∀ ω ∈ MatrixLinearNs730 A, Commute ω (m i)) ∧
    ∀ s, PolynomialRingsNs1066 A h s → m i *ᵥ s = s) (b : ConvexMeasureNs2218 fun i => (1 - ε) * m i) :
    ∃ c : ι → Fin n → ℤ, (∀ i, tau_2 (p : ℚ_[p]) (c i) ∈ MatrixLinearNs898 A ε) ∧ ConvexMeasureNs2218 fun i => tau_2 (p : ℚ_[p]) (-c i + -c i) * m i := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ a, ∃ η ∈ PolynomialRingsNs64 A d, η ∈ WittSubspaceNs282 A p0 ∧ ∀ c ∈ PolynomialRingsNs64 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b ∧ (∑ b, η b * η b = 0 → c a = 0) :=
    fun a => by
      by_cases z : d a = 0
      · exact ⟨0, zero_mem _, zero_mem _, fun c q => by simp [q.2 a z]⟩
      obtain ⟨η, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := (σ.matrix_linear_exists_of_poly_lem ex p0 z).2
      exact ⟨η, witt_subspace_eq_lem_336, matrix_linear_ne_zero_lem_334, fun c q => ⟨core_arithmetic_exists_lem_1208 c q, fun y => by
        have := (Finset.sum_mul_self_eq_zero_iff _ _).1 y a (Finset.mem_univ a); omega⟩⟩
  choose η h1 h2 h3 using this
  obtain ⟨C, hC⟩ := convex_measure_prop_lem _ η h1 (fun c q a => h3 a c q) (Finset.univ.filter fun a => d a ≠ 0).card
  choose ω abelianHeightsDef_260 complexAnalyticDef_38 using fun i => σ.matrix_eq_lem_1402 ex (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2
  choose k hk using fun i => hC (fun a => (matrix_eq_lem_36 (TensorLiouvilleNs94 _ d) (ω i a)).valuation) ⟨fun s a b z => by
    simp only [complexAnalyticDef_38 i s a b z, Padic.valuation_mul (abelianHeightsDef_260 i s).2.1 (abelianHeightsDef_260 i b).2.1], fun a z => by
      simp only [(abelianHeightsDef_260 i a).2.2.1 z, matrix_det_eq_lem_68 matrix_lt_lem_82, Padic.valuation_one]⟩
  have c1 : ∀ i, ∑ a, k i a • η a ∈ PolynomialRingsNs64 A d := fun i => sum_mem fun a _ => zsmul_mem (h1 a) _
  have c2 : ∀ i, ∑ a, k i a • η a ∈ WittSubspaceNs282 A p0 := fun i => sum_mem fun a _ => zsmul_mem (h2 a) _
  obtain ⟨c, hc⟩ : ∃ c : ι → Fin n → ℤ, ∀ i, ∑ a, k i a • η a = c i := ⟨_, fun _ => rfl⟩
  simp only [hc] at c1 c2 hk
  refine ⟨c, fun i => σ.witt_subspace_eq_lem_6 (c2 i) fun s t y _ => by simp [tau_2, diagonal_apply, one_apply, (c1 i).2 s y], fun s t => ?_⟩
  have e : ∀ i, (tau_2 (p : ℚ_[p]) (-c i + -c i) * m i) s t = (p : ℚ_[p]) ^ (-(2 * c i t)) * m i s t := fun i => by
    rw [tau_2, diagonal_mul]
    by_cases y : c i s - c i t = 0
    · rw [Pi.add_apply, Pi.neg_apply, sub_eq_zero.1 y, two_mul, neg_add]
    · rw [σ.matrix_linear_mem_lem_1522 (a i).1 (a i).2.2.2 (c1 i) s t y, mul_zero, mul_zero]
  have f := fun i => congrFun (abelianHeightsDef_260 i t).2.2.2 s
  simp only [e]
  by_cases z : d t = 0
  · convert add_mem (norm_mem_lem_2 (ε s t)) (b s t) using 2 with i
    have := f i
    rw [(abelianHeightsDef_260 i t).2.2.1 z, one_mulVec, mulVec_mulVec, ← ((a i).2.2.1 ε σ.cen).eq, mulVec_single_one, mulVec_single_one] at this
    rw [(c1 i).2 t z, Pi.add_apply]
    beta_reduce
    rw [sub_mul, one_mul, Matrix.sub_apply, show (ε * m i) s t = ε s t from this]
    simp
  have MatrixLinearNs996 := Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ t, z⟩ : t ∈ Finset.univ.filter fun a => d a ≠ 0)
  have q : ∀ ω, matrix_eq_lem_36 (TensorLiouvilleNs94 ℚ_[p] d) (ω * TensorLiouvilleNs94 _ d) = matrix_eq_lem_36 (TensorLiouvilleNs94 _ d) ω := fun ω => by rw [matrix_eq_lem_36, mul_assoc, mul_assoc, matrix_lt_lem_82, matrix_eq_lem_36, mul_assoc]
  convert matrix_linear_exists_lem_198 ((MatrixLinearNs730 A).toSubmodule.map (LinearMap.mulRight ℚ_[p] (TensorLiouvilleNs94 _ d))) (δ := matrix_eq_lem_36 (TensorLiouvilleNs94 _ d)) (Continuous.matrix_det
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const)) MatrixLinearNs996 core_arithmetic_eq_lem_7956
    (by rintro _ ⟨x, x1, rfl⟩ y; exact (q x).trans_ne (σ.matrix_linear_ne_zero_lem_132 x1 y)) (g := fun i => (p : ℚ_[p]) ^ (-(2 * c i t)) • (ω i t * TensorLiouvilleNs94 _ d))
    (fun i => Submodule.smul_mem _ _ ⟨_, (abelianHeightsDef_260 i t).1, rfl⟩) ⟨p ^ C, fun i => ?_⟩ s t using 2 with i
  · have := f i
    rw [σ.expDef_4 (matrix_linear_mem_lem_1236 t) z, mulVec_single_one, mulVec_single_one] at this
    beta_reduce
    rw [Matrix.smul_apply, TensorLiouvilleNs94, propIndicator, mul_diagonal, if_pos z, mul_one, show m i s t = ω i t s t from this, smul_eq_mul]
  have y := pow_ne_zero (Finset.univ.filter fun a => d a ≠ 0).card (zpow_ne_zero (-(2 * c i t)) p0)
  have := hk i MatrixLinearNs996 t
  show ‖matrix_eq_lem_36 _ _‖ ≤ _
  rw [core_arithmetic_eq_lem_7956, q, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero y (abelianHeightsDef_260 i t).2.1), Padic.valuation_mul y (abelianHeightsDef_260 i t).2.1, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by linarith)
theorem IsMultiplicativeSpectrumPoint.matrix_linear_prop_of_matrix_lem (fx : IsFinrankSubmoduleAbsExistsPred2) (G : Subgroup (CoreArithmeticNs1920 n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, MatrixLinearNs2814 A g.1 ∧ ∀ ω ∈ MatrixLinearNs730 A, Commute ω g.1)
    (g2 : ∀ g : (CoreArithmeticNs1920 n ℚ_[p])ˣ, g.1 ∈ MatrixLinearNs898 A ε → g ∈ G) (coreArithmeticDef_2204 : ConvexMeasureNs2218 fun g : G => (1 - ε) * g.1.1) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, ArtinGaloisNs2372 R g.1) → ∃ x ∈ MatrixLinearNs898 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, ArtinGaloisNs2372 C (x * g.1 * x') := by
  have l := σ.toMatrixLinearNs2444
  have un : ∀ x ∈ MatrixLinearNs898 A ε, ∃ g : G, g.1.1 = x := fun x a => let ⟨y, _, e⟩ := linear_recurrence_ne_zero_lem_20 a.1
    ⟨⟨⟨x, y, e, mul_eq_one_comm.1 e⟩, g2 _ a⟩, rfl⟩
  obtain ⟨P, u, u', m, v, v', fin, bu, bv, c⟩ := l.matrix_linear_mem_of_mvpoly_poly_lem_134 σ.matrixLinearDef_1292 G (fun g a => (g1 g a).1) fun j z s => by
    have k := (matrix_linear_eq_lem_2300 σ.mvpoly_poly_det_exists_lem_2.1 z).smul s
    obtain ⟨g, e⟩ := un _ ⟨matrix_linear_mem_lem_2034 (matrix_linear_eq_lem_2300 σ.mvpoly_poly_det_exists_lem_2.1 z) s, by
      obtain ⟨c, e, -⟩ := sum_eq_lem_1124 k
      have : (1 - ε) * s • A (Pi.single j 1) = 0 := by rw [mul_smul_comm, sub_mul, one_mul, ← l.submodule_matrix_mem_lem_6 σ.cen, σ.expDef_4 (matrix_linear_mem_lem_1236 j) z, sub_self, smul_zero]
      rw [e, mul_add, mul_add, ← mul_assoc, ← mul_assoc, this, mul_one, zero_mul, zero_mul, add_zero, add_zero]⟩
    exact ⟨g.1, g.2, by rw [e, map_smul]⟩
  choose U hU using fun g => un _ (σ.witt_subspace_eq_lem_6 (Submonoid.subset_closure (l.log_eq_lem_2 (c g).hu.1 (matrix_linear_mem_lem_2726 (c g).hu.2.1))) fun a b y z =>
    (c g).hu.2.1 a b (by simp [y, z]))
  choose V hV using fun g => un _ (σ.witt_subspace_eq_lem_6 (Submonoid.subset_closure (l.log_eq_lem_2 (c g).core_arithmetic_eq_lem_15176.1 (matrix_linear_mem_lem_2726 (c g).core_arithmetic_eq_lem_15176.2.1))) fun a b y z =>
    (c g).core_arithmetic_eq_lem_15176.2.1 a b (by simp [y, z]))
  have hm : ∀ g : G, MatrixLinearNs2814 A g.1.1 := fun g => (g1 _ g.2).1
  have core_arithmetic_iff_lem_206 : ∀ g : G, g.1.1 * g⁻¹.1.1 = 1 := fun g => g.1.mul_inv
  have artin_galois_le_lem_818 : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ => rfl
  have sum_exists_lem_330 : ∀ g, ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 *ᵥ h = h := fun g => by
    have e : ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 = m g := by
      rw [artin_galois_le_lem_818, artin_galois_le_lem_818, (c g).eq, hV, ← hU, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 _), one_mul, mul_assoc, mul_eq_one_comm.1 (c g).core_arithmetic_eq_lem_15176.2.2,
        mul_one]
    generalize (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w at e
    have : w.1.1 * A h = A h * w.1.1 := by
      rw [e, σ.matrixLinearDef_1292]; ext a b
      rw [mvpoly_poly_tot_deg_le_lem_236, mul_diagonal, diagonal_mul]
      by_cases z : d a = d b
      · rw [z, mul_comm]
      · rw [(c g).hm a b z, mul_zero, zero_mul]
    exact sub_eq_zero.1 (l.inj (by rw [map_sub, sub_eq_zero]; exact w.1.isUnit.mul_right_cancel ((hm w h).symm.trans this)))
  have : ∀ f : Fin n → Fin n, ∃ r : G, ∀ w : G, w.1.1 *ᵥ h = h → (∀ a, w.1.1 a (f a) ≠ 0) → ∀ s, PolynomialRingsNs1066 A h s → (r⁻¹ * w).1.1 *ᵥ s = s :=
    fun f => by
      by_cases k : ∃ r : G, r.1.1 *ᵥ h = h ∧ ∀ a, r.1.1 a (f a) ≠ 0
      · obtain ⟨r, r1, r2⟩ := k
        refine ⟨r, fun w a b s k => ?_⟩
        obtain ⟨c, q⟩ := σ.matrix_eq_lem_1490 s k
        rw [artin_galois_le_lem_818, ← mulVec_mulVec, show w.1.1 *ᵥ s = r.1.1 *ᵥ s from sub_eq_zero.1 (l.inj (by
          rw [map_sub, σ.combinatoricsGraphDef_24 (hm w) (core_arithmetic_iff_lem_206 w) a b k q, σ.combinatoricsGraphDef_24 (hm r) (core_arithmetic_iff_lem_206 r) r1 r2 k q, sub_self])), mulVec_mulVec,
          mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 r), one_mulVec]
      · exact ⟨1, fun w a b => (k ⟨w, a, b⟩).elim⟩
  choose r hr using this
  have : ∀ (w : G) a, ∃ b, w.1.1 a b ≠ 0 := fun w a => by
    by_contra! z
    have := artinGaloisDef_934 (core_arithmetic_iff_lem_206 w) a a
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul], one_apply_eq] at this
    exact zero_ne_one this
  choose f hf using this
  obtain ⟨w, hw⟩ : ∃ w : G → G, ∀ g, (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w g := ⟨_, fun _ => rfl⟩
  simp only [hw] at sum_exists_lem_330
  obtain ⟨t, t1, t2⟩ := σ.tor ex (m := fun g => ((r (f (w g)))⁻¹ * w g).1.1) (fun g => ⟨hm _, core_arithmetic_iff_lem_206 _, (g1 _ (Subtype.mem _)).2,
    hr _ _ (sum_exists_lem_330 g) (hf _)⟩) fun a b => let ⟨C, e⟩ := coreArithmeticDef_2204 a b; ⟨C, fun g => e _⟩
  choose T hT using fun g => un _ (t1 g)
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have bi : ∀ {F : G → G}, ConvexMeasureNs2218 (fun g => (F g).1.1) → ConvexMeasureNs2218 fun g => (F g)⁻¹.1.1 := fun b => l.matrix_linear_eq_lem_564 (fun _ => hm _) (fun _ => core_arithmetic_iff_lem_206 _) b
  obtain ⟨a, b, poly_prop_of_coeff_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4, e⟩ : ∃ a b : G → G, ConvexMeasureNs2218 (fun g => (a g).1.1) ∧ ConvexMeasureNs2218 (fun g => (b g).1.1) ∧ ∀ g, g = a g * T g ^ 2 * b g := by
    refine ⟨fun g => (P g).1⁻¹ * U g * r (f (w g)), fun g => (T g)⁻¹ * (T g)⁻¹ * ((r (f (w g)))⁻¹ * w g) * (V g)⁻¹ * (P g).2⁻¹,
      ((bi (.fin (fin.image fun q => q.1.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)).mul (funext hU ▸ bu)).mul
        (.fin (finite_range fun f => (r f).1.1) fun g => ⟨_, rfl⟩), ConvexMeasureNs2218.mul (ConvexMeasureNs2218.mul ?_ (bi (funext hV ▸ bv)))
        (bi (.fin (fin.image fun q => q.2.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)), fun g => ?_⟩
    · convert t2 using 2 with g
      rw [← abs_exists_lem_250 p0, left_inv_eq_right_inv (by rw [hT, abs_exists_lem_250 p0, neg_add_cancel, matrix_linear_eq_lem_5600] : tau_2 _ (-t g) * (T g).1.1 = 1) (core_arithmetic_iff_lem_206 _)]
      rfl
    · beta_reduce
      generalize r (f (w g)) = R
      rw [← hw]; group
  obtain ⟨C1, witt_subspace_eq_lem_336⟩ := norm_iff_lem_56.1 poly_prop_of_coeff_lem_4
  obtain ⟨ArtinGaloisNs674, core_arithmetic_exists_lem_182⟩ := norm_iff_lem_56.1 (bi poly_prop_of_coeff_lem_4)
  obtain ⟨MatrixLinearNs1582, matrix_linear_ne_zero_lem_334⟩ := norm_iff_lem_56.1 matrix_det_ne_zero_of_lin_indep_lem_4
  obtain ⟨PolynomialRingsNs1868, core_arithmetic_exists_lem_1208⟩ := norm_iff_lem_56.1 (bi matrix_det_ne_zero_of_lin_indep_lem_4)
  obtain ⟨C, hC⟩ := fx _ n G (max (max C1 ArtinGaloisNs674) (max MatrixLinearNs1582 PolynomialRingsNs1868)) fun g k => ⟨_, (a ⟨g, k⟩).2, _, (T ⟨g, k⟩).2, _, (b ⟨g, k⟩).2,
    hT _ ▸ isDiag_diagonal _, congrArg Subtype.val (e ⟨g, k⟩), fun i j => le_max_of_le_left (le_max_of_le_left (witt_subspace_eq_lem_336 _ i j)),
    fun i j => le_max_of_le_left (le_max_of_le_right (core_arithmetic_exists_lem_182 _ i j)), fun i j => le_max_of_le_right (le_max_of_le_left (matrix_linear_ne_zero_lem_334 _ i j)),
    fun i j => le_max_of_le_right (le_max_of_le_right (core_arithmetic_exists_lem_1208 _ i j))⟩
  refine ⟨n * (n * (n * (PolynomialRingsNs1868 * ArtinGaloisNs674) * C) * (n * (C1 * MatrixLinearNs1582))), fun Δ k R => ?_⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hC Δ k R
  obtain ⟨y, rfl⟩ : ∃ y : G, z = y⁻¹.1 := ⟨⟨z, matrix_linear_mem_lem_1776⟩⁻¹, rfl⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := (hm (b y)⁻¹).core_arithmetic_le_lem_90 (core_arithmetic_iff_lem_206 _) (mul_mem (t1 y).1 (t1 y).1)
  have e1 : ((b y)⁻¹ * (T y * T y) * b y).1.1 = x := by rw [artin_galois_le_lem_818, artin_galois_le_lem_818, artin_galois_le_lem_818, hT, core_arithmetic_le_lem_5742, mul_assoc, mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 _), mul_one]
  refine ⟨_, ⟨e1 ▸ x1, ?_⟩, _, core_arithmetic_iff_lem_206 ((b y)⁻¹ * (T y * T y) * b y), fun g q => ?_⟩
  · have cm := fun g : G => ((g1 _ g.2).2 _ (sub_mem (one_mem _) σ.cen)).eq
    rw [artin_galois_le_lem_818, artin_galois_le_lem_818, artin_galois_le_lem_818, hT, ← mul_assoc, ← mul_assoc, cm, mul_assoc _ (1 - ε), ← mul_assoc (1 - ε), (t1 y).2, (t1 y).2, mul_assoc, cm,
      ← mul_assoc, mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 _), one_mul]
  · convert core_arithmetic_eq_lem_25378 (core_arithmetic_eq_lem_25378 (core_arithmetic_eq_lem_25378 (core_arithmetic_exists_lem_1208 y) (core_arithmetic_exists_lem_182 y)) (matrix_linear_ne_zero_lem_38 g q)) (core_arithmetic_eq_lem_25378 (witt_subspace_eq_lem_336 y) (matrix_linear_ne_zero_lem_334 y)) using 1
    have : ∀ a T b x : G, b⁻¹ * (T * T) * b * x * (b⁻¹ * (T * T) * b)⁻¹ =
        b⁻¹ * a⁻¹ * ((a * T ^ 2 * b)⁻¹⁻¹ * x * (a * T ^ 2 * b)⁻¹) * (a * b) := fun a T b x => by
      simp only [pow_two, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have := this (a y) (T y) (b y) ⟨g, k q⟩
    rw [← e y] at this
    exact congrArg (fun g : G => g.1.1) this

end PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402
