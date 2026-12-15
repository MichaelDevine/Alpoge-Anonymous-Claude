import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearNs1928
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs2860
open Matrix Filter
open L (MatrixLinearNs2814 matrix_linear_mem_of_submodule_lem_112 convex_measure_iff_lem_52 matrixDef_478)
open PolynomialRingsNs606 (CoreArithmeticNs42 IsMatrixLtPred28)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K K' : Type} [Field K] [Field K'] {g : GL (Fin n) K}
def artinGaloisDef_98 {ι : Type} (R : Type) [CommRing R] (a : ι → ℤ) : ι → R := fun i => a i
theorem den {ι : Type} [Fintype ι] (x : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  have : ∀ i, ∃ a : ℤ, (a : ℚ) = (∏ i, (x i).den : ℕ) * x i := fun i => by
    obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num, by rw [e]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose a h using this
  exact ⟨a, h⟩
theorem submodule_le_lem_224 [CharZero K] {U : MatrixLinearNs1520 n} {P : Submodule K (IsPolynomialRingsEqPred490 n K)} (h : ∀ a, submoduleDef_248 a ∈ U → artinGaloisDef_98 K a ∈ P) :
    Submodule.span K ((fun x i => (x i : K)) '' (U : Set (IsPolynomialRingsEqPred490 n ℚ))) ≤ P := Submodule.span_le.2 (by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨d, d0, a, e⟩ := den x
  have e1 : submoduleDef_248 a = (d : ℚ) • x := funext e
  have e2 : artinGaloisDef_98 K a = (d : K) • fun i => (x i : K) := funext fun i => by
    have := congrArg (Rat.cast : ℚ → K) (e i)
    simpa [artinGaloisDef_98] using this
  exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 (e2 ▸ h a (e1 ▸ U.smul_mem _ m)))
theorem matrix_linear_eq_lem_8606 [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (f f' : IsPolynomialRingsEqPred490 n K →ₗ[K] M) (h : ∀ a, f (artinGaloisDef_98 K a) = f' (artinGaloisDef_98 K a)) (x) :
    f x = f' x := submodule_le_lem_224 (U := ⊤) (P := f.eqLocus f') (fun a _ => h a) (matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial)
theorem matrix_sum_eq_lem_132 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : ad L S (f ∘ x) = (ad L R x).map f := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem matrix_eq_lem_1200 (R : Type) [CommRing R] (a : IsPolynomialRingsEqPred490 n ℤ) : ad L R (artinGaloisDef_98 R a) = matrixMatrixDef_208 R (ad L ℤ a) := matrix_sum_eq_lem_132 (Int.castRingHom R) a
theorem matrix_eq_lem_2654 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    matrixMatrixDef_208 R (A * B) = matrixMatrixDef_208 R A * matrixMatrixDef_208 R B := Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_prime_exists_of_zmod_lem {a b : Type} (κ : K →+* K') (A : Matrix a b ℤ) : (matrixMatrixDef_208 K A).map κ = matrixMatrixDef_208 K' A := Matrix.ext fun _ _ => map_intCast κ _
theorem matrix_eq_lem_340 {a b : Type} [Fintype b] (κ : K →+* K') (A : Matrix a b K) (x : b → ℤ) : A.map κ *ᵥ artinGaloisDef_98 K' x = κ ∘ (A *ᵥ artinGaloisDef_98 K x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum, artinGaloisDef_98]
theorem matrix_linear_eq_of_matrix_lem_924 {a b : Type} [Fintype a] [Fintype b] (κ : K →+* K') {g' : Matrix a a K} {g : Matrix b b K} {A B : Matrix a b ℤ} {x}
    (e : (g' * matrixMatrixDef_208 K A) *ᵥ artinGaloisDef_98 K x = (matrixMatrixDef_208 K B * g) *ᵥ artinGaloisDef_98 K x) : g'.map κ *ᵥ matrixMatrixDef_208 K' A *ᵥ artinGaloisDef_98 K' x = matrixMatrixDef_208 K' B *ᵥ g.map κ *ᵥ artinGaloisDef_98 K' x := by
  rw [mulVec_mulVec, mulVec_mulVec, ← matrix_prime_exists_of_zmod_lem κ A, ← matrix_prime_exists_of_zmod_lem κ B, ← Matrix.map_mul, ← Matrix.map_mul, matrix_eq_lem_340, matrix_eq_lem_340, e]
theorem polynomial_rings_prop_lem_102 [CharZero K] {A : CoreArithmeticNs1920 n K} (h : ∀ a, A * ad L K (artinGaloisDef_98 K a) = ad L K (A *ᵥ artinGaloisDef_98 K a) * A) : MatrixLinearNs2814 L A :=
  matrix_linear_eq_lem_8606 (LinearMap.mulLeft K A ∘ₗ matrixDef_478 L K) (LinearMap.mulRight K A ∘ₗ matrixDef_478 L K ∘ₗ A.mulVecLin) h
theorem matrix_linear_eq_zero_lem_1100 [CharZero K] {A : CoreArithmeticNs1920 n K} (h : ∀ a, A * matrixMatrixDef_208 K (ad L ℤ a) = matrixMatrixDef_208 K (ad L ℤ a) * A) : A ∈ cen L K :=
  matrix_linear_eq_lem_8606 (LinearMap.mulLeft K A ∘ₗ matrixDef_478 L K) (LinearMap.mulRight K A ∘ₗ matrixDef_478 L K) fun a => by
    have := h a
    rwa [← matrix_eq_lem_1200] at this
theorem matrix_linear_mem_of_submodule_lem_116 [CharZero K] {P : Submodule K (CoreArithmeticNs1920 n K)} (h : ∀ z : CoreArithmeticNs1920 n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → matrixMatrixDef_208 K z ∈ P) :
    ∀ z ∈ cen L K, z ∈ P := fun z m => by
  classical
  have k : ∀ φ : K →ₗ[ℚ] ℚ, (z.map fun t => (φ t : K)) ∈ P := fun φ => by
    obtain ⟨d, d0, w, e⟩ := den fun p : Fin n × Fin n => φ (z p.1 p.2)
    have s : ∀ (x : K) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := h (of fun i j => w (i, j)) fun a => Matrix.ext fun i j => by
      have := congrArg (fun t => (d : ℚ) * φ t) (congrFun₂ (m (artinGaloisDef_98 K a)) i j)
      simp only [matrix_eq_lem_1200, Matrix.mul_apply, map_sum, matrixMatrixDef_208, Matrix.map_apply, mul_comm (z i _), s, Finset.mul_sum] at this
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mul_apply, of_apply, Int.cast_sum, Int.cast_mul, e]
      convert this using 2 <;> ring
    rw [show matrixMatrixDef_208 K (of fun i j => w (i, j)) = (d : K) • z.map fun t => (φ t : K) from Matrix.ext fun i j => by
      simpa [matrixMatrixDef_208] using congrArg (Rat.cast : ℚ → K) (e (i, j))] at this
    exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 this
  have b := Module.Basis.ofVectorSpace ℚ K
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • z.map fun t => (b.coord k t : K) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem matrix_linear_mem_lem_1530 [CharZero K] {A : CoreArithmeticNs1920 n K} (h : ∀ z : CoreArithmeticNs1920 n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → matrixMatrixDef_208 K z * A = A * matrixMatrixDef_208 K z) :
    ∀ z ∈ cen L K, z * A = A * z := matrix_linear_mem_of_submodule_lem_116 (P := (LinearMap.mulRight K A).eqLocus (LinearMap.mulLeft K A)) h
theorem combinatorics_graph_iff_lem_98 {S : Set (CoreArithmeticNs1920 n K)} : g ∈ sum_iff_lem S ↔ ∀ z ∈ S, z * g.1 = g.1 * z :=
  ⟨fun h => h.1, fun h => ⟨h, fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem artin_galois_iff_lem_228 {x : IsPolynomialRingsEqPred490 n K} : g ∈ abs_exists_lem x ↔ g.1 *ᵥ x = x :=
  ⟨fun h => h.1, fun h => ⟨h, show g⁻¹.1 *ᵥ x = x by conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem submodule_iff_lem_66 : g ∈ G L K ↔ MatrixLinearNs2814 L g.1 ∧ ∀ z ∈ cen L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.1.core_arithmetic_eq_lem_90 g.mul_inv⟩, combinatorics_graph_iff_lem_98.2 h.2⟩⟩
theorem matrix_linear_mem_lem_1398 [CharZero K] [CharZero K'] (κ : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map κ g ∈ G L K' := by
  refine submodule_iff_lem_66.2 ⟨polynomial_rings_prop_lem_102 (A := g.1.map κ) fun a => ?_, matrix_linear_mem_lem_1530 (A := g.1.map κ) fun z m => ?_⟩
  · rw [matrix_eq_lem_340, matrix_sum_eq_lem_132, matrix_eq_lem_1200, ← matrix_prime_exists_of_zmod_lem κ, ← Matrix.map_mul, ← Matrix.map_mul, ← matrix_eq_lem_1200, (submodule_iff_lem_66.1 h).1]
  · rw [← matrix_prime_exists_of_zmod_lem κ, ← Matrix.map_mul, ← Matrix.map_mul, (submodule_iff_lem_66.1 h).2 _ (matrix_linear_eq_zero_lem_1100 fun a => by rw [← matrix_eq_lem_2654, ← matrix_eq_lem_2654, m])]
theorem prime_norm_le_lem_4 {v : Val K} {A : CoreArithmeticNs1920 n K} (h : MatrixLinearNs2280 v 1 A) : MatrixLinearNs2280 v 1 (A - 1) := by
  rw [sub_eq_add_neg]
  exact h.add fun i j => (v.ν.map_neg _).trans_le (mvpoly_poly_matrix_le_lem_16 i j)
end

section
variable {l : ℕ} [Fact l.Prime] {x y : ℚ_[l]} {u w : ℕ → ℤ} {a b c : Type}
theorem polynomial_rings_dvd_of_mvpoly_poly_lem {N : ℕ} {z : ℤ} (h : (N : ℤ) ∣ z) : ‖(z : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k))
theorem ExpStruct28 {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖(N : ℚ_[l])‖ < ε := by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := l))
  exact ⟨l ^ k, pow_pos (Fact.out : l.Prime).pos k, by rwa [Nat.cast_pow, norm_pow]⟩
theorem norm_le_lem_690 {r : ℝ} {z : ℚ_[l]} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
def MatrixLinearNs98 (x : ℚ_[l]) (u : ℕ → ℤ) : Prop := ∀ N : ℕ, 0 < N → ‖x - u N‖ ≤ ‖(N : ℚ_[l])‖
theorem MatrixLinearNs98.polynomial_rings_eq_lem_78 (h : MatrixLinearNs98 x u) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : MatrixLinearNs98 x w := fun N p =>
  norm_le_lem_690 (h N p) (polynomial_rings_dvd_of_mvpoly_poly_lem (e N p)) (by push_cast; ring)
theorem MatrixLinearNs98.eq (h : MatrixLinearNs98 x u) (h' : MatrixLinearNs98 y w) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : x = y := by
  by_contra d
  obtain ⟨N, p, q⟩ := ExpStruct28 (l := l) (norm_pos_iff.2 (sub_ne_zero.2 d))
  exact q.not_ge (norm_le_lem_690 (h.polynomial_rings_eq_lem_78 e N p) ((norm_neg _).trans_le (h' N p)) (by ring))
theorem MatrixLinearNs98.mvpoly_poly_eq_lem (h : MatrixLinearNs98 x u) : ‖x‖ ≤ 1 :=
  norm_le_lem_690 ((h 1 one_pos).trans (by simp)) (IsUltrametricDist.norm_intCast_le_one _ (u 1)) (by ring)
theorem IsCoreArithmeticEqPred1112 (z : ℤ) : MatrixLinearNs98 (z : ℚ_[l]) fun _ => z := fun N _ => by simp
theorem MatrixLinearNs98.mul (h : MatrixLinearNs98 x u) (h' : MatrixLinearNs98 y w) : MatrixLinearNs98 (x * y) fun N => u N * w N := fun N p =>
  norm_le_lem_690 (x := x * (y - (w N : ℚ_[l]))) (y := (x - (u N : ℚ_[l])) * (w N : ℚ_[l]))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h.mvpoly_poly_eq_lem).trans (h' N p)))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h N p)))
    (by push_cast; ring)
theorem MatrixLinearNs98.core_arithmetic_prop_lem_8 [Fintype a] {x : a → ℚ_[l]} {u : a → ℕ → ℤ} (h : ∀ i, MatrixLinearNs98 (x i) (u i)) : MatrixLinearNs98 (∑ i, x i) fun N => ∑ i, u i N := fun N p => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i N p
theorem norm_le_lem_338 (h : ∀ N : ℕ, 0 < N → ∀ N' : ℕ, N' ∣ N → (N' : ℤ) ∣ u N' - u N) : ∃ x : ℚ_[l], MatrixLinearNs98 x u := by
  have k : ∀ N : ℕ, 0 < N → ∀ k ≥ N, ‖(u k.factorial : ℚ_[l]) - u N‖ ≤ ‖(N : ℚ_[l])‖ := fun N p k q => by
    rw [norm_sub_rev, ← Int.cast_sub]
    exact polynomial_rings_dvd_of_mvpoly_poly_lem (h _ k.factorial_pos N (Nat.dvd_factorial p q))
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (u k.factorial : ℚ_[l])) (Metric.cauchySeq_iff.2 fun ε e => by
    obtain ⟨N, p, q⟩ := ExpStruct28 (l := l) e
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ q⟩
    rw [dist_eq_norm]
    exact norm_le_lem_690 (k N p i hi) ((norm_neg _).trans_le (k N p j hj)) (by ring))
  exact ⟨x, fun N p => le_of_tendsto (t.sub_const _).norm (eventually_atTop.2 ⟨N, k N p⟩)⟩
def MatrixLinearOneNs2 (x : a → ℚ_[l]) (u : ℕ → a → ℤ) : Prop := ∀ i, MatrixLinearNs98 (x i) fun N => u N i
def MatrixLinearNs298 (A : Matrix a b ℚ_[l]) (u : ℕ → Matrix a b ℤ) : Prop := ∀ i j, MatrixLinearNs98 (A i j) fun N => u N i j
theorem matrix_eq_lem_1590 (A : Matrix a b ℤ) : MatrixLinearNs298 (matrixMatrixDef_208 ℚ_[l] A) fun _ => A := fun _ _ => IsCoreArithmeticEqPred1112 _
variable {A A' : Matrix a b ℚ_[l]} {s s' : ℕ → Matrix a b ℤ}
theorem MatrixLinearNs298.eq (h : MatrixLinearNs298 A s) (h' : MatrixLinearNs298 A' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : A = A' :=
  Matrix.ext fun i j => (h i j).eq (h' i j) fun N p => e N p i j
theorem MatrixLinearNs298.mul [Fintype b] {B : Matrix b c ℚ_[l]} {t} (h : MatrixLinearNs298 A s) (h' : MatrixLinearNs298 B t) : MatrixLinearNs298 (A * B) fun N => s N * t N :=
  fun i j => MatrixLinearNs98.core_arithmetic_prop_lem_8 fun k => (h i k).mul (h' k j)
theorem MatrixLinearNs298.suppCoeffDef [Fintype b] (h : MatrixLinearNs298 A s) (z : b → ℤ) : MatrixLinearOneNs2 (A *ᵥ artinGaloisDef_98 _ z) fun N => s N *ᵥ z :=
  fun i => MatrixLinearNs98.core_arithmetic_prop_lem_8 fun k => (h i k).mul (IsCoreArithmeticEqPred1112 (z k))
theorem MatrixLinearOneNs2.ad {n : ℕ} (L : MatrixMatrixSumStruct n) {x : IsPolynomialRingsEqPred490 n ℚ_[l]} {u} (h : MatrixLinearOneNs2 x u) : MatrixLinearNs298 (ad L _ x) fun N => ad L ℤ (u N) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_id]
  exact MatrixLinearNs98.core_arithmetic_prop_lem_8 fun k => (h k).mul (IsCoreArithmeticEqPred1112 _)
end

variable {D D' : PolynomialRingsNs280} {Γ : Type} [Group Γ] {ρ : Γ → ℕ → CoreArithmeticNs1920 D.n ℤ} {ρ' : Γ → ℕ → CoreArithmeticNs1920 D'.n ℤ} {l : ℕ} [Fact l.Prime]
  {ϱ : Γ →* PolynomialRingsNs2040 D.n l} {h_step_hyp_29182 : Γ →* PolynomialRingsNs2040 D'.n l}
theorem ex (l : ℕ) [Fact l.Prime] (h : CoreArithmeticNs42 D ρ) : ∃ ϱ : Γ →* PolynomialRingsNs2040 D.n l, MatrixLinearNs1928 ρ ϱ := by
  have : ∀ g i j, ∃ x : ℚ_[l], MatrixLinearNs98 x fun N => ρ g N i j := fun g i j => norm_le_lem_338 fun N p N' q => ((h g).2 N p).2.1 N' q i j
  choose m₀ hm₀ using this
  obtain ⟨m, hm⟩ : ∃ m : Γ → CoreArithmeticNs1920 D.n ℚ_[l], ∀ g, MatrixLinearNs298 (m g) (ρ g) := ⟨m₀, hm₀⟩
  have o : matrixMatrixDef_208 ℚ_[l] (1 : CoreArithmeticNs1920 D.n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  let f : Γ →* CoreArithmeticNs1920 D.n ℚ_[l] := ⟨⟨m, ((hm 1).eq (matrix_eq_lem_1590 1) fun N p => ((h 1).2 N p).1).trans o⟩,
    fun g g' => (hm _).eq ((hm g).mul (hm g')) fun N p => ((h g).2 N p).2.2.1 g'⟩
  have k : ∀ g, MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (m g) ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| (m g - 1) := fun g => ⟨fun i j => (hm g i j).mvpoly_poly_eq_lem, fun i j => by
    rw [abs_norm, ← o]
    exact (norm_le_lem_690 (hm g i j 3 three_pos) (polynomial_rings_dvd_of_mvpoly_poly_lem ((h g).1 i j)) (by
      simp only [matrixMatrixDef_208, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]; ring)).trans_eq (by simp)⟩
  refine ⟨f.toHomUnits, fun g => ⟨⟨submodule_iff_lem_66.2 ⟨polynomial_rings_prop_lem_102 (A := m g) fun a => ?_, matrix_linear_mem_lem_1530 (A := m g) fun z q => ?_⟩, k g, k g⁻¹⟩,
    fun N p i j => hm g i j N p⟩⟩
  · rw [matrix_eq_lem_1200]
    exact ((hm g).mul (matrix_eq_lem_1590 _)).eq ((((hm g).suppCoeffDef a).ad D.L).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.1 a
  · exact (((hm g).mul (matrix_eq_lem_1590 z)).eq ((matrix_eq_lem_1590 z).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.2 z fun a _ =>
      ⟨trivial, fun b _ => by rw [mulVec_mulVec, q, mulVec_mulVec]⟩).symm
variable (h : MatrixLinearNs1928 ρ ϱ) (v : CoreArithmeticNs226 l) (g : Γ) {U : MatrixLinearNs1520 D.n}
include h
theorem polynomial_rings_eq_lem_24 : MatrixLinearNs298 (ϱ g).1 (ρ g) := fun i j N p => (h g).2 N p i j
theorem int : MatrixLinearNs2280 v.toVal 1 (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 := fun i j => (v.nm _).trans_le (polynomial_rings_eq_lem_24 h g i j).mvpoly_poly_eq_lem
theorem tensorKronecker : mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g) ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L v.toVal 1 := by
  have k : ∀ g, MatrixLinearNs2280 v.toVal 1 (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 ∧ MatrixLinearNs2280 v.toVal |1| ((mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 - 1) := fun g =>
    ⟨int h v g, by rw [abs_one]; exact prime_norm_le_lem_4 (int h v g)⟩
  have := k g⁻¹
  rw [map_inv, map_inv] at this
  exact ⟨matrix_linear_mem_lem_1398 v.κ (h g).1.1, k g, this⟩
theorem polynomial_rings_exists_lem (f : IsMatrixLtPred28 U (ρ g)) : ∀ a ∈ core_arithmetic_le_lem U, (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 *ᵥ a = a :=
  submodule_le_lem_224 (K := ℂ) (P := (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1.mulVecLin.eqLocus LinearMap.id) fun a m => (matrix_eq_lem_340 v.κ (ϱ g).1 a).trans (funext fun i =>
    (congrArg v.κ (((polynomial_rings_eq_lem_24 h g).suppCoeffDef a i).eq (IsCoreArithmeticEqPred1112 (a i)) fun N p => f N p a m i)).trans (map_intCast _ _))
theorem matrix_linear_le_lem_378 (f : CombinatoricsGraphNs26 (ρ g) U U) : ∀ a ∈ core_arithmetic_le_lem U, (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 *ᵥ a ∈ core_arithmetic_le_lem U :=
  submodule_le_lem_224 (K := ℂ) (P := (core_arithmetic_le_lem U).comap (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1.mulVecLin) fun a m => by
    have k : (ϱ g).1 *ᵥ artinGaloisDef_98 _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := ExpStruct28 (l := l) e
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨submoduleDef_248 b, mvpoly_poly_eq_lem_1986, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_le_lem_690 ((polynomial_rings_eq_lem_24 h g).suppCoeffDef a i N p) (polynomial_rings_dvd_of_mvpoly_poly_lem (polynomial_rings_eq_lem_4406 i)) (by simp [submoduleDef_248])
    show (ϱ g).1.map v.κ *ᵥ artinGaloisDef_98 ℂ a ∈ core_arithmetic_le_lem U
    rw [matrix_eq_lem_340]
    exact convex_measure_iff_lem_52.2 fun φ => matrix_linear_mem_of_submodule_lem_112.1 k (φ.comp v.κ.toRatAlgHom.toLinearMap)
theorem abs_exists_lem_148 (h' : MatrixLinearNs1928 ρ' h_step_hyp_29182) {β} (f : MatrixLinearNs806.IsMatrixMatrixExistsPred14 (ρ g) (ρ' g) U β β) :
    ∀ a ∈ core_arithmetic_le_lem U, (mvpoly_poly_eq_zero_of_prime_val_lem v (h_step_hyp_29182 g)).1 *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a = polynomial_rings_eq_of_matrix_lem_166 β *ᵥ (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 *ᵥ a := by
  obtain ⟨d, A, B, d0, a1, mvpoly_poly_eq_lem_1986, f⟩ := f
  have k : ∀ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → matrixMatrixDef_208 ℂ A = (d : ℂ) • polynomial_rings_eq_of_matrix_lem_166 β := fun A e =>
    Matrix.ext fun i j => by simpa [matrixMatrixDef_208, polynomial_rings_eq_of_matrix_lem_166] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  refine submodule_le_lem_224 (K := ℂ) (P := ((mvpoly_poly_eq_zero_of_prime_val_lem v (h_step_hyp_29182 g)).1.mulVecLin ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin).eqLocus
    ((polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin ∘ₗ (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1.mulVecLin)) fun a m => ?_
  have e : ((h_step_hyp_29182 g).1 * matrixMatrixDef_208 _ A) *ᵥ artinGaloisDef_98 _ a = (matrixMatrixDef_208 _ B * (ϱ g).1) *ᵥ artinGaloisDef_98 ℚ_[l] a := funext fun i =>
    (((polynomial_rings_eq_lem_24 h' g).mul (matrix_eq_lem_1590 A)).suppCoeffDef a i).eq (((matrix_eq_lem_1590 B).mul (polynomial_rings_eq_lem_24 h g)).suppCoeffDef a i) fun N p => by
      have := f N p a m i
      rwa [sub_mulVec] at this
  have e' := matrix_linear_eq_of_matrix_lem_924 v.κ e
  rw [k A a1, k B mvpoly_poly_eq_lem_1986, smul_mulVec, smul_mulVec, mulVec_smul] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℂ) ≠ 0) e'
omit h
theorem convexMeasureDef_2 : CombinatoricsGraphNs804 := fun _ _ _ _ l _ v r => (ex l r).imp fun _ h => ⟨h, fun g => ⟨tensorKronecker h v g, fun _ =>
  ⟨fun f a m => artin_galois_iff_lem_228.2 (polynomial_rings_exists_lem h v g f a m), matrix_linear_le_lem_378 h v g, fun _ _ _ _ h' f => abs_exists_lem_148 h v g h' f⟩⟩⟩
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs2860
