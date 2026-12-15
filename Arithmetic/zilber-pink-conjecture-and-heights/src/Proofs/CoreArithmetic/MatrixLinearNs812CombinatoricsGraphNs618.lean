import Proofs.MatrixLinear.MatrixLinearNs812MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix MatrixLinearNs642.B
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR TensorLiouvilleNs68 coefficientNorm ArtinGaloisNs94 ConvexMeasureNs386 CoreArithmeticNs100 IsArtinGaloisMemPred24 IsMatrixLinearExistsPred92)
open MatrixLinearNs2372.PolynomialRingsNs244 (matrix_linear_exists_lem_470 matrix_eq_lem_1104 polynomial_rings_eq_lem_5264 polynomial_rings_eq_lem_6244 polynomial_rings_dvd_lem_58 matrix_linear_eq_lem_9064 matrix_linear_prop_of_matrix_lem_262 matrix_linear_eq_lem_11938 matrix_linear_exists_lem_144)
variable {g n N : ℕ} {L : MatrixMatrixSumStruct n}
def CombinatoricsGraphNs618 {R : Type} [CommRing R] (b : Fin n → AbelianHeightsNs14 g ℤ) (w : AbelianHeightsNs14 g R) (u : CoreArithmeticNs1920 n R) : Prop :=
  ∀ x, w * core_arithmetic_le_lem_14 R b x = core_arithmetic_le_lem_14 R b (u *ᵥ x) * w
def card_iff_lem_18 (N : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem matrix_zmod_iff_lem_2 {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 N A B ↔ card_iff_lem_18 N A = card_iff_lem_18 N B :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
section
variable {b : Fin n → AbelianHeightsNs14 g ℤ}
section
variable {R : Type} [CommRing R] {w w' : AbelianHeightsNs14 g R} {u u' : CoreArithmeticNs1920 n R}
theorem CombinatoricsGraphNs618.mvpoly_poly_eq_lem : CombinatoricsGraphNs618 b (1 : AbelianHeightsNs14 g R) 1 := fun x => by rw [one_mulVec, one_mul, mul_one]
theorem CombinatoricsGraphNs618.mul (a' : CombinatoricsGraphNs618 b w' u') (a : CombinatoricsGraphNs618 b w u) : CombinatoricsGraphNs618 b (w' * w) (u' * u) := fun x => by
  rw [mul_assoc, a, ← mul_assoc, a', mulVec_mulVec, mul_assoc]
theorem matrix_linear_eq_of_ideal_lem (i : w * w' = 1) {A B : AbelianHeightsNs14 g R} (e : A * w = B * w) : A = B := by
  rw [← mul_one A, ← i, ← mul_assoc, e, mul_assoc, i, mul_one]
theorem CombinatoricsGraphNs618.matrix_linear_eq_of_mvpoly_poly_lem_8 (j : Function.Injective (core_arithmetic_le_lem_14 R b)) (i : w * w' = 1) (a : CombinatoricsGraphNs618 b w u) (a' : CombinatoricsGraphNs618 b w u') : u = u' :=
  norm_exists_lem_136 fun x => j (matrix_linear_eq_of_ideal_lem i ((a x).symm.trans (a' x)))
theorem CombinatoricsGraphNs618.matrix_linear_le_of_matrix_lem_2 (h : ArtinGaloisFramesNs L b) (j : Function.Injective (core_arithmetic_le_lem_14 R b)) (i : w * w' = 1) (a : CombinatoricsGraphNs618 b w u) (x : IsPolynomialRingsEqPred490 n R) :
    u * ad L R x = ad L R (u *ᵥ x) * u := norm_exists_lem_136 fun z => j (matrix_linear_eq_of_ideal_lem i (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← a, h.matrix_linear_le_of_matrix_lem_2, h.matrix_linear_le_of_matrix_lem_2, mul_sub, sub_mul, mul_assoc, mul_assoc, ← a, ← a, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← a, ← a]))
theorem CombinatoricsGraphNs618.map {S : Type} [CommRing S] (f : R →+* S) (a : CombinatoricsGraphNs618 b w u) : CombinatoricsGraphNs618 b (w.map f) (u.map f) := fun x => by
  refine LinearMap.congr_fun (f := LinearMap.mulLeft S (w.map f) ∘ₗ core_arithmetic_le_lem_14 S b)
    (g := LinearMap.mulRight S (w.map f) ∘ₗ core_arithmetic_le_lem_14 S b ∘ₗ (u.map f).mulVecLin) ((Pi.basisFun S _).ext fun i => ?_) x
  have := congrArg (·.map f) (a (Pi.single i 1))
  have e : f ∘ Pi.single i 1 = Pi.basisFun S _ i := funext fun j => by by_cases q : j = i <;> simp [q]
  simp only [Matrix.map_mul, matrix_eq_lem_768] at this
  rw [show f ∘ (u *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec u _), e] at this
  exact this
end
theorem CombinatoricsGraphNs618.zmodZmodDef {w : AbelianHeightsNs14 g ℤ} {u : CoreArithmeticNs1920 n ℤ} (a : CombinatoricsGraphNs618 b w u) (N : ℕ) : CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N w) (card_iff_lem_18 N u) := a.map (Int.castRingHom (ZMod N))
theorem core_arithmetic_iff_lem_544 {w : AbelianHeightsNs14 g ℤ} {u : CoreArithmeticNs1920 n ℤ} :
    CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N w) (card_iff_lem_18 N u) ↔ ∀ a, TensorLiouvilleNs68 N (w * core_arithmetic_le_lem_14 ℤ b a) (core_arithmetic_le_lem_14 ℤ b (u *ᵥ a) * w) := by
  have e : ∀ a, matrix_linear_exists_lem_470 N (core_arithmetic_le_lem_14 ℤ b a) = core_arithmetic_le_lem_14 (ZMod N) b (Int.castRingHom _ ∘ a) := matrix_eq_lem_768 _
  have e' : ∀ a, Int.castRingHom (ZMod N) ∘ (u *ᵥ a) = card_iff_lem_18 N u *ᵥ (Int.castRingHom _ ∘ a) := fun a =>
    funext ((Int.castRingHom _).map_mulVec u a)
  simp only [matrix_eq_lem_1104, map_mul, e, e']
  refine ⟨fun h a => h _, fun h x => ?_⟩
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  exact (show Int.castRingHom _ ∘ a = x from funext ha) ▸ h a
theorem core_arithmetic_iff_lem_26 {w : AbelianHeightsNs14 g ℤ} {u : CoreArithmeticNs1920 n ℤ} : CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N w) (card_iff_lem_18 N u) ↔
    ∀ a A B, combinatoricsGraphDef_32 A = core_arithmetic_le_lem_14 ℚ b (submoduleDef_248 a) → combinatoricsGraphDef_32 B = core_arithmetic_le_lem_14 ℚ b (submoduleDef_248 (u *ᵥ a)) → TensorLiouvilleNs68 N (w * A) (B * w) :=
  core_arithmetic_iff_lem_544.trans ⟨fun h a A B p q => by rw [core_arithmetic_exists_lem_626 (p.trans (matrix_linear_eq_lem_8846 a).symm), core_arithmetic_exists_lem_626 (q.trans (matrix_linear_eq_lem_8846 _).symm)]; exact h a,
    fun h a => h a _ _ (matrix_linear_eq_lem_8846 a) (matrix_linear_eq_lem_8846 _)⟩
theorem ArtinGaloisFramesNs.matrix_mem_lem_164 (h : ArtinGaloisFramesNs L b) (w : AbelianHeightsNs14 g ℤ) (k : ℤ) :
    ∃ u : CoreArithmeticNs1920 n ℤ, ∀ a, core_arithmetic_le_lem_14 ℤ b (u *ᵥ a) * w = w * core_arithmetic_le_lem_14 ℤ b a * (k • -(J (Fin g) ℤ * (wᵀ * J (Fin g) ℤ * w))) := by
  have s : ∀ A, PolynomialRingsNs660 A → PolynomialRingsNs660 (w * A * -(J (Fin g) ℤ * wᵀ * J (Fin g) ℤ)) := fun A a => by
    have j := J_squared (Fin g) ℤ
    unfold PolynomialRingsNs660 at *
    simp only [transpose_mul, transpose_neg, transpose_transpose, J_transpose]
    generalize J (Fin g) ℤ = Q at *
    linear_combination (norm := noncomm_ring) Q * w * Q * a * Q * wᵀ * Q - Q * w * Q * Aᵀ * j * wᵀ * Q - Q * w * j * A * Q * wᵀ * Q
  choose c hc using fun j => h.artin_galois_eq_of_matrix_lem _ ((submoduleDef_240 g ℤ).smul_mem k (s _ (h.sp j)))
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [show (of fun i j => c j i) *ᵥ x = ∑ j, x j • c j from funext fun k => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, show core_arithmetic_le_lem_14 ℤ b x = ∑ i, x i • b i from rfl, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  exact smul_comm _ _ _
theorem ArtinGaloisFramesNs.polynomial_rings_prop_of_surj_lem (h : ArtinGaloisFramesNs L b) (β : IsMultiplicativeSpectrumPoint g) : ∃ u, CombinatoricsGraphNs618 b β.1 u := (h.matrix_mem_lem_164 β.1 1).imp fun u a x => by
  rw [a, SymplecticGroup.mem_iff'.1 β.2, J_squared, neg_neg, one_smul, mul_one]
end

def MatrixLinearNs2500 (σ : ℂ ≃+* ℂ) (τ τ' : ArtinGaloisNs1088 g) (w : ℕ → AbelianHeightsNs14 g ℤ) : Prop := ∃ τ₁ v, ∃ β : IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ₁ v ∧ τ' = MatrixLinearNs2372.arithmeticAction β.1 τ₁ ∧
  ∀ N, 0 < N → matrix_linear_exists_lem_470 N (w N) = matrix_linear_exists_lem_470 N (β.1 * v N)
section
variable (sqrtNormIntegralDef : ArtinGaloisNs94) (c0 : CoreArithmeticNs100) (artin_galois_eq_lem_10278 : IsArtinGaloisMemPred24) (artin_galois_eq_lem_1364 : IsMatrixLinearExistsPred92) {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : ArtinGaloisNs1088 g} {w w' : ℕ → AbelianHeightsNs14 g ℤ}
theorem MatrixLinearNs2500.core_arithmetic_ne_zero_lem_468 (h : MatrixLinearNs2500 σ τ τ' w) {N' : ℕ} (p : 0 < N') (d : N ∣ N') : matrix_linear_exists_lem_470 N (w N) = matrix_linear_exists_lem_470 N (w N') := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  rw [e N (Nat.pos_of_dvd_of_pos d p), matrix_eq_lem_1104.1 (matrix_linear_eq_lem_9064 d (matrix_eq_lem_1104.2 (e N' p))), map_mul, map_mul, matrix_eq_lem_1104.1 (m.core_arithmetic_ne_zero_lem_468 N N' p d)]
theorem MatrixLinearNs2500.sumDef_10 (h : MatrixLinearNs2500 σ τ τ' w) (p : 0 < N) : ∃ k : ℤ, matrix_linear_exists_lem_470 N ((w N)ᵀ * J (Fin g) ℤ * w N) = k • matrix_linear_exists_lem_470 N (J (Fin g) ℤ) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨k, -, q⟩ := m.mul N p
  have t : matrix_linear_exists_lem_470 N (w N)ᵀ = matrix_linear_exists_lem_470 N (β.1 * v N)ᵀ := congrArg transpose (e N p)
  refine ⟨k, ?_⟩
  rw [← map_zsmul, ← matrix_eq_lem_1104.1 q, map_mul, map_mul, t, e N p, ← map_mul, ← map_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) (v N)ᵀ * SymplecticGroup.mem_iff'.1 β.2 * v N
include artin_galois_eq_lem_1364 in
theorem MatrixLinearNs2500.witt_subspace_eq_lem_40 (h : MatrixLinearNs2500 σ τ τ' w) (p : 0 < N) {x : ArtinGaloisNs1088 g} (t : x ∈ absDef_314 g) : ∃ x' v, MatrixLinearNs2500 σ x x' v ∧ matrix_linear_exists_lem_470 N (v N) = matrix_linear_exists_lem_470 N (w N) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨x', v', m', q⟩ := artin_galois_eq_lem_1364 g σ _ _ v m N p x t
  exact ⟨_, fun N => β.1 * v' N, ⟨x', v', β, m', rfl, fun _ _ => rfl⟩, by rw [e N p, map_mul, map_mul, matrix_eq_lem_1104.1 q]⟩
include sqrtNormIntegralDef
theorem MatrixLinearNs2500.convex_measure_mem_lem_12 (h : MatrixLinearNs2500 σ τ τ' w) : τ ∈ absDef_314 g ∧ τ' ∈ absDef_314 g :=
  let ⟨_, _, β, m, e, _⟩ := h; ⟨m.src, e ▸ MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β m.tgt⟩
theorem MatrixLinearNs2500.convexMeasureDef_16 (m : MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ' w) : MatrixLinearNs2500 σ τ τ' w :=
  ⟨τ', w, 1, m, (MatrixLinearNs2372.PolynomialRingsNs244.core_arithmetic_eq_lem_248 sqrtNormIntegralDef τ').symm, fun _ _ => congrArg _ (one_mul _).symm⟩
include c0
include artin_galois_eq_lem_10278 in
theorem core_arithmetic_lt_lem_162 (t : τ ∈ absDef_314 g) : MatrixLinearNs2500 (RingEquiv.refl ℂ) τ τ' w ↔
    ∃ β : IsMultiplicativeSpectrumPoint g, τ' = MatrixLinearNs2372.arithmeticAction β.1 τ ∧ ∀ N, 0 < N → matrix_linear_exists_lem_470 N (w N) = matrix_linear_exists_lem_470 N β.1 := by
  have m := (artin_galois_eq_lem_10278 g).2 1 τ t (.inl (polynomial_rings_eq_lem_5264 _ _))
  rw [MatrixLinearNs2372.PolynomialRingsNs244.core_arithmetic_eq_lem_248 sqrtNormIntegralDef] at m
  refine ⟨fun ⟨x, v, β, m', e, q⟩ => ?_, fun ⟨β, e, q⟩ => ⟨τ, _, β, m, e, fun N p => (q N p).trans (congrArg _ (mul_one _).symm)⟩⟩
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m).2 1 x v ((MatrixLinearNs2372.PolynomialRingsNs244.core_arithmetic_eq_lem_248 sqrtNormIntegralDef τ).symm ▸ m')
  refine ⟨β * δ, e.trans (MatrixLinearNs2372.PolynomialRingsNs244.core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ t).symm, fun N p => ?_⟩
  have := matrix_eq_lem_1104.1 (r N p)
  rw [OneMemClass.coe_one, mul_one, mul_one] at this
  rw [q N p, map_mul, this, ← map_mul]; rfl
include artin_galois_eq_lem_1364
theorem MatrixLinearNs2500.core_arithmetic_eq_lem_90 (h : MatrixLinearNs2500 σ τ τ' w) : ∃ w', MatrixLinearNs2500 σ.symm τ' τ w' ∧ ∀ N, 0 < N → matrix_linear_exists_lem_470 N (w' N) * matrix_linear_exists_lem_470 N (w N) = 1 := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨v', m', q⟩ := (c0 g _ _ _ _ m).1
  obtain ⟨y, v'', m'', -⟩ := artin_galois_eq_lem_1364 g _ _ _ _ m' 1 one_pos _ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β m.tgt)
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m').2 β y v'' m''
  refine ⟨fun N => δ⁻¹.1 * v'' N, ⟨_, v'', δ⁻¹, m'', (MatrixLinearNs2372.PolynomialRingsNs244.core_arithmetic_iff_lem_162 sqrtNormIntegralDef δ m.src).symm, fun _ _ => rfl⟩, fun N p => ?_⟩
  rw [e N p, ← map_mul, mul_assoc, ← mul_assoc (v'' N), map_mul, map_mul, matrix_eq_lem_1104.1 (r N p), ← map_mul, ← map_mul, mul_assoc,
    ← mul_assoc, matrix_linear_exists_lem_144, one_mul, matrix_eq_lem_1104.1 (q N p).1, map_one]
theorem MatrixLinearNs2500.tensor_liouville_prop_lem_2 (h : MatrixLinearNs2500 σ τ τ' w) (p : 0 < N) : ∃ z, matrix_linear_exists_lem_470 N (w N) * z = 1 :=
  let ⟨_, _, q⟩ := h.core_arithmetic_eq_lem_90 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364; ⟨_, mul_eq_one_comm.1 (q N p)⟩
theorem MatrixLinearNs2500.matrix_mem_lem_164 {b : Fin n → AbelianHeightsNs14 g ℤ} (l : ArtinGaloisFramesNs L b) (h : MatrixLinearNs2500 σ τ τ' w) :
    ∃ u : ℕ → CoreArithmeticNs1920 n ℤ, ∀ N, 0 < N → CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N (w N)) (card_iff_lem_18 N (u N)) := by
  obtain ⟨w', h', q⟩ := h.core_arithmetic_eq_lem_90 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364
  have : ∀ N, 0 < N → ∃ u, CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N (w N)) (card_iff_lem_18 N u) := fun N p => by
    obtain ⟨k, e⟩ := h'.sumDef_10 p
    refine (l.matrix_mem_lem_164 (w N) k).imp fun u a => core_arithmetic_iff_lem_544.2 fun x => matrix_eq_lem_1104.2 ?_
    have t : matrix_linear_exists_lem_470 N (w N)ᵀ * matrix_linear_exists_lem_470 N (w' N)ᵀ = 1 := (transpose_mul _ _).symm.trans ((congrArg transpose (q N p)).trans transpose_one)
    rw [a, map_mul _ (_ * _), map_zsmul, map_neg, map_mul _ (J _ _), smul_neg, ← mul_smul_comm, map_mul _ (_ * J _ _),
      map_mul _ _ (J _ _), ← smul_mul_assoc, ← mul_smul_comm, ← e, map_mul _ (_ * J _ _), map_mul _ _ (J _ _), ← mul_assoc (matrix_linear_exists_lem_470 N (w N)ᵀ),
      ← mul_assoc (matrix_linear_exists_lem_470 N (w N)ᵀ), t, one_mul, mul_assoc _ _ (matrix_linear_exists_lem_470 N (w N)), q N p, mul_one, ← map_mul _ (J _ _), J_squared, map_neg,
      neg_neg, map_one, mul_one]
  choose! u hu using this
  exact ⟨u, hu⟩
include artin_galois_eq_lem_10278
theorem MatrixLinearNs2500.mul (h : MatrixLinearNs2500 σ τ τ' w) (h' : MatrixLinearNs2500 σ' τ' τ'' w') : MatrixLinearNs2500 (σ.trans σ') τ τ'' fun N => w' N * w N := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨y, v', β', m', rfl, e'⟩ := h'
  obtain ⟨z, v₃, m₃, -⟩ := artin_galois_eq_lem_1364 g _ _ _ _ m' 1 one_pos _ m.tgt
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m₃).2 β y v' m'
  refine ⟨z, _, β' * δ, (artin_galois_eq_lem_10278 g).1 _ _ _ _ _ _ _ m m₃, (MatrixLinearNs2372.PolynomialRingsNs244.core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ m₃.tgt).symm, fun N p => ?_⟩
  rw [map_mul, e N p, e' N p, ← map_mul, mul_assoc, ← mul_assoc (v' N), map_mul, map_mul, matrix_eq_lem_1104.1 (r N p), ← map_mul, ← map_mul,
    mul_assoc, ← mul_assoc]
  rfl
end

section
variable {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ} (sqrtNormIntegralDef : ArtinGaloisNs94) (h : MatrixLinearNs1644 D b π)
include sqrtNormIntegralDef h
theorem MatrixLinearNs1644.arithmeticAction {β : IsMultiplicativeSpectrumPoint g} {γ : matrixLinearDef_768 D.n} (a : CombinatoricsGraphNs618 b β.1 γ.1) {τ : ArtinGaloisNs1088 g} (t : τ ∈ absDef_314 g) : π (MatrixLinearNs2372.arithmeticAction β.1 τ) = arithmeticAction γ (π τ) := by
  have i : toR (combinatoricsGraphDef_32 β.1) * toR (combinatoricsGraphDef_32 β⁻¹.1) = 1 := by
    rw [← matrix_eq_lem_766, ← MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772, matrix_linear_eq_lem_11938, MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_1702]; exact map_one (Rat.castHom ℝ).mapMatrix
  have := (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 β).1).2 τ t).2.1
  have a' : toR (combinatoricsGraphDef_32 β.1) * core_arithmetic_le_lem_14 ℝ b (π τ) = core_arithmetic_le_lem_14 ℝ b (PureShimura.arithmeticAction γ (π τ)) * toR (combinatoricsGraphDef_32 β.1) := by
    rw [toR, matrix_eq_lem_2968]; exact a.map (Int.castRingHom ℝ) _
  rw [← (sqrtNormIntegralDef g).1, h.artinGaloisDef_132 _ t, h.artinGaloisDef_132 _ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β t), inv_eq_right_inv i, mul_smul_comm, a', smul_mul_assoc, mul_assoc, i,
    mul_one] at this
  exact h.lin_indep_inj_eq_lem_2 (smul_right_injective _ two_ne_zero this)
theorem MatrixLinearNs1644.polynomial_rings_exists_lem_458 (β : IsMultiplicativeSpectrumPoint g) : ∃ γ : matrixLinearDef_768 D.n, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ CombinatoricsGraphNs618 b β.1 γ.1 := by
  obtain ⟨u, a⟩ := h.polynomial_rings_prop_of_surj_lem β
  obtain ⟨u', a'⟩ := h.polynomial_rings_prop_of_surj_lem β⁻¹
  let γ : matrixLinearDef_768 D.n := ⟨u, u', CombinatoricsGraphNs618.matrix_linear_eq_of_mvpoly_poly_lem_8 h.inj (mul_one 1) (matrix_linear_eq_lem_11938 β ▸ a.mul a') .mvpoly_poly_eq_lem,
    CombinatoricsGraphNs618.matrix_linear_eq_of_mvpoly_poly_lem_8 h.inj (mul_one 1) (matrix_linear_exists_lem_144 β ▸ a'.mul a) .mvpoly_poly_eq_lem⟩
  refine ⟨γ, ⟨a.matrix_linear_le_of_matrix_lem_2 h.toArtinGaloisFramesNs h.inj (matrix_linear_eq_lem_11938 β), Set.Subset.antisymm ?_ fun x m => ?_⟩, a⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    exact h.arithmeticAction sqrtNormIntegralDef (γ := γ) a t ▸ h.bij.1 (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β t)
  · obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    have t' := MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β⁻¹ t
    exact ⟨_, h.bij.1 t', by rw [← h.arithmeticAction sqrtNormIntegralDef (γ := γ) a t', MatrixLinearNs2372.PolynomialRingsNs244.matrix_linear_eq_lem_4446 sqrtNormIntegralDef β t]⟩
theorem MatrixLinearNs1644.core_arithmetic_exists_lem_338 (l1 : coefficientNorm) {γ : matrixLinearDef_768 D.n} (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) : ∃ β : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs618 b β.1 γ.1 :=
  (h.polynomial_rings_eq_lem_90 l1 sqrtNormIntegralDef a).imp fun β q x => core_arithmetic_exists_lem_626 (by
    rw [MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772, MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772, matrix_linear_eq_lem_8846, matrix_linear_eq_lem_8846, ← q]
    exact congrArg (fun y => core_arithmetic_le_lem_14 ℚ b y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm))
theorem MatrixLinearNs1644.matrix_linear_exists_lem_198 {a : IsPolynomialRingsEqPred490 D.n ℚ} (z : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0) : a = 0 := by
  have k : ∀ Y, MatrixLinearNs1438 Y → Y * core_arithmetic_le_lem_14 ℚ b a = core_arithmetic_le_lem_14 ℚ b a * Y := fun Y ⟨_, τ, t, e⟩ => matrix_inj_eq_lem_2 (by
    rw [matrix_eq_lem_766, matrix_eq_lem_766, ← e, h.artinGaloisDef_132 τ t, inj_eq_lem_406, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero, ← smul_sub, ← h.matrix_linear_le_of_matrix_lem_2,
      z _ (h.bij.1 t), map_zero, smul_zero])
  refine h.lin_indep_inj_eq_lem_2 ((matrix_linear_eq_zero_lem_170 (h.complexAnalyticDef_30 a) fun e e0 => ?_).trans (map_zero _).symm)
  have k' := fun t => k _ (matrix_linear_prop_lem_28 sqrtNormIntegralDef e t)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k'
  refine smul_right_injective _ (r := e ⬝ᵥ e) (mt dotProduct_self_eq_zero.1 e0) ?_
  beta_reduce
  linear_combination (norm := module) (4 : ℚ)⁻¹ • ((2 : ℚ) • k' 0 - k' 1 - k' (-1))
end

def CoreArithmeticNs3798 {D : PolynomialRingsNs280} (b : Fin D.n → AbelianHeightsNs14 g ℤ) (π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ) : D.MatrixLinearNs2044 := fun σ x x' u => MatrixLinearNs774 3 (u 3) 1 ∧
  ∃ τ τ' w, MatrixLinearNs2500 σ τ τ' w ∧ x = π τ ∧ x' = π τ' ∧ ∀ N, 0 < N → CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N (w N)) (card_iff_lem_18 N (u N))
theorem core_arithmetic_iff_lem_830 {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ} {T : MatrixLinearNs1490 D} :
    IsMatrixLinearIffPred100 (core_arithmetic_le_lem_14 ℚ b) π T ↔ ∀ σ x x' u, T.SchemesCurvesNs244 σ x x' u ↔ CoreArithmeticNs3798 b π σ x x' u :=
  forall₄_congr fun _ _ _ _ => iff_congr .rfl (and_congr_right fun _ =>
    ⟨fun ⟨τ, τ', v, β, m, p, q, r⟩ => ⟨τ, _, fun N => β.1 * v N, ⟨τ', v, β, m, rfl, fun _ _ => rfl⟩, p, q,
      fun N a => core_arithmetic_iff_lem_26.2 (r N a)⟩,
    fun ⟨τ, _, _, ⟨τ', v, β, m, e, s⟩, p, q, r⟩ => ⟨τ, τ', v, β, m, p, e ▸ q, fun N a => core_arithmetic_iff_lem_26.1 (s N a ▸ r N a)⟩⟩)

theorem artin_galois_eq_lem_6502 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (c0 : CoreArithmeticNs100) (artin_galois_eq_lem_10278 : IsArtinGaloisMemPred24) (artin_galois_eq_lem_1364 : IsMatrixLinearExistsPred92) (lv : F.CanonicalHeights) : IsPolynomialRingsExistsPred170 := fun g D _ π s => by
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  have un : ∀ {σ} {τ τ' : ArtinGaloisNs1088 g} {w N u u'}, MatrixLinearNs2500 σ τ τ' w → 0 < N → CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N (w N)) u → CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N (w N)) u' → u = u' :=
    fun e p a a' => let ⟨_, i⟩ := e.tensor_liouville_prop_lem_2 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364 p; a.matrix_linear_eq_of_mvpoly_poly_lem_8 (h.inj_zmod_exists_lem p) i a'
  have co : ∀ {σ} {τ τ' : ArtinGaloisNs1088 g} {w} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}, MatrixLinearNs2500 σ τ τ' w → (∀ N, 0 < N → CombinatoricsGraphNs618 b (matrix_linear_exists_lem_470 N (w N)) (card_iff_lem_18 N (u N))) →
      ∀ N N', 0 < N' → N ∣ N' → card_iff_lem_18 N (u N) = card_iff_lem_18 N (u N') := fun e a N N' p d =>
    have q := Nat.pos_of_dvd_of_pos d p
    un e q (a N q) ((e.core_arithmetic_ne_zero_lem_468 p d).symm ▸ core_arithmetic_iff_lem_544.2 fun x => matrix_linear_eq_lem_9064 d (core_arithmetic_iff_lem_544.1 (a N' p) x))
  refine ⟨⟨CoreArithmeticNs3798 b π, ?_, fun y m₀ y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, core_arithmetic_iff_lem_830.2 fun _ _ _ _ => .rfl, fun σ τ τ' v m c => ?_⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    refine ⟨h.bij.1 (e.convex_measure_mem_lem_12 sqrtNormIntegralDef).1, h.bij.1 (e.convex_measure_mem_lem_12 sqrtNormIntegralDef).2, c, fun N N' p d => matrix_zmod_iff_lem_2.2 (co e a N N' p d), fun N p x => ⟨?_, fun z i => ?_⟩⟩
    · obtain ⟨_, i⟩ := e.tensor_liouville_prop_lem_2 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364 p
      have z : ∀ x, card_iff_lem_18 N (ad D.L ℤ x) = ad D.L (ZMod N) (Int.castRingHom _ ∘ x) := fun x => by
        ext p q; simp [card_iff_lem_18, ad, Matrix.sum_apply, -zsmul_eq_mul]
      rw [matrix_zmod_iff_lem_2, map_mul, map_mul, z, z, (a N p).matrix_linear_le_of_matrix_lem_2 h.toArtinGaloisFramesNs (h.inj_zmod_exists_lem p) i]
      exact congrArg (fun y => ad D.L _ y * _) (funext fun i => ((Int.castRingHom _).map_mulVec (u N) x i).symm)
    · obtain rfl : x = 0 := funext fun i => Int.cast_eq_zero.1 (congrFun (h.matrix_linear_exists_lem_198 sqrtNormIntegralDef z) i)
      simp
  · rintro ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨β, rfl, q⟩ := (core_arithmetic_lt_lem_162 sqrtNormIntegralDef c0 artin_galois_eq_lem_10278 (e.convex_measure_mem_lem_12 sqrtNormIntegralDef).1).1 e
    obtain ⟨γ, p, t⟩ := h.polynomial_rings_exists_lem_458 sqrtNormIntegralDef β
    have k : ∀ N, 0 < N → card_iff_lem_18 N (u N) = card_iff_lem_18 N γ.1 := fun N o => un e o (a N o) ((q N o).symm ▸ t.zmodZmodDef N)
    exact ⟨γ, ((lv D 3).1 γ).2 ⟨p, matrix_zmod_iff_lem_2.2 ((k 3 three_pos).symm.trans (matrix_zmod_iff_lem_2.1 c))⟩, h.arithmeticAction sqrtNormIntegralDef t (e.convex_measure_mem_lem_12 sqrtNormIntegralDef).1,
      fun N o => matrix_zmod_iff_lem_2.2 (k N o)⟩
  · rintro ⟨γ, p, rfl, q⟩
    obtain ⟨p, c⟩ := ((lv D 3).1 γ).1 p
    obtain ⟨β, t⟩ := h.core_arithmetic_exists_lem_338 sqrtNormIntegralDef l1 p
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact ⟨matrix_zmod_iff_lem_2.2 ((matrix_zmod_iff_lem_2.1 (q 3 three_pos)).trans (matrix_zmod_iff_lem_2.1 c)), τ, _, fun _ => β.1, (core_arithmetic_lt_lem_162 sqrtNormIntegralDef c0 artin_galois_eq_lem_10278 m).2 ⟨β, rfl, fun _ _ => rfl⟩,
      rfl, (h.arithmeticAction sqrtNormIntegralDef t m).symm, fun N o => (matrix_zmod_iff_lem_2.1 (q N o)).symm ▸ t.zmodZmodDef N⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨w', e', q⟩ := e.core_arithmetic_eq_lem_90 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364
    obtain ⟨u', a'⟩ := e'.matrix_mem_lem_164 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364 h.toArtinGaloisFramesNs
    have k : ∀ N, 0 < N → card_iff_lem_18 N (u' N) * card_iff_lem_18 N (u N) = 1 := fun N o =>
      CombinatoricsGraphNs618.matrix_linear_eq_of_mvpoly_poly_lem_8 (h.inj_zmod_exists_lem o) (mul_one 1) (q N o ▸ (a' N o).mul (a N o)) .mvpoly_poly_eq_lem
    refine ⟨u', ⟨matrix_zmod_iff_lem_2.2 ?_, _, _, w', e', rfl, rfl, a'⟩, fun N o => matrix_zmod_iff_lem_2.2 (by rw [map_mul, k N o, map_one])⟩
    rw [map_one, ← k 3 three_pos, matrix_zmod_iff_lem_2.1 c, map_one, mul_one]
  · rintro σ σ' _ _ _ u u' ⟨c, τ, τ', w, e, rfl, rfl, a⟩ ⟨c', x, τ'', w', e', q, rfl, a'⟩
    obtain rfl := h.bij.2.1 (e.convex_measure_mem_lem_12 sqrtNormIntegralDef).2 (e'.convex_measure_mem_lem_12 sqrtNormIntegralDef).1 q
    exact ⟨matrix_zmod_iff_lem_2.2 (by rw [map_mul, matrix_zmod_iff_lem_2.1 c, matrix_zmod_iff_lem_2.1 c', map_one, mul_one]), _, _, _, e.mul sqrtNormIntegralDef c0 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 e', rfl, rfl,
      fun N o => by rw [map_mul, map_mul]; exact (a' N o).mul (a N o)⟩
  · rintro M σ _ _ u o d ⟨c, τ, τ', w, e, rfl, rfl, a⟩ _ m₀
    obtain ⟨x, m, rfl⟩ := h.bij.2.2 m₀
    obtain ⟨x', w', e', q⟩ := e.witt_subspace_eq_lem_40 artin_galois_eq_lem_1364 o m
    obtain ⟨u', a'⟩ := e'.matrix_mem_lem_164 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364 h.toArtinGaloisFramesNs
    have k := matrix_zmod_iff_lem_2.2 (un e o (q ▸ a' M o) (a M o))
    refine ⟨_, u', ⟨matrix_zmod_iff_lem_2.2 ?_, _, _, w', e', rfl, rfl, a'⟩, k⟩
    rw [co e' a' 3 M o d, ← matrix_zmod_iff_lem_2.1 c, co e a 3 M o d]
    exact matrix_zmod_iff_lem_2.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (k i j)
  · have e := MatrixLinearNs2500.convexMeasureDef_16 sqrtNormIntegralDef m
    obtain ⟨u, a⟩ := e.matrix_mem_lem_164 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364 h.toArtinGaloisFramesNs
    exact ⟨u, ⟨matrix_zmod_iff_lem_2.2 (un e three_pos (a 3 three_pos) (by rw [matrix_eq_lem_1104.1 c, map_one, map_one]; exact .mvpoly_poly_eq_lem)), _, _, v, e, rfl, rfl, a⟩,
      fun N o => core_arithmetic_iff_lem_26.1 (a N o)⟩

end PureShimura.MatrixLinearNs806.MatrixLinearNs812
