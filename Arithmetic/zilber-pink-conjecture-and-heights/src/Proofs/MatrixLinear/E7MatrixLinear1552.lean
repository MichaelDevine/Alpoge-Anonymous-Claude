import Proofs.LinearRecurrence.E7ArtinGaloisEq
import Proofs.MatrixLinear.ArtinGaloisNs210MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module Filter Topology PureShimura.MatrixLinearNs806
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open E (AlgClosureLoc10 CoreArithmeticNs92 ArtinGaloisNs2082 core_arithmetic_eq_lem_218)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : MatrixMatrixSumStruct n}
abbrev matrixLinearDef_1552 (l : ℕ) [Fact l.Prime] (A : CombinatoricsGraphNs978 m n ℤ) : CombinatoricsGraphNs978 m n ℚ_[l] := A.map Int.cast
def MatrixLinearSizeNs2 (x : ℕ → CombinatoricsGraphNs978 m n ℤ) (a : CombinatoricsGraphNs978 m n ℚ_[l]) : Prop := Tendsto (fun j => matrixLinearDef_1552 l (x j)) atTop (𝓝 a)
theorem artinGaloisDef (j : ℕ) : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
theorem matrix_eq_lem_1246 (A : CombinatoricsGraphNs978 m n ℤ) (B : CombinatoricsGraphNs978 n r ℤ) : matrixLinearDef_1552 l (A * B) = matrixLinearDef_1552 l A * matrixLinearDef_1552 l B := Matrix.map_mul (f := Int.castRingHom ℚ_[l])
theorem matrix_eq_lem_1458 : matrixLinearDef_1552 l (1 : CoreArithmeticNs1920 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_norm_le_lem_2 (A : CombinatoricsGraphNs978 m n ℤ) : mvpolyPolyMvpolyDef_106 ℚ_[l] (A.map (Int.cast : ℤ → ℚ)) = matrixLinearDef_1552 l A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem norm_iff_lem_20 (A : CombinatoricsGraphNs978 m n ℤ) (i j) : ‖matrixLinearDef_1552 l A i j‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
theorem norm_iff_lem_60 {j : ℕ} {A B : CombinatoricsGraphNs978 m n ℤ} : MatrixLinearNs774 (l ^ j) A B ↔ ∀ p q, ‖(matrixLinearDef_1552 l A - matrixLinearDef_1552 l B) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  forall₂_congr fun p q => by
    rw [show (matrixLinearDef_1552 l A - matrixLinearDef_1552 l B) p q = ((A - B) p q : ℤ) from (Int.cast_sub _ _).symm, Nat.cast_pow]
    refine ⟨fun ⟨c, e⟩ => ?_, val_iff_lem_160⟩
    rw [e, Int.cast_mul, norm_mul, Int.cast_pow, norm_pow, Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
variable {x x' : ℕ → CombinatoricsGraphNs978 m n ℤ} {a b : CombinatoricsGraphNs978 m n ℚ_[l]}
theorem artinGaloisDef_934 {f : ℕ → CombinatoricsGraphNs978 m n ℚ_[l]} (h : Tendsto f atTop (𝓝 a)) (p q) : Tendsto (fun j => f j p q) atTop (𝓝 (a p q)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) q
theorem polynomial_rings_le_lem_4 {K : Type} [NormedField K] {f : ℕ → CombinatoricsGraphNs978 m n K} {g : ℕ → CombinatoricsGraphNs978 n r K} {a : CombinatoricsGraphNs978 m n K} {b : CombinatoricsGraphNs978 n r K} (h : Tendsto f atTop (𝓝 a))
    (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun j => f j * g j) atTop (𝓝 (a * b)) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => by
    simp only [Matrix.mul_apply]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h' i) q)
theorem tendsto_eq_lem_478 {K : Type} [NormedField K] {f : ℕ → CombinatoricsGraphNs978 m n K} {a : CombinatoricsGraphNs978 m n K} (h : Tendsto f atTop (𝓝 a)) (v : IsPolynomialRingsEqPred490 n K) :
    Tendsto (fun j => f j *ᵥ v) atTop (𝓝 (a *ᵥ v)) :=
  tendsto_pi_nhds.2 fun p => by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul_const _
theorem MatrixLinearSizeNs2.const (A : CombinatoricsGraphNs978 m n ℤ) : MatrixLinearSizeNs2 (fun _ => A) (matrixLinearDef_1552 l A) := tendsto_const_nhds
theorem MatrixLinearSizeNs2.mul {y : ℕ → CombinatoricsGraphNs978 n r ℤ} {c : CombinatoricsGraphNs978 n r ℚ_[l]} (h : MatrixLinearSizeNs2 x a) (h' : MatrixLinearSizeNs2 y c) : MatrixLinearSizeNs2 (fun j => x j * y j) (a * c) :=
  (polynomial_rings_le_lem_4 h h').congr fun _ => (matrix_eq_lem_1246 _ _).symm
theorem MatrixLinearSizeNs2.eq (h : MatrixLinearSizeNs2 x a) (h' : MatrixLinearSizeNs2 x' b) (c : ∀ j, MatrixLinearNs774 (l ^ j) (x j) (x' j)) : a = b := sub_eq_zero.1 (Matrix.ext fun p q =>
  norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (artinGaloisDef_934 (h.sub h') p q).norm IsMvpolyPolyCoeffNeZeroPred fun j => norm_iff_lem_60.1 (c j) p q))
theorem MatrixLinearSizeNs2.sum_ne_zero_of_abs_lem (h : MatrixLinearSizeNs2 x a) {A : CombinatoricsGraphNs978 m n ℤ} {j : ℕ} (c : ∀ i ≥ j, MatrixLinearNs774 (l ^ j) (x i) A) (p q) :
    ‖(a - matrixLinearDef_1552 l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  le_of_tendsto (artinGaloisDef_934 (h.sub_const _) p q).norm (eventually_atTop.2 ⟨j, fun i u => norm_iff_lem_60.1 (c i u) p q⟩)
theorem MatrixLinearSizeNs2.IsMvpolyPolyCardExistsPred10 (h : MatrixLinearSizeNs2 x a) (p q) : ‖a p q‖ ≤ 1 := le_of_tendsto' (artinGaloisDef_934 h p q).norm fun _ => norm_iff_lem_20 _ p q
theorem matrix_linear_eq_lem_10210 (c : ∀ j, MatrixLinearNs774 (l ^ j) (x j) (x (j + 1))) : ∃ a : CombinatoricsGraphNs978 m n ℚ_[l], MatrixLinearSizeNs2 x a := by
  choose a e using fun p q => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (matrixDef_4 (l := l))
    (f := fun j => matrixLinearDef_1552 l (x j) p q) fun j => by rw [dist_eq_norm, one_mul]; exact norm_iff_lem_60.1 (c j) p q)
  exact ⟨Matrix.of a, tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 (e p)⟩
theorem cont_abs_eq_lem (c : ∀ j, MatrixLinearNs774 (l ^ j) (x j) (x (j + 1))) (j : ℕ) : ∀ i ≥ j, MatrixLinearNs774 (l ^ j) (x i) (x j) := fun i u => by
  induction i, u using Nat.le_induction with
  | base => exact artin_galois_eq_lem_6518
  | succ i u ih => exact core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (core_arithmetic_eq_lem_21510 (pow_dvd_pow l u) (c i))) ih
theorem cont_eq_lem_14 {K : Type} [NormedField K] : Continuous (ad L K) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem MatrixLinearSizeNs2.artinGaloisDef_8 {x : ℕ → CoreArithmeticNs1920 n ℤ} {g : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearSizeNs2 x g)
    (c : ∀ j a, MatrixLinearNs774 (l ^ j) (x j * ad L ℤ a) (ad L ℤ (x j *ᵥ a) * x j)) : MatrixLinearNs2814 L g := fun y => by
  have e : ∀ i, g * matrixDef_478 L ℚ_[l] (Pi.single i 1) = matrixDef_478 L ℚ_[l] (g *ᵥ Pi.single i 1) * g := fun i => by
    have s : Int.castRingHom ℚ_[l] ∘ Pi.single i 1 = Pi.single i 1 :=
      funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]
    have := (h.mul (.const _)).eq (MatrixLinearSizeNs2.mul (a := ad L ℚ_[l] (g *ᵥ Pi.single i 1)) (((cont_eq_lem_14.tendsto _).comp (tendsto_eq_lem_478 h _)).congr fun j =>
      ((matrix_sum_eq_lem_132 (Int.castRingHom ℚ_[l]) (x j *ᵥ Pi.single i 1)).trans (by rw [sum_eq_lem_322, s]; rfl)).symm) h) fun j => c j (Pi.single i 1)
    rwa [show matrixLinearDef_1552 l (ad L ℤ (Pi.single i 1)) = _ from matrix_sum_eq_lem_132 (Int.castRingHom ℚ_[l]) (Pi.single i 1), s] at this
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem closed_submodule_mem_lem_6 {K : Type} [NormedField K] (V : Submodule K (IsPolynomialRingsEqPred490 n K)) : IsClosed (V : Set (IsPolynomialRingsEqPred490 n K)) := by
  rw [show (V : Set (IsPolynomialRingsEqPred490 n K)) = ⋂ φ ∈ V.dualAnnihilator, φ ⁻¹' {0} from Set.ext fun v => by
    rw [Set.mem_iInter₂]; exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).symm]
  exact isClosed_biInter fun φ _ => isClosed_singleton.preimage φ.continuous_on_pi
theorem matrix_linear_mem_of_submodule_tendsto_lem {K : Type} [NormedField K] {V : Submodule K (IsPolynomialRingsEqPred490 n K)} {t : ℕ → K} {g : ℕ → CoreArithmeticNs1920 n K} {A : CoreArithmeticNs1920 n K}
    (h : Tendsto (fun j => t j • (g j - 1)) atTop (𝓝 A)) {v : IsPolynomialRingsEqPred490 n K} (k : ∀ j, g j *ᵥ v - v ∈ V) : A *ᵥ v ∈ V :=
  (closed_submodule_mem_lem_6 V).mem_of_tendsto (tendsto_eq_lem_478 h v) (.of_forall fun j => by
    rw [smul_mulVec, sub_mulVec, one_mulVec]; exact V.smul_mem _ (k j))

section
variable {g s s' : CoreArithmeticNs1920 n ℚ_[l]} {a v : IsPolynomialRingsEqPred490 n ℚ_[l]} {V : CoreArithmeticNs2466 n ℚ_[l]}
theorem matrix_linear_mem_lem_146 (h : MatrixLinearNs1324 L g a) (k : ∀ v ∈ V, g *ᵥ v ∈ V) : a ∈ matrix_linear_prop_lem_2132 L V := matrix_linear_iff_lem_1104.2 fun v u => h.elim fun _ h => matrix_linear_mem_of_submodule_tendsto_lem h.2 fun j =>
  sub_mem (polynomial_rings_prop_lem_2038 (S := {g}) (fun _ e => e ▸ k) (pow_mem (Algebra.self_mem_adjoin_singleton _ g) _) v u) u
theorem matrix_linear_eq_zero_lem_472 (h : MatrixLinearNs1324 L g a) (k : g *ᵥ v = v) : ad L ℚ_[l] a *ᵥ v = 0 :=
  h.elim fun _ h => matrix_linear_mem_of_submodule_tendsto_lem (V := ⊥) h.2 fun j => sub_eq_zero.2 (ideal_abs_le_lem_4 k _)
theorem matrix_linear_lt_lem_264 (h : MatrixLinearNs1324 L g a) (p : MatrixLinearNs2814 L s) (i : s * s' = 1) : MatrixLinearNs1324 L (s * g * s') (s *ᵥ a) := h.imp fun m h => ⟨h.1, by
  rw [p.matrix_linear_eq_lem_11628 i]
  refine (polynomial_rings_le_lem_4 (polynomial_rings_le_lem_4 tendsto_const_nhds h.2) tendsto_const_nhds).congr fun j => ?_
  rw [core_arithmetic_eq_lem_21700 i (mul_eq_one_comm.1 i), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, i]⟩
theorem card_eq_lem_550 {k : ℕ} (z : 0 < k) (h : MatrixLinearNs1324 L (g ^ k) a) : MatrixLinearNs1324 L g a :=
  h.elim fun m h => ⟨k * m, Nat.mul_pos z h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
theorem tensor_liouville_eq_lem_782 {L₁ : MatrixMatrixSumStruct m} {J} (p : J ∈ matrix_linear_nonempty_lem_12 L₁) {φ : CombinatoricsGraphNs978 n m ℚ_[l]} {ψ : CombinatoricsGraphNs978 m n ℚ_[l]} (i : ψ * φ = 1) {g₁ : CoreArithmeticNs1920 m ℚ_[l]} (q : MatrixLinearNs2814 L₁ g₁) (e : g * φ = φ * g₁)
    (h : MatrixLinearNs1324 L g a) : ∃ a₁, MatrixLinearNs1324 L₁ g₁ a₁ ∧ ad L ℚ_[l] a * φ = φ * ad L₁ ℚ_[l] a₁ := by
  obtain ⟨k, z, h⟩ := h
  have e1 : ∀ (t : ℚ_[l]) j, t • (g ^ j - 1) * φ = φ * t • (g₁ ^ j - 1) := fun t j => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 2
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1 := (polynomial_rings_le_lem_4 h (tendsto_const_nhds (x := φ))).congr fun j => e1 _ _
  have h2 := (polynomial_rings_le_lem_4 (tendsto_const_nhds (x := ψ)) h1).congr fun j => (Matrix.mul_assoc _ _ _).symm.trans (by rw [i, Matrix.one_mul])
  obtain ⟨a₁, e2⟩ := E.MatrixLinearNs1604.deriv_sum_eq_of_coeff_lem p _ _ _ (fun j => ⟨pow_ne_zero j convexMeasureDef_642, by
    rw [smul_inv_smul₀ (pow_ne_zero j convexMeasureDef_642), add_sub_cancel]; exact abs_eq_lem_54 q _⟩) core_arithmetic_ne_zero_lem_778 h2
  rw [e2] at h2
  exact ⟨a₁, ⟨k, z, h2⟩, tendsto_nhds_unique h1 (polynomial_rings_le_lem_4 tendsto_const_nhds h2)⟩
theorem norm_le_lem_928 (p : MatrixLinearNs2814 L g) (i : s * g = 1) (b : ArtinGaloisNs2372 1 g) (b' : ArtinGaloisNs2372 1 s) : matrixDef_514 L g :=
  ⟨⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), p⟩, b, by rwa [inv_eq_left_inv i]⟩
theorem combinatorics_graph_eq_lem_6382 {j : ℕ} (h : ∀ p q, ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 2)) : ArtinGaloisNs2082 (l : ℝ)⁻¹ g 1 := fun p q =>
  (h p q).trans_lt ((pow_lt_self_of_lt_one₀ abelianHeightsDef_526 matrixDef_4 (by omega)).trans_eq Padic.norm_p)
end

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k k' : AlgClosureLoc10} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {g g' : CoreArithmeticNs1920 D.n ℚ_[l]}
theorem norm_le_lem_530 (h : C.SchemesCurvesNs244 σ y y' u) : ∃ g : CoreArithmeticNs1920 D.n ℚ_[l], MatrixLinearNs2860 u g :=
  matrix_linear_eq_lem_10210 fun j => (C.wf _ _ _ _ h).2.2.2.1 _ _ (artinGaloisDef _) (pow_dvd_pow l j.le_succ)
theorem norm_le_lem_356 (h : C.SchemesCurvesNs244 σ y y' u) (t : MatrixLinearNs2860 u g) {j N : ℕ} (z : 0 < N) (d : l ^ j ∣ N) {A} (c : MatrixLinearNs774 N (u N) A) (p q) :
    ‖(g - matrixLinearDef_1552 l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  have w := (C.wf _ _ _ _ h).2.2.2.1
  MatrixLinearSizeNs2.sum_ne_zero_of_abs_lem t (fun i e => core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (w _ _ (artinGaloisDef i) (pow_dvd_pow l e))) (core_arithmetic_dvd_lem_168 (w _ _ z d) (core_arithmetic_eq_lem_21510 d c))) p q
theorem abs_lt_lem_2 (h : C.SchemesCurvesNs244 σ y y u) (i : ℕ) : C.SchemesCurvesNs244 (σ ^ (i + 1)) y y fun N => u N ^ (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [pow_succ _ (i + 1)]; exact C.mul _ _ _ _ _ _ _ h ih
variable (l C k y) in
def IsAbsExistsPred234 : Set (CoreArithmeticNs1920 D.n ℚ_[l]) := {g | ∃ u, CoreArithmeticNs92 C k y u ∧ MatrixLinearNs2860 u g}
theorem matrix_linear_mem_lem_2422 (h : y ∈ D.X) : 1 ∈ IsAbsExistsPred234 l C k y := ⟨fun _ => 1, ⟨_, fun _ _ => rfl, (C.one y h y _).2 ⟨1, one_mem _,
  ((congrArg (· *ᵥ y) matrix_eq_lem_1670).trans (one_mulVec y)).symm, fun _ _ => artin_galois_eq_lem_6518⟩⟩, matrix_eq_lem_1458 (l := l) ▸ MatrixLinearSizeNs2.const 1⟩
theorem matrix_linear_mem_lem_2078 (h : g ∈ IsAbsExistsPred234 l C k y) (h' : g' ∈ IsAbsExistsPred234 l C k y) : g * g' ∈ IsAbsExistsPred234 l C k y := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', ⟨σ', a', b'⟩, c'⟩ := h'
  exact ⟨_, ⟨_, fun z w => (congrArg σ (a' z w)).trans (a z w), C.mul _ _ _ _ _ _ _ b' b⟩, MatrixLinearSizeNs2.mul c c'⟩
theorem matrix_linear_exists_lem_1368 (h : g ∈ IsAbsExistsPred234 l C k y) : ∃ g' ∈ IsAbsExistsPred234 l C k y, g' * g = 1 := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', b', e⟩ := C.inv _ _ _ _ b
  obtain ⟨g', c'⟩ := norm_le_lem_530 (l := l) b'
  exact ⟨g', ⟨u', ⟨_, fun z w => σ.symm_apply_eq.2 (a z w).symm, b'⟩, c'⟩,
    ((MatrixLinearSizeNs2.mul c' c).eq (.const 1) fun j => e _ (artinGaloisDef j)).trans matrix_eq_lem_1458⟩
theorem matrix_linear_eq_lem_9074 (h : g ∈ IsAbsExistsPred234 l C k y) : MatrixLinearNs2814 D.L g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  MatrixLinearSizeNs2.artinGaloisDef_8 c fun j a => ((C.wf _ _ _ _ b).2.2.2.2 _ (artinGaloisDef j) a).1
theorem matrix_linear_eq_lem_1606 (h : g ∈ IsAbsExistsPred234 l C k y) : matrixDef_514 D.L g :=
  let ⟨_, ⟨_, _, c'⟩, i⟩ := matrix_linear_exists_lem_1368 h
  norm_le_lem_928 (matrix_linear_eq_lem_9074 h) i (MatrixLinearSizeNs2.IsMvpolyPolyCardExistsPred10 h.choose_spec.2) (MatrixLinearSizeNs2.IsMvpolyPolyCardExistsPred10 c')
theorem matrix_linear_mem_lem_2738 (e : k ≤ k') (h : g ∈ IsAbsExistsPred234 l C k' y) : g ∈ IsAbsExistsPred234 l C k y :=
  let ⟨u, ⟨σ, a, b⟩, c⟩ := h
  ⟨u, ⟨σ, fun z w => a z (e w), b⟩, c⟩
theorem matrix_linear_exists_lem_68 (f : FiniteDimensional ℚ k') (h : g ∈ IsAbsExistsPred234 l C k y) : ∃ m, 0 < m ∧ g ^ m ∈ IsAbsExistsPred234 l C k' y := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  obtain ⟨i, j, d, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := by
    obtain ⟨i, j, d, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (σ ^ i).toRingHom.toRatAlgHom.comp k'.val
    have e' : ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := fun z w => DFunLike.congr_fun e ⟨z, w⟩
    exact d.lt_or_gt.elim (fun d => ⟨i, j, d, e'⟩) fun d => ⟨j, i, d, fun z w => (e' z w).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨m + 1, m.succ_pos, _, ⟨_, fun z w => (σ ^ i).injective ?_, abs_lt_lem_2 b m⟩, ?_⟩
  · rw [e z w, add_assoc, pow_add σ i]; rfl
  · clear d e
    induction m with
    | zero => simpa using c
    | succ m ih => simp only [pow_succ _ (m + 1)]; exact MatrixLinearSizeNs2.mul ih c
theorem matrix_linear_exists_lem_1040 {ω : CoreArithmeticNs1920 D.n ℚ} (h : ω ∈ W.IsMvpolyPolyExistsPred54 D) : ∃ (d : ℕ) (z : CoreArithmeticNs1920 D.n ℤ), 0 < d ∧ MatrixLinearNs806.matrixMatrixDef_106 z = (d : ℚ) • ω ∧
    ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := by
  obtain ⟨d, z, -, p, e, -⟩ := core_arithmetic_exists_lem_184 ω ω
  refine ⟨d, z, p, e, fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  simp only [Matrix.map_mul, matrix_sum_eq_lem_132]
  rw [show z.map (Int.castRingHom ℚ) = _ from e, smul_mul_assoc, mul_smul_comm, h]
theorem diff_deriv_eq_lem_8 {x : ℕ → CoreArithmeticNs1920 D.n ℤ} (c : MatrixLinearSizeNs2 x g) (h : ∀ z : CoreArithmeticNs1920 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ j, MatrixLinearNs774 (l ^ j) (x j * z) (z * x j)) : PolynomialRingsChainNs4 D g := fun ω w => by
  obtain ⟨d, z, p, e, q⟩ := matrix_linear_exists_lem_1040 w
  have := (c.mul (.const z)).eq ((MatrixLinearSizeNs2.const z).mul c) (h z q)
  rw [← matrix_norm_le_lem_2, show z.map _ = _ from e, show mvpolyPolyMvpolyDef_106 ℚ_[l] _ = _ from matrix_eq_lem_1030 _ ω, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (by simpa using p.ne') this
theorem matrix_linear_eq_lem_4830 (MatrixLinearSizeNs : IsMatrixLinearLtPred) (h : g ∈ IsAbsExistsPred234 l C k y) : PolynomialRingsChainNs4 D g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  diff_deriv_eq_lem_8 c fun z q j => MatrixLinearSizeNs D C _ _ _ _ b z q _ (artinGaloisDef j)
theorem MatrixLinearSizeNs2.on (h : MatrixLinearSizeNs2 x a) (h' : MatrixLinearSizeNs2 x' b) {U : MatrixLinearNs1520 n} (c : ∀ A, submoduleDef_248 A ∈ U → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ (x j *ᵥ A - x' j *ᵥ A) i)
    {t : IsPolynomialRingsEqPred490 n ℚ} (m : t ∈ U) : a *ᵥ matrix_linear_eq_lem_11738 t = b *ᵥ matrix_linear_eq_lem_11738 t := by
  obtain ⟨d, A, -, p, e1, -⟩ := core_arithmetic_exists_lem_586 t t
  have e2 : (fun i => (A i : ℚ_[l])) = (d : ℚ_[l]) • matrix_linear_eq_lem_11738 t := funext fun i => by
    simpa [submoduleDef_248, matrix_linear_eq_lem_11738] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun e1 i)
  have := (h.mul (.const (replicateCol (Fin 1) A))).eq (h'.mul (.const (replicateCol (Fin 1) A))) fun j i _ =>
    c A (e1 ▸ U.smul_mem _ m) j i
  have matrix_linear_eq_lem_9940 : (a *ᵥ fun i => (A i : ℚ_[l])) = b *ᵥ fun i => (A i : ℚ_[l]) := funext fun i => congrFun₂ this i 0
  rw [e2, mulVec_smul, mulVec_smul] at matrix_linear_eq_lem_9940
  exact smul_right_injective _ (by simpa using p.ne') matrix_linear_eq_lem_9940
theorem matrix_linear_eq_lem_12764 (t1 : IsMatrixLinearEqPred1402) (h : g ∈ IsAbsExistsPred234 l C k y) {U : MatrixLinearNs1520 D.n} (e : ∀ t ∈ U, CoreArithmeticNs3214 D y t) {t : IsPolynomialRingsEqPred490 D.n ℚ} (m : t ∈ U) :
    g *ᵥ matrix_linear_eq_lem_11738 t = matrix_linear_eq_lem_11738 t := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  have := MatrixLinearSizeNs2.on c (.const 1) (fun A q j i => by rw [one_mulVec]; exact t1 D C σ y u b A (e _ q) _ i (artinGaloisDef j)) m
  rwa [matrix_eq_lem_1458, one_mulVec] at this
theorem submodule_le_lem_248 {V : CoreArithmeticNs2466 D.n ℚ_[l]} (h : ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∀ g ∈ IsAbsExistsPred234 l C k y, ∀ a, MatrixLinearNs1324 D.L g a → core_arithmetic_eq_lem_218 ω *ᵥ a ∈ V) : sum_eq_lem_6 l C k y ≤ V :=
  Submodule.span_le.2 fun _ ⟨ω, w, u, g, a, p, q, s, e⟩ => e ▸ h ω w g ⟨u, p, q⟩ a s
theorem core_arithmetic_mem_lem_14 {ω a} (w : ω ∈ W.IsMvpolyPolyExistsPred54 D) (h : g ∈ IsAbsExistsPred234 l C k y) (s : MatrixLinearNs1324 D.L g a) : core_arithmetic_eq_lem_218 ω *ᵥ a ∈ sum_eq_lem_6 l C k y :=
  let ⟨u, p, q⟩ := h
  Submodule.subset_span ⟨ω, w, u, g, a, p, q, s, rfl⟩
theorem lie_mem' {a} (h : g ∈ IsAbsExistsPred234 l C k y) (s : MatrixLinearNs1324 D.L g a) : a ∈ sum_eq_lem_6 l C k y := by
  have := core_arithmetic_mem_lem_14 (mvpoly_poly_eq_lem_914.1 (one_mem (coeff_eq_lem_6 D.L ℚ))) h s
  rwa [show core_arithmetic_eq_lem_218 1 = 1 from matrix_eq_lem_1778, one_mulVec] at this
theorem matrix_linear_mem_lem_684 {ω} (w : ω ∈ W.IsMvpolyPolyExistsPred54 D) : ∀ a ∈ sum_eq_lem_6 l C k y, core_arithmetic_eq_lem_218 ω *ᵥ a ∈ sum_eq_lem_6 l C k y :=
  submodule_le_lem_248 (V := (sum_eq_lem_6 l C k y).comap (core_arithmetic_eq_lem_218 ω).mulVecLin) fun ω' w' g h a s => by
    have := core_arithmetic_mem_lem_14 (mvpoly_poly_eq_lem_914.1 (mul_mem (mvpoly_poly_eq_lem_914.2 w) (mvpoly_poly_eq_lem_914.2 w'))) h s
    rwa [show core_arithmetic_eq_lem_218 _ = _ from matrix_eq_lem_2100 _ _, ← mulVec_mulVec] at this
theorem matrix_linear_mem_lem_154 (MatrixLinearSizeNs : IsMatrixLinearLtPred) (h : g ∈ IsAbsExistsPred234 l C k y) : ∀ a ∈ sum_eq_lem_6 l C k y, g *ᵥ a ∈ sum_eq_lem_6 l C k y :=
  submodule_le_lem_248 (V := (sum_eq_lem_6 l C k y).comap g.mulVecLin) fun ω w g₁ h₁ a s => by
    obtain ⟨g', m, i⟩ := matrix_linear_exists_lem_1368 h
    have := core_arithmetic_mem_lem_14 w (matrix_linear_mem_lem_2078 (matrix_linear_mem_lem_2078 h h₁) m) (matrix_linear_lt_lem_264 s (matrix_linear_eq_lem_9074 h) (mul_eq_one_comm.1 i))
    rwa [mulVec_mulVec, ← matrix_linear_eq_lem_4830 MatrixLinearSizeNs h ω w, ← mulVec_mulVec] at this
theorem matrix_linear_le_lem_36 (MatrixLinearSizeNs : IsMatrixLinearLtPred) : sum_eq_lem_6 l C k y ≤ matrix_linear_prop_lem_2132 D.L (sum_eq_lem_6 l C k y) := submodule_le_lem_248 fun ω w g h a s => matrix_linear_iff_lem_1104.2 fun b m => by
  rw [show ad D.L _ (core_arithmetic_eq_lem_218 ω *ᵥ a) *ᵥ b = _ from linear_recurrence_ne_lem_2 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w)) a b]
  exact matrix_linear_iff_lem_1104.1 (matrix_linear_mem_lem_146 s (matrix_linear_mem_lem_154 MatrixLinearSizeNs h)) _ (matrix_linear_mem_lem_684 w b m)
theorem matrix_linear_le_lem_1202 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (f : FiniteDimensional ℚ k') : sum_eq_lem_6 l C k y ≤ sum_eq_lem_6 l C k' y := submodule_le_lem_248 fun ω w g h a s => by
  obtain ⟨m, z, h'⟩ := matrix_linear_exists_lem_68 f h
  obtain ⟨a', s'⟩ := (matrixLinearDef_900 _ D.L l _ ⟨_, D.mem⟩ (matrix_linear_eq_lem_1606 h')).1
  obtain ⟨q, -, rfl⟩ := ((matrixLinearDef_900 _ D.L l _ ⟨_, D.mem⟩ (matrix_linear_eq_lem_1606 h)).2 a' (card_eq_lem_550 z s')).2.1 a s
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (core_arithmetic_mem_lem_14 w h' s')
theorem norm_le_lem_314 {j : ℕ} (h : ∀ u, CoreArithmeticNs92 C k y u → ∃ N, 0 < N ∧ l ^ j ∣ N ∧ MatrixLinearNs774 N (u N) 1) (m : g ∈ IsAbsExistsPred234 l C k y) (p q) :
    ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := m
  obtain ⟨N, z, d, e⟩ := h u ⟨σ, a, b⟩
  exact matrix_eq_lem_1458 (l := l) ▸ norm_le_lem_356 b c z d e p q

omit [Fact l.Prime]
theorem val_le_lem_136 (h : C.ArtinGaloisNs846 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.ArtinGaloisNs846 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem inf_place_exp_le_lem_6 {η η' : ℝ} (h : C.PolynomialRingsNs56 k y η) (e : η ≤ η') : C.PolynomialRingsNs56 k y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem matrix_linear_exists_lem_484 (h : C.ArtinGaloisNs846 k y) : ∃ η, C.PolynomialRingsNs56 k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  choose m c z e using fun i => E.ArtinGaloisNs210.matrix_linear_exists_lem_750 (x := C.θ 3 y i / C.θ 3 y j)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have M0 : ((∏ i, m i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => z i)
  refine ⟨‖((∏ i, m i : ℤ) : ℂ)‖ + ∑ i, c i, by positivity, (∏ i, m i : ℤ) / C.θ 3 y j, div_ne_zero M0 a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨mul_mem (intCast_mem k _) (h.2.2.2 i j), ?_, fun σ => ?_⟩
  · obtain ⟨d, e1⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [e1, mul_comm (m i), Int.cast_mul, mul_assoc]
    exact (isIntegral_algebraMap (x := d)).mul (e i).1
  · have e1 := (e i).2 σ
    rw [map_mul, norm_mul, map_intCast] at e1 ⊢
    rw [Real.exp_add]
    refine mul_le_mul ((le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)) (((le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      e1).trans (Real.exp_le_exp.2 (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (z i)
theorem polynomial_rings_mem_lem_578 {M : ℕ} {γ : matrixLinearDef_768 D.n} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  (((card_abs_eq_lem_4 D M).1 γ).1 m).1.2.le ⟨y, h, rfl⟩
theorem matrix_linear_prop_lem_798 {γ : matrixLinearDef_768 D.n} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : C.ArtinGaloisNs846 k y) {η} (h' : C.PolynomialRingsNs56 k y η) :
    C.ArtinGaloisNs846 k (arithmeticAction γ y) ∧ C.PolynomialRingsNs56 k (arithmeticAction γ y) η := by
  obtain ⟨s, z, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h.1 _ (polynomial_rings_mem_lem_578 m h.1)).2 ⟨γ, m, rfl⟩
  obtain ⟨p, t, z', q⟩ := h'
  refine ⟨⟨polynomial_rings_mem_lem_578 m h.1, h.2.1, h.2.2.1, fun i j => ?_⟩, p, t / s, div_ne_zero z' z, fun i => ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ z]
    exact h.2.2.2 i j
  · rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ z]
    exact q i
end PureShimura.E7
