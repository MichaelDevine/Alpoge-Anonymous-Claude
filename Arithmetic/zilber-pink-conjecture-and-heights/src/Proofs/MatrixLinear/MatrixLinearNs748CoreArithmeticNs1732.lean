import Proofs.MatrixLinear.MatrixLinearNs748Approx
import Proofs.MatrixLinear.MatrixLinearNs748MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (combinatorics_graph_mem_lem_360 PolynomialRingsNs2078)
open MatrixLinearNs790 (InjTypeclass matrixMatrixDef_106)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def CoreArithmeticNs1732 {R : Type} [CommRing R] (c : R) (A : AbelianHeightsNs14 (g + r) R) : Prop :=
  ∀ j i, A (.inr (Fin.natAdd g j)) i = if .inr (Fin.natAdd g j) = i then c else 0
theorem CoreArithmeticNs1732.mul {R : Type} [CommRing R] {c d : R} {A B : AbelianHeightsNs14 (g + r) R} (a : CoreArithmeticNs1732 c A) (b : CoreArithmeticNs1732 d B) : CoreArithmeticNs1732 (c * d) (A * B) :=
  fun j i => by simp only [mul_apply, a j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, b j, mul_ite,
    mul_zero]
theorem CoreArithmeticNs1732.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : R} {A : AbelianHeightsNs14 (g + r) R} (a : CoreArithmeticNs1732 c A) :
    CoreArithmeticNs1732 (f c) (f.mapMatrix A) := fun j i => (congrArg f (a j i)).trans (by rw [apply_ite f, map_zero])
theorem matrix_linear_eq_lem_4946 {c : ℚ} {A : AbelianHeightsNs14 (g + r) ℤ} (a : CoreArithmeticNs1732 c (matrixMatrixDef_106 A)) : CoreArithmeticNs1732 c.num A := fun j i =>
  (congrArg Rat.num (a j i)).trans (apply_ite Rat.num _ _ _)
theorem submodule_eq_lem_390 {σ} {T T' : ArtinGaloisNs1088 (g + r)} {u} (mk : TensorLiouvilleStruct16 σ T T' u) (N : ℕ) : CoreArithmeticNs1732 1 (u N) := fun j i => by
  rw [mk.row, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
def submoduleDef_26 (g r : ℕ) : Submodule ℚ (AbelianHeightsNs14 (g + r) ℚ) where
  carrier := {A | ∃ c, CoreArithmeticNs1732 c A}
  zero_mem' := ⟨0, fun _ _ => (ite_self _).symm⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun j i => by rw [Matrix.add_apply, a, b, ite_add_ite, add_zero]⟩
  smul_mem' := fun t _ ⟨c, a⟩ => ⟨t * c, fun j i => by rw [Matrix.smul_apply, a, smul_eq_mul, mul_ite, mul_zero]⟩

theorem matrix_linear_eq_lem_5488 {R : Type} [CommRing R] (A : AbelianHeightsNs14 (g + r) R) (j : Fin r) :
    (Aᵀ * J _ R) *ᵥ low R g j = A (.inr (Fin.natAdd g j)) := by
  ext i
  simp [low, J, mul_apply, one_apply]

theorem matrix_linear_iff_lem_394 {R : Type} [CommRing R] {A B : AbelianHeightsNs14 (g + r) R} (h : Bᵀ * J _ R = J _ R * A) (c : R) :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ CoreArithmeticNs1732 c B := forall_congr' fun j => by
  rw [← funext_iff, show (fun i => if .inr (Fin.natAdd g j) = i then c else 0) = (c • 1 : AbelianHeightsNs14 (g + r) R) (.inr (Fin.natAdd g j)) from
    funext fun i => by simp [one_apply], ← matrix_linear_eq_lem_5488 B, ← matrix_linear_eq_lem_5488 (c • 1), h, transpose_smul, transpose_one, smul_one_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_smul]
  refine ⟨congrArg _, fun h => ?_⟩
  simpa [← mul_assoc, J_squared, neg_mulVec, mulVec_smul] using congrArg (J _ R *ᵥ ·) h

theorem matrix_linear_eq_lem_5092 {R : Type} [CommRing R] {A B : AbelianHeightsNs14 (g + r) R} {c d : R} (hA : ∀ j, A *ᵥ low R g j = c • low R g j)
    (hB : CoreArithmeticNs1732 d B) : artin_galois_mem_lem_1100 (A * B) = artin_galois_mem_lem_1100 A * artin_galois_mem_lem_1100 B := by
  have ne : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext a b
  have : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (hA j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)
    rcases a with a | a <;> simpa [low, ne] using this
  rcases b with b | b <;> simp [artin_galois_mem_lem_1100, mul_apply, Fin.sum_univ_add, this, hB _, (ne _ _).symm]

theorem matrix_linear_eq_zero_of_matrix_lem_68 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V a ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (ha : aᵀ * ω + ω * a = 0) :
    (k • V)ᵀ * ω = ω * U ∧ (U * a * V)ᵀ * ω + ω * (U * a * V) = 0 := by
  have hU := mul_eq_one_comm.1 hV
  have e1 : (k • V)ᵀ * ω = ω * U := by
    rw [transpose_smul, smul_mul_assoc, ← mul_smul_comm, ← hk, mul_assoc, ← mul_assoc, ← transpose_mul, hU, transpose_one, one_mul]
  have e2 : Uᵀ * ω = k • ω * V := by rw [← hk, mul_assoc, hU, mul_one]
  refine ⟨e1, ?_⟩
  rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, e2, ← mul_assoc ω, ← mul_assoc ω, ← e1, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← smul_add, ← mul_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ha, zero_mul, mul_zero, smul_zero]

theorem finrank_le_lem_230 {G : ℕ} {u u' : ℕ → AbelianHeightsNs14 G ℤ} {𝔩 h_step_hyp_27536 : Lie G} (h : ∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1)
    (hc : CombinatoricsGraphNs26 u (matrix_linear_le_lem_32 𝔩) (matrix_linear_le_lem_32 h_step_hyp_27536)) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ h_step_hyp_27536 := by
  have h1 := matrix_zmod_iff_lem_8.1 (h 2 two_pos)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  rw [← Nat.pow_le_pow_iff_right one_lt_two, ← MatrixLinearNs1854.T.finrank_card_eq_lem_28 two_pos, ← MatrixLinearNs1854.T.finrank_card_eq_lem_28 two_pos]
  exact Nat.card_le_card_of_injective (fun x => ⟨matrix_linear_exists_lem_470 2 (u 2) * x * matrix_linear_exists_lem_470 2 (u' 2), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc 2 two_pos A hA
      refine ⟨⟨B, hB⟩, show matrix_linear_exists_lem_470 2 B = matrix_linear_exists_lem_470 2 (u 2) * matrix_linear_exists_lem_470 2 A * matrix_linear_exists_lem_470 2 (u' 2) from ?_⟩
      rw [← map_mul, matrix_zmod_iff_lem_8.1 e, map_mul, mul_assoc, h2, mul_one]⟩) fun x y e => Subtype.ext (by
    have := congrArg (fun z => matrix_linear_exists_lem_470 2 (u' 2) * z.1 * matrix_linear_exists_lem_470 2 (u 2)) e
    simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (matrix_linear_exists_lem_470 2 (u' 2)) (matrix_linear_exists_lem_470 2 (u 2)), mul_one] using this)

def IsSubmoduleExistsPred14 (τ : ArtinGaloisNs1088 g) : Submodule ℚ (AbelianHeightsNs14 g ℚ) := Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (matrix_linear_le_lem_32 (MatrixLinearNs2372.submoduleDef_14 τ)))

theorem matrix_linear_exists_of_submodule_lem_6 {G L : ℕ} {W : Submodule ℚ (AbelianHeightsNs14 G ℚ)} {x y : AbelianHeightsNs14 G ℤ} (h : matrixMatrixDef_106 y ∈ W) (e : matrix_linear_exists_lem_470 L x = matrix_linear_exists_lem_470 L y) {t : AbelianHeightsNs14 G ℚ}
    (ht : t = matrixMatrixDef_106 x) : ∃ w ∈ W, ∃ z, t = w + matrixMatrixDef_106 ((L : ℤ) • z) := by
  obtain ⟨z, rfl⟩ := MatrixLinearNs790.matrix_eq_lem_1104.1 (matrix_zmod_iff_lem_8.2 e)
  exact ⟨_, h, z, ht.trans (MatrixLinearNs790.matrix_eq_lem_684 _ _)⟩

theorem matrix_linear_eq_lem_9334 {R : Type} [Ring R] {U V A Y Z W : R} (core_arithmetic_le_lem_4728 : V * U = 1) (core_arithmetic_le_lem_2850 : U * V = 1) (c0 : V * Z = Y * V)
    (c1 : U * (A * Y - Y * A) = W * U) : U * A * V * Z - Z * (U * A * V) = W := by
  linear_combination (norm := noncomm_ring) U * A * c0 + core_arithmetic_le_lem_2850 * (Z * U * A * V) - U * c0 * (U * A * V) -
    U * Y * core_arithmetic_le_lem_4728 * (A * V) + c1 * V + W * core_arithmetic_le_lem_2850

theorem matrix_linear_eq_lem_12926 {R : Type} [Ring R] {U V A B B' ψ : R} {m : ℤ} (core_arithmetic_le_lem_2850 : U * V = 1) (c1 : U * B = B' * U)
    (c2 : U * (m • A - B) = ψ * U) : m • (U * (A * V)) = B' + ψ := by
  rw [← mul_one (B' + ψ), ← core_arithmetic_le_lem_2850, ← mul_assoc (B' + ψ), add_mul, ← c1, ← c2, ← mul_add, add_sub_cancel, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem matrix_linear_eq_lem_9742 {σ} {T T' : ArtinGaloisNs1088 (g + r)} {u} (mk : TensorLiouvilleStruct16 σ T T' u) {L : ℕ} (h : 0 < L) {V A : AbelianHeightsNs14 (g + r) ℤ}
    (core_arithmetic_le_lem_4728 : matrix_linear_exists_lem_470 L V * matrix_linear_exists_lem_470 L (u L) = 1) (sp : PolynomialRingsNs660 (combinatoricsGraphDef_32 A)) : ∃ k : ℤ, (k • matrix_linear_exists_lem_470 L V)ᵀ * J _ _ = J _ _ * matrix_linear_exists_lem_470 L (u L) ∧
      matrix_linear_exists_lem_470 L ((u L * A * V)ᵀ * J _ ℤ + J _ ℤ * (u L * A * V)) = matrix_linear_exists_lem_470 L 0 := by
  have artin_galois_eq_lem_7226 : Aᵀ * J _ ℤ + J _ ℤ * A = 0 := MatrixLinearNs1854.T.core_arithmetic_exists_lem_626 (by
    rw [MatrixLinearNs1854.T.matrix_linear_eq_lem_6060, MatrixLinearNs1854.T.matrix_eq_lem_772, MatrixLinearNs1854.T.matrix_eq_lem_772, MatrixLinearNs1854.T.abs_lt_lem_476]
    exact sp.trans (map_zero MatrixLinearNs790.matrixDef_170).symm)
  obtain ⟨k, -, hk⟩ := mk.mul L h
  have j : matrix_linear_exists_lem_470 L (J (Fin (g + r)) ℤ) = J _ _ := Matrix.map_J _ _
  have t : ∀ y : AbelianHeightsNs14 (g + r) ℤ, matrix_linear_exists_lem_470 L yᵀ = (matrix_linear_exists_lem_470 L y)ᵀ := fun _ => rfl
  have := congrArg (matrix_linear_exists_lem_470 L) artin_galois_eq_lem_7226
  simp only [matrix_zmod_iff_lem_8, map_mul, map_zsmul, map_add, map_zero, j, t] at hk this ⊢
  exact ⟨k, matrix_linear_eq_zero_of_matrix_lem_68 (J_squared _ _) hk core_arithmetic_le_lem_4728 this⟩

theorem matrix_linear_eq_lem_10766 {σ} {T T' : ArtinGaloisNs1088 (g + r)} {u} (mk : TensorLiouvilleStruct16 σ T T' u) {L : ℕ} (h : 0 < L) {V A : AbelianHeightsNs14 (g + r) ℤ}
    (core_arithmetic_le_lem_4728 : matrix_linear_exists_lem_470 L V * matrix_linear_exists_lem_470 L (u L) = 1) (hV : CoreArithmeticNs1732 1 V) (p : IsTensorLiouvilleExistsPred10 (combinatoricsGraphDef_32 A)) {d : ℤ} (hA : CoreArithmeticNs1732 d A) :
    matrix_linear_exists_lem_470 L (artin_galois_mem_lem_1100 (u L)) * matrix_linear_exists_lem_470 L (artin_galois_mem_lem_1100 V) = 1 ∧ matrix_linear_exists_lem_470 L (artin_galois_mem_lem_1100 (u L * A * V)) = matrix_linear_exists_lem_470 L (artin_galois_mem_lem_1100 (u L)) * (matrix_linear_exists_lem_470 L (artin_galois_mem_lem_1100 A) * matrix_linear_exists_lem_470 L (artin_galois_mem_lem_1100 V)) := by
  obtain ⟨k, s1, -⟩ := matrix_linear_eq_lem_9742 mk h core_arithmetic_le_lem_4728 p.1
  obtain ⟨-, c, hc⟩ := p
  have r' := hV.map (Int.castRingHom (ZMod L))
  have lo := (matrix_linear_iff_lem_394 s1 k).2 fun j i => (congrArg (k • ·) (r' j i)).trans (by split_ifs <;> simp)
  refine ⟨(matrix_linear_eq_lem_5092 lo r').symm.trans ((congrArg artin_galois_mem_lem_1100 (mul_eq_one_comm.1 core_arithmetic_le_lem_4728)).trans
    (submatrix_one _ ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)))), ?_⟩
  rw [← map_mul, mul_assoc, show artin_galois_mem_lem_1100 A * artin_galois_mem_lem_1100 V = artin_galois_mem_lem_1100 (A * V) from MatrixLinearNs1854.T.core_arithmetic_exists_lem_626 ((MatrixLinearNs1854.T.matrix_eq_lem_772 _ _).trans
    ((congrArg artin_galois_mem_lem_1100 (MatrixLinearNs1854.T.matrix_eq_lem_772 _ _)).trans (matrix_linear_eq_lem_5092 hc (hV.map (Int.castRingHom ℚ)))).symm)]
  exact (congrArg artin_galois_mem_lem_1100 (map_mul (matrix_linear_exists_lem_470 L) _ _)).trans (matrix_linear_eq_lem_5092 lo ((hA.mul hV).map (Int.castRingHom (ZMod L))))

theorem submodule_exists_lem_30 (f : Frame) {σ} {τ τ' : ArtinGaloisNs1088 g} {u} (mk : SchemesCurvesNs244 σ τ τ' u) {𝔩 h_step_hyp_27536} (hl : WittSubspaceNs20 𝔩 τ) (hl' : WittSubspaceNs20 h_step_hyp_27536 τ')
    {a : AbelianHeightsNs14 g ℤ} (h : ∃ b ∈ 𝔩, combinatoricsGraphDef_32 a - b ∈ InjTypeclass (-artinGaloisDef_132 τ)) : ∃ m : ℕ, 0 < m ∧ ∀ L, 0 < L → ∃ y, matrixMatrixDef_106 y ∈ h_step_hyp_27536.toSubmodule ⊔ IsSubmoduleExistsPred14 τ' ∧
      ∀ V, matrix_linear_exists_lem_470 L (u L) * V = 1 → (m : ℤ) • (matrix_linear_exists_lem_470 L (u L) * (matrix_linear_exists_lem_470 L a * V)) = matrix_linear_exists_lem_470 L y := by
  obtain ⟨b, hb, en⟩ := h
  obtain ⟨m, B, m0, hB⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 b
  obtain ⟨𝔨, t, matrix_deriv_coeff_eq_lem, -, -, le, -⟩ := (f.val_fld_5780 g σ _ _ _ mk).2 𝔩 hl.1
  have kl := ((f.val_fld_4048 g 𝔨 _).2 t).2.2 h_step_hyp_27536 _ hl'.1.1 (hl'.2.2 ▸ fun x hx => ⟨hx.1, MatrixLinearNs1854.T.submodule_iff_lem_134 (le hl.2.1) hx.2⟩)
  obtain ⟨⟨w, -, IsSumEqZeroPred24⟩, a3⟩ := f.val_fld_5600 g σ _ _ _ mk
  obtain ⟨φ, abs_exists_lem_148, val_fld_1126⟩ := a3 (combinatoricsGraphDef_32 ((m : ℤ) • a - B)) (by
    rw [MatrixLinearNs1854.T.matrix_linear_eq_lem_9496, MatrixLinearNs1854.T.matrix_eq_lem_1510, show combinatoricsGraphDef_32 B = _ from hB.symm, Int.cast_natCast, ← smul_sub, MatrixLinearNs1854.T.matrix_linear_eq_zero_lem_526,
      mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (neg_injective ((neg_mul _ _).symm.trans (en.trans (mul_neg _ _)))))
  obtain ⟨ψ, rfl, hψ⟩ := matrix_linear_exists_lem_1246 mk.core_arithmetic_ne_zero_lem_468 IsSumEqZeroPred24 abs_exists_lem_148
  refine ⟨m, m0, fun L h_eq_hyp_7516 => ?_⟩
  obtain ⟨B', h1, c1⟩ := matrix_deriv_coeff_eq_lem L h_eq_hyp_7516 B (show matrixMatrixDef_106 B ∈ 𝔩 from hB ▸ 𝔩.smul_mem _ hb)
  have c2 := hψ L h_eq_hyp_7516
  simp only [matrix_zmod_iff_lem_8, map_mul, map_sub, map_zsmul] at c1 c2
  refine ⟨B' + ψ, ?_, fun V hV => (matrix_linear_eq_lem_12926 hV c1 c2).trans (map_add _ _ _).symm⟩
  rw [MatrixLinearNs790.matrix_eq_lem_684]
  exact Submodule.add_mem_sup (kl h1) ((matrix_linear_iff_lem_1004 f mk.tgt _).1 ((neg_mul _ _).trans ((congrArg _ val_fld_1126).trans (mul_neg _ _).symm)))

theorem matrix_linear_prop_lem_2004 (x : Ext) {σ} {T T' : ArtinGaloisNs1088 (g + r)} {u} (mk : TensorLiouvilleStruct16 σ T T' u) {𝔲 : Sub r} (IsMatrixSumEqPred2 : PolynomialRingsNs2078 𝔲) :
    CombinatoricsGraphNs26 u (matrix_linear_le_lem_32 (combinatorics_graph_mem_lem_360 𝔲 T)) (matrix_linear_le_lem_32 (combinatorics_graph_mem_lem_360 𝔲 T')) := by
  obtain ⟨u', mk', core_arithmetic_iff_lem_206⟩ := ((x.galois_mem_lem_4.2.1 g r).1 σ T T' u mk).1
  obtain ⟨𝔩, hl⟩ := (matrix_linear_eq_lem_5006 x.fr g _ mk.pure.src).2.2.1
  obtain ⟨h_step_hyp_27536, hl'⟩ := (matrix_linear_eq_lem_5006 x.fr g _ mk.pure.tgt).2.2.1
  replace core_arithmetic_iff_lem_206 : ∀ L, 0 < L → matrix_linear_exists_lem_470 L (u' L) * matrix_linear_exists_lem_470 L (u L) = 1 := fun L h => by
    simpa only [map_mul, map_one] using matrix_zmod_iff_lem_8.1 (core_arithmetic_iff_lem_206 L h)
  intro N MatrixLinearNs996 A hA
  obtain ⟨p, co, en⟩ := (matrix_linear_iff_lem_1000 x mk.src IsMatrixSumEqPred2 hl _).1 hA
  obtain ⟨d, row⟩ : ∃ d, CoreArithmeticNs1732 d A := p.2.elim fun c hc => ⟨_, matrix_linear_eq_lem_4946 ((matrix_linear_iff_lem_394 (A := -matrixMatrixDef_106 A)
    ((eq_neg_of_add_eq_zero_left p.1).trans (mul_neg _ _).symm) (-c)).1 fun j => by
      rw [neg_mulVec, neg_smul]; exact congrArg _ (hc j))⟩
  obtain ⟨e, e0, H⟩ := approx (fun L => u L * A * u' L) (matrix_linear_le_lem_32 (combinatorics_graph_mem_lem_360 𝔲 T')) fun y H => by
    have h_exists_hyp_290 : PolynomialRingsNs660 y := H _ (LinearMap.mulRight ℚ (J _ ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap +
      LinearMap.mulLeft ℚ (J _ ℚ)) ⊥ 1 one_pos fun L h_eq_hyp_7516 => matrix_linear_exists_of_submodule_lem_6 (map_zero MatrixLinearNs790.matrixDef_170)
        (matrix_linear_eq_lem_9742 mk h_eq_hyp_7516 (core_arithmetic_iff_lem_206 L h_eq_hyp_7516) p.1).choose_spec.2 (by
          clear * -
          rw [MatrixLinearNs790.matrix_eq_lem_684, MatrixLinearNs790.matrix_eq_lem_1324 _ (J _ ℤ), MatrixLinearNs790.matrix_eq_lem_1324 (J _ ℤ), show matrixMatrixDef_106 (J _ ℤ) = _ from MatrixLinearNs1854.T.abs_lt_lem_476, Nat.cast_one, one_smul]
          rfl)
    refine (matrix_linear_iff_lem_1000 x mk.tgt IsMatrixSumEqPred2 hl' y).2 ⟨h_exists_hyp_290, ?_⟩ (fun Y hY => ?_) ?_
    · obtain ⟨c, hc⟩ := H _ LinearMap.id (submoduleDef_26 g r) 1 one_pos fun L h_eq_hyp_7516 => matrix_linear_exists_of_submodule_lem_6 (L := L) (W := submoduleDef_26 g r)
        ⟨_, (((submodule_eq_lem_390 mk L).mul row).mul (submodule_eq_lem_390 mk' L)).map (Int.castRingHom ℚ)⟩ rfl (one_smul ℚ _)
      exact ⟨-c, fun j => neg_injective (by
        rw [← neg_mulVec, neg_smul, neg_neg]
        exact (matrix_linear_iff_lem_394 ((eq_neg_of_add_eq_zero_left h_exists_hyp_290).trans (mul_neg _ _).symm) c).2 hc j)⟩
    · obtain ⟨m, Z, m0, IsConvexMeasureExistsPred82⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 Y
      refine H _ (LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y) (tensorLiouvilleDef_70 𝔲 T').toSubmodule m m0 fun L h_eq_hyp_7516 => ?_
      clear H
      obtain ⟨Y₀, h0, c0⟩ := (x.galois_mem_lem_4.2.2 g r _ _ _ _ 𝔲 mk' IsMatrixSumEqPred2).2 L h_eq_hyp_7516 Z (Set.mem_of_eq_of_mem IsConvexMeasureExistsPred82.symm
        ⟨(tensorLiouvilleDef_70 𝔲 T').smul_mem _ hY.1, Submodule.smul_mem _ (m : ℚ) hY.2⟩)
      obtain ⟨W, h1, c1⟩ := (x.galois_mem_lem_4.2.2 g r _ _ _ _ 𝔲 mk IsMatrixSumEqPred2).2 L h_eq_hyp_7516 (A * Y₀ - Y₀ * A) (by
        rw [MatrixLinearNs1854.T.matrix_linear_eq_lem_9496, MatrixLinearNs1854.T.matrix_eq_lem_772, MatrixLinearNs1854.T.matrix_eq_lem_772]; exact co _ h0)
      refine matrix_linear_exists_of_submodule_lem_6 (x := u L * A * u' L * Z - Z * (u L * A * u' L)) h1.1 ?_ ?_
      · simp only [matrix_zmod_iff_lem_8, map_mul, map_sub] at c0 c1 ⊢
        exact matrix_linear_eq_lem_9334 (core_arithmetic_iff_lem_206 L h_eq_hyp_7516) (mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 L h_eq_hyp_7516)) c0 c1
      · clear * - IsConvexMeasureExistsPred82
        change _ = combinatoricsGraphDef_32 _
        rw [MatrixLinearNs1854.T.matrix_linear_eq_lem_9496, MatrixLinearNs1854.T.matrix_eq_lem_772 _ Z, MatrixLinearNs1854.T.matrix_eq_lem_772 Z, show combinatoricsGraphDef_32 Z = _ from IsConvexMeasureExistsPred82.symm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub]
        rfl
    · obtain ⟨m, m0, h⟩ := submodule_exists_lem_30 x.fr mk.pure hl hl' (a := artin_galois_mem_lem_1100 A) en
      obtain ⟨b', hb', a, ha, e⟩ := Submodule.mem_sup.1 (H _ ⟨⟨artin_galois_mem_lem_1100, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        (h_step_hyp_27536.toSubmodule ⊔ IsSubmoduleExistsPred14 (tau_2 T')) m m0 fun L h_eq_hyp_7516 => (h L h_eq_hyp_7516).elim fun y h =>
          have q := matrix_linear_eq_lem_10766 mk h_eq_hyp_7516 (core_arithmetic_iff_lem_206 L h_eq_hyp_7516) (submodule_eq_lem_390 mk' L) p row
          matrix_linear_exists_of_submodule_lem_6 (x := (m : ℤ) • artin_galois_mem_lem_1100 (u L * A * u' L)) h.1 ((map_zsmul _ _ _).trans ((congrArg _ q.2).trans (h.2 _ q.1)))
            (MatrixLinearNs1854.T.matrix_eq_lem_1510 m _).symm)
      exact ⟨b', hb', Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 e.symm) ((matrix_linear_iff_lem_1004 x.fr mk.pure.tgt a).2 ha)⟩
  obtain ⟨y, hy, c1⟩ := H N MatrixLinearNs996
  refine ⟨y, hy, matrix_zmod_iff_lem_8.2 ?_⟩
  have d := dvd_mul_left N e
  rw [map_mul, map_mul, ← matrix_zmod_iff_lem_8.1 c1, map_mul, map_mul, ← matrix_zmod_iff_lem_8.1 (mk.core_arithmetic_ne_zero_lem_468 N _ (by positivity) d),
    ← matrix_zmod_iff_lem_8.1 (mk'.core_arithmetic_ne_zero_lem_468 N _ (by positivity) d), mul_assoc _ (matrix_linear_exists_lem_470 N (u' N)), core_arithmetic_iff_lem_206 N MatrixLinearNs996, mul_one]

theorem matrix_linear_eq_lem_6456 : IsMatrixLinearEqPred854 := fun x _ g r σ T T' u 𝔲 mk IsMatrixSumEqPred2 => by
  obtain ⟨u', mk', core_arithmetic_iff_lem_206⟩ := ((x.galois_mem_lem_4.2.1 g r).1 σ T T' u mk).1
  obtain ⟨u'', -, convexMeasureDef_82⟩ := ((x.galois_mem_lem_4.2.1 g r).1 _ _ _ _ mk').1
  exact ⟨(finrank_le_lem_230 core_arithmetic_iff_lem_206 (matrix_linear_prop_lem_2004 x mk IsMatrixSumEqPred2)).antisymm (finrank_le_lem_230 convexMeasureDef_82 (matrix_linear_prop_lem_2004 x mk' IsMatrixSumEqPred2)), matrix_linear_prop_lem_2004 x mk IsMatrixSumEqPred2⟩

end OptimalSubvarieties.MatrixLinearNs748
