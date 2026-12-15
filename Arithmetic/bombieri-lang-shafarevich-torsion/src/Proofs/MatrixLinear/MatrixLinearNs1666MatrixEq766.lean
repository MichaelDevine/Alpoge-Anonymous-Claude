import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs790LinearRecurrenceEq
import Proofs.MatrixLinear.ZMatrixCardAbs

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace TorsionPoints.P.MatrixLinearNs1666

variable {g : ℕ}

theorem matrix_eq_lem_766 (a b : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) : MatrixLinearNs2372.toR (a * b) = MatrixLinearNs2372.toR a * MatrixLinearNs2372.toR b := by
  ext i j; simp [MatrixLinearNs2372.toR, Matrix.mul_apply]

theorem matrix_eq_lem_564 (a : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) : (MatrixLinearNs2372.toR a).trace = (a.trace : ℝ) := by
  simp [MatrixLinearNs2372.toR, Matrix.trace]

theorem matrix_linear_eq_lem_1430 (a b : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) : MatrixLinearNs2372.toR (a + b) = MatrixLinearNs2372.toR a + MatrixLinearNs2372.toR b := by
  ext i j; simp [MatrixLinearNs2372.toR]

theorem matrix_linear_eq_zero_lem_526 (r : ℚ) (a : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) : MatrixLinearNs2372.toR (r • a) = (r : ℝ) • MatrixLinearNs2372.toR a := by
  ext i j; simp [MatrixLinearNs2372.toR]

theorem matrix_linear_eq_zero_lem_1258 : MatrixLinearNs2372.toR (0 : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) = 0 := by
  ext i j; simp [MatrixLinearNs2372.toR]

theorem matrix_linear_eq_zero_lem_1342 (S : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) (w : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ MatrixLinearNs2372.submoduleDef_216 S, (MatrixLinearNs2372.toR w * Z).trace = 0 := by
  intro Z IsConvexMeasureExistsPred82
  induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (MatrixLinearNs2372.toR w * MatrixLinearNs2372.toR a).trace = 0
    rw [← matrix_eq_lem_766, matrix_eq_lem_564, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem matrix_linear_mem_lem_14 (S : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) (z : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ MatrixLinearNs2372.submoduleDef_216 S, Y * MatrixLinearNs2372.toR z = MatrixLinearNs2372.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change MatrixLinearNs2372.toR b * MatrixLinearNs2372.toR z = MatrixLinearNs2372.toR z * MatrixLinearNs2372.toR b
    rw [← matrix_eq_lem_766, ← matrix_eq_lem_766, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem matrix_linear_prop_lem_2132 {𝔩 : MatrixLinearNs2372.Lie g} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (hs : τ ∈ MatrixLinearNs2372.absDef_314 g) (mvpoly_poly_submodule_exists_lem_6 : MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 𝔩)
    (hc : MatrixLinearNs2372.artinGaloisDef_132 τ ∈ MatrixLinearNs2372.matrixLinearDef_666 𝔩) : MatrixLinearNs2372.ArtinGaloisNs1668 𝔩 τ :=
  ⟨hs, mvpoly_poly_submodule_exists_lem_6, fun A hA => ((MatrixLinearNs2372.artin_galois_eq_lem_5302 g).2.2 𝔩).2.2.1 _ hc _ ((((MatrixLinearNs2372.artin_galois_eq_lem_5302 g).2.2 𝔩).2.1 A).2 hA)⟩

theorem matrix_linear_eq_zero_lem_812 {𝔩 : MatrixLinearNs2372.Lie g} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (hN : MatrixLinearNs2372.ArtinGaloisNs1668 𝔩 τ) {w : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (MatrixLinearNs2372.matrix_linear_eq_lem_1458 g 𝔩 τ hN).2.1 (MatrixLinearNs2372.toR w) ((((MatrixLinearNs2372.artin_galois_eq_lem_5302 g).2.2 𝔩).2.1 w).2 hw)
    (matrix_linear_eq_zero_lem_1342 (𝔩 : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [MatrixLinearNs2372.toR] using this

theorem tensorLiouvilleDef_6 {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem matrix_linear_exists_lem_22 {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (hN : MatrixLinearNs2372.ArtinGaloisNs1668 (MatrixLinearNs2372.submoduleDef_14 τ) τ) (a : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ MatrixLinearNs2372.submoduleDef_14 τ, ∀ y ∈ MatrixLinearNs2372.submoduleDef_14 τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := MatrixLinearNs2372.matrix_linear_eq_lem_1458 g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := tensorLiouvilleDef_6 a
  have hA' : (d : ℚ) • a = MatrixLinearNs2372.combinatoricsGraphDef_32 A := hA
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_15176 A
  refine ⟨N * d, Nat.mul_pos abs_sum_le_lem_246 hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def submoduleDef_248 (𝔥 : MatrixLinearNs2372.Lie g) : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem submodule_eq_lem_20 (𝔥 : MatrixLinearNs2372.Lie g) : (submoduleDef_248 𝔥 : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) =
    MatrixLinearNs790.matrixLinearDef_916 (𝔥.toSubmodule : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) ((⊥ : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ))
  simp [sub_eq_zero]

def cen (𝔥 : MatrixLinearNs2372.Lie g) : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) := 𝔥.toSubmodule ⊓ submoduleDef_248 𝔥

def submoduleDef_176 (𝔥 : MatrixLinearNs2372.Lie g) (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) where
  carrier := {z | z ∈ cen 𝔥 ∧ (MatrixLinearNs2372.artinGaloisDef_132 τ * MatrixLinearNs2372.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [matrix_linear_eq_lem_1430, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [matrix_linear_eq_zero_lem_1258, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [matrix_linear_eq_zero_lem_526, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem matrix_linear_eq_zero_lem_444 {𝔥 : MatrixLinearNs2372.Lie g} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} {z : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ} (h : z ∈ submoduleDef_176 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (MatrixLinearNs2372.artinGaloisDef_132 τ * MatrixLinearNs2372.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def core_arithmetic_prop_lem_2 (𝔥 : MatrixLinearNs2372.Lie g) (z : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : MatrixLinearNs2372.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem matrix_linear_mem_lem_2762 {𝔥 : MatrixLinearNs2372.Lie g} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (hc : MatrixLinearNs2372.artinGaloisDef_132 τ ∈ MatrixLinearNs2372.matrixLinearDef_666 𝔥) {z : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (MatrixLinearNs2372.artinGaloisDef_132 τ * MatrixLinearNs2372.toR z).trace = 0) :
    MatrixLinearNs2372.artinGaloisDef_132 τ ∈ MatrixLinearNs2372.matrixLinearDef_666 (core_arithmetic_prop_lem_2 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((MatrixLinearNs2372.artin_galois_eq_lem_5302 g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) = {A | ∀ B ∈ (T : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((core_arithmetic_prop_lem_2 𝔥 z hz : MatrixLinearNs2372.Lie g) : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : MatrixLinearNs2372.artinGaloisDef_132 τ ∈ MatrixLinearNs2372.submoduleDef_216 {A | ∀ B ∈ (T : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(MatrixLinearNs2372.artin_galois_eq_lem_5302 g).2.1] at h1
  show MatrixLinearNs2372.artinGaloisDef_132 τ ∈ MatrixLinearNs2372.submoduleDef_216 ((core_arithmetic_prop_lem_2 𝔥 z hz : MatrixLinearNs2372.Lie g) : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ))
  rw [e2, (MatrixLinearNs2372.artin_galois_eq_lem_5302 g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem matrix_linear_eq_zero_lem_1060 {𝔥 : MatrixLinearNs2372.Lie g} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (hs : τ ∈ MatrixLinearNs2372.absDef_314 g) (hc : MatrixLinearNs2372.artinGaloisDef_132 τ ∈ MatrixLinearNs2372.matrixLinearDef_666 𝔥) :
    ∀ x ∈ MatrixLinearNs2372.submoduleDef_14 τ, ∀ z ∈ submoduleDef_176 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, deriv_card_coeff_prop_lem, ht⟩ := matrix_linear_eq_zero_lem_444 hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((MatrixLinearNs2372.abs_mem_lem_390 g).2.2.2.2 τ hs).2 _ (matrix_linear_mem_lem_2762 hc deriv_card_coeff_prop_lem ht) hx).2

theorem matrix_linear_exists_lem_892 {𝔥 : MatrixLinearNs2372.Lie g} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (hA : MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred 𝔥 τ) {a : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ MatrixLinearNs2372.submoduleDef_14 τ, (n : ℚ) • a - m ∈ submoduleDef_176 𝔥 τ := by
  have hs := hA.1.1
  have CoreArithmeticNs1156 := (MatrixLinearNs2372.abs_mem_lem_390 g).2.2.2.2 τ hs
  have h_eq_hyp_1912 := matrix_linear_prop_lem_2132 hs CoreArithmeticNs1156.1.2.1 CoreArithmeticNs1156.1.2.2
  have h_eq_hyp_7904 := matrix_linear_prop_lem_2132 hs hA.1.2.1 hA.1.2.2
  have le := CoreArithmeticNs1156.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := matrix_linear_exists_lem_22 h_eq_hyp_1912 a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with h_deriv_hyp_20
  clear_value w
  have hw : w ∈ 𝔥 := by rw [h_deriv_hyp_20]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (matrix_linear_eq_zero_lem_812 h_eq_hyp_7904 hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have matrix_linear_mem_lem_1702 : (MatrixLinearNs2372.artinGaloisDef_132 τ * MatrixLinearNs2372.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact matrix_linear_eq_zero_lem_1342 (MatrixLinearNs2372.submoduleDef_14 τ : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) w ho _ CoreArithmeticNs1156.1.2.2
  show w ∈ cen 𝔥 ∧ (MatrixLinearNs2372.artinGaloisDef_132 τ * MatrixLinearNs2372.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, matrix_linear_mem_lem_1702⟩

theorem submodule_eq_lem_290 {𝔥 : MatrixLinearNs2372.Lie g} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (hA : MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred 𝔥 τ) :
    MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_le_lem_32 (MatrixLinearNs2372.submoduleDef_14 τ) = (𝔥.toSubmodule : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) ∩ (pp (submoduleDef_176 𝔥 τ) : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) := by
  have hs := hA.1.1
  have le := ((MatrixLinearNs2372.abs_mem_lem_390 g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := matrix_linear_eq_zero_lem_1060 (𝔥 := 𝔥) hs hA.1.2.2
  have h_eq_hyp_7904 := matrix_linear_prop_lem_2132 hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ submoduleDef_176 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := matrix_linear_exists_lem_892 hA hx'
    have wp : ∀ y ∈ submoduleDef_176 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have polynomial_rings_lt_lem_158 : (n : ℚ) • x - m = 0 := by
      refine matrix_linear_eq_zero_lem_812 h_eq_hyp_7904 (matrix_linear_eq_zero_lem_444 hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := matrix_linear_exists_lem_892 hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ MatrixLinearNs2372.submoduleDef_14 τ := by rw [sub_eq_zero.1 polynomial_rings_lt_lem_158]; exact hm
    have := (MatrixLinearNs2372.submoduleDef_14 τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end TorsionPoints.P.MatrixLinearNs1666

namespace TorsionPoints.P
open TorsionPoints.P.MatrixLinearNs1666

theorem card_le_lem_176 (rel : MvpolyPolyStruct108) (num : CoreArithmeticNs938) : IsCoreArithmeticLePred84 := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, matrix_linear_mem_lem_1776⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, norm_le_lem_26, matrix_linear_ne_zero_lem_38⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_838 MatrixLinearNs790.matrixDef_4 (Fin h ⊕ Fin h) R hR hκ
  have norm_abs_le_lem_152 : ∀ (k c Y : ℕ), c ≤ CoreArithmeticNs1418.E k R → ((Y : ℝ) + 2) ^ c ≤ (tensorPower k R Y : ℝ) := fun k c Y hc => by
    simp only [TorsionPoints.tensorPower, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ tensorPower b R Z → (tensorPower a R Y : ℝ) ≤ (tensorPower c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have h_step_hyp_50692 : ∀ a Y : ℕ, (Y : ℝ) ≤ (tensorPower a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → MatrixLinearNs790.ConvexMeasurePermNs U Y → MatrixLinearNs790.ConvexMeasurePermNs U Z :=
    fun U Y Z h0 h1 hs => (matrix_linear_ne_zero_lem_38 Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have h_step_hyp_43688 : MatrixLinearNs790.ConvexMeasurePermNs ((⊥ : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : MatrixLinearNs790.ConvexMeasurePermNs ((𝔥.toSubmodule : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) (X : ℝ) := hX
  have h_step_hyp_46064 : MatrixLinearNs790.ConvexMeasurePermNs ((submoduleDef_248 𝔥 : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) (tensorPower 2 R X : ℝ) := by
    rw [submodule_eq_lem_20]
    exact mono _ _ _ (by positivity) (norm_abs_le_lem_152 2 c2 X norm_le_lem_26) ((matrix_linear_ne_zero_lem_38 X (by positivity)).2.2 _ _ sh h_step_hyp_43688).2.2
  have h_step_hyp_23162 : MatrixLinearNs790.ConvexMeasurePermNs ((cen 𝔥 : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) (tensorPower 3 R X : ℝ) := by
    have := ((matrix_linear_ne_zero_lem_38 (tensorPower 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_step_hyp_50692 2 X) sh) h_step_hyp_46064).2.1
    exact mono _ _ _ (by positivity)
      ((norm_abs_le_lem_152 2 c2 _ norm_le_lem_26).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have h_step_hyp_14994 : MatrixLinearNs790.ConvexMeasurePermNs ((submoduleDef_176 𝔥 τ : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) (tensorPower 6 R X : ℝ) := by
    have := rel h R (tensorPower 3 R X) τ (cen 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      matrix_linear_mem_lem_14 (𝔥 : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) h_step_hyp_23162
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have h_step_hyp_6850 : MatrixLinearNs790.ConvexMeasurePermNs ((pp (submoduleDef_176 𝔥 τ) : Submodule ℚ (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) : Set (MatrixLinearNs2372.AbelianHeightsNs14 h ℚ)) (tensorPower 7 R X : ℝ) := by
    have := (matrix_linear_mem_lem_1776 (submoduleDef_176 𝔥 τ) (tensorPower 6 R X) (by positivity) h_step_hyp_14994).1
    exact mono _ _ _ (by positivity)
      ((norm_abs_le_lem_152 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((matrix_linear_ne_zero_lem_38 (tensorPower 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_step_hyp_50692 7 X) sh) h_step_hyp_6850).2.1
  rw [submodule_eq_lem_290 hA]
  exact mono _ _ _ (by positivity)
    ((norm_abs_le_lem_152 2 c2 _ norm_le_lem_26).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end TorsionPoints.P
