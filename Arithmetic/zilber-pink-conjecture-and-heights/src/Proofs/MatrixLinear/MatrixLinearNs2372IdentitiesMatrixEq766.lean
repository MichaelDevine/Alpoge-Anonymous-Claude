import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
set_option autoImplicit false

namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma matrix_eq_lem_1460 (A B : AbelianHeightsNs14 g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma submodule_mem_lem_200 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (h : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma submodule_iff_lem_134 {𝔩 h_step_hyp_27536 : Lie g} (h : 𝔩 ≤ h_step_hyp_27536) : matrixLinearDef_666 𝔩 ≤ matrixLinearDef_666 h_step_hyp_27536 :=
  Submodule.span_mono (Set.image_mono h)

private lemma deg_sum_iff_lem {τ : ArtinGaloisNs1088 g} {Y : AbelianHeightsNs14 g ℝ} : Y ∈ norm_sum_le_lem τ ↔ artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := by
  simp [norm_sum_le_lem]

private lemma matrix_linear_mem_lem_1176 {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔞) (IsConvexMeasureExistsPred82 : Z ∈ matrixLinearDef_666 𝔟) : Y * Z - Z * Y ∈ matrixLinearDef_666 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := submodule_mem_lem_200 (h a ha b hb)
      rw [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766] at this
      exact this
    | zero => simp
    | add z w _ _ hz hw =>
      convert add_mem hz hw using 1; noncomm_ring
    | smul c z _ hz =>
      convert Submodule.smul_mem _ c hz using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1; noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

section Identities
variable {R : Type*} [Ring R]

private lemma matrix_linear_eq_lem_3266 {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma matrix_linear_eq_zero_lem_1038 {J X : R} (matrix_eq_zero_lem_168 : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, matrix_eq_zero_lem_168]; simp

private lemma matrix_linear_eq_lem_4184 {J X : R} (matrix_eq_zero_lem_168 : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, matrix_eq_zero_lem_168]; simp

private lemma matrix_linear_eq_zero_lem_1382 {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma matrix_linear_eq_lem_5638 {J Y : R} (matrix_eq_zero_lem_168 : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, matrix_eq_zero_lem_168, hY]; simp

end Identities

private lemma matrix_linear_mem_lem_896 {𝔩 h_step_hyp_23472 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ)
    (hP : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 h_step_hyp_23472) {X Y : AbelianHeightsNs14 g ℝ} (hX : X ∈ matrixLinearDef_666 𝔩) (hY : Y ∈ matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) :
    X * Y - Y * X ∈ matrixLinearDef_666 h_step_hyp_23472 := by
  have matrix_eq_zero_lem_168 : artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 := ((matrix_linear_eq_lem_7998 g).1 τ hN.1).1
  have h_mem_hyp_1404 : artinGaloisDef_132 τ * X * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := (matrix_linear_eq_lem_1458 g 𝔩 τ hN).1 X hX
  have hp : X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX h_mem_hyp_1404, deg_sum_iff_lem.mpr (matrix_linear_eq_zero_lem_1038 matrix_eq_zero_lem_168)⟩
  have hk : X - artinGaloisDef_132 τ * X * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := sub_mem hX h_mem_hyp_1404
  have hY' := Submodule.mem_inf.mp hY
  have h_step_hyp_58398 : (X - artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) * Y - Y * (X - artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) ∈ matrixLinearDef_666 h_step_hyp_23472 :=
    hP (Submodule.mem_inf.mpr ⟨((artin_galois_eq_lem_5302 g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      deg_sum_iff_lem.mpr (matrix_linear_eq_zero_lem_1382 (matrix_linear_eq_lem_4184 matrix_eq_zero_lem_168) (deg_sum_iff_lem.mp hY'.2))⟩)
  have card_le_fld_18 : (X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) * Y - Y * (X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) ∈ matrixLinearDef_666 h_step_hyp_23472 :=
    ((artin_galois_eq_lem_5302 g).2.2 h_step_hyp_23472).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) * Y - Y * (X - artinGaloisDef_132 τ * X * artinGaloisDef_132 τ)) +
      ((X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) * Y - Y * (X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ))) := by
    have e2 : ((X - artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) * Y - Y * (X - artinGaloisDef_132 τ * X * artinGaloisDef_132 τ)) +
        ((X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) * Y - Y * (X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem h_step_hyp_58398 card_le_fld_18)

private lemma matrix_linear_iff_lem_808 {𝔩 : Lie g} {T : Set (AbelianHeightsNs14 g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : AbelianHeightsNs14 g ℝ) :
    Y ∈ matrixLinearDef_666 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (AbelianHeightsNs14 g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show matrixLinearDef_666 𝔩 = submoduleDef_216 {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg submoduleDef_216 e]
  exact (artin_galois_eq_lem_5302 g).2.1 T Y

private lemma matrix_linear_eq_of_matrix_lem_434 {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma matrix_linear_le_lem_40 {𝔩 h_step_hyp_23472 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ)
    (hP : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 h_step_hyp_23472) (artin_galois_exists_of_submodule_matrix_lem : ∀ h_step_hyp_27536 : Lie g, matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 h_step_hyp_27536 → h_step_hyp_23472 ≤ h_step_hyp_27536) :
    𝔩 ≤ h_step_hyp_23472.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ h_step_hyp_23472 → V ∈ h_step_hyp_23472 → U * V - V * U ∈ h_step_hyp_23472 := fun U V hU hV => by
    simpa [Ring.lie_def] using h_step_hyp_23472.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ h_step_hyp_23472 ∧ A * X - X * A ∈ h_step_hyp_23472}
      add_mem' := fun {X Y} hX hY => ⟨h_step_hyp_23472.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact h_step_hyp_23472.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨h_step_hyp_23472.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨h_step_hyp_23472.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact h_step_hyp_23472.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨h_step_hyp_23472.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact h_step_hyp_23472.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((artin_galois_eq_lem_5302 g).1 h_step_hyp_23472.toSubmodule).2
  have hT₀ : ∀ X, X ∈ h_step_hyp_23472 ↔ ∀ B ∈ (T : Set (AbelianHeightsNs14 g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (AbelianHeightsNs14 g ℚ) := (T : Set (AbelianHeightsNs14 g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (AbelianHeightsNs14 g ℚ))
  have h_iff_hyp_96 : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ h_step_hyp_23472 ∧ A * X - X * A ∈ h_step_hyp_23472 ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, matrix_linear_eq_of_matrix_lem_434]
  have hle : h_step_hyp_23472 ≤ 𝔪 := artin_galois_exists_of_submodule_matrix_lem 𝔪 (fun Y hY => by
    rw [matrix_linear_iff_lem_808 h_iff_hyp_96]
    have h_mem_hyp_3916 := (matrix_linear_iff_lem_808 hT₀ Y).mp (hP hY)
    have h_le_hyp_12510 := (matrix_linear_iff_lem_808 hT₀ _).mp (matrix_linear_mem_lem_896 hN hP (submodule_mem_lem_200 hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨h_mem_hyp_3916, fun B hB => ?_⟩
    rw [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766, ← matrix_linear_eq_of_matrix_lem_434]
    exact h_le_hyp_12510 B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma matrix_linear_exists_lem_304 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ) :
    ∃ h_step_hyp_23472 ≤ 𝔩, CoreArithmeticNs236 h_step_hyp_23472 τ ∧ submoduleAbsDef h_step_hyp_23472 τ = submoduleAbsDef 𝔩 τ ∧ 𝔩 ≤ h_step_hyp_23472.normalizer := by
  set 𝒮 : Set (Lie g) := {h_step_hyp_27536 | matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 h_step_hyp_27536}
  have hP : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 (sInf 𝒮) := by
    rw [(abs_mem_lem_390 g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have artin_galois_exists_of_submodule_matrix_lem : ∀ h_step_hyp_27536 : Lie g, matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 h_step_hyp_27536 → sInf 𝒮 ≤ h_step_hyp_27536 := fun h_step_hyp_27536 h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := artin_galois_exists_of_submodule_matrix_lem 𝔩 inf_le_left
  have hnorm := matrix_linear_le_lem_40 hN hP artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨A₀, h_step_hyp_46510, hA₀⟩ := (matrix_linear_eq_lem_1458 g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : ArtinGaloisNs1668 (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [matrix_linear_eq_lem_3266 (hA₀ _ (submodule_iff_lem_134 hle (submodule_mem_lem_200 hB))).1]
    refine matrix_linear_mem_lem_1176 (fun a ha b hb => ?_) h_step_hyp_46510 (submodule_mem_lem_200 hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun h_step_hyp_27536 h => artin_galois_exists_of_submodule_matrix_lem h_step_hyp_27536 (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, submodule_iff_lem_134 hle h.2⟩) ?_
  exact ((matrix_linear_mem_lem_1424 g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma matrix_linear_le_lem_286 {𝔩 h_step_hyp_27536 : Lie g} {τ τ' : ArtinGaloisNs1088 g} (hT : CoreArithmeticNs236 𝔩 τ) (hN' : ArtinGaloisNs1668 h_step_hyp_27536 τ')
    (hs : submoduleAbsDef 𝔩 τ ⊆ submoduleAbsDef h_step_hyp_27536 τ') : 𝔩 ≤ h_step_hyp_27536 := by
  have hτ : τ ∈ submoduleAbsDef h_step_hyp_27536 τ' := hs (matrix_linear_mem_lem_1424 g 𝔩 τ hT.1).1
  obtain ⟨h_ne_zero_hyp_1820, hws, -⟩ := (matrix_linear_mem_lem_1424 g h_step_hyp_27536 τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((matrix_linear_mem_lem_1424 g 𝔩 τ hT.1).2.2.2.1 h_step_hyp_27536 h_ne_zero_hyp_1820).1, hws]
  exact hs

private lemma submodule_abs_exists_lem {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hT : CoreArithmeticNs236 𝔩 τ) (A : AbelianHeightsNs14 g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : AbelianHeightsNs14 g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have matrix_eq_zero_lem_168 : artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 := ((matrix_linear_eq_lem_7998 g).1 τ hN.1).1
  obtain ⟨A₀, h_step_hyp_46510, hA₀⟩ := (matrix_linear_eq_lem_1458 g 𝔩 τ hN).2.2.2.2.1
  have hP : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 𝔡 := fun Y hY => by
    obtain ⟨h_step_hyp_16286, h_step_hyp_52078⟩ := Submodule.mem_inf.mp hY
    have h_le_hyp_12876 := deg_sum_iff_lem.mp h_step_hyp_52078
    have IsConvexMeasureExistsPred82 : A₀ * Y - Y * A₀ ∈ matrixLinearDef_666 𝔩 := ((artin_galois_eq_lem_5302 g).2.2 𝔩).2.2.1 _ h_step_hyp_46510 _ h_step_hyp_16286
    have hJY : artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ = A₀ * Y - Y * A₀ := matrix_linear_eq_lem_3266 (hA₀ Y h_step_hyp_16286).1
    have h_step_hyp_62782 := matrix_linear_eq_lem_3266 (hA₀ _ IsConvexMeasureExistsPred82).1
    rw [← hJY, matrix_linear_eq_lem_5638 matrix_eq_zero_lem_168 h_le_hyp_12876] at h_step_hyp_62782
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← h_step_hyp_62782]; module
    rw [e]
    exact Submodule.smul_mem _ _ (matrix_linear_mem_lem_1176 hgen h_step_hyp_46510 IsConvexMeasureExistsPred82)
  exact hT.2 𝔡 hP hA

theorem matrix_linear_eq_lem_13232 : PolynomialRingsNs1912 := by
  intro g 𝔩 τ
  refine ⟨matrix_linear_exists_lem_304, fun hT => ⟨fun τ₁ hτ₁ => ?_, submodule_abs_exists_lem hT, fun h_step_hyp_27536 τ' hN' hs =>
    matrix_linear_le_lem_286 hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (matrix_linear_mem_lem_1424 g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨h_step_hyp_4844, hle, hT₁, h_mem_hyp_3076, -⟩ := matrix_linear_exists_lem_304 ((matrix_linear_mem_lem_1424 g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have IsSumExistsPred28 : 𝔩 ≤ h_step_hyp_4844 := matrix_linear_le_lem_286 hT hT₁.1 (by rw [h_mem_hyp_3076, hws])
  rwa [le_antisymm hle IsSumExistsPred28] at hT₁

end MatrixLinearNs2372
