import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Matrix.MatrixTraceFinrank3
set_option autoImplicit false

namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma aux_eq_lem_7875 (A B : AuxNs196 g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma aux_mem_lem_1169 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (h : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma aux_sym_7129 {𝔩 h_step_24355 : Lie g} (h : 𝔩 ≤ h_step_24355) : aux_sym_4713 𝔩 ≤ aux_sym_4713 h_step_24355 :=
  Submodule.span_mono (Set.image_mono h)

private lemma aux_iff_lem_1915 {τ : aux_sym_3628 g} {Y : AuxNs196 g ℝ} : Y ∈ aux_sym_19 τ ↔ aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 := by
  simp [aux_sym_19]

private lemma aux_mem_lem_1183 {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔞) (aux_sym_5944 : Z ∈ aux_sym_4713 𝔟) : Y * Z - Z * Y ∈ aux_sym_4713 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction aux_sym_5944 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := aux_mem_lem_1169 (h a ha b hb)
      rw [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133] at this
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

private lemma aux_eq_lem_3970 {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma aux_eq_zero_lem_1332 {J X : R} (aux_sym_5952 : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, aux_sym_5952]; simp

private lemma aux_eq_lem_4975 {J X : R} (aux_sym_5952 : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, aux_sym_5952]; simp

private lemma aux_eq_zero_lem_1770 {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma aux_eq_lem_6662 {J Y : R} (aux_sym_5952 : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, aux_sym_5952, hY]; simp

end Identities

private lemma aux_mem_lem_889 {𝔩 h_step_20775 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ)
    (hP : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 h_step_20775) {X Y : AuxNs196 g ℝ} (hX : X ∈ aux_sym_4713 𝔩) (hY : Y ∈ aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) :
    X * Y - Y * X ∈ aux_sym_4713 h_step_20775 := by
  have aux_sym_5952 : aux_sym_822 τ * aux_sym_822 τ = -1 := ((aux_lem_18853 g).1 τ hN.1).1
  have h_step_17166 : aux_sym_822 τ * X * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := (aux_lem_3471 g 𝔩 τ hN).1 X hX
  have hp : X + aux_sym_822 τ * X * aux_sym_822 τ ∈ aux_sym_4713 𝔩 ⊓ aux_sym_19 τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX h_step_17166, aux_iff_lem_1915.mpr (aux_eq_zero_lem_1332 aux_sym_5952)⟩
  have hk : X - aux_sym_822 τ * X * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := sub_mem hX h_step_17166
  have hY' := Submodule.mem_inf.mp hY
  have h_step_51685 : (X - aux_sym_822 τ * X * aux_sym_822 τ) * Y - Y * (X - aux_sym_822 τ * X * aux_sym_822 τ) ∈ aux_sym_4713 h_step_20775 :=
    hP (Submodule.mem_inf.mpr ⟨((aux_lem_17026 g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      aux_iff_lem_1915.mpr (aux_eq_zero_lem_1770 (aux_eq_lem_4975 aux_sym_5952) (aux_iff_lem_1915.mp hY'.2))⟩)
  have aux_sym_4677 : (X + aux_sym_822 τ * X * aux_sym_822 τ) * Y - Y * (X + aux_sym_822 τ * X * aux_sym_822 τ) ∈ aux_sym_4713 h_step_20775 :=
    ((aux_lem_17026 g).2.2 h_step_20775).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - aux_sym_822 τ * X * aux_sym_822 τ) * Y - Y * (X - aux_sym_822 τ * X * aux_sym_822 τ)) +
      ((X + aux_sym_822 τ * X * aux_sym_822 τ) * Y - Y * (X + aux_sym_822 τ * X * aux_sym_822 τ))) := by
    have e2 : ((X - aux_sym_822 τ * X * aux_sym_822 τ) * Y - Y * (X - aux_sym_822 τ * X * aux_sym_822 τ)) +
        ((X + aux_sym_822 τ * X * aux_sym_822 τ) * Y - Y * (X + aux_sym_822 τ * X * aux_sym_822 τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem h_step_51685 aux_sym_4677)

private lemma trace_iff_lem_3 {𝔩 : Lie g} {T : Set (AuxNs196 g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : AuxNs196 g ℝ) :
    Y ∈ aux_sym_4713 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (AuxNs196 g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show aux_sym_4713 𝔩 = submoduleDef_92 {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg submoduleDef_92 e]
  exact (aux_lem_17026 g).2.1 T Y

private lemma trace_eq_of_matrix_lem_11 {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma aux_le_lem_88 {𝔩 h_step_20775 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ)
    (hP : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 h_step_20775) (aux_sym_2099 : ∀ h_step_24355 : Lie g, aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 h_step_24355 → h_step_20775 ≤ h_step_24355) :
    𝔩 ≤ h_step_20775.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ h_step_20775 → V ∈ h_step_20775 → U * V - V * U ∈ h_step_20775 := fun U V hU hV => by
    simpa [Ring.lie_def] using h_step_20775.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ h_step_20775 ∧ A * X - X * A ∈ h_step_20775}
      add_mem' := fun {X Y} hX hY => ⟨h_step_20775.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact h_step_20775.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨h_step_20775.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨h_step_20775.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact h_step_20775.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨h_step_20775.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact h_step_20775.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((aux_lem_17026 g).1 h_step_20775.toSubmodule).2
  have hT₀ : ∀ X, X ∈ h_step_20775 ↔ ∀ B ∈ (T : Set (AuxNs196 g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (AuxNs196 g ℚ) := (T : Set (AuxNs196 g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (AuxNs196 g ℚ))
  have h_step_47776 : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ h_step_20775 ∧ A * X - X * A ∈ h_step_20775 ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, trace_eq_of_matrix_lem_11]
  have hle : h_step_20775 ≤ 𝔪 := aux_sym_2099 𝔪 (fun Y hY => by
    rw [trace_iff_lem_3 h_step_47776]
    have h_step_50514 := (trace_iff_lem_3 hT₀ Y).mp (hP hY)
    have h_step_44914 := (trace_iff_lem_3 hT₀ _).mp (aux_mem_lem_889 hN hP (aux_mem_lem_1169 hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨h_step_50514, fun B hB => ?_⟩
    rw [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133, ← trace_eq_of_matrix_lem_11]
    exact h_step_44914 B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma aux_le_lem_1969 {𝔩 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ) :
    ∃ h_step_20775 ≤ 𝔩, AuxNs458 h_step_20775 τ ∧ aux_sym_179 h_step_20775 τ = aux_sym_179 𝔩 τ ∧ 𝔩 ≤ h_step_20775.normalizer := by
  set 𝒮 : Set (Lie g) := {h_step_24355 | aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 h_step_24355}
  have hP : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 (sInf 𝒮) := by
    rw [(aux_lem_29848 g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have aux_sym_2099 : ∀ h_step_24355 : Lie g, aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 h_step_24355 → sInf 𝒮 ≤ h_step_24355 := fun h_step_24355 h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := aux_sym_2099 𝔩 inf_le_left
  have hnorm := aux_le_lem_88 hN hP aux_sym_2099
  obtain ⟨A₀, h_step_41079, hA₀⟩ := (aux_lem_3471 g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : aux_sym_5787 (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [aux_eq_lem_3970 (hA₀ _ (aux_sym_7129 hle (aux_mem_lem_1169 hB))).1]
    refine aux_mem_lem_1183 (fun a ha b hb => ?_) h_step_41079 (aux_mem_lem_1169 hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun h_step_24355 h => aux_sym_2099 h_step_24355 (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, aux_sym_7129 hle h.2⟩) ?_
  exact ((aux_lem_17283 g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma aux_le_lem_1201 {𝔩 h_step_24355 : Lie g} {τ τ' : aux_sym_3628 g} (hT : AuxNs458 𝔩 τ) (hN' : aux_sym_5787 h_step_24355 τ')
    (hs : aux_sym_179 𝔩 τ ⊆ aux_sym_179 h_step_24355 τ') : 𝔩 ≤ h_step_24355 := by
  have hτ : τ ∈ aux_sym_179 h_step_24355 τ' := hs (aux_lem_17283 g 𝔩 τ hT.1).1
  obtain ⟨h_step_48616, hws, -⟩ := (aux_lem_17283 g h_step_24355 τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((aux_lem_17283 g 𝔩 τ hT.1).2.2.2.1 h_step_24355 h_step_48616).1, hws]
  exact hs

private lemma aux_lem_1435 {𝔩 : Lie g} {τ : aux_sym_3628 g} (hT : AuxNs458 𝔩 τ) (A : AuxNs196 g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : AuxNs196 g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have aux_sym_5952 : aux_sym_822 τ * aux_sym_822 τ = -1 := ((aux_lem_18853 g).1 τ hN.1).1
  obtain ⟨A₀, h_step_41079, hA₀⟩ := (aux_lem_3471 g 𝔩 τ hN).2.2.2.2.1
  have hP : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 𝔡 := fun Y hY => by
    obtain ⟨h_step_14346, h_step_46113⟩ := Submodule.mem_inf.mp hY
    have h_step_46279 := aux_iff_lem_1915.mp h_step_46113
    have aux_sym_5944 : A₀ * Y - Y * A₀ ∈ aux_sym_4713 𝔩 := ((aux_lem_17026 g).2.2 𝔩).2.2.1 _ h_step_41079 _ h_step_14346
    have hJY : aux_sym_822 τ * Y - Y * aux_sym_822 τ = A₀ * Y - Y * A₀ := aux_eq_lem_3970 (hA₀ Y h_step_14346).1
    have h_step_55576 := aux_eq_lem_3970 (hA₀ _ aux_sym_5944).1
    rw [← hJY, aux_eq_lem_6662 aux_sym_5952 h_step_46279] at h_step_55576
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← h_step_55576]; module
    rw [e]
    exact Submodule.smul_mem _ _ (aux_mem_lem_1183 hgen h_step_41079 aux_sym_5944)
  exact hT.2 𝔡 hP hA

theorem aux_lem_31446 : AuxNs5713 := by
  intro g 𝔩 τ
  refine ⟨aux_le_lem_1969, fun hT => ⟨fun τ₁ hτ₁ => ?_, aux_lem_1435 hT, fun h_step_24355 τ' hN' hs =>
    aux_le_lem_1201 hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (aux_lem_17283 g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨h_step_4254, hle, hT₁, h_step_39756, -⟩ := aux_le_lem_1969 ((aux_lem_17283 g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have aux_sym_1561 : 𝔩 ≤ h_step_4254 := aux_le_lem_1201 hT hT₁.1 (by rw [h_step_39756, hws])
  rwa [le_antisymm hle aux_sym_1561] at hT₁

end aux_sym_9078
