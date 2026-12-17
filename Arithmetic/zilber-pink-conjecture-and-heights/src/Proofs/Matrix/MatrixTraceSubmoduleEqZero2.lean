import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.General.AuxLemmas228
import Proofs.Polynomial.PolyMatrixDetEq9
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixFinrankSubmoduleMem2
import Proofs.Matrix.MatrixDetTraceEqZero2
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma eq_zero_of_tendsto_eventually_lem {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨aux_sym_3785, hε2⟩, h_step_11661⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg h_step_11661 hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨aux_sym_3785, hε2⟩, h_step_11661⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos h_step_11661 hε2
    linarith

private lemma complex_eq_lem_350 {g : ℕ} (τ₀ s : aux_sym_3628 g) (ε : ℝ) :
    auxDef_3694 τ₀ ((ε : ℂ) • s) = ε • auxDef_3694 τ₀ s := by
  ext i j
  simp [auxDef_3694, aux_sym_6817, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma trace_eq_zero_of_eventually_lem {g : ℕ} (𝔥 : Lie g) (τ₁ : aux_sym_3628 g) (t : AuxNs196 g ℚ)
    (hN : aux_sym_5787 𝔥 τ₁)
    (aux_sym_2099 : ∀ᶠ τ in nhdsWithin τ₁ (aux_sym_179 𝔥 τ₁), -(toR t * aux_sym_822 τ₁).trace ≤ -(toR t * aux_sym_822 τ).trace) :
    ∀ Y ∈ aux_sym_4713 𝔥, Y ∈ aux_sym_19 τ₁ → aux_sym_2941 Y → (toR t * aux_sym_822 τ₁ * Y).trace = 0 := by
  intro Y h_step_52911 h_step_46113 h_step_3261
  have hs₁ : τ₁ ∈ aux_sym_5808 g := hN.1
  have aux_sym_10106 := aux_lem_3374 g τ₁ hs₁
  have h7 := aux_lem_2932 g τ₁ hs₁
  have h_step_21241 := aux_lem_11274 g 𝔥 τ₁ hN
  have hcx : ContinuousOn (aux_sym_822 (g := g)) (aux_sym_5808 g) := (aux_lem_18853 g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_step_46113 h_step_3261
  have h_step_5480 : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ h_step_52911⟩
  obtain ⟨O, hO, hdisc⟩ := aux_sym_10106.2.2.2.2.1
  have h_step_54250 : co τ₁ τ₁ = 0 := aux_sym_10106.2.2.1
  have h_step_32788 : (0 : aux_sym_3628 g) ∈ aux_sym_8326 τ₁ := by
    have := (aux_sym_10106.1 τ₁ hs₁).1
    rwa [h_step_54250] at this
  have h_step_17648 : auxDef_12087 τ₁ 0 = τ₁ := by
    have := (aux_sym_10106.1 τ₁ hs₁).2
    rwa [h_step_54250] at this
  set p : ℝ → aux_sym_3628 g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have h_step_10893 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ aux_sym_8326 τ₁ := by
    have h_step_6769 : (0 : aux_sym_3628 g) ∈ O := by
      rw [hdisc] at h_step_32788
      exact h_step_32788.1
    have aux_sym_398 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds h_step_6769)
    filter_upwards [aux_sym_398] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have aux_sym_2202 : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (aux_sym_8326 τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, h_step_10893⟩
  have hγ : Filter.Tendsto (fun ε => auxDef_12087 τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((aux_sym_10106.2.2.2.2.2.2 0 h_step_32788).tendsto).comp aux_sym_2202
    rwa [h_step_17648] at this
  have h_step_2272 : ∀ᶠ ε in nhds (0 : ℝ), auxDef_12087 τ₁ (p ε) ∈ aux_sym_179 𝔥 τ₁ := by
    filter_upwards [h_step_10893] with ε hε
    have hsg := (aux_sym_10106.2.1 _ hε).1
    refine (h_step_21241 _ hsg).2 ?_
    rw [(aux_sym_10106.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ h_step_5480
  have h_step_51805 : ∀ᶠ ε in nhds (0 : ℝ), auxDef_12087 τ₁ (p ε) ∈ aux_sym_5808 g := by
    filter_upwards [h_step_10893] with ε hε
    exact (aux_sym_10106.2.1 _ hε).1
  have aux_sym_398 := (tendsto_nhdsWithin_iff.2 ⟨hγ, h_step_2272⟩).eventually aux_sym_2099
  have aux_sym_5952 : Filter.Tendsto (fun ε => aux_sym_822 (auxDef_12087 τ₁ (p ε))) (nhds 0) (nhds (aux_sym_822 τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, h_step_51805⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * aux_sym_822 τ₁ - aux_sym_822 (auxDef_12087 τ₁ (p ε)) * Y)).trace with h_step_15761
  have h_step_32086 : Continuous fun M : AuxNs196 g ℝ => (toR t * (Y * aux_sym_822 τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * aux_sym_822 τ₁ - aux_sym_822 τ₁ * Y)).trace)) :=
    (h_step_32086.tendsto _).comp aux_sym_5952
  have h_step_2030 : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [h_step_10893, aux_sym_398] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, complex_eq_lem_350, hsY] at hc
    set h_step_18816 := aux_sym_822 (auxDef_12087 τ₁ ((ε : ℂ) • s)) with h_step_2301
    have h' : h_step_18816 + ε • (h_step_18816 * Y) = aux_sym_822 τ₁ + ε • (Y * aux_sym_822 τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * h_step_18816 = toR t * aux_sym_822 τ₁ + ε • (toR t * (Y * aux_sym_822 τ₁ - h_step_18816 * Y)) := by
      have : h_step_18816 = aux_sym_822 τ₁ + ε • (Y * aux_sym_822 τ₁ - h_step_18816 * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have aux_sym_6778 : (toR t * h_step_18816).trace = (toR t * aux_sym_822 τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * aux_sym_822 τ₁).trace ≤ -(toR t * h_step_18816).trace := hm
    linarith
  have hL := eq_zero_of_tendsto_eventually_lem hG h_step_2030
  have hanti : aux_sym_822 τ₁ * Y + Y * aux_sym_822 τ₁ = 0 := by
    simpa [aux_sym_19] using h_step_46113
  have h_step_1869 : Y * aux_sym_822 τ₁ = -(aux_sym_822 τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [h_step_1869, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma trace_eq_zero_lem_4 {g : ℕ} {J M : AuxNs196 g ℝ} (aux_sym_5952 : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, aux_sym_5952, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma aux_lem_29147 {g : ℕ} {A : AuxNs196 g ℚ} (h : aux_sym_2941 A) :
    aux_sym_2941 (A.map (Rat.cast : ℚ → ℝ)) := by
  have aux_sym_5952 : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold aux_sym_2941
  rw [aux_sym_5952, ← Matrix.transpose_map]
  exact this

private lemma aux_lem_32728 {g : ℕ} {𝔥 : Lie g} (h : auxDef_7669 𝔥) {Y : AuxNs196 g ℝ}
    (hY : Y ∈ aux_sym_4713 𝔥) : aux_sym_2941 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact aux_lem_29147 (h A hA)
  | zero => simp [aux_sym_2941]
  | add x y _ _ hx hy =>
    unfold aux_sym_2941 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold aux_sym_2941 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma aux_mem_lem_714 {g : ℕ} {𝔥 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔥 τ) {Y : AuxNs196 g ℝ}
    (hY : Y ∈ aux_sym_4713 𝔥) : aux_sym_822 τ * Y - Y * aux_sym_822 τ ∈ aux_sym_4713 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma aux_iff_lem_966 {g : ℕ} {τ : aux_sym_3628 g} {Y : AuxNs196 g ℝ} :
    Y ∈ aux_sym_19 τ ↔ aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 := by
  simp [aux_sym_19, LinearMap.mem_ker]

private lemma eq_of_trace_lem_4 {g : ℕ} (𝔥 : Lie g) (τ₁ : aux_sym_3628 g) (t : AuxNs196 g ℚ)
    (hN : aux_sym_5787 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ aux_sym_4713 𝔥, Y ∈ aux_sym_19 τ₁ → aux_sym_2941 Y → (toR t * aux_sym_822 τ₁ * Y).trace = 0) :
    aux_sym_822 τ₁ * toR t = toR t * aux_sym_822 τ₁ := by
  have h_step_16957 : aux_sym_822 τ₁ * aux_sym_822 τ₁ = -1 := ((aux_lem_18853 g).1 τ₁ hN.1).1
  have h1 : aux_sym_822 τ₁ * aux_sym_822 τ₁ + 1 = 0 := by rw [h_step_16957]; simp
  have h5 := aux_lem_3471 g 𝔥 τ₁ hN
  have hT : toR t ∈ aux_sym_4713 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ aux_sym_19 τ₁ ↔ aux_sym_822 τ₁ * Z + Z * aux_sym_822 τ₁ = 0 := fun Z => aux_iff_lem_966
  set J := aux_sym_822 τ₁ with h_step_5234
  set T := toR t with h_step_53689
  set P := T + J * T * J with h_step_45036
  set K := T - J * T * J with h_step_23840
  have hP : P ∈ aux_sym_4713 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [h_step_45036]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have h_step_24797 : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [h_step_23840]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with h_step_49587
  have hQ : Q ∈ aux_sym_4713 𝔥 := aux_mem_lem_714 hN hP
  have h_step_38694 : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [h_step_49587]; noncomm_ring
    rw [h1] at e
    simpa using e
  have h_step_17208 : Q = 0 := by
    refine h5.2.1 Q hQ fun Z aux_sym_5944 => ?_
    set aux_sym_4942 := Z + J * Z * J with h_step_14199
    set h_step_27784 := Z - J * Z * J with h_step_45489
    have h_step_30901 : aux_sym_4942 ∈ aux_sym_4713 𝔥 := add_mem aux_sym_5944 (h5.1 Z aux_sym_5944)
    have h_step_27996 : J * aux_sym_4942 + aux_sym_4942 * J = 0 := by
      have e : J * aux_sym_4942 + aux_sym_4942 * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [h_step_14199]; noncomm_ring
      rw [h1] at e
      simpa using e
    have h_step_47220 : J * h_step_27784 - h_step_27784 * J = 0 := by
      have e : J * h_step_27784 - h_step_27784 * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [h_step_45489]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc aux_sym_4942 h_step_30901 ((hanti aux_sym_4942).2 h_step_27996) (aux_lem_32728 hN.2.1 h_step_30901)
    have h_step_19754 : (K * J * aux_sym_4942).trace = 0 := by
      refine trace_eq_zero_lem_4 h_step_16957 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * aux_sym_4942) + K * J * aux_sym_4942 * J = (J * K - K * J) * J * aux_sym_4942 + K * J * (J * aux_sym_4942 + aux_sym_4942 * J) := by
        noncomm_ring
      rw [e, h_step_24797, h_step_27996]
      simp
    have h_step_17065 : (Q * h_step_27784).trace = 0 := by
      refine trace_eq_zero_lem_4 h_step_16957 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * h_step_27784) + Q * h_step_27784 * J = (J * Q + Q * J) * h_step_27784 - Q * (J * h_step_27784 - h_step_27784 * J) := by
        noncomm_ring
      rw [e, h_step_38694, h_step_47220]
      simp
    have h_step_28736 : (P * J * aux_sym_4942).trace = 0 := by
      have e : P * J * aux_sym_4942 = (2 : ℝ) • (T * J * aux_sym_4942) - K * J * aux_sym_4942 := by
        rw [h_step_45036, h_step_23840]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', h_step_19754]
      simp
    have hQp : (Q * aux_sym_4942).trace = 0 := by
      have e : Q * aux_sym_4942 = -((2 : ℝ) • (P * J * aux_sym_4942)) := by
        rw [h_step_49587, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, h_step_28736]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * aux_sym_4942 + Q * h_step_27784 := by
      rw [h_step_14199, h_step_45489, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, h_step_17065] at this
    simpa using this
  have hP0 : P = 0 := by
    have h_step_43453 : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [h_step_49587, two_smul]; noncomm_ring
    rw [h_step_17208, h1, h_step_43453] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [h_step_45036]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma nhds_eq_lem_3 {g : ℕ} (J₀ : AuxNs196 g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ aux_sym_5808 g, ∀ t : AuxNs196 g ℚ, aux_sym_2941 t → (aux_sym_822 τ₁, toR t) ∈ V →
      aux_sym_822 τ₁ * toR t = toR t * aux_sym_822 τ₁ → aux_sym_3590 τ₁ := by
  let _ : NormedRing (AuxNs196 g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (AuxNs196 g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ h_step_31185 => ?_⟩
  set J := aux_sym_822 τ₁ with h_step_5234
  set T := toR t with h_step_53689
  set B := toR A with h_step_18648
  have h_step_16957 : J * J = -1 := ((aux_lem_18853 g).1 τ₁ hτ₁).1
  have h_step_34827 : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, h_step_31185]
  set P := B + J * B * J with h_step_45036
  set E := J * (J - T) with h_step_41183
  have h_step_22396 : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [h_step_34827]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have h_step_44540 : P * T = T * P := by
    rw [h_step_45036, add_mul, mul_add, h_step_34827, h_step_22396]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_step_45036]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [h_step_16957]; noncomm_ring
      _ = -(P * J) := by rw [h_step_45036]; noncomm_ring
  have h_step_2030 : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [h_step_41183]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← h_step_44540]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [h_step_16957, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [h_step_2030, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have h_step_43576 : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 h_step_43576
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_step_45036]; noncomm_ring
      _ = J * B - B * J := by rw [h_step_16957]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma compact_mem_of_nhds_lem {g : ℕ} {𝔥 : Lie g} {τ₀ : aux_sym_3628 g} (hN : aux_sym_5787 𝔥 τ₀)
    (U : Set (aux_sym_3628 g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (aux_sym_3628 g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ aux_sym_179 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (aux_sym_179 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (aux_sym_3628 g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (aux_sym_3628 g) := Matrix.normedSpace
  have _ : ProperSpace (aux_sym_3628 g) := FiniteDimensional.proper ℂ (aux_sym_3628 g)
  have hs₀ : τ₀ ∈ aux_sym_5808 g := hN.1
  obtain ⟨aux_sym_8282, h_step_2046, h_step_54250, -, ⟨O, hO, hdisc⟩, h_step_45800, h_step_2654⟩ := aux_lem_3374 g τ₀ hs₀
  have h_step_5480 : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ auxDef_3694 τ₀ s ∈ aux_sym_4713 𝔥 :=
    ((aux_lem_2932 g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ aux_sym_5808 g, τ ∈ aux_sym_179 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := aux_lem_11274 g 𝔥 τ₀ hN
  have h_step_32788 : (0 : aux_sym_3628 g) ∈ aux_sym_8326 τ₀ := h_step_54250 ▸ (aux_sym_8282 τ₀ hs₀).1
  have h_step_17648 : auxDef_12087 τ₀ 0 = τ₀ := by
    have := (aux_sym_8282 τ₀ hs₀).2
    rwa [h_step_54250] at this
  have h_step_34601 : (0 : aux_sym_3628 g) ∈ O := by
    rw [hdisc] at h_step_32788
    exact h_step_32788.1
  obtain ⟨ε₁, hε₁, h_step_31118⟩ := Metric.isOpen_iff.1 hO 0 h_step_34601
  have hpre : auxDef_12087 τ₀ ⁻¹' U ∈ nhdsWithin (0 : aux_sym_3628 g) (aux_sym_8326 τ₀) :=
    (h_step_2654 0 h_step_32788).preimage_mem_nhdsWithin (h_step_17648.symm ▸ hU)
  obtain ⟨ε₂, hε₂, h_step_6119⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (aux_sym_3628 g) := (slice 𝔥 τ₀ : Set (aux_sym_3628 g)) ∩ Metric.closedBall 0 r with hS
  have h_step_12717 : S ⊆ aux_sym_8326 τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨h_step_31118 ?_, ((h_step_5480 s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (aux_sym_3628 g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have h_step_46513 : (slice 𝔥 τ₀ : Set (aux_sym_3628 g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have h_step_15739 : IsCompact ((slice 𝔥 τ₀ : Set (aux_sym_3628 g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨auxDef_12087 τ₀ '' S, auxDef_12087 τ₀ '' ((slice 𝔥 τ₀ : Set (aux_sym_3628 g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (h_step_2654.mono h_step_12717),
    h_step_15739.image_of_continuousOn (h_step_2654.mono (h_step_46513.trans h_step_12717)), ?_, ?_,
    Set.image_mono h_step_46513, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, h_step_17648⟩
  · rintro ⟨s, hs, hseq⟩
    have aux_sym_4289 := h_step_12717 (h_step_46513 hs)
    have h1 : co τ₀ (auxDef_12087 τ₀ s) = s := (h_step_2046 s aux_sym_4289).2.1
    rw [hseq, h_step_54250] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have aux_sym_4289 := h_step_12717 hs
    obtain ⟨h_step_16678, hcs, -⟩ := h_step_2046 s aux_sym_4289
    refine ⟨h_step_6119 ⟨?_, aux_sym_4289⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ h_step_16678, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have aux_sym_4289 := h_step_12717 hs
    obtain ⟨h_step_16678, hcs, -⟩ := h_step_2046 s aux_sym_4289
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have h_step_19795 : ContinuousWithinAt (co τ₀) (aux_sym_5808 g) (auxDef_12087 τ₀ s) := h_step_45800 _ h_step_16678
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (auxDef_12087 τ₀ s) (aux_sym_5808 g) :=
      h_step_19795.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have h_step_25680 : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (auxDef_12087 τ₀ s) (aux_sym_179 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem h_step_25680 self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (aux_sym_8282 τ' hw.1).2⟩

private lemma trace_eventually_lt_of_compact_lem {g : ℕ} (K : Set (aux_sym_3628 g)) (hK : IsCompact K)
    (hKs : K ⊆ aux_sym_5808 g) (J₀ : AuxNs196 g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * aux_sym_822 τ).trace - (J₀ * aux_sym_822 τ).trace| < ε := by
  have hC : IsCompact (aux_sym_822 '' K) :=
    hK.image_of_continuousOn ((aux_lem_18853 g).2.2.1.mono hKs)
  have hP : ∀ M ∈ aux_sym_822 '' K, ∀ᶠ z : AuxNs196 g ℝ × AuxNs196 g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : AuxNs196 g ℝ × AuxNs196 g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (aux_sym_822 τ) ⟨τ, hτ, rfl⟩

theorem aux_lem_4894 : auxDef_6035 := by
  intro g 𝔥 τ₀ hA
  have h_step_11541 := (aux_lem_25793 g τ₀).2.1 𝔥 hA
  have hN₀ : aux_sym_5787 𝔥 τ₀ := h_step_11541.1
  rw [h_step_11541.2.1]
  have h_step_256 := aux_lem_17283 g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ aux_sym_5808 g := hA.1
  have hcont : ContinuousOn (aux_sym_822 (g := g)) (aux_sym_5808 g) := (aux_lem_18853 g).2.2.1
  have hsq : ∀ τ ∈ aux_sym_5808 g, aux_sym_822 τ * aux_sym_822 τ = -1 := fun τ hτ => ((aux_lem_18853 g).1 τ hτ).1
  have h_step_10901 : -(aux_sym_822 τ₀ * aux_sym_822 τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, h_step_35176⟩ := nhds_eq_lem_3 (aux_sym_822 τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : aux_sym_822 ⁻¹' W₁ ∈ nhdsWithin τ₀ (aux_sym_5808 g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, h_step_14321, h_step_2327⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, h_step_32083, h_step_53392, hBK, hKU, h_step_1424⟩ :=
    compact_mem_of_nhds_lem hN₀ (U ∩ U₁) (Filter.inter_mem hU h_step_14321)
  have hKs : K ⊆ aux_sym_5808 g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : AuxNs196 g ℝ, Continuous fun N : AuxNs196 g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, h_step_49986⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(aux_sym_822 τ₀ * aux_sym_822 τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨aux_sym_7745, h_step_47604, aux_sym_2099⟩ :=
        hB.exists_isMinOn h ((hf (aux_sym_822 τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have aux_sym_8036 : aux_sym_7745 ≠ τ₀ := fun h => h_step_53392 (h ▸ h_step_47604)
      have hlt := AuxNs180.trace_lt_lem_8 τ₀ aux_sym_7745 hs₀ (hKs (hBK h_step_47604)) aux_sym_8036
      refine ⟨-(aux_sym_822 τ₀ * aux_sym_822 aux_sym_7745).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 aux_sym_2099 τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := trace_eventually_lt_of_compact_lem K hK hKs (aux_sym_822 τ₀) (δ / 2) (by linarith)
  have aux_sym_446 := ((aux_lem_17026 g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at aux_sym_446
  obtain ⟨t', ⟨h_step_42058, hW₂'⟩, t, ht, rfl⟩ := aux_sym_446 _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, h_step_15095, aux_sym_2099⟩ :=
    hK.exists_isMinOn ⟨τ₀, h_step_32083⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have h_step_48220 : ∀ τ ∈ K, -(toR t * aux_sym_822 τ₁).trace ≤ -(toR t * aux_sym_822 τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 aux_sym_2099 τ hτ
  have h_step_44535 : τ₁ ∉ B := by
    intro hb
    have h1 := h_step_48220 τ₀ h_step_32083
    have h2 := abs_lt.1 (h_step_42058 τ₁ h_step_15095)
    have h3 := abs_lt.1 (h_step_42058 τ₀ h_step_32083)
    have h4 := h_step_49986 τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have h_step_39756 : τ₁ ∈ aux_sym_179 𝔥 τ₀ := (hKU h_step_15095).2
  have hs₁ : τ₁ ∈ aux_sym_5808 g := h_step_39756.1
  obtain ⟨hN₁, h_step_5962, -⟩ := h_step_256.2.1 τ₁ h_step_39756
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (aux_sym_179 𝔥 τ₁),
      -(toR t * aux_sym_822 τ₁).trace ≤ -(toR t * aux_sym_822 τ).trace := by
    rw [h_step_5962]
    exact Filter.mem_of_superset (h_step_1424 τ₁ ⟨h_step_15095, h_step_44535⟩) fun τ hτ => h_step_48220 τ hτ
  have hcomm := eq_of_trace_lem_4 𝔥 τ₁ t hN₁ ht
    (trace_eq_zero_of_eventually_lem 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU h_step_15095).1.1, h_step_39756,
    h_step_35176 τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨h_step_2327 ⟨(hKU h_step_15095).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end aux_sym_9078
