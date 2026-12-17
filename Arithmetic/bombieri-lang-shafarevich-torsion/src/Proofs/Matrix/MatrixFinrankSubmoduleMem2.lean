import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.General.AuxLemmas228
import Proofs.Matrix.MatrixTraceFinrank3
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma aux_mem_lem_801 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (hA : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma aux_le_lem_2113 {𝔩 h_step_24355 : Lie g} (h : 𝔩 ≤ h_step_24355) : aux_sym_4713 𝔩 ≤ aux_sym_4713 h_step_24355 :=
  Submodule.span_mono (Set.image_mono h)

private lemma aux_eq_lem_8177 (𝔞 𝔟 : Lie g) : aux_sym_4713 (𝔞 ⊓ 𝔟) = aux_sym_4713 𝔞 ⊓ aux_sym_4713 𝔟 := by
  have h := (aux_lem_29848 g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma aux_eq_lem_9921 : aux_sym_4713 (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma aux_le_lem_8461 {𝔞 𝔟 : Lie g} (h : aux_sym_4713 𝔞 ≤ aux_sym_4713 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((aux_lem_17026 g).2.2 𝔟).2.1 A).1 (h (aux_mem_lem_801 hA))

private lemma aux_lem_32728 {𝔩 : Lie g} (h : auxDef_7669 𝔩) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔩) :
    aux_sym_2941 Y := by
  obtain ⟨𝔰, h_step_44877, h_step_14127⟩ := (aux_lem_29848 g).2.1
  exact (h_step_14127 Y).1 (aux_le_lem_2113 (fun A hA => (h_step_44877 A).2 (h A hA)) hY)

private lemma aux_lem_3607 {𝔩 : Lie g} (h : ∀ Y ∈ aux_sym_4713 𝔩, aux_sym_2941 Y) : auxDef_7669 𝔩 := by
  obtain ⟨𝔰, h_step_44877, h_step_14127⟩ := (aux_lem_29848 g).2.1
  intro A hA
  exact (h_step_44877 A).1 ((((aux_lem_17026 g).2.2 𝔰).2.1 A).1 ((h_step_14127 _).2 (h _ (aux_mem_lem_801 hA))))

private lemma aux_iff_lem_966 {τ : aux_sym_3628 g} {Y : AuxNs196 g ℝ} : Y ∈ aux_sym_19 τ ↔ aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 := by
  simp [aux_sym_19, LinearMap.mem_ker]

private lemma aux_iff_lem_1674 {𝔥 : Lie g} {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    τ ∈ aux_sym_108 𝔥 ↔ aux_sym_822 τ ∈ aux_sym_4713 𝔥 := by
  have h := ((aux_lem_18853 g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, aux_sym_5952, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, aux_sym_822 τ, hc, (h _).2 rfl⟩

private lemma aux_lem_10701 {𝔥 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_7570 𝔥 τ) : aux_sym_5787 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((aux_lem_17026 g).2.2 𝔥).2.2.1 _ h.2.2 _ (aux_mem_lem_801 hA)⟩

private lemma aux_mem_lem_1985 {𝔥 : Lie g} {J Y : AuxNs196 g ℝ} (aux_sym_5952 : J ∈ aux_sym_4713 𝔥) (h_step_16957 : J * J = -1)
    (hY : Y ∈ aux_sym_4713 𝔥.normalizer) (h_step_1869 : J * Y + Y * J = 0) : Y ∈ aux_sym_4713 𝔥 := by
  have hb : ∀ Z ∈ aux_sym_4713 𝔥, Y * Z - Z * Y ∈ aux_sym_4713 𝔥 := by
    intro Z aux_sym_5944
    induction aux_sym_5944 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((aux_lem_29848 g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left h_step_1869
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, h_step_16957]
    simp
  have hm := ((aux_lem_17026 g).2.2 𝔥).2.2.1 J aux_sym_5952 _ (hb J aux_sym_5952)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, h_step_16957]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma aux_mem_lem_1885 {𝔥 : Lie g} {τ τ' : aux_sym_3628 g} (h : aux_sym_7570 𝔥 τ) (h' : aux_sym_5787 𝔥 τ') :
    τ' ∈ aux_sym_108 𝔥 := by
  obtain ⟨𝔰, h_step_44877, h_step_14127⟩ := (aux_lem_29848 g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (h_step_44877 A).2 (h.2.1 A hA)⟩
  have hrs := aux_eq_lem_8177 𝔥.normalizer 𝔰
  have hadm : aux_sym_7570 (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (h_step_44877 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, aux_le_lem_2113 hle h.2.2⟩
  have hcx : aux_sym_822 τ' ∈ aux_sym_4713 (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((aux_lem_29848 g).2.2.1 𝔥 _).2 h'.2.2, (h_step_14127 _).2 ((aux_lem_18853 g).1 τ' hτ').2.1⟩
  have hsub : aux_sym_179 (𝔥.normalizer ⊓ 𝔰) τ ⊆ aux_sym_179 𝔥 τ := by
    refine (((aux_lem_17283 g _ τ (aux_lem_10701 hadm)).2.2.2.1 𝔥 (aux_lem_10701 h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact aux_mem_lem_1985 h.2.2 ((aux_lem_18853 g).1 τ hτ).1 hY.1.1 (aux_iff_lem_966.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (aux_iff_lem_1674 hτ').2 (by simpa using add_mem hd h.2.2)

private lemma aux_le_lem_2017 {𝔩 h_step_24355 : Lie g} (τ : aux_sym_3628 g) (h : 𝔩 ≤ h_step_24355) : aux_sym_5355 𝔩 τ ≤ aux_sym_5355 h_step_24355 τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (aux_le_lem_2113 h)))

private lemma aux_eq_lem_12535 {𝔩 h_step_24355 : Lie g} {τ : aux_sym_3628 g} (hl : aux_sym_5787 𝔩 τ) (hl' : aux_sym_5787 h_step_24355 τ)
    (hle : 𝔩 ≤ h_step_24355) (h_step_23904 : aux_sym_5355 h_step_24355 τ ≤ aux_sym_5355 𝔩 τ) : slice h_step_24355 τ = slice 𝔩 τ := by
  have h7 := aux_lem_2932 g τ hl.1
  have hsub : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 h_step_24355 ⊓ aux_sym_19 τ := inf_le_inf_right _ (aux_le_lem_2113 hle)
  have heq : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ = aux_sym_4713 h_step_24355 ⊓ aux_sym_19 τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 h_step_24355 hl').2.2.2]
    have := aux_le_lem_2017 τ hle
    omega
  ext s
  rw [(h7.2.2.2 h_step_24355 hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : auxDef_3694 τ s ∈ aux_sym_4713 𝔩 ⊓ aux_sym_19 τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def submoduleDef_38 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
  { 𝔞.toSubmodule ⊔ 𝔩.toSubmodule with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', l', hl', rfl⟩ := Submodule.mem_sup.1 hy
      have hn := fun {b} (hb : b ∈ 𝔞) => (LieSubalgebra.mem_normalizer_iff _ _).1 (h hb)
      show _ ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule
      rw [lie_add, add_lie, add_lie]
      refine add_mem (add_mem (Submodule.mem_sup_left (𝔞.lie_mem ha ha')) ?_)
        (add_mem (Submodule.mem_sup_right (hn ha l' hl')) (Submodule.mem_sup_right
          (𝔩.lie_mem hl hl')))
      rw [← lie_skew]
      exact Submodule.mem_sup_right (neg_mem (hn ha' l hl)) }

private lemma aux_iff_lem_1733 {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : AuxNs196 g ℚ} :
    x ∈ submoduleDef_38 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma aux_eq_lem_16607 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    aux_sym_4713 (submoduleDef_38 𝔞 𝔩 h) = aux_sym_4713 𝔞 ⊔ aux_sym_4713 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (aux_iff_lem_1733.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (aux_mem_lem_801 ha))
      (Submodule.mem_sup_right (aux_mem_lem_801 hl))
  · exact sup_le (aux_le_lem_2113 fun x hx => aux_iff_lem_1733.2 (Submodule.mem_sup_left hx))
      (aux_le_lem_2113 fun x hx => aux_iff_lem_1733.2 (Submodule.mem_sup_right hx))

private lemma aux_eq_lem_15860 (τ₀ s t : aux_sym_3628 g) : auxDef_3694 τ₀ (s - t) = auxDef_3694 τ₀ s - auxDef_3694 τ₀ t := by
  ext i j
  simp [auxDef_3694, aux_sym_6817, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma aux_eq_zero_lem_1410 {J : AuxNs196 g ℝ} (h_step_16957 : J * J = -1) (X : AuxNs196 g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, h_step_16957]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, h_step_16957]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma aux_eq_lem_8222 {𝔞 𝔩 𝔥 : Lie g} {τ : aux_sym_3628 g} (ha : aux_sym_5787 𝔞 τ) (hl : aux_sym_5787 𝔩 τ) (hh : aux_sym_5787 𝔥 τ)
    (hs : aux_sym_4713 𝔥 = aux_sym_4713 𝔞 ⊔ aux_sym_4713 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := aux_lem_2932 g τ hτ
  have h_step_16957 := ((aux_lem_18853 g).1 τ hτ).1
  apply le_antisymm
  · intro s aux_sym_8119
    rw [(h7.2.2.2 𝔥 hh).1] at aux_sym_8119
    obtain ⟨hsym, hY⟩ := aux_sym_8119
    have h_step_46113 := aux_iff_lem_966.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, aux_sym_9233, b, h_step_51704, hab⟩ := Submodule.mem_sup.1 hY
    set P : AuxNs196 g ℝ → AuxNs196 g ℝ := fun X => (1 / 2 : ℝ) • (X + aux_sym_822 τ * X * aux_sym_822 τ) with hP
    have hPa : P a ∈ aux_sym_4713 𝔞 := Submodule.smul_mem _ _ (add_mem aux_sym_9233 ((aux_lem_3471 g 𝔞 τ ha).1 a aux_sym_9233))
    have hPb : P b ∈ aux_sym_4713 𝔩 := Submodule.smul_mem _ _ (add_mem h_step_51704 ((aux_lem_3471 g 𝔩 τ hl).1 b h_step_51704))
    have hsum : P a + P b = auxDef_3694 τ s := by
      rw [← (aux_eq_zero_lem_1410 h_step_16957 (auxDef_3694 τ s)).2 h_step_46113, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (aux_iff_lem_966.2 (aux_eq_zero_lem_1410 h_step_16957 a).1)
      (aux_lem_32728 ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [aux_eq_lem_15860, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s aux_sym_8119
      rw [(h7.2.2.2 𝔞 ha).1] at aux_sym_8119
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨aux_sym_8119.1, Submodule.mem_sup_left aux_sym_8119.2⟩
    · intro s aux_sym_8119
      rw [(h7.2.2.2 𝔩 hl).1] at aux_sym_8119
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨aux_sym_8119.1, Submodule.mem_sup_right aux_sym_8119.2⟩

private lemma finrank_complex_eq_of_submodule_lem_4 (S : Submodule ℂ (aux_sym_3628 g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] aux_sym_3628 g :=
    { toFun := fun f => Matrix.of fun i j => f s(i, j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ h
    funext z
    induction z using Sym2.ind with
    | h i j => exact congr_fun₂ h i j
  have hrange : LinearMap.range φ = S := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun i j => by simp [φ, Sym2.eq_swap]
    · intro hs
      refine ⟨Sym2.lift ⟨fun i j => s i j, fun i j => (hs.apply i j).symm⟩, ?_⟩
      ext i j
      simp [φ]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem aux_lem_25793 : AuxNs5361 := by
  intro g τ
  obtain ⟨𝔰, h_step_44877, h_step_14127⟩ := (aux_lem_29848 g).2.1
  have h_step_25639 : ∀ τ' ∈ aux_sym_5808 g, aux_sym_822 τ' ∈ aux_sym_4713 𝔰 := fun τ' hτ' =>
    (h_step_14127 _).2 ((aux_lem_18853 g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : aux_sym_3628 g}, aux_sym_7570 𝔥 τ → τ' ∈ aux_sym_108 𝔥 → aux_sym_7570 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (aux_iff_lem_1674 h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 h_step_39911
    have hτ : τ ∈ aux_sym_5808 g := h_step_39911.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (h_step_44877 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [aux_eq_lem_8177]
      exact ⟨(aux_iff_lem_1674 hτ).1 h_step_39911, h_step_25639 τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [aux_iff_lem_1674 hτ', aux_eq_lem_8177] at h
        exact (aux_iff_lem_1674 hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [aux_iff_lem_1674 hτ'] at h ⊢
        rw [aux_eq_lem_8177]
        exact ⟨h, h_step_25639 τ' hτ'⟩
  · intro 𝔥 h
    have hN := aux_lem_10701 h
    have hτ := h.1
    have hmt := (aux_lem_29848 g).2.2.2.2 τ hτ
    have hle : aux_decl_364 τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => aux_lem_10701 (hadm h h'), aux_mem_lem_1885 h⟩,
      fun τ' => ⟨hadm h, fun h' => (aux_iff_lem_1674 h'.1).2 h'.2.2⟩, aux_le_lem_2017 τ hle,
      fun h_step_23904 => aux_eq_lem_12535 (aux_lem_10701 hmt.1) hN hle h_step_23904⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((aux_iff_lem_1674 h'.1).1 h') h.2.2⟩
    · intro h'
      exact (aux_iff_lem_1674 h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨h_step_19580, h_step_23902⟩ := (aux_lem_29848 g).2.2.2.2 τ hτ
    have hnorm : aux_decl_364 τ ≤ 𝔩.normalizer := h_step_23902 _ (((aux_lem_29848 g).2.2.1 𝔩 (aux_sym_822 τ)).2 hl.2.2)
    have hrs := aux_eq_lem_16607 (aux_decl_364 τ) 𝔩 hnorm
    have h_step_12497 : aux_sym_7570 (submoduleDef_38 (aux_decl_364 τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, aux_lem_3607 fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := aux_lem_32728 h_step_19580.2.1 ha
        have h2 := aux_lem_32728 hl.2.1 hb
        unfold aux_sym_2941 at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left h_step_19580.2.2
    have hN := aux_lem_10701 h_step_12497
    have h7 := aux_lem_2932 g τ hτ
    refine ⟨_, h_step_12497, fun τ' h' => ?_, aux_le_lem_8461 (hrs ▸ le_sup_left), ?_⟩
    · refine (aux_iff_lem_1674 h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        aux_sym_822 τ' - aux_sym_822 τ ∈ aux_sym_4713 (submoduleDef_38 (aux_decl_364 τ) 𝔩 hnorm)) h_step_12497.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (aux_decl_364 τ) τ) (slice 𝔩 τ)
      rw [← aux_eq_lem_8222 (aux_lem_10701 h_step_19580) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (aux_lem_10701 h_step_19580)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have h_step_6826 : aux_sym_5787 ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [aux_sym_2941]
      · simp [toR]
    have h_step_20799 : aux_sym_7570 𝔰 τ := ⟨hτ, fun A hA => (h_step_44877 A).1 hA, h_step_25639 τ hτ⟩
    refine ⟨h_step_6826, ?_, 𝔰, h_step_20799, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [aux_eq_lem_9921, Submodule.mem_bot, sub_eq_zero] at hd
        exact (aux_lem_18853 g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (aux_iff_lem_1674 h).2 (h_step_25639 τ' h)⟩
    · have h7 := aux_lem_2932 g τ hτ
      rw [← (h7.2.2.2 𝔰 (aux_lem_10701 h_step_20799)).2.2.1]
      refine finrank_complex_eq_of_submodule_lem_4 _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (aux_lem_10701 h_step_20799)).1]
      exact ⟨And.left, fun hs => ⟨hs, (h_step_14127 _).2 (h7.1 s hs).1⟩⟩

end aux_sym_9078
