import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma submodule_le_lem_82 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (hA : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma submodule_le_lem_52 {𝔩 h_step_hyp_27536 : Lie g} (h : 𝔩 ≤ h_step_hyp_27536) : matrixLinearDef_666 𝔩 ≤ matrixLinearDef_666 h_step_hyp_27536 :=
  Submodule.span_mono (Set.image_mono h)

private lemma matrix_linear_eq_lem_7020 (𝔞 𝔟 : Lie g) : matrixLinearDef_666 (𝔞 ⊓ 𝔟) = matrixLinearDef_666 𝔞 ⊓ matrixLinearDef_666 𝔟 := by
  have h := (abs_mem_lem_390 g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma submodule_le_lem_176 : matrixLinearDef_666 (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma matrix_linear_le_lem_1964 {𝔞 𝔟 : Lie g} (h : matrixLinearDef_666 𝔞 ≤ matrixLinearDef_666 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((artin_galois_eq_lem_5302 g).2.2 𝔟).2.1 A).1 (h (submodule_le_lem_82 hA))

private lemma matrix_linear_prop_lem_2536 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) :
    PolynomialRingsNs660 Y := by
  obtain ⟨𝔰, h_step_hyp_50682, h_step_hyp_16006⟩ := (abs_mem_lem_390 g).2.1
  exact (h_step_hyp_16006 Y).1 (submodule_le_lem_52 (fun A hA => (h_step_hyp_50682 A).2 (h A hA)) hY)

private lemma matrix_linear_eq_lem_1498 {𝔩 : Lie g} (h : ∀ Y ∈ matrixLinearDef_666 𝔩, PolynomialRingsNs660 Y) : IsMatrixMatrixEqZeroPred2 𝔩 := by
  obtain ⟨𝔰, h_step_hyp_50682, h_step_hyp_16006⟩ := (abs_mem_lem_390 g).2.1
  intro A hA
  exact (h_step_hyp_50682 A).1 ((((artin_galois_eq_lem_5302 g).2.2 𝔰).2.1 A).1 ((h_step_hyp_16006 _).2 (h _ (submodule_le_lem_82 hA))))

private lemma matrix_linear_iff_lem_568 {τ : ArtinGaloisNs1088 g} {Y : AbelianHeightsNs14 g ℝ} : Y ∈ norm_sum_le_lem τ ↔ artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := by
  simp [norm_sum_le_lem, LinearMap.mem_ker]

private lemma matrix_linear_iff_lem_1028 {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    τ ∈ IsAbsExistsPred6 𝔥 ↔ artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥 := by
  have h := ((matrix_linear_eq_lem_7998 g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, matrix_eq_zero_lem_168, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, artinGaloisDef_132 τ, hc, (h _).2 rfl⟩

private lemma matrix_linear_eq_zero_lem_514 {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ConvexMeasureNs1540 𝔥 τ) : ArtinGaloisNs1668 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((artin_galois_eq_lem_5302 g).2.2 𝔥).2.2.1 _ h.2.2 _ (submodule_le_lem_82 hA)⟩

private lemma matrix_linear_mem_lem_2016 {𝔥 : Lie g} {J Y : AbelianHeightsNs14 g ℝ} (matrix_eq_zero_lem_168 : J ∈ matrixLinearDef_666 𝔥) (h_le_hyp_4674 : J * J = -1)
    (hY : Y ∈ matrixLinearDef_666 𝔥.normalizer) (h_step_hyp_2166 : J * Y + Y * J = 0) : Y ∈ matrixLinearDef_666 𝔥 := by
  have hb : ∀ Z ∈ matrixLinearDef_666 𝔥, Y * Z - Z * Y ∈ matrixLinearDef_666 𝔥 := by
    intro Z IsConvexMeasureExistsPred82
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((abs_mem_lem_390 g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left h_step_hyp_2166
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, h_le_hyp_4674]
    simp
  have hm := ((artin_galois_eq_lem_5302 g).2.2 𝔥).2.2.1 J matrix_eq_zero_lem_168 _ (hb J matrix_eq_zero_lem_168)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, h_le_hyp_4674]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma matrix_linear_mem_lem_1920 {𝔥 : Lie g} {τ τ' : ArtinGaloisNs1088 g} (h : ConvexMeasureNs1540 𝔥 τ) (h' : ArtinGaloisNs1668 𝔥 τ') :
    τ' ∈ IsAbsExistsPred6 𝔥 := by
  obtain ⟨𝔰, h_step_hyp_50682, h_step_hyp_16006⟩ := (abs_mem_lem_390 g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (h_step_hyp_50682 A).2 (h.2.1 A hA)⟩
  have hrs := matrix_linear_eq_lem_7020 𝔥.normalizer 𝔰
  have hadm : ConvexMeasureNs1540 (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (h_step_hyp_50682 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, submodule_le_lem_52 hle h.2.2⟩
  have hcx : artinGaloisDef_132 τ' ∈ matrixLinearDef_666 (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((abs_mem_lem_390 g).2.2.1 𝔥 _).2 h'.2.2, (h_step_hyp_16006 _).2 ((matrix_linear_eq_lem_7998 g).1 τ' hτ').2.1⟩
  have hsub : submoduleAbsDef (𝔥.normalizer ⊓ 𝔰) τ ⊆ submoduleAbsDef 𝔥 τ := by
    refine (((matrix_linear_mem_lem_1424 g _ τ (matrix_linear_eq_zero_lem_514 hadm)).2.2.2.1 𝔥 (matrix_linear_eq_zero_lem_514 h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact matrix_linear_mem_lem_2016 h.2.2 ((matrix_linear_eq_lem_7998 g).1 τ hτ).1 hY.1.1 (matrix_linear_iff_lem_568.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (matrix_linear_iff_lem_1028 hτ').2 (by simpa using add_mem hd h.2.2)

private lemma finrank_submodule_le_lem_6 {𝔩 h_step_hyp_27536 : Lie g} (τ : ArtinGaloisNs1088 g) (h : 𝔩 ≤ h_step_hyp_27536) : finrankDef_12 𝔩 τ ≤ finrankDef_12 h_step_hyp_27536 τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (submodule_le_lem_52 h)))

private lemma matrix_linear_eq_lem_10676 {𝔩 h_step_hyp_27536 : Lie g} {τ : ArtinGaloisNs1088 g} (hl : ArtinGaloisNs1668 𝔩 τ) (hl' : ArtinGaloisNs1668 h_step_hyp_27536 τ)
    (hle : 𝔩 ≤ h_step_hyp_27536) (h_finrank_le_hyp_74 : finrankDef_12 h_step_hyp_27536 τ ≤ finrankDef_12 𝔩 τ) : slice h_step_hyp_27536 τ = slice 𝔩 τ := by
  have h7 := core_arithmetic_eq_lem_2146 g τ hl.1
  have hsub : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 h_step_hyp_27536 ⊓ norm_sum_le_lem τ := inf_le_inf_right _ (submodule_le_lem_52 hle)
  have heq : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ = matrixLinearDef_666 h_step_hyp_27536 ⊓ norm_sum_le_lem τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 h_step_hyp_27536 hl').2.2.2]
    have := finrank_submodule_le_lem_6 τ hle
    omega
  ext s
  rw [(h7.2.2.2 h_step_hyp_27536 hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : matrixLinearDef_416 τ s ∈ matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def submoduleDef_100 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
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

private lemma submodule_iff_lem_176 {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : AbelianHeightsNs14 g ℚ} :
    x ∈ submoduleDef_100 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma matrix_linear_eq_lem_14100 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    matrixLinearDef_666 (submoduleDef_100 𝔞 𝔩 h) = matrixLinearDef_666 𝔞 ⊔ matrixLinearDef_666 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (submodule_iff_lem_176.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (submodule_le_lem_82 ha))
      (Submodule.mem_sup_right (submodule_le_lem_82 hl))
  · exact sup_le (submodule_le_lem_52 fun x hx => submodule_iff_lem_176.2 (Submodule.mem_sup_left hx))
      (submodule_le_lem_52 fun x hx => submodule_iff_lem_176.2 (Submodule.mem_sup_right hx))

private lemma matrix_eq_zero_lem_286 (τ₀ s t : ArtinGaloisNs1088 g) : matrixLinearDef_416 τ₀ (s - t) = matrixLinearDef_416 τ₀ s - matrixLinearDef_416 τ₀ t := by
  ext i j
  simp [matrixLinearDef_416, IsMvpolyPolyMvpolyLePred2, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma matrix_linear_eq_zero_lem_1114 {J : AbelianHeightsNs14 g ℝ} (h_le_hyp_4674 : J * J = -1) (X : AbelianHeightsNs14 g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, h_le_hyp_4674]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, h_le_hyp_4674]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma matrix_linear_eq_lem_7066 {𝔞 𝔩 𝔥 : Lie g} {τ : ArtinGaloisNs1088 g} (ha : ArtinGaloisNs1668 𝔞 τ) (hl : ArtinGaloisNs1668 𝔩 τ) (hh : ArtinGaloisNs1668 𝔥 τ)
    (hs : matrixLinearDef_666 𝔥 = matrixLinearDef_666 𝔞 ⊔ matrixLinearDef_666 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := core_arithmetic_eq_lem_2146 g τ hτ
  have h_le_hyp_4674 := ((matrix_linear_eq_lem_7998 g).1 τ hτ).1
  apply le_antisymm
  · intro s polynomial_rings_eq_lem_5442
    rw [(h7.2.2.2 𝔥 hh).1] at polynomial_rings_eq_lem_5442
    obtain ⟨hsym, hY⟩ := polynomial_rings_eq_lem_5442
    have h_step_hyp_52078 := matrix_linear_iff_lem_568.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, prop_fld_1970, b, h_ne_zero_hyp_1932, hab⟩ := Submodule.mem_sup.1 hY
    set P : AbelianHeightsNs14 g ℝ → AbelianHeightsNs14 g ℝ := fun X => (1 / 2 : ℝ) • (X + artinGaloisDef_132 τ * X * artinGaloisDef_132 τ) with hP
    have hPa : P a ∈ matrixLinearDef_666 𝔞 := Submodule.smul_mem _ _ (add_mem prop_fld_1970 ((matrix_linear_eq_lem_1458 g 𝔞 τ ha).1 a prop_fld_1970))
    have hPb : P b ∈ matrixLinearDef_666 𝔩 := Submodule.smul_mem _ _ (add_mem h_ne_zero_hyp_1932 ((matrix_linear_eq_lem_1458 g 𝔩 τ hl).1 b h_ne_zero_hyp_1932))
    have hsum : P a + P b = matrixLinearDef_416 τ s := by
      rw [← (matrix_linear_eq_zero_lem_1114 h_le_hyp_4674 (matrixLinearDef_416 τ s)).2 h_step_hyp_52078, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (matrix_linear_iff_lem_568.2 (matrix_linear_eq_zero_lem_1114 h_le_hyp_4674 a).1)
      (matrix_linear_prop_lem_2536 ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [matrix_eq_zero_lem_286, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s polynomial_rings_eq_lem_5442
      rw [(h7.2.2.2 𝔞 ha).1] at polynomial_rings_eq_lem_5442
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨polynomial_rings_eq_lem_5442.1, Submodule.mem_sup_left polynomial_rings_eq_lem_5442.2⟩
    · intro s polynomial_rings_eq_lem_5442
      rw [(h7.2.2.2 𝔩 hl).1] at polynomial_rings_eq_lem_5442
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨polynomial_rings_eq_lem_5442.1, Submodule.mem_sup_right polynomial_rings_eq_lem_5442.2⟩

private lemma finrank_eq_of_submodule_lem_46 (S : Submodule ℂ (ArtinGaloisNs1088 g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 g :=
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

theorem matrix_linear_eq_lem_10910 : ArtinGaloisNs2432 := by
  intro g τ
  obtain ⟨𝔰, h_step_hyp_50682, h_step_hyp_16006⟩ := (abs_mem_lem_390 g).2.1
  have h_mem_hyp_1998 : ∀ τ' ∈ absDef_314 g, artinGaloisDef_132 τ' ∈ matrixLinearDef_666 𝔰 := fun τ' hτ' =>
    (h_step_hyp_16006 _).2 ((matrix_linear_eq_lem_7998 g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : ArtinGaloisNs1088 g}, ConvexMeasureNs1540 𝔥 τ → τ' ∈ IsAbsExistsPred6 𝔥 → ConvexMeasureNs1540 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (matrix_linear_iff_lem_1028 h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 h_iff_hyp_74
    have hτ : τ ∈ absDef_314 g := h_iff_hyp_74.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (h_step_hyp_50682 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [matrix_linear_eq_lem_7020]
      exact ⟨(matrix_linear_iff_lem_1028 hτ).1 h_iff_hyp_74, h_mem_hyp_1998 τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [matrix_linear_iff_lem_1028 hτ', matrix_linear_eq_lem_7020] at h
        exact (matrix_linear_iff_lem_1028 hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [matrix_linear_iff_lem_1028 hτ'] at h ⊢
        rw [matrix_linear_eq_lem_7020]
        exact ⟨h, h_mem_hyp_1998 τ' hτ'⟩
  · intro 𝔥 h
    have hN := matrix_linear_eq_zero_lem_514 h
    have hτ := h.1
    have hmt := (abs_mem_lem_390 g).2.2.2.2 τ hτ
    have hle : submoduleDef_14 τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => matrix_linear_eq_zero_lem_514 (hadm h h'), matrix_linear_mem_lem_1920 h⟩,
      fun τ' => ⟨hadm h, fun h' => (matrix_linear_iff_lem_1028 h'.1).2 h'.2.2⟩, finrank_submodule_le_lem_6 τ hle,
      fun h_finrank_le_hyp_74 => matrix_linear_eq_lem_10676 (matrix_linear_eq_zero_lem_514 hmt.1) hN hle h_finrank_le_hyp_74⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((matrix_linear_iff_lem_1028 h'.1).1 h') h.2.2⟩
    · intro h'
      exact (matrix_linear_iff_lem_1028 h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨h_step_hyp_22140, h_step_hyp_27030⟩ := (abs_mem_lem_390 g).2.2.2.2 τ hτ
    have hnorm : submoduleDef_14 τ ≤ 𝔩.normalizer := h_step_hyp_27030 _ (((abs_mem_lem_390 g).2.2.1 𝔩 (artinGaloisDef_132 τ)).2 hl.2.2)
    have hrs := matrix_linear_eq_lem_14100 (submoduleDef_14 τ) 𝔩 hnorm
    have h_step_hyp_14174 : ConvexMeasureNs1540 (submoduleDef_100 (submoduleDef_14 τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, matrix_linear_eq_lem_1498 fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := matrix_linear_prop_lem_2536 h_step_hyp_22140.2.1 ha
        have h2 := matrix_linear_prop_lem_2536 hl.2.1 hb
        unfold PolynomialRingsNs660 at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left h_step_hyp_22140.2.2
    have hN := matrix_linear_eq_zero_lem_514 h_step_hyp_14174
    have h7 := core_arithmetic_eq_lem_2146 g τ hτ
    refine ⟨_, h_step_hyp_14174, fun τ' h' => ?_, matrix_linear_le_lem_1964 (hrs ▸ le_sup_left), ?_⟩
    · refine (matrix_linear_iff_lem_1028 h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        artinGaloisDef_132 τ' - artinGaloisDef_132 τ ∈ matrixLinearDef_666 (submoduleDef_100 (submoduleDef_14 τ) 𝔩 hnorm)) h_step_hyp_14174.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (submoduleDef_14 τ) τ) (slice 𝔩 τ)
      rw [← matrix_linear_eq_lem_7066 (matrix_linear_eq_zero_lem_514 h_step_hyp_22140) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (matrix_linear_eq_zero_lem_514 h_step_hyp_22140)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have h_step_hyp_7764 : ArtinGaloisNs1668 ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [PolynomialRingsNs660]
      · simp [toR]
    have h_step_hyp_23486 : ConvexMeasureNs1540 𝔰 τ := ⟨hτ, fun A hA => (h_step_hyp_50682 A).1 hA, h_mem_hyp_1998 τ hτ⟩
    refine ⟨h_step_hyp_7764, ?_, 𝔰, h_step_hyp_23486, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [submodule_le_lem_176, Submodule.mem_bot, sub_eq_zero] at hd
        exact (matrix_linear_eq_lem_7998 g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (matrix_linear_iff_lem_1028 h).2 (h_mem_hyp_1998 τ' h)⟩
    · have h7 := core_arithmetic_eq_lem_2146 g τ hτ
      rw [← (h7.2.2.2 𝔰 (matrix_linear_eq_zero_lem_514 h_step_hyp_23486)).2.2.1]
      refine finrank_eq_of_submodule_lem_46 _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (matrix_linear_eq_zero_lem_514 h_step_hyp_23486)).1]
      exact ⟨And.left, fun hs => ⟨hs, (h_step_hyp_16006 _).2 (h7.1 s hs).1⟩⟩

end MatrixLinearNs2372
