module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart15
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound

@[expose] public section

open scoped BigOperators
open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs370 (MatrixLinearDigitsNs MatrixLinearNs1134 towerBound MatrixLinearNs806 convexMeasureDef_40 IsSubmoduleIffPred42)

namespace MatrixLinearNs296

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def core_arithmetic_eq_lem_8322 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem sum_eq_lem_2060 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    core_arithmetic_eq_lem_8322 a f x = x + ∑ k, f k x • a k := by
  simp [core_arithmetic_eq_lem_8322]

theorem matrix_linear_eq_lem_11810 {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : core_arithmetic_eq_lem_8322 a f (core_arithmetic_eq_lem_8322 b f x) = core_arithmetic_eq_lem_8322 (a + b) f x := by
  simp only [sum_eq_lem_2060, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem matrix_linear_eq_zero_lem_1664 (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : core_arithmetic_eq_lem_8322 0 f x = x := by
  simp [sum_eq_lem_2060]

def wittSubspaceDef_454 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (core_arithmetic_eq_lem_8322 a f) (core_arithmetic_eq_lem_8322 (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, matrix_linear_eq_lem_11810 (fun j k => by simp [h]), add_neg_cancel, matrix_linear_eq_zero_lem_1664]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, matrix_linear_eq_lem_11810 h, neg_add_cancel, matrix_linear_eq_zero_lem_1664]; rfl)

def matrixLinearDef_1384 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : MatrixLinearDigitsNs R :=
  ⟨wittSubspaceDef_454 a f h, hf.mono fun n hn => by simp [wittSubspaceDef_454, sum_eq_lem_2060, hn]⟩

theorem sum_eq_lem_126 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (matrixLinearDef_1384 a f h hf).1 x = x + ∑ k, f k x • a k :=
  sum_eq_lem_2060 a f x

theorem matrix_linear_eq_lem_4628 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (matrixLinearDef_1384 a f h hf).1 x 0 = x 0 := by
  rw [sum_eq_lem_126]
  simp [ha]

theorem disjoint_exists_lem_62 [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (abs_sum_le_lem_246 : ∀ k, v k 0 = 0)
    (h_ne_zero_hyp_1598 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (h_step_hyp_23174 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : MatrixLinearDigitsNs R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [h_step_hyp_23174]
  let E₁ := matrixLinearDef_1384 v f h1 hf1
  let E₂ := matrixLinearDef_1384 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, matrix_linear_eq_lem_4628 _ _ _ _ (fun k => by simp [hc0 k]),
      matrix_linear_eq_lem_4628 _ _ _ _ abs_sum_le_lem_246]
  · rw [hmul, sum_eq_lem_126, sum_eq_lem_126]
    simp [f, h_ne_zero_hyp_1598, hc0]
  · rw [hmul, sum_eq_lem_126, sum_eq_lem_126]
    simp [f, Finsupp.single_apply, hc.eq_iff, h_step_hyp_23174, hd]

theorem abs_exists_lem_304 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => coeff_ne_zero_of_val_lem ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem card_le_lem_340 (A : Type) [Fintype A] (k : A) : 0 < IsCoreArithmeticExistsPred320 A k ∧ IsCoreArithmeticExistsPred320 A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem supp_iff_lem_80 {p m : ℕ} (x : IsSubmoduleIffPred42 p m) : x ∈ PlacedTensorLiouville.MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 ↔ x 0 = 0 := by
  have : PlacedTensorLiouville.MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl h_ne_zero_hyp_608 => hl (h_ne_zero_hyp_608 ▸ h0)⟩

end MatrixLinearNs296

theorem sum_zmod_exists_lem_4 : MatrixLinearNs296 := by
  intro p _ m A A' _ _ _ _ Z L _ h_mem_hyp_862
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := MatrixLinearNs296.abs_exists_lem_304 h_mem_hyp_862 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => IsCoreArithmeticExistsPred320 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (IsCoreArithmeticExistsPred320 A).injective (by simpa [c] using h)
  have hA := MatrixLinearNs296.card_le_lem_340 A
  have hA' := MatrixLinearNs296.card_le_lem_340 A'
  have h_step_hyp_61688 : ∀ j k, IsCoreArithmeticExistsPred320 A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have h_step_hyp_11444 : ∀ β k, IsCoreArithmeticExistsPred320 A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_sum_hyp_216, hS⟩ := MatrixLinearNs296.disjoint_exists_lem_62 (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (IsCoreArithmeticExistsPred320 A k) 1) (fun j => Finsupp.lapply (IsCoreArithmeticExistsPred320 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [h_step_hyp_61688 j k]) (fun j k => by simp [Ne.symm (h_step_hyp_61688 j k)])
    (fun j k => by simp [Finsupp.single_apply, (IsCoreArithmeticExistsPred320 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (IsCoreArithmeticExistsPred320 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (IsCoreArithmeticExistsPred320 A' β)
  have core_arithmetic_eq_lem_15176 : ∀ k l, (∀ β, IsCoreArithmeticExistsPred320 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (IsCoreArithmeticExistsPred320 A' β) := fun j x => by simp [ψ]
  have h_eq_hyp_8526 : ∀ k β, v k (IsCoreArithmeticExistsPred320 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (IsCoreArithmeticExistsPred320 A').injective.eq_iff]
  have h_ne_zero_hyp_620 : ∀ β, IsCoreArithmeticExistsPred320 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, val_fld_2864, h_step_hyp_45116, hT⟩ := MatrixLinearNs296.disjoint_exists_lem_62 v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => core_arithmetic_eq_lem_15176 k 0 h_ne_zero_hyp_620)
    (fun j => by simp [hψ, h_ne_zero_hyp_620])
    (fun j k => core_arithmetic_eq_lem_15176 j _ fun β => h_step_hyp_11444 β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (h_step_hyp_11444 β k)])
    (fun j k => by
      rw [hψ]
      simp only [h_eq_hyp_8526, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ IsCoreArithmeticExistsPred320 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have h_card_hyp_122 : ∀ k, S.1.symm (Finsupp.single (IsCoreArithmeticExistsPred320 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have h_step_hyp_60012 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, val_fld_2864, h_step_hyp_60012]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 h_sum_hyp_216.symm, h_step_hyp_45116]
  · ext x
    simp only [PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_120, Submodule.mem_map, MatrixLinearNs296.supp_iff_lem_80]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [h_card_hyp_122, hT]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
