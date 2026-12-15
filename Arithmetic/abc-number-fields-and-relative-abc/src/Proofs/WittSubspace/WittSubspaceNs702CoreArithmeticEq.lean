import Proofs.MatrixLinear.WittSubspaceNs702SubmoduleSuppAbsPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

theorem core_arithmetic_eq_lem_2186 : IsPrimeZmodEqPred8 := by
  intro p _ _ m A _ _ Z IsConvexMeasureExistsPred82
  have names : MatrixLinearNs370.MatrixLinearNs1134 fun ω k =>
      polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m) ω :=
    MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_1048 (Function.Embedding.refl ℕ) (1 : MatrixLinearNs806 p m) (IsCoreArithmeticExistsPred320 A)
  obtain ⟨g, hg⟩ := MatrixLinearNs370.conj' names.1 IsConvexMeasureExistsPred82.1
      (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 names IsConvexMeasureExistsPred82)
  have ex : ∃ g : SchemesCurvesNs400, ∀ k, convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ)
      (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold matrix_linear_prop_lem_30
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs370 (MatrixLinearDigitsNs MatrixLinearNs1134 towerBound MatrixLinearNs806 convexMeasureDef_40 IsSubmoduleIffPred42)

namespace MatrixLinearNs296

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def core_arithmetic_eq_lem_8322 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem sum_eq_lem_2060 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    core_arithmetic_eq_lem_8322 a f x = x + ∑ k, f k x • a k := by
  simp [core_arithmetic_eq_lem_8322]

theorem matrix_linear_eq_lem_11810 {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : core_arithmetic_eq_lem_8322 a f (core_arithmetic_eq_lem_8322 b f x) = core_arithmetic_eq_lem_8322 (a + b) f x := by
  simp only [sum_eq_lem_2060, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem matrix_linear_eq_zero_lem_1664 (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : core_arithmetic_eq_lem_8322 0 f x = x := by
  simp [sum_eq_lem_2060]

def wittSubspaceDef_454 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (core_arithmetic_eq_lem_8322 a f) (core_arithmetic_eq_lem_8322 (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, matrix_linear_eq_lem_11810 (fun j k => by simp [h]), add_neg_cancel,
          matrix_linear_eq_zero_lem_1664]; rfl)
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

theorem abs_exists_lem_304 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => coeff_ne_zero_of_val_lem ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem card_le_lem_340 (A : Type) [Fintype A] (k : A) : 0 < IsCoreArithmeticExistsPred320 A k ∧ IsCoreArithmeticExistsPred320 A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem supp_iff_lem_80 {p m : ℕ} (x : IsSubmoduleIffPred42 p m) : x ∈ PlacedTensorLiouville.MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 ↔ x 0 = 0 := by
  have : PlacedTensorLiouville.MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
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
  have h_step_hyp_61688 : ∀ j k, IsCoreArithmeticExistsPred320 A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have h_step_hyp_11444 : ∀ β k, IsCoreArithmeticExistsPred320 A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_sum_hyp_216, hS⟩ := MatrixLinearNs296.disjoint_exists_lem_62 (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (IsCoreArithmeticExistsPred320 A k) 1) (fun j => Finsupp.lapply (IsCoreArithmeticExistsPred320 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [h_step_hyp_61688 j k])
        (fun j k => by simp [Ne.symm (h_step_hyp_61688 j k)])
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

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs1738

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem convex_measure_eq_lem_5384 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.complex_analytic_eq_lem_98 n E) x) (hx' : Cone (S.complex_analytic_eq_lem_98 n E) x') (hy : Cone (S.complex_analytic_eq_lem_98 n E') y)
    (hy' : Cone (S.complex_analytic_eq_lem_98 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  have sub := (S.abs_prop_lem_10 h₁).2
  have sub' := (S.abs_prop_lem_10 h₂).2
  exact (convex_measure_eq_lem_7626 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem convex_measure_le_lem_3572 (hγ : CombinatoricsGraphNs812 p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b))
    (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ (S.poly_eq_lem_2 γ n a') (S.poly_eq_lem_2 γ n b')) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 κ (S.poly_eq_lem_2 γ n (a + a')) (S.poly_eq_lem_2 γ n (b + b')) := fun E E' hE => by
  have h_exp_le_hyp_114 := CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE κ
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  have h₃ := (convex_measure_iff_lem_102.1 h_exp_le_hyp_114).1
  have m := fun {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) => S.core_arithmetic_eq_lem_3954 hγ hE
  rw [S.core_arithmetic_eq_lem_24700 hγ h₃, S.core_arithmetic_eq_lem_24700 hγ h₁, S.core_arithmetic_eq_lem_24700 hγ h₂,
      convex_measure_eq_lem_5384 S h_exp_le_hyp_114 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    convex_measure_eq_lem_5384 S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem zmod_prop_lem_18 (hγ : CombinatoricsGraphNs812 p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, core_arithmetic_eq_of_matrix_lem_476 a (k + i) ≤ core_arithmetic_eq_of_matrix_lem_476 b k) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i * χ) (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b) := by
  have single : ∀ (j : Fin n) t E, MatrixLinearNs1134 E →
      S.poly_eq_lem_2 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.core_arithmetic_eq_lem_2704 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine CoreArithmeticNs2898.combinatorics_graph_prop_lem_924 (ι := Unit) i
    (P := fun A B => CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i * χ) (S.poly_eq_lem_2 γ n fun k => A ((), k))
      (S.poly_eq_lem_2 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => convex_measure_le_lem_3572 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.complex_analytic_eq_zero_of_diff_lem γ _).trans (S.complex_analytic_eq_zero_of_diff_lem γ _).symm)
  · have gen := (S.zmod_prop_lem_66 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.convex_measure_eq_zero_lem_32 hγ hE]
    exact (S.complex_analytic_eq_zero_of_diff_lem γ E).trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 t).symm
  · exact ((S.zmod_prop_lem_66 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem convex_measure_eq_lem_3516 (hγ : CombinatoricsGraphNs812 p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E a = (S.poly_eq_lem_2 γ n (fun j => a (α, j)) (E α) ⊞₂ S.poly_eq_lem_2 γ n (fun j => a (β, j))
        (E β)) ⊞₂
      core_arithmetic_prop_lem_1546 ((Finset.univ.erase α).erase β) fun δ => S.poly_eq_lem_2 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  flat.convex_measure_eq_lem_4176 (u := fun δ => S.poly_eq_lem_2 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.core_arithmetic_eq_lem_3954 hγ ((convex_measure_iff_lem_316.1 hE).1 δ) _)

end CoreArithmeticNs1738

theorem core_arithmetic_eq_lem_18662 : CoreArithmeticNs1738 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := convex_measure_eq_of_measurable_lem_10 (p := p) hU.measurableSet hI
  have matrix_eq_lem_724 : MatrixLinearNs1134 fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using CoreArithmeticNs2898.matrix_linear_eq_lem_8256 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [CoreArithmeticNs1738.convex_measure_eq_lem_3516 S hγ matrix_eq_lem_724 e, CoreArithmeticNs1738.convex_measure_eq_lem_3516 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, CoreArithmeticNs1738.zmod_prop_lem_18 S hγ i χ hl _ _ (CoreArithmeticNs2898.prime_integral_eq_lem hE e)]
  refine congrArg _ (convex_measure_eq_lem_5068 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650

namespace WittSubspaceNs658

variable {p : ℕ} [Fact p.Prime]

theorem sum_eq_lem_496 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (l : ℕ) :
    sumZmodDef_2 r l = ∑ k, if IsCoreArithmeticExistsPred320 A k = l then r k else 0 := by
  unfold sumZmodDef_2
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem witt_subspace_eq_zero_lem_44 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) : sumZmodDef_2 r 0 = 0 := by
  rw [sum_eq_lem_496]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : IsCoreArithmeticExistsPred320 A k ≠ 0 := by simp [IsCoreArithmeticExistsPred320]
  simp [this]

theorem witt_subspace_exists_lem_146 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (k : A) : sumZmodDef_2 r (IsCoreArithmeticExistsPred320 A k) =
    r k := by
  rw [sum_eq_lem_496, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(IsCoreArithmeticExistsPred320 A).injective.ne hb]
  · simp

theorem witt_subspace_prop_lem_546 {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittSubspaceNs46 p)
    (h : ∀ k, (p : WittSubspaceNs46 p) ^ n ∣ r k - r' k) : (sumZmodDef_2 r).IsAbsEqPred2 n (sumZmodDef_2 r') := by
  intro l
  rw [sum_eq_lem_496, sum_eq_lem_496, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem witt_subspace_prop_of_matrix_lem_36 {A σ : Type} [Fintype A] {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w)
    (α : σ) :
    (sumZmodDef_2 (w α)).IsWittSubspaceExistsPred4 := by
  have coeff_ne_zero_of_val_lem : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
  exact ⟨IsCoreArithmeticExistsPred320 A l, by rw [witt_subspace_exists_lem_146]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end WittSubspaceNs658

open WittSubspaceNs658 in
theorem witt_subspace_eq_lem_1944 : WittSubspaceNs658 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have h_step_hyp_45128 : ∀ α (j : Fin (m + 1)), R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (sumZmodDef_2 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (witt_subspace_eq_zero_lem_44 _) (witt_subspace_eq_zero_lem_44 _) (witt_subspace_prop_of_matrix_lem_36 hw α) (by omega)
      (witt_subspace_prop_lem_546 _ _ _ (hc α))
  unfold coreArithmeticDef_1760
  simp only [h_step_hyp_45128]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceNs166

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_lem_1874 {Γ : Type} (a b : SchemesCurvesNs400) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (a * b) Z = convex_measure_eq_lem_1760 a (convex_measure_eq_lem_1760 b Z) :=
  rfl

theorem zmod_eq_lem_864 {m : ℕ} (v : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 (1 : MatrixLinearNs806 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittSubspaceNs46 p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold wittSubspaceDef_1040
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [mvpolyPolyMvpolyDef_18, convexMeasureDef_40, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem witt_subspace_eq_zero_lem_44 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) : sumZmodDef_2 r 0 = 0 := by
  simp [sumZmodDef_2, Finsupp.finsetSum_apply, IsCoreArithmeticExistsPred320]

theorem witt_subspace_exists_lem_146 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (k : A) : sumZmodDef_2 r (IsCoreArithmeticExistsPred320 A k) =
    r k := by
  simp only [sumZmodDef_2, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((IsCoreArithmeticExistsPred320 A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem witt_subspace_exists_lem_50 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (l : ℕ)
    (h : sumZmodDef_2 r l ≠ 0) :
    ∃ k, IsCoreArithmeticExistsPred320 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [sumZmodDef_2, Finsupp.finsetSum_apply, hl]

theorem witt_subspace_prop_of_matrix_lem_36 {A σ : Type} [Fintype A] {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w)
    (α : σ) :
    (sumZmodDef_2 (w α)).IsWittSubspaceExistsPred4 := by
  have coeff_ne_zero_of_val_lem : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (funext h)
  exact ⟨IsCoreArithmeticExistsPred320 A l, by rw [witt_subspace_exists_lem_146]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end WittSubspaceNs166

open WittSubspaceNs166 in
theorem witt_subspace_eq_lem_3076 : WittSubspaceNs166 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_step_hyp_7150 R A σ _ _ _ Z w a g IsConvexMeasureExistsPred82 hw
  have hZ' : MatrixLinearNs1134 (fun ω α => convex_measure_eq_lem_1760 g (fun ω α => Z α ω) ω α) := IsConvexMeasureExistsPred82.convex_measure_eq_lem_1760 g
  have line : ∀ α (j : Fin (m + 1)), (g * matrix_linear_prop_lem_30 m Z) • artin_galois_eq_lem_1890 R.hφ
      (R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1)) =
      matrix_linear_prop_lem_30 m (fun α => convex_measure_eq_lem_1760 g (Z α)) • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_step_hyp_7150 R (matrix_linear_prop_lem_30 m fun α => convex_measure_eq_lem_1760 g (Z α)) (g * matrix_linear_prop_lem_30 m Z) 1
        (sumZmodDef_2 (w α))
      ((j : ℕ) + 1) (witt_subspace_eq_zero_lem_44 _) (witt_subspace_prop_of_matrix_lem_36 hw α) (by omega) rfl (submodule_eq_lem_66 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := witt_subspace_exists_lem_50 _ l hl
        rw [witt_subspace_eq_lem_1874, hC p m Z IsConvexMeasureExistsPred82 k]
        exact (hC p m (fun α => convex_measure_eq_lem_1760 g (Z α)) hZ' k).symm)
    rwa [zmod_eq_lem_864] at key
  unfold coreArithmeticDef_1760
  rw [smul_smul, MatrixLinearNs370.abs_eq_lem_178, MatrixLinearNs370.abs_eq_lem_178]
  congr 1
  funext α
  rw [MatrixLinearNs370.abs_eq_lem_178, MatrixLinearNs370.abs_eq_lem_178]
  congr 1
  funext j
  rw [smul_comm (g * matrix_linear_prop_lem_30 m Z), smul_comm (matrix_linear_prop_lem_30 m _), line α j]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end
