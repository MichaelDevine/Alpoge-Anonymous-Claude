module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs826

section ConvexMeasureNs1594
variable {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {Γ T : Type}

def IsMatrixEqPred40 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) ((x i).step (α i))

theorem convex_measure_prop_lem_798 {N' : ConvexMeasureNs826.{0} K} (φ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170)
    (h : ∀ A : N.Sub Unit, matrixLinearDef_900 (M := N') (φ.app Unit A) = matrixLinearDef_900 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (IsMatrixEqPred40 t x α) = IsMatrixEqPred40 t (fun i => matrix_linear_prop_lem_2170 φ h (x i)) α := by
  simp only [IsMatrixEqPred40, convex_measure_eq_lem_2530, φ.matrix_linear_mem_lem_858, convex_measure_eq_lem_6416]

def IsMatrixEqZeroPred8 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => x (σ g (a i))) α) = matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => x (a i)) α)

theorem convex_measure_eq_lem_4188 {x : T → N.F} {σ : Γ → T → T} (inv : IsMatrixEqZeroPred8 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.ConvexMeasureGenNs (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), matrixLinearDef_900 (M := N) (ψ.app ι A) = matrixLinearDef_900 A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := artin_galois_eq_lem_14 N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, FilteredRingGrading.convex_measure_ne_zero_lem_168]) (by simp [r, hσ, FilteredRingGrading.convex_measure_ne_zero_lem_168]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem convex_measure_exists_lem_480 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : IsMatrixEqZeroPred8 x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : ConvexMeasureNs826.{0} K) (φ : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), matrixLinearDef_900 (M := N) (φ.app ι S) = matrixLinearDef_900 S) (a : ConvexMeasureNs1594 Γ M₀) (x₀ : T → M₀.F),
      M₀.mass_2 = N.mass_2 ∧ (∀ τ, matrix_linear_prop_lem_2170 φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.convexMeasureDef_370 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.convex_measure_iff_lem_228 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => convex_measure_eq_lem_1350 (N.convexMeasureDef_748 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.convex_measure_iff_lem_78 𝒰).2 (N.convex_measure_exists_lem_152 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).ConvexMeasureGenNs (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => convex_measure_eq_lem_3176 <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← convex_measure_eq_lem_6416 _ (hφ Unit), hx₀]⟩
  have inv₀ : IsMatrixEqZeroPred8 x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, convex_measure_prop_lem_798 _ (hφ Unit), convex_measure_prop_lem_798 _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (convex_measure_eq_lem_3730 _ (hφ Unit)).injective (by rw [hx₀, ho, ConvexMeasureNs826.convex_measure_eq_zero_lem_734])
  choose ψ hψ hlg using convex_measure_eq_lem_4188 inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.convexMeasureDef_748 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => FilteredRingGrading.ext (funext (hψ g τ))⟩
  · refine convex_measure_prop_lem_232 (ψ 1) (ψ := .polynomial_rings_eq_lem_6 _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_188]
  · refine convex_measure_prop_lem_232 (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, hψ, hψ, hψ, mul]
end ConvexMeasureNs1594

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := ArtinGaloisStruct14 p ⊕ {φ : PolynomialRingsNs232 p // MatrixLinearNs2146 p φ}

theorem zmod_iff_lem_62 (g : MatrixLinearNs2728 p) {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : MatrixLinearNs2146 p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem convex_measure_iff_of_zmod_lem {c : ZMod p} (hc : c ≠ 0) {φ : PolynomialRingsNs232 p} : MatrixLinearNs2146 p (c • φ) ↔ MatrixLinearNs2146 p φ := by
  simp only [MatrixLinearNs2146, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem convex_measure_eq_lem_5268 (i : ℕ) : MatrixLinearNs2146 p (IsZmodEventuallyPred p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [IsZmodEventuallyPred, e] using LinearMap.congr_fun h (e p i)
  · simp [IsZmodEventuallyPred, e, hn.ne]
theorem core_arithmetic_eq_lem_8044 : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := by
  refine ⟨fun h => ?_, ((convex_measure_eq_lem_5268 (p := p) 0).2.and (convex_measure_eq_lem_5268 (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [IsZmodEventuallyPred, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : MatrixLinearNs2728 p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, zmod_iff_lem_62 g φ.2⟩

structure ConvexMeasureNs1300 {N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (F : ArtinGaloisStruct14 p → N.F) (H : PolynomialRingsNs232 p → N.F) : Prop where
  integral_ne_zero_lem_4 : F 0 = 0
  inv : IsMatrixEqZeroPred8 (Sum.elim F fun φ => H φ.1) Tag.move
  convex_measure_eq_lem_2454 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  convex_measure_ne_zero_lem_106 : ∀ (c : ZMod p) φ, c ≠ 0 → MatrixLinearNs2146 p φ → H (c • φ) = H φ
  mean : (F (e p 0)).integrable_integral_eq_of_tendsto_lem = 0
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (F (e p 0)) (H (IsZmodEventuallyPred p 0))
  prop_fld_870 : tensorLiouvilleDef_126 (F (e p 0)) (F (e p 1)) = 0
  prop_fld_1788 : tensorLiouvilleDef_126 (F (e p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  prop_fld_784 : tensorLiouvilleDef_126 (H (IsZmodEventuallyPred p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  convex_measure_eq_of_lin_indep_zmod_lem_2 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  prop_fld_2308 : H (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) ⊞₂ H (IsZmodEventuallyPred p 1) = H (IsZmodEventuallyPred p 0) ⊞₂ H (IsZmodEventuallyPred p 1)

open Classical in
theorem ConvexMeasureNs1300.convex_measure_ne_zero_lem_190 {N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (hN : N.mass_2 = 1) {F : ArtinGaloisStruct14 p → N.F} {H : PolynomialRingsNs232 p → N.F}
    (h : ConvexMeasureNs1300 F H) : ∃ Z : ConvexMeasureNs198 p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, MatrixLinearNs2146 p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := convex_measure_exists_lem_480 (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.integral_ne_zero_lem_4
  let H₀ : PolynomialRingsNs232 p → M₀.F := fun φ => if hφ : MatrixLinearNs2146 p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have h_step_hyp_51770 : ∀ {φ} (hφ : MatrixLinearNs2146 p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, matrix_linear_prop_lem_2170 ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, MatrixLinearNs2146 p φ → matrix_linear_prop_lem_2170 ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [h_step_hyp_51770 hφ, hx]; rfl
  have inj := (convex_measure_eq_lem_3730 ι (hι Unit)).injective
  have e₀ := convex_measure_eq_lem_5268 (p := p) 0
  have e₁ := convex_measure_eq_lem_5268 (p := p) 1
  let X : ConvexMeasureNs34 a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      prop_fld_178 := fun g d _ => move g _
      prop_fld_2368 := fun g φ hφ => by rw [h_step_hyp_51770 hφ, h_step_hyp_51770 (zmod_iff_lem_62 g hφ), move]; rfl
      convex_measure_eq_lem_2454 := fun c d hc => inj (by rw [hF, hF, h.convex_measure_eq_lem_2454 c d hc])
      convex_measure_ne_zero_lem_106 := fun c φ hc => by
        by_cases hφ : MatrixLinearNs2146 p φ
        · exact inj (by rw [hH hφ, hH ((convex_measure_iff_of_zmod_lem hc).2 hφ), h.convex_measure_ne_zero_lem_106 c φ hc hφ])
        · simp only [H₀, convex_measure_iff_of_zmod_lem hc, hφ, dite_false]
      mean := by rw [← ConvexMeasureNs826.convex_measure_iff_lem_26 ι (hι Unit), hF, h.mean]
      matrix_linear_eq_lem_3368 := by rw [← convex_measure_iff_lem_266 ι (hι Unit), hF, hH e₀]; exact h.matrix_linear_eq_lem_3368
      prop_fld_870 := by rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 ι (hι Unit), hF, hF, h.prop_fld_870]
      prop_fld_1788 := by rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 ι (hι Unit), hF, hH e₁, h.prop_fld_1788]
      prop_fld_784 := by rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 ι (hι Unit), hH e₀, hH e₁, h.prop_fld_784]
      convex_measure_eq_of_lin_indep_zmod_lem_2 := inj (by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1150, hF, h.convex_measure_eq_of_lin_indep_zmod_lem_2])
      prop_fld_2308 := inj (by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1150, hH e₀, hH e₁, hH core_arithmetic_eq_lem_8044, h.prop_fld_2308]) }
  obtain ⟨B⟩ := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_ne_zero_lem_190 (mass.trans hN) X
  let Z : ConvexMeasureNs198 p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.convex_measure_eq_lem_380 hd).trans (hF d), fun φ hφ => (Z.zmod_ne_zero_lem_2 hφ).trans (hH hφ)⟩

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
