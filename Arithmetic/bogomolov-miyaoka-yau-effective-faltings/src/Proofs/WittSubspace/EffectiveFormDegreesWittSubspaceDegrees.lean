module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyPred106
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.EffectiveForm

abbrev WittSubspaceDegreesNs (ζ φ : Type) : Type :=
  (φ × Bool) × Bool ⊕ (φ × Bool) × Bool × ζ ⊕ (φ × Bool) ⊕ (φ × Bool) ⊕ Fin 3

abbrev WittSubspaceDegreesNs14 (ι φ : Type) : Type := ι ⊕ φ ⊕ (φ × Bool) × Bool ⊕ Fin 2

namespace WittSubspaceDegreesNs
variable {ζ φ : Type}

abbrev wittSubspaceDef_704 (f : φ × Bool) (s : Bool) : WittSubspaceDegreesNs ζ φ := .inl (f, s)
abbrev wittSubspaceDef_114 (f : φ × Bool) (s : Bool) (i : ζ) : WittSubspaceDegreesNs ζ φ := .inr (.inl (f, s, i))
abbrev wittSubspaceDef_154 (f : φ × Bool) : WittSubspaceDegreesNs ζ φ := .inr (.inr (.inl f))
abbrev wittSubspaceDef_738 (f : φ × Bool) : WittSubspaceDegreesNs ζ φ := .inr (.inr (.inr (.inl f)))
abbrev wittSubspaceDef_766 : WittSubspaceDegreesNs ζ φ := .inr (.inr (.inr (.inr 0)))
abbrev wittSubspaceDef_718 : WittSubspaceDegreesNs ζ φ := .inr (.inr (.inr (.inr 1)))
abbrev wittSubspaceDef_146 : WittSubspaceDegreesNs ζ φ := .inr (.inr (.inr (.inr 2)))

end WittSubspaceDegreesNs

namespace WittSubspaceDegreesNs14
variable {ι φ : Type}

abbrev wittSubspaceDef_678 (l : ι) : WittSubspaceDegreesNs14 ι φ := .inl l
abbrev wittSubspaceDef_210 (f : φ) : WittSubspaceDegreesNs14 ι φ := .inr (.inl f)
abbrev polynomialRingsDef_870 (f : φ × Bool) (s : Bool) : WittSubspaceDegreesNs14 ι φ := .inr (.inr (.inl (f, s)))
abbrev wittSubspaceDef_234 : WittSubspaceDegreesNs14 ι φ := .inr (.inr (.inr 0))
abbrev mvpolyPolyDef_378 : WittSubspaceDegreesNs14 ι φ := .inr (.inr (.inr 1))

end WittSubspaceDegreesNs14

open WittSubspaceDegreesNs WittSubspaceDegreesNs14

variable {ι ζ φ : Type} [Fintype φ]

def mvpolyPolySumDef_12 (A : ℕ) : MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ :=
  ∑ f : φ × Bool, X (.inl (wittSubspaceDef_154 f)) * X (.inl (wittSubspaceDef_704 f true)) ^ A * X (.inr (wittSubspaceDef_210 f.1))

abbrev MvpolyPolyAbsStruct46 (ζ φ : Type) : Type :=
  φ ⊕ (φ × Bool) × Bool ⊕ Bool ⊕ (φ × Bool) × Bool × ζ ⊕ Unit

def mvpolyPolyAbsDef_16 (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    MvpolyPolyAbsStruct46 ζ φ → MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ
  | .inl f => X (.inr (wittSubspaceDef_210 f)) * X (.inr (wittSubspaceDef_678 (β f))) - 1
  | .inr (.inl q) => X (.inl (wittSubspaceDef_704 q.1 q.2)) * X (.inr (polynomialRingsDef_870 q.1 q.2)) - 1
  | .inr (.inr (.inl false)) => X (.inl wittSubspaceDef_718) * X (.inr wittSubspaceDef_234) - 1
  | .inr (.inr (.inl true)) => X (.inr mvpolyPolyDef_378) * mvpolyPolySumDef_12 A - 1
  | .inr (.inr (.inr (.inl q))) => X (.inl (wittSubspaceDef_114 q.1 q.2.1 q.2.2)) -
      X (.inl (wittSubspaceDef_704 q.1 q.2.1)) * X (.inr (wittSubspaceDef_678 (z q.1.1 q.2.2)))
  | .inr (.inr (.inr (.inr _))) => X (.inl wittSubspaceDef_718) * mvpolyPolySumDef_12 A - X (.inl wittSubspaceDef_766) *
      (∑ f : φ × Bool, X (.inl (wittSubspaceDef_738 f)) * X (.inl (wittSubspaceDef_704 f false)) ^ A *
        X (.inr (wittSubspaceDef_210 f.1)) + X (.inl wittSubspaceDef_146) * mvpolyPolySumDef_12 A)

def mvpolyPolyMvpolyDef_188 (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    Set (MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ) :=
  rename (fun l => Sum.inr (wittSubspaceDef_678 l)) '' S ∪ Set.range (mvpolyPolyAbsDef_16 z β A)

theorem ideal_iff_of_mvpoly_poly_lem_12 {σ R : Type} [CommRing R] (T : Set (MvPolynomial σ ℤ)) (x : σ → R) :
    IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span T) x ↔ IsWittMvpolyPolyEqZeroPred2 T x := by
  refine ⟨fun h q hq => h q (Ideal.subset_span hq), fun h q hq => ?_⟩
  have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    Ideal.span_le.2 fun q hq => (RingHom.mem_ker).2 (h q hq)
  exact (RingHom.mem_ker).1 (hle hq)

theorem witt_subspace_iff_of_mvpoly_poly_lem_8 {R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} (x : WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ → R) :
    IsWittMvpolyPolyEqZeroPred2 (mvpolyPolyMvpolyDef_188 S z β A) x ↔
      IsWittMvpolyPolyEqZeroPred2 S (fun l => x (.inr (wittSubspaceDef_678 l))) ∧ ∀ r, aeval x (mvpolyPolyAbsDef_16 z β A r) = 0 := by
  refine ⟨fun h => ⟨fun q hq => ?_, fun r => h _ (Or.inr ⟨r, rfl⟩)⟩, ?_⟩
  · have := h _ (Or.inl ⟨q, hq, rfl⟩)
    rwa [aeval_rename] at this
  · rintro ⟨hS, hr⟩ _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
    · rw [aeval_rename]
      exact hS q hq
    · exact hr r

theorem witt_subspace_prop_of_mvpoly_poly_lem_22 {F : Type} [Field F] [NumberField F] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} {t : ι → F} (hS : IsWittMvpolyPolyEqZeroPred2 S t) (hβ : ∀ f, t (β f) ≠ 0)
    {n : φ × Bool → Bool → 𝓞 F} {w : φ × Bool → Bool → ζ → 𝓞 F} {y c : φ × Bool → 𝓞 F}
    {U M μ : 𝓞 F} {Θ : F} (hn : ∀ f s, n f s ≠ 0)
    (hw : ∀ f s i, (w f s i : F) = n f s * t (z f.1 i))
    (hM : M ≠ 0) (hΘ : Θ = ∑ f, (y f : F) * n f true ^ A / t (β f.1)) (h_le_hyp_6660 : Θ ≠ 0)
    (hrel : (M : F) * Θ = U * (∑ f, (c f : F) * n f false ^ A / t (β f.1) + μ * Θ)) :
    IsWittMvpolyPolyEqZeroPred2 (mvpolyPolyMvpolyDef_188 S z β A)
      (Sum.elim (fun l : WittSubspaceDegreesNs ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹])) := by
  have core_arithmetic_le_lem_1142 : ∀ f s, (n f s : F) ≠ 0 := fun f s => by exact_mod_cast hn f s
  have prop_fld_1538 : (M : F) ≠ 0 := by exact_mod_cast hM
  refine (witt_subspace_iff_of_mvpoly_poly_lem_8 _).2 ⟨hS, ?_⟩
  have hθ : aeval (Sum.elim (fun l : WittSubspaceDegreesNs ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹]))
      (mvpolyPolySumDef_12 A : MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ) = Θ := by
    simp [mvpolyPolySumDef_12, hΘ, div_eq_mul_inv]
  rintro (f | q | (_ | _) | q | _) <;>
    simp only [mvpolyPolyAbsDef_16, map_sub, map_add, map_mul, map_one, aeval_X, hθ]
  · simp [hβ]
  · simp [core_arithmetic_le_lem_1142]
  · simp [prop_fld_1538]
  · simp [h_le_hyp_6660]
  · simp [hw]
  · rw [sub_eq_zero]
    simpa [map_sum, div_eq_mul_inv] using hrel

section degrees
variable {p : ℕ} {L K : Type} [Field K]

private theorem coeff_eq_lem_426 (l : L) :
    (threeSiteGhzOrWittVar p (fun _ : L => 2) K l).coeff 0 = X (⟨(l, 0), two_pos⟩ : ConvexMeasureNs106 fun _ : L => 2) := by
  simp [threeSiteGhzOrWittVar]
  rfl

private def wittMvpolyPolyDef_44 (p : ℕ) (K : Type) [Field K] (l : L) : CoreArithmeticNs16 K fun _ : L => 2 :=
  (threeSiteGhzOrWittVar p (fun _ : L => 2) K l).coeff 0 ^ p

private theorem artin_galois_eq_lem_1330 [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p L S)
    (l : L) : ev K _ x (wittMvpolyPolyDef_44 p K l) = (x l).coeff 0 ^ p := by
  rw [wittMvpolyPolyDef_44, map_pow, coeff_eq_lem_426]
  exact congrArg (· ^ p) (aeval_X _ _)

private theorem artin_galois_ne_zero_lem_418 [Fact p.Prime] (ω : L → ℝ) (l : L) :
    wittMvpolyPolyDef_44 p K l ∈ IsSubmoduleAbsLePred p (fun _ : L => 2) K ω (ω l) := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have core_arithmetic_eq_lem_15176 : a ∈ (X (⟨(l, 0), two_pos⟩ : ConvexMeasureNs106 fun _ : L => 2) ^ p : CoreArithmeticNs16 K fun _ : L => 2).support := by
    rwa [wittMvpolyPolyDef_44, coeff_eq_lem_426] at ha
  rw [support_X_pow] at core_arithmetic_eq_lem_15176
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finset.mem_singleton.1 core_arithmetic_eq_lem_15176]
  unfold deg_ne_lem
  erw [Finsupp.weight_single]
  simp only [val_iff_lem_160, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp
  ring

private theorem witt_subspace_mem_of_prime_lem_38 [Fact p.Prime] {ω : L → ℝ} {s γ : ℝ} (h : ∀ l, ω l ≤ s)
    {Q : CoreArithmeticNs16 K fun _ : L => 2} (hQ : Q ∈ submoduleAbsDef_16 p (fun _ : L => 2) K 1 γ) :
    Q ∈ IsSubmoduleAbsLePred p (fun _ : L => 2) K ω (s * γ) := by
  refine supp_iff_lem_50.2 fun a ha => (sum_le_lem_1482 h a).trans_eq ?_
  rw [← supp_iff_lem_32.1 hQ a ha, deg_ne_lem, deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, Pi.one_apply]; ring

private theorem matrix_linear_mem_lem_974 [Fact p.Prime] {ω : L → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K fun _ : L => 2}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : L => 2) K ω γ) (h : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p (fun _ : L => 2) K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

end degrees

private def injDef_20 (f : φ × Bool) (s : Bool) : Option ζ → WittSubspaceDegreesNs ζ φ :=
  fun o => o.elim (wittSubspaceDef_704 f s) (wittSubspaceDef_114 f s)

omit [Fintype φ] in
private theorem inj_prop_lem_182 (f : φ × Bool) (s : Bool) :
    Function.Injective (injDef_20 (ζ := ζ) f s) := by
  rintro (_ | i) (_ | j) h <;> simp_all [injDef_20]

private theorem coeff_ne_zero_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {a b : WittVector p S} (h : a * b = 1) : a.coeff 0 ≠ 0 := by
  intro h0
  have := congrArg (fun c : WittVector p S => c.coeff 0) h
  simp [WittVector.mul_coeff_zero, h0] at this

open MatrixLinearNs370 (AlgClosureLoc6) in
theorem ideal_prop_of_mvpoly_poly_lem_4 [Finite ζ] (core_arithmetic_eq_lem_14920 : PolynomialRingsNs54) {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {k : ℕ} (h_step_hyp_44314 : IsPrimeCoeffMvpolyExistsPred (Ideal.span S) z β k) {k' : ℕ}
    {τ : WittSubspaceDegreesNs ζ φ → ℝ} {s γ : ℝ} (hk' : 2 * k + 3 ≤ k')
    (h_mem_hyp_4058 : ∀ f, τ (wittSubspaceDef_704 f true) ≤ s ∧ ∀ i, τ (wittSubspaceDef_114 f true i) ≤ s)
    (h_step_hyp_19646 : ∀ f, τ wittSubspaceDef_718 + τ (wittSubspaceDef_154 f) + 2 * k * s ≤ γ) :
    IsPrimeMvpolyPolyExistsPred (Ideal.span (mvpolyPolyMvpolyDef_188 S z β (2 * k))) wittSubspaceDef_766 k' τ γ := by
  intro p _ hp x₀ hx₀
  classical
  have := Fintype.ofFinite ζ
  have val_fld_5316 : IsMvpolyPolyLogHeightExistsPred p (AlgClosureLoc6 p) 2 := (core_arithmetic_eq_lem_14920 p (AlgClosureLoc6 p) 2).2.2.2.2
  have h_step_hyp_21922 : InjStruct36 p (AlgClosureLoc6 p) 2 := (core_arithmetic_eq_lem_14920 p (AlgClosureLoc6 p) 2).2.2.2.1
  let logFinPlaceDef : WittVector p (AlgClosureLoc6 p) →+* AlgClosureLoc6 p := (frobenius (AlgClosureLoc6 p) p).comp WittVector.constantCoeff
  have hbw : ∀ a, logFinPlaceDef a = a.coeff 0 ^ p := fun a => by
    simp [logFinPlaceDef, frobenius_def, WittVector.constantCoeff_apply]
  have hθ : ∀ x : ArtinGaloisNs1088 p (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) (AlgClosureLoc6 p), aeval x (mvpolyPolySumDef_12 (2 * k)) =
      ∑ f : φ × Bool, x (.inl (wittSubspaceDef_154 f)) * x (.inl (wittSubspaceDef_704 f true)) ^ (2 * k) *
        x (.inr (wittSubspaceDef_210 f.1)) := fun x => by
    simp [mvpolyPolySumDef_12]
  have h_step_hyp_52744 : ∀ x : ArtinGaloisNs1088 p (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) (AlgClosureLoc6 p),
      IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span (mvpolyPolyMvpolyDef_188 S z β (2 * k))) x →
      IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span S) (fun l => x (.inr (wittSubspaceDef_678 l))) ∧
      (∀ f s, x (.inl (wittSubspaceDef_704 f s)) * x (.inr (polynomialRingsDef_870 f s)) = 1) ∧
      (∀ f, x (.inr (wittSubspaceDef_210 f)) * x (.inr (wittSubspaceDef_678 (β f))) = 1) ∧
      (∀ f s i, x (.inl (wittSubspaceDef_114 f s i)) =
        x (.inl (wittSubspaceDef_704 f s)) * x (.inr (wittSubspaceDef_678 (z f.1 i)))) ∧
      x (.inl wittSubspaceDef_718) * x (.inr wittSubspaceDef_234) = 1 ∧
      x (.inr mvpolyPolyDef_378) * aeval x (mvpolyPolySumDef_12 (2 * k)) = 1 ∧
      x (.inl wittSubspaceDef_718) * aeval x (mvpolyPolySumDef_12 (2 * k)) = x (.inl wittSubspaceDef_766) *
        (∑ f : φ × Bool, x (.inl (wittSubspaceDef_738 f)) * x (.inl (wittSubspaceDef_704 f false)) ^ (2 * k) *
          x (.inr (wittSubspaceDef_210 f.1)) + x (.inl wittSubspaceDef_146) * aeval x (mvpolyPolySumDef_12 (2 * k))) := by
    intro x hx
    obtain ⟨hS, h⟩ := (witt_subspace_iff_of_mvpoly_poly_lem_8 x).1 ((ideal_iff_of_mvpoly_poly_lem_12 _ x).1 hx)
    refine ⟨(ideal_iff_of_mvpoly_poly_lem_12 _ _).2 hS, fun f s => ?_, fun f => ?_, fun f s i => ?_, ?_, ?_, ?_⟩
    · simpa [mvpolyPolyAbsDef_16, sub_eq_zero] using h (.inr (.inl (f, s)))
    · simpa [mvpolyPolyAbsDef_16, sub_eq_zero] using h (.inl f)
    · simpa [mvpolyPolyAbsDef_16, sub_eq_zero] using h (.inr (.inr (.inr (.inl (f, s, i)))))
    · simpa [mvpolyPolyAbsDef_16, sub_eq_zero] using h (.inr (.inr (.inl false)))
    · simpa [mvpolyPolyAbsDef_16, sub_eq_zero] using h (.inr (.inr (.inl true)))
    · simpa [mvpolyPolyAbsDef_16, sub_eq_zero] using h (.inr (.inr (.inr (.inr ()))))
  have hβ : ∀ x : ArtinGaloisNs1088 p (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) (AlgClosureLoc6 p),
      IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span (mvpolyPolyMvpolyDef_188 S z β (2 * k))) x →
      ∀ f, (x (.inr (wittSubspaceDef_678 (β f)))).coeff 0 ≠ 0 := fun x hx f =>
    coeff_ne_zero_of_witt_prime_lem ((mul_comm _ _).trans ((h_step_hyp_52744 x hx).2.2.1 f))
  have hkp : k < p := by omega
  obtain ⟨R, h_deg_hyp_20, h_ne_zero_hyp_1972, h_step_hyp_51082⟩ := h_step_hyp_44314 p hkp _ (h_step_hyp_52744 x₀ hx₀).1 (hβ x₀ hx₀)
  choose R' h_eq_hyp_4678 h_step_hyp_54328 h_step_hyp_24046 using fun f => val_fld_5316 k (R f) two_pos (h_deg_hyp_20 f)
  let Q : φ × Bool → Bool → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : WittSubspaceDegreesNs ζ φ => 2 :=
    fun f s => pull p (AlgClosureLoc6 p) 2 (injDef_20 f s) (R' f.1)
  have h_step_hyp_20682 : ∀ x : ArtinGaloisNs1088 p (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) (AlgClosureLoc6 p),
      IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span (mvpolyPolyMvpolyDef_188 S z β (2 * k))) x → ∀ f s,
      ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (Q f s) =
        logFinPlaceDef (x (.inl (wittSubspaceDef_704 f s))) ^ (2 * k) * logFinPlaceDef (x (.inr (wittSubspaceDef_210 f.1))) *
          mvpolyPolyDef_66 p z β R (fun l => x (.inr (wittSubspaceDef_678 l))) f.1 := by
    intro x hx f s
    obtain ⟨-, hden, h_le_hyp_8330, mvpoly_poly_tot_deg_le_lem_206, -⟩ := h_step_hyp_52744 x hx
    have hb := congrArg logFinPlaceDef (h_le_hyp_8330 f.1)
    rw [map_mul, map_one] at hb
    have h1 := (h_step_hyp_21922 _ (inj_prop_lem_182 (ζ := ζ) f s)).2.2.1 (AlgClosureLoc6 p)
      (fun l => x (.inl l)) (R' f.1)
    have h2 := h_step_hyp_24046 f.1 (AlgClosureLoc6 p) ((fun l => x (.inl l)) ∘ injDef_20 f s)
      (fun i => x (.inr (wittSubspaceDef_678 (z f.1 i)))) (coeff_ne_zero_of_witt_prime_lem (hden f s)) (mvpoly_poly_tot_deg_le_lem_206 f s)
    have h_step_hyp_41612 : ∀ c b t e : AlgClosureLoc6 p, b * t = 1 → c * e = c * b * (t * e) := fun c b t e h => by
      linear_combination (-(c * e)) * h
    change ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (pull p (AlgClosureLoc6 p) 2 (injDef_20 f s) (R' f.1)) = _
    rw [h1, h2, mvpolyPolyDef_66, show p ^ (2 - 1) = p by norm_num]
    simp only [hbw] at hb ⊢
    exact h_step_hyp_41612 _ _ _ _ hb
  obtain ⟨f₀⟩ : Nonempty φ := by
    by_contra hφ
    rw [not_nonempty_iff] at hφ
    have h := (h_step_hyp_52744 x₀ hx₀).2.2.2.2.2.1
    simp [hθ] at h
  have hsum : ∀ x : ArtinGaloisNs1088 p (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) (AlgClosureLoc6 p),
      IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span (mvpolyPolyMvpolyDef_188 S z β (2 * k))) x →
      ∀ (c : φ × Bool → WittSubspaceDegreesNs ζ φ) (s : Bool),
      ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (∑ f, wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) (c f) * Q f s) =
        (∑ f : φ × Bool, logFinPlaceDef (x (.inl (c f))) * logFinPlaceDef (x (.inl (wittSubspaceDef_704 f s))) ^ (2 * k) *
          logFinPlaceDef (x (.inr (wittSubspaceDef_210 f.1)))) *
          mvpolyPolyDef_66 p z β R (fun l => x (.inr (wittSubspaceDef_678 l))) f₀ := by
    intro x hx c s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, artin_galois_eq_lem_1330, ← hbw, h_step_hyp_20682 x hx f s,
      h_step_hyp_51082 _ (h_step_hyp_52744 x hx).1 (hβ x hx) f.1 f₀]
    ring
  have h_step_hyp_8056 : ∀ x : ArtinGaloisNs1088 p (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) (AlgClosureLoc6 p),
      logFinPlaceDef (aeval x (mvpolyPolySumDef_12 (2 * k))) = ∑ f : φ × Bool, logFinPlaceDef (x (.inl (wittSubspaceDef_154 f))) *
        logFinPlaceDef (x (.inl (wittSubspaceDef_704 f true))) ^ (2 * k) * logFinPlaceDef (x (.inr (wittSubspaceDef_210 f.1))) := fun x => by
    rw [hθ]
    simp only [map_sum, map_mul, map_pow]
  have h_mem_hyp_4282 : ∀ f, Q f true ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) τ (s * ((2 * k : ℕ) : ℝ)) := fun f =>
    (h_step_hyp_21922 _ (inj_prop_lem_182 f true)).1 τ _ _ (witt_subspace_mem_of_prime_lem_38 (fun o => by
      cases o with
      | none => exact (h_mem_hyp_4058 f).1
      | some i => exact (h_mem_hyp_4058 f).2 i) (h_eq_hyp_4678 f.1))
  have h_le_hyp_656 : ∀ f s, Q f s ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    (h_step_hyp_21922 _ (inj_prop_lem_182 f s)).1 1 _ _ (witt_subspace_mem_of_prime_lem_38 (fun _ => le_rfl) (h_eq_hyp_4678 f.1))
  have h_le_hyp_1226 : (2 * k + 3 : ℝ) ≤ k' := by exact_mod_cast hk'
  have IsPolyCoeffNatDegLePred6 : ∀ f s, wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) (wittSubspaceDef_154 f) * Q f s ∈
      IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (1 + 1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 1 _) (h_le_hyp_656 f s)
  refine ⟨wittMvpolyPolyDef_44 p _ wittSubspaceDef_718 * ∑ f, wittMvpolyPolyDef_44 p _ (wittSubspaceDef_154 f) * Q f true,
    ∑ f, wittMvpolyPolyDef_44 p _ (wittSubspaceDef_738 f) * Q f false +
      wittMvpolyPolyDef_44 p _ wittSubspaceDef_146 * ∑ f, wittMvpolyPolyDef_44 p _ (wittSubspaceDef_154 f) * Q f true, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 τ _)
      (witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 τ _) (h_mem_hyp_4282 f))) ?_
    have := h_step_hyp_19646 f
    push_cast
    linarith
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 1 _) (IsPolyCoeffNatDegLePred6 f true)) ?_
    push_cast
    simp only [Pi.one_apply]
    linarith
  · refine add_mem (Submodule.sum_mem _ fun f _ =>
      matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 1 _) (h_le_hyp_656 f false)) ?_) ?_
    · push_cast
      simp only [Pi.one_apply]
      linarith
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ =>
        matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 1 _) (IsPolyCoeffNatDegLePred6 f true)) ?_
      push_cast
      simp only [Pi.one_apply]
      linarith
  · obtain ⟨-, -, -, -, absDef_164, hinv, -⟩ := h_step_hyp_52744 x₀ hx₀
    have hM := congrArg logFinPlaceDef absDef_164
    have hΘ := congrArg logFinPlaceDef hinv
    rw [map_mul, map_one] at hM hΘ
    rw [h_step_hyp_8056] at hΘ
    rw [map_mul, artin_galois_eq_lem_1330, ← hbw, hsum x₀ hx₀]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hM)
      (mul_ne_zero (right_ne_zero_of_mul_eq_one hΘ) (h_ne_zero_hyp_1972 f₀))
  · intro x hx
    have hrel := congrArg logFinPlaceDef (h_step_hyp_52744 x hx).2.2.2.2.2.2
    simp only [map_mul, map_add, map_sum, map_pow, h_step_hyp_8056] at hrel
    rw [map_mul, map_add, map_mul, artin_galois_eq_lem_1330, artin_galois_eq_lem_1330, ← hbw, ← hbw, ← hbw,
      hsum x hx, hsum x hx]
    linear_combination mvpolyPolyDef_66 p z β R (fun l => x (.inr (wittSubspaceDef_678 l))) f₀ * hrel

section sizes
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

omit [Fintype φ]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

private theorem mvpoly_poly_eq_lem_34 : Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.2.1 1 (by norm_num)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_916 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (combinatorics_graph_eq_lem_6106 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((combinatorics_graph_eq_lem_6106 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_poly_prop_lem_394 (a b c : σ) (A : ℕ) :
    Bounded2 (A + 2) (X a * X b ^ A * X c : MvPolynomial σ ℤ) := by
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 a)
    ((combinatorics_graph_eq_lem_6106 σ σ 1 1 (X b) (X b)).2.2.2.2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 b) A)) (mvpoly_poly_inj_le_lem_8 c)
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {τ : Type} [Fintype τ] (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i, Bounded2 g (f i)) : Bounded2 (g + Fintype.card τ) (∑ i, f i) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f (fun i _ => hf i) |>.1

end sizes

theorem witt_subspace_prop_of_mvpoly_poly_lem_222 {S : Set (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι}
    {A g g' : ℕ} (hS : IsMvpolyPolyMvpolyMemPred g S) (hg : g ≤ g')
    (hA : A + Fintype.card (φ × Bool) + 6 ≤ g') : IsMvpolyPolyMvpolyMemPred g' (mvpolyPolyMvpolyDef_188 S z β A) := by
  set c := Fintype.card (φ × Bool)
  have hθ : Bounded2 (A + 2 + c)
      (mvpolyPolySumDef_12 A : MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ) :=
    card_sum_mem_of_mvpoly_poly_lem_10 _ fun _ => mvpoly_poly_prop_lem_394 _ _ _ A
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ a b : WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ, Bounded2 2 (X a * X b : MvPolynomial _ ℤ) :=
    fun a b => polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 a) (mvpoly_poly_inj_le_lem_8 b)
  have hunit : ∀ a b : WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ,
      Bounded2 g' (X a * X b - 1 : MvPolynomial _ ℤ) := fun a b =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (mvpoly_poly_tot_deg_le_lem_206 a b) (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) mvpoly_poly_eq_lem_34))
  rintro _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hg ((combinatorics_graph_eq_lem_6106 ι _ g g q q).2.2.2.2.2.2.2.2.2.1 (hS q hq) _)
  rcases r with f | q | (_ | _) | q | _
  · exact hunit _ _
  · exact hunit _ _
  · exact hunit _ _
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) hθ)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) mvpoly_poly_eq_lem_34))
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _))
      (mvpoly_poly_tot_deg_le_lem_206 _ _))
  · have hsum : Bounded2 (A + 2 + c) (∑ f : φ × Bool, X (.inl (wittSubspaceDef_738 f)) *
        X (.inl (wittSubspaceDef_704 f false)) ^ A * X (.inr (wittSubspaceDef_210 f.1)) :
          MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ) :=
      card_sum_mem_of_mvpoly_poly_lem_10 _ fun _ => mvpoly_poly_prop_lem_394 _ _ _ A
    have h_eq_hyp_9392 : Bounded2 (1 + (A + 2 + c)) (X (.inl wittSubspaceDef_146) * mvpolyPolySumDef_12 A :
        MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ) := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) hθ
    have core_arithmetic_prop_lem_2620 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (show A + 2 + c ≤ 1 + (A + 2 + c) by omega) hsum) h_eq_hyp_9392
    have hU := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (σ := WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) (.inl wittSubspaceDef_766)) core_arithmetic_prop_lem_2620
    have hM : Bounded2 (1 + (A + 2 + c)) (X (.inl wittSubspaceDef_718) * mvpolyPolySumDef_12 A :
        MvPolynomial (WittSubspaceDegreesNs ζ φ ⊕ WittSubspaceDegreesNs14 ι φ) ℤ) := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) hθ
    have h := polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (show 1 + (A + 2 + c) ≤ 1 + (1 + (A + 2 + c) + 1) by omega)
      hM) hU
    simp only [mvpolyPolyAbsDef_16]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h

omit [Fintype φ] in
theorem card_eq_lem_470 [Fintype ι] [Fintype ζ] [Fintype φ] :
    Fintype.card (WittSubspaceDegreesNs ζ φ) + Fintype.card (WittSubspaceDegreesNs14 ι φ) =
      13 * Fintype.card φ + 4 * Fintype.card φ * Fintype.card ζ + Fintype.card ι + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end Arithmetic2.CurveReduction.EffectiveForm
