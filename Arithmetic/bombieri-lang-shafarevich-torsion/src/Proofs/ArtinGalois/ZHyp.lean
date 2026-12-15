import Mathlib
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z

open PolynomialRingsNs360 (IsPolynomialRingsExistsPred266 IsCM mvpolyPolyDef_1024 AlgebraicNumbers)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev CoreArithmeticNs212 (β : Type) : Type := hyp.Germ β

def artinGaloisDef_1336 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : CoreArithmeticNs212 A →+* CoreArithmeticNs212 B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def artinGaloisDef_494 : ℂ →+* CoreArithmeticNs212 ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def artinGaloisDef_308 {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → CoreArithmeticNs212 ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : CoreArithmeticNs212 ℂ)

def artinGaloisDef_1600 (K0 : IntermediateField ℚ ℂ) (s : Set (CoreArithmeticNs212 ℂ)) : ℕ∞ :=
  letI : Algebra K0 (CoreArithmeticNs212 ℂ) := (artinGaloisDef_494.comp (algebraMap K0 ℂ)).toAlgebra
  TensorLiouvilleNs66.artinGaloisDef_56 K0 s

def mvpolyPolyDef_840 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def InjStruct62 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (artinGaloisDef_1336 f)

def ArtinGaloisStruct400 : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (CoreArithmeticNs212 C)

def ArtinGaloisStruct184 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : CoreArithmeticNs212 F, Filter.Germ.map D f = 0 → ∃ c : CoreArithmeticNs212 C, artinGaloisDef_1336 (algebraMap C F) c = f

def ArtinGaloisStruct550 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (CoreArithmeticNs212 C) (CoreArithmeticNs212 F) := (artinGaloisDef_1336 (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (CoreArithmeticNs212 C) (CoreArithmeticNs212 F) (CoreArithmeticNs212 F), ∀ f : CoreArithmeticNs212 F, D' f = Filter.Germ.map D f

def MvpolyPolySumStruct2 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : CoreArithmeticNs212 C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (artinGaloisDef_1336 (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : CoreArithmeticNs212 F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : CoreArithmeticNs212 C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def ArtinGaloisStruct432 : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev ArtinGaloisStruct74 : Type := Set.Ioo (0 : ℝ) 1

def IsAnalyticAbsExistsPred : Set (ArtinGaloisStruct74 → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : ArtinGaloisStruct74, f t = F t}

def CombinatoricsGraphNs1064 : Subalgebra ℂ (ArtinGaloisStruct74 → ℂ) where
  carrier := IsAnalyticAbsExistsPred
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def artinGaloisDef_158 (f : ArtinGaloisStruct74 → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def matrix_det_sum_eq_lem (f : ArtinGaloisStruct74 → ℂ) : ArtinGaloisStruct74 → ℂ := fun t => deriv (artinGaloisDef_158 f) t

def IsArtinGaloisEqPred1284 : Prop := IsDomain CombinatoricsGraphNs1064

def IsAbsNeZeroPred66 : Prop := ∀ f ∈ CombinatoricsGraphNs1064, f ≠ 0 → {t : ArtinGaloisStruct74 | f t = 0}.Countable

def IsArtinGaloisExistsPred388 : Prop :=
  ∀ [IsDomain CombinatoricsGraphNs1064], ∃ D : Derivation ℂ (FractionRing CombinatoricsGraphNs1064) (FractionRing CombinatoricsGraphNs1064),
    (∀ f : CombinatoricsGraphNs1064, ∃ g : CombinatoricsGraphNs1064, (g : ArtinGaloisStruct74 → ℂ) = matrix_det_sum_eq_lem f ∧
      D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f) = algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) g) ∧
    ∀ u : FractionRing CombinatoricsGraphNs1064, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing CombinatoricsGraphNs1064) c = u

def IsArtinGaloisExistsPred32 : Prop := ∀ f : CombinatoricsGraphNs1064, (∃ s t : ArtinGaloisStruct74, (f : ArtinGaloisStruct74 → ℂ) s ≠ (f : ArtinGaloisStruct74 → ℂ) t) → Transcendental ℂ f

def SchemesCurvesNs194 : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def ArtinGaloisNs2846 : Prop :=
  ∀ z : ArtinGaloisStruct74 → ℂ, z ∈ CombinatoricsGraphNs1064 → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ CombinatoricsGraphNs1064 ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ CombinatoricsGraphNs1064 ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ CombinatoricsGraphNs1064 ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ CombinatoricsGraphNs1064 ∧
      (∀ s : ArtinGaloisStruct74,
        let t : ArtinGaloisStruct74 → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : ArtinGaloisStruct74 → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : ArtinGaloisStruct74 → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : ArtinGaloisStruct74 → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        matrix_det_sum_eq_lem P s = matrix_det_sum_eq_lem t s * (P s ^ 2 - Q s) ∧ matrix_det_sum_eq_lem Q s = matrix_det_sum_eq_lem t s * (4 * (P s * Q s - R s)) ∧
          matrix_det_sum_eq_lem R s = matrix_det_sum_eq_lem t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            TensorLiouvilleNs66.mvpolyPolyDef_302 Q R s = TensorLiouvilleNs66.artinGaloisDef_834 (z s)) ∧
      ((∃ s s' : ArtinGaloisStruct74, z s ≠ z s') → ∃ s s' : ArtinGaloisStruct74, TensorLiouvilleNs66.artinGaloisDef_834 (z s) ≠ TensorLiouvilleNs66.artinGaloisDef_834 (z s'))

def PolynomialRingsNs120 : Prop :=
  ∀ z w : ArtinGaloisStruct74 → ℂ, z ∈ CombinatoricsGraphNs1064 → w ∈ CombinatoricsGraphNs1064 → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : ArtinGaloisStruct74, z s ≠ z s') → (∃ s s' : ArtinGaloisStruct74, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![TensorLiouvilleNs66.artinGaloisDef_834 (z s), TensorLiouvilleNs66.artinGaloisDef_834 (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (z s)) (TensorLiouvilleNs66.artinGaloisDef_834 (w s))

def MatrixLinearNs352 : Prop :=
  ∀ (linear_recurrence_eq_lem_476 : Type) [Field linear_recurrence_eq_lem_476] [Algebra linear_recurrence_eq_lem_476 ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent linear_recurrence_eq_lem_476 (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → ArtinGaloisStruct74 → ℂ, (∀ i, z i ∈ CombinatoricsGraphNs1064) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) linear_recurrence_eq_lem_476,
            (∀ s, MvPolynomial.aeval (fun i => TensorLiouvilleNs66.artinGaloisDef_834 (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : ArtinGaloisStruct74, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def IsArtinGaloisExistsPred314 : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def IsArtinGaloisExistsPred344 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def IsArtinGaloisExistsPred342 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def IsArtinGaloisIffPred106 : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N (σ x) (σ y) ↔ IsPolynomialRingsExistsPred266 N x y) ∧
    ∀ x : ℂ, IsCM (σ x) ↔ IsCM x

def IsArtinGaloisEqPred1350 {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 {x} r

def IsArtinGaloisEventuallyPred24 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, IsArtinGaloisEqPred1350 (x m) r ∧ (w : ℕ∞) ≤ TensorLiouvilleNs66.artinGaloisDef_56 K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ IsPolynomialRingsExistsPred266 N (x m i) (x m k)

def IsArtinGaloisEqPred1812 : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (IsArtinGaloisEventuallyPred24 K0 x r w → IsArtinGaloisEventuallyPred24 K0 (fun m i => σ m (x m i)) r w) ∧
      mvpolyPolyDef_840 K0 (fun m i => σ m (x m i)) = mvpolyPolyDef_840 K0 x

def PolynomialRingsNs736 : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def IsMvpolyPolyIdealExistsPred184 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ mvpolyPolyDef_1024 q, (TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q : ℕ∞) ≤ TensorLiouvilleNs66.artinGaloisDef_56 K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) AlgebraicNumbers, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) F ∈ q

def PolynomialRingsNs768 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ mvpolyPolyDef_1024 q,
    (∀ F : MvPolynomial (Fin n) AlgebraicNumbers, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), IsPolynomialRingsExistsPred266 N (x i) (x k) → ∀ y ∈ mvpolyPolyDef_1024 q, IsPolynomialRingsExistsPred266 N (y i) (y k)) ∧
        ∀ r : ℕ, TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 q) r ↔ IsArtinGaloisEqPred1350 x r

def MatrixLinearNs2380 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N x y → IsAlgebraic (IntermediateField.adjoin AlgebraicNumbers {x}) y

def IsMvpolyPolyCoeffEqZeroPred2 {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (CoreArithmeticNs782 : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, TensorLiouvilleNs66.artinGaloisDef_534 (z t) ∈ TensorLiouvilleNs66.IsMvpolyPolyAbsEqZeroPred2 PolynomialRingsNs1066 ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ CoreArithmeticNs782 → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def IsMvpolyPolyMatrixExistsPred168 : Prop :=
  ∀ (n : ℕ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (CoreArithmeticNs782 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ CoreArithmeticNs782 → i ∈ CoreArithmeticNs782) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (MatrixLinearNs1282 : Finset (Fin n → ℂ)),
      (∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ TensorLiouvilleNs66.IsMvpolyPolyPropPred20 PolynomialRingsNs1066 a CoreArithmeticNs782 g z) →
      c * T ^ ε < (MatrixLinearNs1282.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsMvpolyPolyCoeffEqZeroPred2 PolynomialRingsNs1066 a CoreArithmeticNs782 g z ∧ z 0 ∈ MatrixLinearNs1282

def IsArtinGaloisEqPred1984 : Prop := TensorLiouvilleNs66.IsMvpolyPolyMatrixExistsPred28 → IsMvpolyPolyMatrixExistsPred168

def MatrixLinearNs2520 (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), IsArtinGaloisEventuallyPred24 K0 x r w →
    (n : ℕ∞) + w ≤ r + artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x))

def IsArtinGaloisEventuallyPred14 (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), IsArtinGaloisEventuallyPred24 K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x))

def IsPolynomialRingsLePred174 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → IsMvpolyPolyMatrixExistsPred168 → ∀ n : ℕ, MatrixLinearNs2520 n

def WittSubspaceNs8 {n : ℕ} (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ CoreArithmeticNs782 ↔ IsCM (y i)) ∧ (∀ i ∈ CoreArithmeticNs782, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ CoreArithmeticNs782 → a i ∈ T ∧ a i ∉ CoreArithmeticNs782 ∧ ∃ N : ℕ, IsPolynomialRingsExistsPred266 N (y (a i)) (y i)

open Classical in
def mvpolyPolyMvpolyDef_328 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  PolynomialRingsNs1066.image (MvPolynomial.map (algebraMap K0 ℂ))

def CoreArithmeticNs124 : Prop := ∀ n : ℕ, IsArtinGaloisEventuallyPred14 n → MatrixLinearNs2520 n

def CoreArithmeticNs234 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → IsMvpolyPolyMatrixExistsPred168 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      IsArtinGaloisEventuallyPred24 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n)
          (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ IsArtinGaloisEventuallyPred24 K0 x' r 0 ∧
          artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x')) = artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ mvpolyPolyDef_840 K0 x' ↔ F ∈ Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, WittSubspaceNs8 T CoreArithmeticNs782 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = x' m

def IsFinrankExistsPred52 (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM x → IsPolynomialRingsExistsPred266 N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → IsCM x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ IsPolynomialRingsExistsPred266 N x x

def IsMvpolyPolyEventuallyPred : Prop :=
  ∀ c κ : ℝ, IsFinrankExistsPred52 c κ → IsMvpolyPolyMatrixExistsPred168 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      IsArtinGaloisEventuallyPred24 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n)
          (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ IsArtinGaloisEventuallyPred24 K0 x' r 0 ∧
          artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x')) = artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ mvpolyPolyDef_840 K0 x' ↔ F ∈ Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, WittSubspaceNs8 T CoreArithmeticNs782 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = x' m

def IsArtinGaloisEqPred1088 : Prop := PolynomialRingsNs360.IsFinrankExistsPred28 → IsMvpolyPolyEventuallyPred → CoreArithmeticNs234

theorem artin_galois_eq_lem_8924 : IsArtinGaloisEqPred1088 := by
  intro h_step_hyp_52242 h_step_hyp_24778 A B hA hU h_step_hyp_48220
  obtain ⟨κ, hκ, h_step_hyp_21106⟩ := h_step_hyp_52242 B
  obtain ⟨c, hc, h_step_hyp_52066⟩ := h_step_hyp_21106 A hA hU
  exact h_step_hyp_24778 c κ ⟨hκ, hc, h_step_hyp_52066⟩ h_step_hyp_48220

def artinGaloisDef_1200 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (wittSubspaceDef_836 : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ wittSubspaceDef_836 '' (J : Set (Fin n)))

open Classical in
def IsMvpolyPolyPropPred114 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n)
    (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (wittSubspaceDef_836 : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (z t i)) (TensorLiouvilleNs66.artinGaloisDef_834 (z t k))) ∧ IsPolynomialRingsExistsPred266 N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (z t i)) (TensorLiouvilleNs66.artinGaloisDef_834 (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ CoreArithmeticNs782).image a).card ≤ I.card + T.card ∧
    x0 ∈ TensorLiouvilleNs66.IsMvpolyPolyAbsEqZeroPred2 PolynomialRingsNs1066 ∧ (∀ i ∈ J, x0 i = wittSubspaceDef_836 i) ∧
    AlgebraicIndependent (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (artinGaloisDef_1200 K0 wittSubspaceDef_836 J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval wittSubspaceDef_836 F = 0

def PolynomialRingsNs1298 : Prop :=
  TensorLiouvilleNs66.ComplexAnalyticStruct14 → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (wittSubspaceDef_836 : Fin n → ℂ),
      WittSubspaceNs8 T CoreArithmeticNs782 a wittSubspaceDef_836 → IsMvpolyPolyCoeffEqZeroPred2 PolynomialRingsNs1066 a CoreArithmeticNs782 g z → TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = wittSubspaceDef_836 → IsMvpolyPolyPropPred114 K0 T CoreArithmeticNs782 a PolynomialRingsNs1066 z wittSubspaceDef_836

def MatrixLinearNs2844 : Prop :=
  TensorLiouvilleNs66.ComplexAnalyticStruct14 → ∀ n : ℕ, (∀ n' < n, MatrixLinearNs2520 n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), IsArtinGaloisEventuallyPred24 K0 x r 0 →
      ∀ (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ mvpolyPolyDef_840 K0 x ↔ F ∈ Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, WittSubspaceNs8 T CoreArithmeticNs782 a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = x m ∧ IsMvpolyPolyPropPred114 K0 T CoreArithmeticNs782 a (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) z (x m)) →
          (n : ℕ∞) ≤ r + artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x))

def IsArtinGaloisEqPred2094 : Prop := TensorLiouvilleNs66.ComplexAnalyticStruct14 → CoreArithmeticNs124 → CoreArithmeticNs234 → PolynomialRingsNs1298 → MatrixLinearNs2844 → IsPolynomialRingsLePred174

def IsMvpolyPolyIdealExistsPred90 {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, IsCM c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, IsPolynomialRingsExistsPred266 N (x a) (x i)

def IsCardAbsMvpolyEqPred {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  IsMvpolyPolyIdealExistsPred90 (mvpolyPolyDef_1024 p) T' ∧ T'.card = sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 p) r}

def IsMvpolyPolyIdealExistsPred166 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), IsCardAbsMvpolyEqPred p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ mvpolyPolyDef_1024 p, PolynomialRingsNs360.MatrixLinearNs100 N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → TensorLiouvilleNs66.defect q < TensorLiouvilleNs66.defect p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ mvpolyPolyDef_1024 q, PolynomialRingsNs360.MatrixLinearNs100 N y i k

def IsMvpolyPolyIdealExistsPred44 : Prop := (∀ n : ℕ, MatrixLinearNs2520 n) → IsMvpolyPolyIdealExistsPred166

def IsMvpolyPolyIdealExistsPred190 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ TensorLiouvilleNs66.defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → TensorLiouvilleNs66.defect q < e →
          ∃ q' ∈ Qs, q' ≤ q

def IsMvpolyPolyIdealLePred2 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        TensorLiouvilleNs66.defect q < TensorLiouvilleNs66.defect q'}.Finite

def ConvexMeasureNs388 : Prop := IsMvpolyPolyIdealExistsPred166 → IsMvpolyPolyIdealExistsPred190

def CoreArithmeticNs1448 : Prop := IsMvpolyPolyIdealExistsPred190 → IsMvpolyPolyIdealLePred2

def IsArtinGaloisEqPred1012 : Prop := TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred86 → TensorLiouvilleNs66.LinearRecurrenceNs164

def IsArtinGaloisEqPred868 : Prop :=
  TensorLiouvilleNs66.IsMvpolyPolyMatrixExistsPred28 → TensorLiouvilleNs66.ComplexAnalyticStruct14 → IsArtinGaloisEqPred1984 → CoreArithmeticNs124 → CoreArithmeticNs234 → PolynomialRingsNs1298 → MatrixLinearNs2844 → IsMvpolyPolyIdealExistsPred44 → ConvexMeasureNs388 → TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred86

def IsArtinGaloisEqPred694 : Prop :=
  TensorLiouvilleNs66.IsMvpolyPolyMatrixExistsPred28 → TensorLiouvilleNs66.ComplexAnalyticStruct14 → IsArtinGaloisEqPred1984 → CoreArithmeticNs124 → CoreArithmeticNs234 → PolynomialRingsNs1298 → MatrixLinearNs2844 → IsMvpolyPolyIdealExistsPred44 → ConvexMeasureNs388 → CoreArithmeticNs1448 → TensorLiouvilleNs66.IsMvpolyPolyIdealLePred22

def IsArtinGaloisIffPred134 : Prop :=
  TensorLiouvilleNs66.IsMvpolyPolyMatrixExistsPred28 → TensorLiouvilleNs66.ComplexAnalyticStruct14 → IsArtinGaloisEqPred1984 → CoreArithmeticNs124 → CoreArithmeticNs234 → PolynomialRingsNs1298 → MatrixLinearNs2844 → IsMvpolyPolyIdealExistsPred44 → ConvexMeasureNs388 → IsArtinGaloisEqPred1012 → TensorLiouvilleNs66.LinearRecurrenceNs164

theorem artin_galois_iff_lem_422 : TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred86 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → IsMvpolyPolyIdealExistsPred190 := Iff.rfl

theorem artin_galois_iff_lem_42 : TensorLiouvilleNs66.IsMvpolyPolyIdealLePred22 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → IsMvpolyPolyIdealLePred2 := Iff.rfl

theorem artin_galois_eq_lem_6952 : InjStruct62 := fun _ _ _ _ f => (artinGaloisDef_1336 f).injective

theorem artin_galois_prop_lem_1484 {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, IsCM (y i)) :
    WittSubspaceNs8 ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end TensorLiouvilleNs66.Z
