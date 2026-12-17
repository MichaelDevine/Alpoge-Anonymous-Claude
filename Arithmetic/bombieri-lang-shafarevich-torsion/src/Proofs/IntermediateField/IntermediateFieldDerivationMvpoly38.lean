import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z

open aux_sym_1422 (complexDef_349 complexDef_637 mvpolyIdealComplexDef_50 aux_sym_4014)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev aux_sym_348 (β : Type) : Type := hyp.Germ β

def ringHomFilterDef {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : aux_sym_348 A →+* aux_sym_348 B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def ringHomComplexFilterDef : ℂ →+* aux_sym_348 ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def complexFilterDef_2 {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → aux_sym_348 ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : aux_sym_348 ℂ)

def intermediateFieldAlgHomComplexDef_4 (K0 : IntermediateField ℚ ℂ) (s : Set (aux_sym_348 ℂ)) : ℕ∞ :=
  letI : Algebra K0 (aux_sym_348 ℂ) := (ringHomComplexFilterDef.comp (algebraMap K0 ℂ)).toAlgebra
  aux_sym_2662.aux_sym_332 K0 s

def intermediateFieldMvpolyComplexDef_6 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def ringHomDef_160 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (ringHomFilterDef f)

def aux_sym_6878 : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (aux_sym_348 C)

def derivationAlgHomFilterDef : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : aux_sym_348 F, Filter.Germ.map D f = 0 → ∃ c : aux_sym_348 C, ringHomFilterDef (algebraMap C F) c = f

def derivationAlgHomFilterDef_2 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (aux_sym_348 C) (aux_sym_348 F) := (ringHomFilterDef (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (aux_sym_348 C) (aux_sym_348 F) (aux_sym_348 F), ∀ f : aux_sym_348 F, D' f = Filter.Germ.map D f

def mvpolyAlgHomEventuallyDef : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : aux_sym_348 C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (ringHomFilterDef (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : aux_sym_348 F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : aux_sym_348 C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def eventuallyDef_14 : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev auxDef_1609 : Type := Set.Ioo (0 : ℝ) 1

def complexDef_229 : Set (auxDef_1609 → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : auxDef_1609, f t = F t}

def aux_sym_10665 : Subalgebra ℂ (auxDef_1609 → ℂ) where
  carrier := complexDef_229
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def complexDef_51 (f : auxDef_1609 → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def aux_decl_179 (f : auxDef_1609 → ℂ) : auxDef_1609 → ℂ := fun t => deriv (complexDef_51 f) t

def auxDef_8390 : Prop := IsDomain aux_sym_10665

def aux_sym_9337 : Prop := ∀ f ∈ aux_sym_10665, f ≠ 0 → {t : auxDef_1609 | f t = 0}.Countable

def derivationLocalizationAlgHomDef_3 : Prop :=
  ∀ [IsDomain aux_sym_10665], ∃ D : Derivation ℂ (FractionRing aux_sym_10665) (FractionRing aux_sym_10665),
    (∀ f : aux_sym_10665, ∃ g : aux_sym_10665, (g : auxDef_1609 → ℂ) = aux_decl_179 f ∧
      D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f) = algebraMap aux_sym_10665 (FractionRing aux_sym_10665) g) ∧
    ∀ u : FractionRing aux_sym_10665, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing aux_sym_10665) c = u

def complexDef_37 : Prop := ∀ f : aux_sym_10665, (∃ s t : auxDef_1609, (f : auxDef_1609 → ℂ) s ≠ (f : auxDef_1609 → ℂ) t) → Transcendental ℂ f

def aux_sym_1902 : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def aux_sym_9861 : Prop :=
  ∀ z : auxDef_1609 → ℂ, z ∈ aux_sym_10665 → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ aux_sym_10665 ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ aux_sym_10665 ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ aux_sym_10665 ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ aux_sym_10665 ∧
      (∀ s : auxDef_1609,
        let t : auxDef_1609 → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : auxDef_1609 → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : auxDef_1609 → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : auxDef_1609 → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        aux_decl_179 P s = aux_decl_179 t s * (P s ^ 2 - Q s) ∧ aux_decl_179 Q s = aux_decl_179 t s * (4 * (P s * Q s - R s)) ∧
          aux_decl_179 R s = aux_decl_179 t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            aux_sym_2662.auxDef_2825 Q R s = aux_sym_2662.aux_sym_5590 (z s)) ∧
      ((∃ s s' : auxDef_1609, z s ≠ z s') → ∃ s s' : auxDef_1609, aux_sym_2662.aux_sym_5590 (z s) ≠ aux_sym_2662.aux_sym_5590 (z s'))

def AuxNs475 : Prop :=
  ∀ z w : auxDef_1609 → ℂ, z ∈ aux_sym_10665 → w ∈ aux_sym_10665 → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : auxDef_1609, z s ≠ z s') → (∃ s s' : auxDef_1609, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![aux_sym_2662.aux_sym_5590 (z s), aux_sym_2662.aux_sym_5590 (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, complexDef_349 N (aux_sym_2662.aux_sym_5590 (z s)) (aux_sym_2662.aux_sym_5590 (w s))

def aux_sym_1183 : Prop :=
  ∀ (aux_sym_5270 : Type) [Field aux_sym_5270] [Algebra aux_sym_5270 ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent aux_sym_5270 (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → auxDef_1609 → ℂ, (∀ i, z i ∈ aux_sym_10665) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) aux_sym_5270,
            (∀ s, MvPolynomial.aeval (fun i => aux_sym_2662.aux_sym_5590 (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : auxDef_1609, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def auxDef_8364 : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def auxDef_8974 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def auxDef_8928 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def ringHomComplexDef_47 : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), complexDef_349 N (σ x) (σ y) ↔ complexDef_349 N x y) ∧
    ∀ x : ℂ, complexDef_637 (σ x) ↔ complexDef_637 x

def complexDef_406 {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := aux_sym_2662.complexFinsetCardDef_6 {x} r

def intermediateFieldComplexEventuallyDef_2 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, complexDef_406 (x m) r ∧ (w : ℕ∞) ≤ aux_sym_2662.aux_sym_332 K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ complexDef_349 N (x m i) (x m k)

def intermediateFieldAlgHomComplexDef_3 : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (intermediateFieldComplexEventuallyDef_2 K0 x r w → intermediateFieldComplexEventuallyDef_2 K0 (fun m i => σ m (x m i)) r w) ∧
      intermediateFieldMvpolyComplexDef_6 K0 (fun m i => σ m (x m i)) = intermediateFieldMvpolyComplexDef_6 K0 x

def aux_sym_3388 : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def intermediateFieldMvpolyIdealDef_11 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ mvpolyIdealComplexDef_50 q, (aux_sym_2662.mvpolyIdealComplexDef_34 q : ℕ∞) ≤ aux_sym_2662.aux_sym_332 K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) aux_sym_4014, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap aux_sym_4014 ℂ) F ∈ q

def AuxNs2420 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ mvpolyIdealComplexDef_50 q,
    (∀ F : MvPolynomial (Fin n) aux_sym_4014, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap aux_sym_4014 ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), complexDef_349 N (x i) (x k) → ∀ y ∈ mvpolyIdealComplexDef_50 q, complexDef_349 N (y i) (y k)) ∧
        ∀ r : ℕ, aux_sym_2662.complexFinsetCardDef_6 (mvpolyIdealComplexDef_50 q) r ↔ complexDef_406 x r

def aux_sym_9099 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), complexDef_349 N x y → IsAlgebraic (IntermediateField.adjoin aux_sym_4014 {x}) y

def auxDef_9398 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (aux_sym_1951 : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, aux_sym_2662.aux_sym_3524 (z t) ∈ aux_sym_2662.mvpolyComplexFinsetDef_5 aux_sym_4881 ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ aux_sym_1951 → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def mvpolyMatrixDetDef_39 : Prop :=
  ∀ (n : ℕ) (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (aux_sym_1951 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ aux_sym_1951 → i ∈ aux_sym_1951) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (aux_sym_4990 : Finset (Fin n → ℂ)),
      (∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ aux_sym_2662.mvpolyMatrixDetDef_2 aux_sym_4881 a aux_sym_1951 g z) →
      c * T ^ ε < (aux_sym_4990.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          auxDef_9398 aux_sym_4881 a aux_sym_1951 g z ∧ z 0 ∈ aux_sym_4990

def auxDef_12484 : Prop := aux_sym_2662.mvpolyMatrixDetDef_6 → mvpolyMatrixDetDef_39

def AuxNs5939 (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), intermediateFieldComplexEventuallyDef_2 K0 x r w →
    (n : ℕ∞) + w ≤ r + intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x))

def intermediateFieldComplexEventuallyDef (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), intermediateFieldComplexEventuallyDef_2 K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x))

def auxDef_11668 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → mvpolyMatrixDetDef_39 → ∀ n : ℕ, AuxNs5939 n

def AuxNs38 {n : ℕ} (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ aux_sym_1951 ↔ complexDef_637 (y i)) ∧ (∀ i ∈ aux_sym_1951, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ aux_sym_1951 → a i ∈ T ∧ a i ∉ aux_sym_1951 ∧ ∃ N : ℕ, complexDef_349 N (y (a i)) (y i)

open Classical in
def intermediateFieldMvpolyAlgHomDef_8 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  aux_sym_4881.image (MvPolynomial.map (algebraMap K0 ℂ))

def AuxNs249 : Prop := ∀ n : ℕ, intermediateFieldComplexEventuallyDef n → AuxNs5939 n

def AuxNs452 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → mvpolyMatrixDetDef_39 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      intermediateFieldComplexEventuallyDef_2 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n)
          (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ intermediateFieldComplexEventuallyDef_2 K0 x' r 0 ∧
          intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x')) = intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ intermediateFieldMvpolyComplexDef_6 K0 x' ↔ F ∈ Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, AuxNs38 T aux_sym_1951 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = x' m

def intermediateFieldFinrankComplexDef_2 (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ complexDef_637 x → complexDef_349 N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → complexDef_637 x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ complexDef_349 N x x

def aux_sym_3878 : Prop :=
  ∀ c κ : ℝ, intermediateFieldFinrankComplexDef_2 c κ → mvpolyMatrixDetDef_39 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      intermediateFieldComplexEventuallyDef_2 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n)
          (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ intermediateFieldComplexEventuallyDef_2 K0 x' r 0 ∧
          intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x')) = intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ intermediateFieldMvpolyComplexDef_6 K0 x' ↔ F ∈ Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, AuxNs38 T aux_sym_1951 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = x' m

def auxDef_6948 : Prop := aux_sym_1422.aux_sym_2277 → aux_sym_3878 → AuxNs452

theorem aux_lem_28139 : auxDef_6948 := by
  intro h_step_46242 h_step_21931 A B hA hU h_step_42658
  obtain ⟨κ, hκ, h_step_18673⟩ := h_step_46242 B
  obtain ⟨c, hc, h_step_46102⟩ := h_step_18673 A hA hU
  exact h_step_21931 c κ ⟨hκ, hc, h_step_46102⟩ h_step_42658

def intermediateFieldComplexFinsetDef {n : ℕ} (K0 : IntermediateField ℚ ℂ) (aux_sym_8863 : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ aux_sym_8863 '' (J : Set (Fin n)))

open Classical in
def intermediateFieldMvpolyComplexDef_3 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n)
    (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (aux_sym_8863 : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, complexDef_349 N (aux_sym_2662.aux_sym_5590 (z t i)) (aux_sym_2662.aux_sym_5590 (z t k))) ∧ complexDef_349 N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, complexDef_349 N (aux_sym_2662.aux_sym_5590 (z t i)) (aux_sym_2662.aux_sym_5590 (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ aux_sym_1951).image a).card ≤ I.card + T.card ∧
    x0 ∈ aux_sym_2662.mvpolyComplexFinsetDef_5 aux_sym_4881 ∧ (∀ i ∈ J, x0 i = aux_sym_8863 i) ∧
    AlgebraicIndependent (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval aux_sym_8863 F = 0

def aux_sym_5953 : Prop :=
  aux_sym_2662.derivationAlgHomCardDef_2 → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n) (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (aux_sym_8863 : Fin n → ℂ),
      AuxNs38 T aux_sym_1951 a aux_sym_8863 → auxDef_9398 aux_sym_4881 a aux_sym_1951 g z → aux_sym_2662.aux_sym_3524 (z 0) = aux_sym_8863 → intermediateFieldMvpolyComplexDef_3 K0 T aux_sym_1951 a aux_sym_4881 z aux_sym_8863

def aux_sym_10644 : Prop :=
  aux_sym_2662.derivationAlgHomCardDef_2 → ∀ n : ℕ, (∀ n' < n, AuxNs5939 n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), intermediateFieldComplexEventuallyDef_2 K0 x r 0 →
      ∀ (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n) (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ intermediateFieldMvpolyComplexDef_6 K0 x ↔ F ∈ Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, AuxNs38 T aux_sym_1951 a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = x m ∧ intermediateFieldMvpolyComplexDef_3 K0 T aux_sym_1951 a (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) z (x m)) →
          (n : ℕ∞) ≤ r + intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x))

def auxDef_13225 : Prop := aux_sym_2662.derivationAlgHomCardDef_2 → AuxNs249 → AuxNs452 → aux_sym_5953 → aux_sym_10644 → auxDef_11668

def complexFinsetDef_6 {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, complexDef_637 c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, complexDef_349 N (x a) (x i)

def mvpolyIdealComplexDef_38 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  complexFinsetDef_6 (mvpolyIdealComplexDef_50 p) T' ∧ T'.card = sInf {r : ℕ | aux_sym_2662.complexFinsetCardDef_6 (mvpolyIdealComplexDef_50 p) r}

def mvpolyIdealComplexDef_57 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), mvpolyIdealComplexDef_38 p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ mvpolyIdealComplexDef_50 p, aux_sym_1422.AuxNs297 N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → aux_sym_2662.aux_sym_3781 q < aux_sym_2662.aux_sym_3781 p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ mvpolyIdealComplexDef_50 q, aux_sym_1422.AuxNs297 N y i k

def aux_sym_3143 : Prop := (∀ n : ℕ, AuxNs5939 n) → mvpolyIdealComplexDef_57

def mvpolyIdealComplexDef_59 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ aux_sym_2662.aux_sym_3781 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → aux_sym_2662.aux_sym_3781 q < e →
          ∃ q' ∈ Qs, q' ≤ q

def mvpolyIdealComplexDef_4 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        aux_sym_2662.aux_sym_3781 q < aux_sym_2662.aux_sym_3781 q'}.Finite

def aux_sym_1772 : Prop := mvpolyIdealComplexDef_57 → mvpolyIdealComplexDef_59

def AuxNs2517 : Prop := mvpolyIdealComplexDef_59 → mvpolyIdealComplexDef_4

def auxDef_6397 : Prop := aux_sym_2662.mvpolyIdealComplexDef_31 → aux_sym_2662.aux_sym_10271

def auxDef_5354 : Prop :=
  aux_sym_2662.mvpolyMatrixDetDef_6 → aux_sym_2662.derivationAlgHomCardDef_2 → auxDef_12484 → AuxNs249 → AuxNs452 → aux_sym_5953 → aux_sym_10644 → aux_sym_3143 → aux_sym_1772 → aux_sym_2662.mvpolyIdealComplexDef_31

def auxDef_4328 : Prop :=
  aux_sym_2662.mvpolyMatrixDetDef_6 → aux_sym_2662.derivationAlgHomCardDef_2 → auxDef_12484 → AuxNs249 → AuxNs452 → aux_sym_5953 → aux_sym_10644 → aux_sym_3143 → aux_sym_1772 → AuxNs2517 → aux_sym_2662.auxDef_11480

def auxDef_14209 : Prop :=
  aux_sym_2662.mvpolyMatrixDetDef_6 → aux_sym_2662.derivationAlgHomCardDef_2 → auxDef_12484 → AuxNs249 → AuxNs452 → aux_sym_5953 → aux_sym_10644 → aux_sym_3143 → aux_sym_1772 → auxDef_6397 → aux_sym_2662.aux_sym_10271

theorem aux_iff_lem_1101 : aux_sym_2662.mvpolyIdealComplexDef_31 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → mvpolyIdealComplexDef_59 := Iff.rfl

theorem aux_iff_lem_109 : aux_sym_2662.auxDef_11480 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → mvpolyIdealComplexDef_4 := Iff.rfl

theorem aux_lem_22249 : ringHomDef_160 := fun _ _ _ _ f => (ringHomFilterDef f).injective

theorem finset_of_complex_lem_2 {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, complexDef_637 (y i)) :
    AuxNs38 ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end aux_sym_2662.Z
