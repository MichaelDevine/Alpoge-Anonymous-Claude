import Proofs.WittSubspace.VAbelianHeights36Part2
import Proofs.WittSubspace.CoreCoreArithmeticInjPart2
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def WittSubspaceNs468 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatrixLinearNs166 K n (α ⊕ β)), 𝒳 ≤ IsSubmoduleAbsLePred p _ K 1 k ∧ 𝒳 ≤ IsSubmoduleAbsLePred p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 k,
        coeffDef_64 p K n den ^ E * (Q - coeffDef_60 p K n u ^ a * B) ∈
      submoduleAbsDef_20 p K n k (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      coeffDef_64 p K n den ^ E * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ submoduleAbsDef_20 p K n k (rel p K n den num)) * IsSubmoduleAbsLePred p _ K 1 k

def AbelianHeightsStateNs (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatrixLinearNs166 K n (α ⊕ β)) (A : Fin m → MatrixLinearNs166 K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ IsSubmoduleAbsLePred p _ K τ γ ∧ P i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ R i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
      IsMvpolyPolyNeZeroPred8 p K n den num (P i - coeffDef_60 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    IsMvpolyPolyNeZeroPred8 p K n den num (coeffDef_64 p K n den * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure PolynomialRingsNs2298 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : discrLogAbsDef_6 F ≤ ρ * J
  small : ∀ g, logHeightFinrankDef_2 (c g) ≤ ρ * J
  size : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k
  artin_galois_ne_zero_of_matrix_det_lem : abelianHeightsDef_36 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, abelianHeightsDef_36 c (z ∘ .inl) den * z (.inr l) = abelianHeightsDef_36 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ artinGaloisDef M ≤ k * J

def CoreArithmeticNs596 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, logHeightFinrankDef_2 (H.coeff a) ≤ r) ∧ eval y H = 0

def WittSubspaceNs1034 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def FinrankLogSumStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ logHeightFinrankDef_2 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def InfPlaceFinrankLogStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ discrLogAbsDef_6 F ∧ ∀ x y : 𝓞 F,
  logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y ∧ logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 ∧ logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x ∧ 0 ≤ logHeightFinrankDef_2 x ∧
  (y ≠ 0 → logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y) ∧ ht (x : F) ≤ logHeightFinrankDef_2 x ∧
  artinGaloisDef (Algebra.norm ℤ x) ≤ finrank ℚ F * logHeightFinrankDef_2 x ∧
  (x ≠ 0 → artinGaloisDef (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (logHeightFinrankDef_2 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n

abbrev MvpolyPolyAbsStruct (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvpolyPolyAbsDef_8 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (MvpolyPolyAbsStruct α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev WittSubspaceNs64 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev WittSubspaceStruct6 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def WittSubspaceNs64.mvpolyPolyDerivDef_4 {ι φ : Type} (f : φ) (s : Bool) : WittSubspaceNs64 ι φ :=
  .inr (.inl (f, if s then 1 else 0))
def WittSubspaceNs64.wittSubspaceDef_16 {σ ν φ : Type} (o : Option σ) : WittSubspaceNs64 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def wittSubspaceDef_682 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : WittSubspaceNs64 ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def CoreArithmeticNs3336 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    (num : WittSubspaceStruct6 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R),
    (IsUnit (abelianHeightsDef_36 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → mvpolyPolyDef_1352 c t Θ 𝒜.W = 0 →
      let D := abelianHeightsDef_36 c t 𝒜.D
      let β := fun f => mvpolyPolyDef_1352 c t Θ (𝒜.β f)
      (IsUnit (abelianHeightsDef_36 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (wittSubspaceDef_682 A x D β 2 true)) ∧
      abelianHeightsDef_36 c' x den * x (.inl none) ^ e * ∏ f, β f =
        abelianHeightsDef_36 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * wittSubspaceDef_682 A x D β 2 true ∧
      (IsUnit (abelianHeightsDef_36 c' x den) → ∀ w : WittSubspaceStruct6 ζ φ → R,
          (∀ l, abelianHeightsDef_36 c' x den * w l = abelianHeightsDef_36 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) * mvpolyPolyDef_1352 c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * wittSubspaceDef_682 A x D β 2 true =
          x (.inr (.inr 0)) * (wittSubspaceDef_682 A x D β 3 false + w none * wittSubspaceDef_682 A x D β 2 true))

end Arithmetic2.V.WittSubspaceNs60

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V

variable {p : ℕ} [Fact p.Prime]

def wittCoeffDef_4 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_56 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittCoeffDef_4 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def wittMvpolyPolyDef_44 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixLinearNs166 K n ι :=
  (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def IsPrimeCoeffLtPred {ι : Type} (hn : 0 < n) (l : ι) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem coeff_eq_lem_426 {ι : Type} (hn : 0 < n) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = X (IsPrimeCoeffLtPred hn l) := by
  simp [threeSiteGhzOrWittVar, hn, IsPrimeCoeffLtPred]

omit [Fact p.Prime] in
theorem coeff_eq_lem_118 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : ArtinGaloisNs1088 p ι S)
    (l : ι) :
    ev K _ x ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_eq_lem_426 hn]
  exact ideal_eq_lem_354 (K := K) x _

theorem artin_galois_eq_lem_1330 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : ArtinGaloisNs1088 p ι S)
    (l : ι) :
    ev K _ x (wittMvpolyPolyDef_44 p K n l) = wittCoeffDef_4 p n S (x l) := by
  rw [wittMvpolyPolyDef_44, map_pow, coeff_eq_lem_118 hn, coeff_eq_of_witt_lem_56]

theorem artin_galois_mem_lem_290 {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [wittMvpolyPolyDef_44, coeff_eq_lem_426 hn, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [val_iff_lem_160, IsPrimeCoeffLtPred, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem artin_galois_le_lem_1382 {ι : Type} (hn : 0 < n) (l : ι) :
    wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 1 :=
  artin_galois_mem_lem_290 hn 1 l

theorem witt_subspace_mem_lem_182 {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : MatrixLinearNs166 K n ι} (h : A ∈ IsSubmoduleAbsLePred p _ K ω a)
    (hab : a ≤ b) :
    A ∈ IsSubmoduleAbsLePred p _ K ω b :=
  supp_iff_lem_50.2 fun c hc => (supp_iff_lem_50.1 h c hc).trans hab

theorem artin_galois_mem_lem_1048 {ι : Type} {ω : ι → ℝ} {A : MatrixLinearNs166 K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ submoduleAbsDef_16 p _ K 1 c) : A ∈ IsSubmoduleAbsLePred p _ K ω (t₀ * c) := by
  refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (ω' := fun _ => t₀) hω le_rfl (supp_iff_lem_50.2 fun a ha => le_of_eq ?_)
  rw [← supp_iff_lem_32.1 h a ha]
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem sum_prod_mem_lem_224 {ι α : Type} (s : Finset α) (A : α → MatrixLinearNs166 K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ IsSubmoduleAbsLePred p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ IsSubmoduleAbsLePred p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_mem_lem_190 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem coeff_eq_of_witt_mvpoly_lem_10 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : ArtinGaloisNs1088 p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (wittMvpolyPolyDef_6 p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (wittMvpolyPolyDef_6 p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [wittMvpolyPolyDef_6, WittVector.map_coeff]
    · simp [wittMvpolyPolyDef_6, coeff_eq_lem_118 hn]
  exact DFunLike.congr_fun h F

theorem witt_eq_of_mvpoly_lem_66 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    wittMvpolyPolyDef_6 p K x (specialize c F) = abelianHeightsDef_36
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (wittMvpolyPolyDef_6 p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      abelianHeightsDef_36 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [wittMvpolyPolyDef_6, abelianHeightsDef_36]
  exact DFunLike.congr_fun h F

theorem coeff_eq_of_mvpoly_poly_lem_286 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : ArtinGaloisNs1088 p ι S)
    (h : MvPolynomial ι K) : ev K _ x (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K h) =
        aeval (fun l => wittCoeffDef_4 p n S (x l)) h := by
  have : (ev K _ x).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K) = aeval fun l => wittCoeffDef_4 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, aeval_X]
    show ev K _ x (wittMvpolyPolyDef_44 p K n l) = _
    exact artin_galois_eq_lem_1330 hn x l
  exact DFunLike.congr_fun this h

theorem coeff_mem_of_witt_mvpoly_lem_10 [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      IsSubmoduleAbsLePred p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittCoeffDef_4 p n (MatrixLinearNs166 K n α)).comp (WittVector.map (algebraMap K (MatrixLinearNs166 K n α))))
        (fun a => wittMvpolyPolyDef_44 p K n a) F := by
    rw [← coeff_eq_of_witt_lem_56, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittCoeffDef_4 p n (MatrixLinearNs166 K n α)).comp (WittVector.map (algebraMap K (MatrixLinearNs166 K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [coeff_eq_of_witt_lem_56, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => abs_mem_lem_232 (artin_galois_le_lem_1382 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def mvpolyPolyDef_10 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem deg_le_of_mvpoly_poly_lem_6 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem polynomial_rings_le_of_poly_lem {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (mvpolyPolyDef_10 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := deg_le_of_mvpoly_poly_lem_6 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem artin_galois_eq_of_mvpoly_poly_lem_270 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (mvpolyPolyDef_10 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [mvpolyPolyDef_10, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := deg_le_of_mvpoly_poly_lem_6 he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_42 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    mvpolyPolyDef_10 e h ≠ 0 := by
  intro H
  have := artin_galois_eq_of_mvpoly_poly_lem_270 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem artin_galois_prop_of_witt_mvpoly_lem_6 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : MatrixLinearNs166 K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : ArtinGaloisNs1088 p (α ⊕ β) S),
      (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) den * x (.inr l) = wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    IsMvpolyPolyNeZeroPred8 p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have mvpoly_poly_coeff_eq_lem_106 : ∀ F, wittMvpolyPolyDef_6 p K (ArtinGaloisNs1088.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) F) := by
    intro F
    have : wittMvpolyPolyDef_6 p K (ArtinGaloisNs1088.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [wittMvpolyPolyDef_6, WittVector.map_coeff]
      · simp [wittMvpolyPolyDef_6, ArtinGaloisNs1088.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (ArtinGaloisNs1088.map (j : S →+* AlgebraicClosure S) x)
    (by rw [mvpoly_poly_coeff_eq_lem_106, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, ← hrel l, map_mul]; rfl)
  rw [← witt_eq_lem_238] at key
  exact hj (by rw [key, map_zero])

theorem witt_coeff_ne_zero_lem {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_ne_zero_of_witt_prime_lem {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem inj_abs_lt_lem_10 {σ ν φ : Type} :
    Function.Injective (WittSubspaceNs64.wittSubspaceDef_16 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [WittSubspaceNs64.wittSubspaceDef_16]

def injAbsDef_10 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → WittSubspaceNs64 ι φ ⊕ WittSubspaceStruct6 ζ φ
  | none => .inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s)
  | some i => .inr (some (f, s, i))

theorem inj_abs_lt_lem_18 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (injAbsDef_10 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [injAbsDef_10]

section WittSubspaceWeightsNs4
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def mvpolyPolySumDef_68 (j : Fin 4) (s : Bool) (R' : φ → MatrixLinearNs166 K n (Option ζ)) :
    MatrixLinearNs166 K n (WittSubspaceNs64 ι φ ⊕ WittSubspaceStruct6 ζ φ) :=
  ∑ f, wittMvpolyPolyDef_44 p K n (.inl (.inr (.inl (f, j)))) * pull p K n (injAbsDef_10 s f) (R' f)

def artinGaloisDef_1602 (R' : φ → MatrixLinearNs166 K n (Option ζ)) : MatrixLinearNs166 K n (WittSubspaceNs64 ι φ ⊕ WittSubspaceStruct6 ζ φ) :=
  wittMvpolyPolyDef_44 p K n (.inl (.inr (.inr 1))) * mvpolyPolySumDef_68 p K n 2 true R'

def wittMvpolyPolyDef_82 (R' : φ → MatrixLinearNs166 K n (Option ζ)) : MatrixLinearNs166 K n (WittSubspaceNs64 ι φ ⊕ WittSubspaceStruct6 ζ φ) :=
  mvpolyPolySumDef_68 p K n 3 false R' + wittMvpolyPolyDef_44 p K n (.inr none) * mvpolyPolySumDef_68 p K n 2 true R'

def wittMvpolyDef_4 {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ WittSubspaceNs64 (σ ⊕ ν) φ) ℤ)
    (A' : MatrixLinearNs166 K n (Option σ)) : MatrixLinearNs166 K n (WittSubspaceNs64 (σ ⊕ ν) φ) :=
  (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n WittSubspaceNs64.wittSubspaceDef_16 A'
end WittSubspaceWeightsNs4

end Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs

namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V ArtinGaloisHomogenizeNs

end Arithmetic2.V.WittSubspaceNs60

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open MvPolynomial

namespace PolynomialRingsNs2272

theorem polynomial_rings_eq_lem_3788 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    abelianHeightsDef_36 c x (X v) = Sum.elim c x v := by
  simp [abelianHeightsDef_36]

theorem coeff_eq_of_mvpoly_poly_lem_282 {γ ι ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : mvpolyPolyDef_1352 c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c t Θ q = abelianHeightsDef_36 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = abelianHeightsDef_36 c t (-𝒜.W.coeff 0) := by
    rw [mvpolyPolyDef_1352, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, mvpolyPolyDef_1352, Polynomial.eval₂_at_apply]

theorem polynomial_rings_iff_lem_312 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem polynomial_rings_iff_lem_514 {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [polynomial_rings_iff_lem_312 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end PolynomialRingsNs2272

end Arithmetic2.V.WittSubspaceNs60

end

end
