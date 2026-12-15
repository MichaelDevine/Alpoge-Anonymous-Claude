import Proofs.WittSubspace.ExplicitBoundsWittTeichmullerCoeff
import Proofs.WittSubspace.WittSubspaceNs940WittMvpolyPoly

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def primeDef_202 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1880 {ι : Type} (I : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 I = (primeDef_202 p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem witt_subspace_le_lem_750 {ι : Type} (hn : 0 < n) {I : CombinatoricsGraphNs4 fun _ : ι => n} {k : ℕ}
    (h : deg_ne_lem p 1 I ≤ k) : primeDef_202 p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [witt_subspace_eq_lem_1880, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def primeDef_70 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (CombinatoricsGraphNs4 dep) :=
  (abs_le_lem_1396 (p := p) (dep := dep) b).toFinset

def primeDef_134 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (CombinatoricsGraphNs4 dep) :=
  (primeDef_70 p dep t).filter fun I => deg_ne_lem p 1 I < t

theorem witt_subspace_iff_lem_102 {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : CombinatoricsGraphNs4 dep} :
    I ∈ primeDef_70 p dep b ↔ deg_ne_lem p 1 I ≤ b := by
  rw [primeDef_70, Set.Finite.mem_toFinset]
  rfl

theorem witt_subspace_iff_lem_108 {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : CombinatoricsGraphNs4 dep} :
    I ∈ primeDef_134 p dep t ↔ deg_ne_lem p 1 I < t := by
  rw [primeDef_134, Finset.mem_filter, witt_subspace_iff_lem_102]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem matrix_linear_eq_zero_of_supp_lem {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem witt_subspace_eq_zero_lem_118 (ω : ι → ℝ) : deg_ne_lem p ω (0 : CombinatoricsGraphNs4 dep) = 0 := by
  rw [deg_ne_lem, map_zero]

theorem artin_galois_eq_lem_7762 (ω : ι → ℝ) (a b : CombinatoricsGraphNs4 dep) : deg_ne_lem p ω (a + b) = deg_ne_lem p ω a + deg_ne_lem p ω b := by
  rw [deg_ne_lem, deg_ne_lem, deg_ne_lem, map_add]

theorem prime_le_lem_106 (v : ConvexMeasureNs106 dep) : deg_ne_lem p 1 (Finsupp.single v 1) = val_iff_lem_160 p v := by
  simp [deg_ne_lem, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem supp_coeff_sum_mem_lem_50 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => by rwa [matrix_linear_eq_zero_of_supp_lem ha, witt_subspace_eq_zero_lem_118]

theorem witt_subspace_le_lem_10 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω γ :=
  supp_iff_lem_72.2 fun a ha => by rwa [matrix_linear_eq_zero_of_supp_lem ha, witt_subspace_eq_zero_lem_118]

theorem witt_subspace_mem_lem_580 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  simpa using supp_coeff_sum_mem_lem_50 (1 : K) hγ

theorem witt_subspace_eq_zero_lem_176 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω γ := by
  simpa using witt_subspace_le_lem_10 (1 : K) hγ

theorem supp_coeff_le_lem_12 [Nontrivial K] {γ : ℝ} (v : ConvexMeasureNs106 dep) (h : val_iff_lem_160 p v ≤ γ) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 γ :=
  supp_iff_lem_50.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, prime_le_lem_106]

theorem supp_le_lem_52 [Nontrivial K] {γ : ℝ} (v : ConvexMeasureNs106 dep) (h : γ ≤ val_iff_lem_160 p v) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K 1 γ :=
  supp_iff_lem_72.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, prime_le_lem_106]

theorem witt_subspace_mem_lem_394 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_130 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : IsSubmoduleAbsLePred4 p dep K ω γ ≤ IsSubmoduleAbsLePred4 p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def wittSubspaceDef_878 {ι : Type} (ω : ι → ℝ) (u : ℝ) : WittJetPolynomials.FilteredRingGrading (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) where
  F x := (IsSubmoduleAbsLePred p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) ∈ IsSubmoduleAbsLePred p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [matrix_linear_eq_zero_of_supp_lem ha, Set.mem_ofPred_eq, witt_subspace_eq_zero_lem_118]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ IsSubmoduleAbsLePred p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, artin_galois_eq_lem_7762, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem witt_subspace_iff_lem_124 {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} :
    A ∈ (wittSubspaceDef_878 p K n ω u).F x ↔ A ∈ IsSubmoduleAbsLePred p _ K ω (x * u) := Iff.rfl

theorem mono_prop_lem_24 {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (wittSubspaceDef_878 p K n ω u).F :=
  fun _ _ hxy _ hA => witt_subspace_mem_lem_394 (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def wittSubspaceDef_112 {ζ : Type} (k : ℕ) (R : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ) :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - primeDef_202 p a)) *
    ev K _ (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) *
      wittTeichmullerCoeffDef_4 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none)) (monomial a 1))

def matrix_linear_eq_lem_7632 {ι κ : Type} (w : ℝ) (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) :
    Submodule K (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) :=
  (submoduleAbsDef_16 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def wittDef_20 : WittVector p (WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)) :=
  WittSubspaceNs940.wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den

def sumDef_26 : ArtinGaloisNs1088 p (α ⊕ β) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    WittSubspaceNs940.wittSubspaceDef_40 p K n den num l * -wittTeichmullerCoeffDef_4 n (wittDef_20 p K n den)

def wittSubspaceDef_1024 [Finite α] [Finite β] (t : ℕ) :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) →ₗ[K] WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) :=
  ∑ I ∈ primeDef_134 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittDef_20 p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - primeDef_202 p I)) *
      ev K _ (sumDef_26 p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem coeff_sum_mem_lem_54 [Finite α] [Finite β] (t : ℕ)
    (A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)) :
    wittSubspaceDef_1024 p K n den num t A =
      ∑ I ∈ primeDef_134 p (fun _ : α ⊕ β => n) t, D p K I A *
        ((wittDef_20 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - primeDef_202 p I)) *
          ev K _ (sumDef_26 p K n den num) (monomial I 1)) := by
  simp [wittSubspaceDef_1024, LinearMap.sum_apply, mul_assoc]

def IsWittMvpolyPolyExistsPred22 {ι : Type} (T : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι →ₗ[K] WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
    (θ a : ℕ) (P : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) :
    Submodule K (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) :=
  Submodule.span K
    {x | ∃ I : CombinatoricsGraphNs4 fun _ : ι => n, deg_ne_lem p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def wittSubspaceDef_182 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def wittSubspaceDef_730 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def finPlaceIdealFinPlaceDef_2 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def wittSubspaceDef_752 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def wittSubspaceDef_468 (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def wittSubspaceDef_608 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def IsMvpolyPolyPrimeExistsPred2 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : CoreArithmeticNs16 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ submoduleAbsDef_16 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        IsPolynomialRingsExistsPred102 p dep K h ∈ IsIdealSuppAbsExistsPred p (2 * S) Q

end ExplicitBounds.WittSubspaceNs972
