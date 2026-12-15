import Proofs.WittSubspace.WittSubspaceNs82PolyMvpolyPoly
import Proofs.PolynomialRings.WittSubspaceNs82OneVariableMvpolyPolyProd

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

abbrev matrixLinearDef_134 (r m : ℕ) : CoreArithmeticNs2806 r → ℕ := fun _ => m + 1

def mvpolyPolyDef_18 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def matrixLinearDef_780 (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    ArtinGaloisNs1088 p (Fin 5) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (ρ j)

end

section WittSubspaceWeightsNs4
variable (K : Type) [Field K] (d r : ℕ)

def mvpolyPolyMvpolyDef_162 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  aeval ![X (CoreArithmeticNs2806.coreArithmeticDef_472, i), X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)] (h i)

def mvpolyPolyDef_144 (c : K) (i : Fin d) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.wittSubspaceDef_140, i) * X (CoreArithmeticNs2806.coreArithmeticDef_472, i) + X (CoreArithmeticNs2806.wittSubspaceDef_288, i) * X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i) - C c

end WittSubspaceWeightsNs4

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def primeDef_202 (p : ℕ) {ι : Type} (dep : ι → ℕ) : ConvexMeasureNs106 dep → ℕ := fun v => p ^ v.1.2

def primeDef_86 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (x e : ArtinGaloisNs1088 p (Fin 2) S) : S :=
  ∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter (fun I => deg_ne_lem p 1 I < 1),
    ev K (primeDef_54 2 (m + 1)) x (D p K I P) * ev K (primeDef_54 2 (m + 1)) e (monomial I 1)

def WittSubspaceNs294 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N : ℕ), P ∈ IsWittSubmoduleWittLePred2 p K m θ R l T s →
    weightedHomogeneousComponent (primeDef_202 p (primeDef_54 2 (m + 1))) N P ∈ IsWittSubmoduleWittLePred2 p K m θ R l T s

def WittSubspaceNs600 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : ArtinGaloisNs1088 p ι S) (c : S) (N : ℕ) (P : CoreArithmeticNs16 K dep), P.IsWeightedHomogeneous (primeDef_202 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def PolynomialRingsNs1116 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (CoreArithmeticNs16 K dep)), ∃ w : WittVector p (CoreArithmeticNs16 K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : ConvexMeasureNs106 dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def WittSubspaceNs864 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (CoreArithmeticNs16 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : CoreArithmeticNs16 K dep) (lam : ℝ), 0 ≤ lam → c ∈ IsSubmoduleAbsLePred p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c).coeff j ∈ IsSubmoduleAbsLePred p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (threeSiteGhzOrWittVar p dep K l).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (ω l * p ^ j / p ^ m)

def MatrixLinearNs1596 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : ArtinGaloisNs1088 p (Fin n) (CoreArithmeticNs16 K dep)) (Λ D' : ℝ) (Q : CoreArithmeticNs16 K (primeDef_54 n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ IsSubmoduleAbsLePred p _ K 1 D' →
    ev K (primeDef_54 n (m + 1)) x Q ∈ IsSubmoduleAbsLePred p dep K ω (Λ * D')

def MatrixLinearNs1148 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (x e : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ IsSubmoduleAbsLePred p _ K 1 D' → primeDef_86 p K m P x e ∈ IsSubmoduleAbsLePred p dep K ω (Λ * D')

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def PolynomialRingsNs166 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i =
        mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ G * Q₂ + mvpolyPolyDef_144 K d r c i * Q₃

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def wittMvpolyPolyDef_10 (q r s l m κ : ℕ) : ℕ := IsCardLePred44 1 q r s l m κ / 16

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace MatrixLinearNs1596

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem witt_subspace_mem_lem_182 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem sum_prod_mem_lem_72 {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ IsSubmoduleAbsLePred p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ IsSubmoduleAbsLePred p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (p := p) (ω := ω) (γ := 0) (Q := (0 : CoreArithmeticNs16 K dep)) (zero_mem _) 0
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem matrix_linear_ne_zero_lem_278 {n m : ℕ} (v : ConvexMeasureNs106 (primeDef_54 n (m + 1))) : val_iff_lem_160 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [val_iff_lem_160]
  simp only [primeDef_54]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem supp_sum_mem_lem_16 {n m : ℕ} (a : CombinatoricsGraphNs4 (primeDef_54 n (m + 1))) :
    deg_ne_lem p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, matrix_linear_ne_zero_lem_278]

end MatrixLinearNs1596

open MatrixLinearNs1596 in
theorem submodule_supp_coeff_mem_lem : MatrixLinearNs1596 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 ?_ (sum_prod_mem_lem_72 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * deg_ne_lem p 1 a := by
        rw [supp_sum_mem_lem_16, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ a ha) hΛ

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace MatrixLinearNs1148

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem matrix_linear_mem_lem_974 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans hγ

theorem matrix_linear_eq_lem_3014 (m : ℕ) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) (k : ℕ) :
    deg_ne_lem p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, val_iff_lem_160]
  congr 1
  simp only [primeDef_54, pow_succ]
  field_simp

theorem matrix_linear_mem_of_coeff_lem_12 (m : ℕ) (x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m))
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) x (monomial a 1) ∈ IsSubmoduleAbsLePred p dep K ω (Λ * deg_ne_lem p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, deg_ne_lem, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have core_arithmetic_eq_lem_15176 : ev K (primeDef_54 2 (m + 1)) x (X v) ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := witt_subspace_mem_lem_190 (abs_mem_lem_232 core_arithmetic_eq_lem_15176 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [witt_subspace_le_lem_1044, matrix_linear_eq_lem_3014]
    refine matrix_linear_mem_lem_974 (le_of_eq ?_) h
    ring

theorem matrix_linear_mem_of_coeff_lem (m : ℕ) (x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m))
    (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 δ) : ev K (primeDef_54 2 (m + 1)) x Q ∈ IsSubmoduleAbsLePred p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (matrix_linear_mem_lem_974 (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ a ha) hΛ) (matrix_linear_mem_of_coeff_lem_12 m x Λ hx a))

end MatrixLinearNs1148

open MatrixLinearNs1148 in
theorem submodule_eq_lem_300 : MatrixLinearNs1148 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := witt_subspace_mem_lem_190
    (matrix_linear_mem_of_coeff_lem m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (witt_subspace_mem_lem_516 I hP))
    (matrix_linear_mem_of_coeff_lem m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (supp_iff_lem_50.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs600

variable (p : ℕ) [Fact p.Prime]

theorem witt_teichmuller_mvpoly_eq_lem :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have core_arithmetic_prop_lem_2620 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' core_arithmetic_prop_lem_2620]
  ring

theorem witt_teichmuller_mvpoly_eq_lem_2 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using witt_teichmuller_mvpoly_eq_lem p

theorem witt_teichmuller_coeff_eq_lem_20 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (witt_teichmuller_mvpoly_eq_lem_2 p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem matrix_linear_eq_of_mvpoly_poly_lem_328 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end WittSubspaceNs600

open WittSubspaceNs600 in
theorem witt_subspace_eq_lem_164 : WittSubspaceNs600 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := matrix_linear_eq_of_mvpoly_poly_lem_328 (primeDef_202 p dep)
      (fun v : ConvexMeasureNs106 dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, primeDef_202] at h ⊢
  have hf : (fun v : ConvexMeasureNs106 dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => witt_teichmuller_coeff_eq_lem_20 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace MatrixLinearNs2316

theorem matrix_linear_mem_of_mvpoly_poly_lem_12 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    IsPolynomialRingsExistsPred102 p dep K f ∈ IsSubmoduleAbsLePred p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end MatrixLinearNs2316

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end
