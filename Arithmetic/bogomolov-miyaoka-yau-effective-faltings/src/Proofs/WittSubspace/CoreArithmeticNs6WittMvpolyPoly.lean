import Proofs.WittSubspace.CoreArithmeticNs6DefsSum32

noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs846

variable (p : ℕ) [hp : Fact p.Prime]

def wittMvpolyPolyDef_32 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)

omit hp in
theorem poly_eq_of_mvpoly_lem_38 {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]

theorem witt_mvpoly_poly_ne_zero_lem_2 {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero

theorem witt_eq_lem_66 : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := _root_.wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [poly_eq_of_mvpoly_lem_38] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h

theorem witt_subspace_eq_lem_348 : C (p : ℤ) * wittMvpolyPolyDef_32 p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_eq_lem_66 p)
  simpa [wittMvpolyPolyDef_32] using h

theorem witt_eq_lem_246 : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (wittMvpolyPolyDef_32 p) := by
  apply mul_left_cancel₀ (witt_mvpoly_poly_ne_zero_lem_2 p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (witt_subspace_eq_lem_348 p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination witt_eq_lem_66 p - h

theorem witt_mvpoly_poly_eq_lem_34 : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (witt_mvpoly_poly_ne_zero_lem_2 p)
  have h := _root_.wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [poly_eq_of_mvpoly_lem_38] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h

theorem witt_eq_lem_112 (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (witt_mvpoly_poly_ne_zero_lem_2 p)
  have h := _root_.wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [poly_eq_of_mvpoly_lem_38] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) :=
    WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h

variable {p}

theorem coeff_sum_mem_of_witt_prime_lem {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (wittMvpolyPolyDef_32 p) := by
  rw [WittVector.add_coeff, witt_eq_lem_246]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have core_arithmetic_eq_lem_15176 : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [core_arithmetic_eq_lem_15176]
  rfl

theorem coeff_eq_of_witt_prime_lem {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, witt_mvpoly_poly_eq_lem_34]
  simp [WittVector.peval]

theorem witt_coeff_eq_lem_114 (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, witt_eq_lem_112 p hp2]
  simp [WittVector.peval]

theorem witt_subspace_eq_lem_760 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (a b : S) :
    aeval ![a, b] (sumDef_32 p) = aeval ![a, b] (wittMvpolyPolyDef_32 p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, coeff_sum_mem_of_witt_prime_lem] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, sumDef_32] at h ⊢
  exact h.symm

theorem witt_subspace_eq_lem_2080 : sumDef_32 p = map (algebraMap ℤ (AlgClosureLoc6 p)) (wittMvpolyPolyDef_32 p) := by
  have h := witt_subspace_eq_lem_760 (p := p) (S := MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (AlgClosureLoc6 p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := AlgClosureLoc6 p), aeval_X_left_apply] at h
  exact h

variable (p) in
theorem mvpoly_poly_eq_lem_2584 : (wittMvpolyPolyDef_32 p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p :=
    ((hx 0).add (hx 1)).sub h2
  rw [← witt_subspace_eq_lem_348] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

end WittSubspaceNs846

theorem witt_subspace_eq_zero_lem_158 : WittSubspaceNs846 := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, WittSubspaceNs846.witt_coeff_eq_lem_114 hp2 x⟩⟩
  · rw [WittSubspaceNs846.witt_subspace_eq_lem_2080]
    exact (WittSubspaceNs846.mvpoly_poly_eq_lem_2584 p).map _
  · rw [WittSubspaceNs846.coeff_sum_mem_of_witt_prime_lem, WittSubspaceNs846.witt_subspace_eq_lem_760]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (AlgClosureLoc6 p) S), ← map_natCast (algebraMap (ZMod p) (AlgClosureLoc6 p)), ZMod.natCast_self,
        map_zero, map_zero]
    rw [WittSubspaceNs846.coeff_eq_of_witt_prime_lem, hS]
    ring

end Arithmetic2.Flat.CoreArithmeticNs6
