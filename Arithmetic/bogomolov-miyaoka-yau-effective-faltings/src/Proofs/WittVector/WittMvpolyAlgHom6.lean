import Proofs.WittVector.WittMvpolySubmodule66

noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs4823

variable (p : ℕ) [hp : Fact p.Prime]

def wittMvpolyAevalDef_3 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)

omit hp in
theorem witt_eq_of_mvpoly_lem_2 {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]

theorem mvpoly_ne_zero_lem_21 {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero

theorem witt_lem_16 : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := _root_.wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [witt_eq_of_mvpoly_lem_2] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h

theorem aux_eq_lem_1847 : C (p : ℤ) * wittMvpolyAevalDef_3 p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_lem_16 p)
  simpa [wittMvpolyAevalDef_3] using h

theorem aux_eq_lem_16314 : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (wittMvpolyAevalDef_3 p) := by
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem_21 p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (aux_eq_lem_1847 p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination witt_lem_16 p - h

theorem aux_lem_22743 : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem_21 p)
  have h := _root_.wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [witt_eq_of_mvpoly_lem_2] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h

theorem witt_eq_lem_16 (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem_21 p)
  have h := _root_.wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [witt_eq_of_mvpoly_lem_2] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) :=
    WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h

variable {p}

theorem coeff_eq_of_witt_lem_3 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (wittMvpolyAevalDef_3 p) := by
  rw [WittVector.add_coeff, aux_eq_lem_16314]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have aux_sym_6589 : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [aux_sym_6589]
  rfl

theorem coeff_eq_of_witt_lem_2 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, aux_lem_22743]
  simp [WittVector.peval]

theorem coeff_eq_of_witt_lem_42 (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, witt_eq_lem_16 p hp2]
  simp [WittVector.peval]

theorem aeval_eq_lem_31 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (a b : S) :
    aeval ![a, b] (aux_decl_454 p) = aeval ![a, b] (wittMvpolyAevalDef_3 p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (aux_sym_7932 p) →ₐ[aux_sym_7932 p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, coeff_eq_of_witt_lem_3] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, aux_decl_454] at h ⊢
  exact h.symm

theorem alg_hom_eq_lem_233 : aux_decl_454 p = map (algebraMap ℤ (aux_sym_7932 p)) (wittMvpolyAevalDef_3 p) := by
  have h := aeval_eq_lem_31 (p := p) (S := MvPolynomial (Fin 2) (aux_sym_7932 p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (aux_sym_7932 p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := aux_sym_7932 p), aeval_X_left_apply] at h
  exact h

variable (p) in
theorem aux_lem_32832 : (wittMvpolyAevalDef_3 p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p :=
    ((hx 0).add (hx 1)).sub h2
  rw [← aux_eq_lem_1847] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

end AuxNs4823

theorem aux_lem_18173 : AuxNs4823 := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, AuxNs4823.coeff_eq_of_witt_lem_42 hp2 x⟩⟩
  · rw [AuxNs4823.alg_hom_eq_lem_233]
    exact (AuxNs4823.aux_lem_32832 p).map _
  · rw [AuxNs4823.coeff_eq_of_witt_lem_3, AuxNs4823.aeval_eq_lem_31]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (aux_sym_7932 p) S), ← map_natCast (algebraMap (ZMod p) (aux_sym_7932 p)), ZMod.natCast_self,
        map_zero, map_zero]
    rw [AuxNs4823.coeff_eq_of_witt_lem_2, hS]
    ring

end aux_sym_5167.Flat.AuxNs21
