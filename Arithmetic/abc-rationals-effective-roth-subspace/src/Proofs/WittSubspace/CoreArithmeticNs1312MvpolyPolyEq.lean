import Proofs.WittSubspace.CoreArithmeticNs1312WittSubspaceMem
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem mvpoly_poly_eq_lem_276 (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    mvpolyPolyMvpolyDef_128 K d r h i =
      rename (fun y => (y, i))
        (aeval (![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a]  :
          Fin 2 → MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K)
          h) := by
  rw [mvpolyPolyMvpolyDef_128, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section h_step_hyp_3758

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def mvpolyPolyCoeffDef_56 (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K :=
  ![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * X
      Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104]

private theorem witt_subspace_eq_lem_2702 (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K (X y) = (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y).coeff 0 ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]

private theorem coeff_eq_lem_564 {ι S : Type} [CommRing S] [Algebra K S] (ζ : ArtinGaloisNs1088 p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [IsPolynomialRingsExistsPred102, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_20 [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p K r m) (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K h) =
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K (aeval (mvpolyPolyCoeffDef_56 K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, coeff_eq_lem_564]
  fin_cases i <;>
    simp only [matrixLinearDef_1490, mvpolyPolyCoeffDef_56, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, witt_subspace_eq_lem_2702,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem mvpoly_poly_mem_of_prime_lem_4 [Fact p.Prime] (j : Fin 2) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K ((![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] :
            Fin 2 → MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K) j) ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K 1 1 := by
  have hj : ((![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] : Fin 2 →
      MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem witt_subspace_mem_of_prime_lem_12 [Fact p.Prime] (j : Fin 2) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K (mvpolyPolyCoeffDef_56 K r j) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K 1 ((r : ℝ) + 1) := by
  have hj : (mvpolyPolyCoeffDef_56 K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem mvpoly_poly_mem_lem_194 [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) _
              (aeval (![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] : Fin 2 →
                  MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (AlgClosureLoc6 p)) h) -
            IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) _ (aeval (mvpolyPolyCoeffDef_56 (AlgClosureLoc6 p) r) h) ∈
      submoduleDef_166 p (AlgClosureLoc6 p) r m k * IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] 0 : MvPolynomial
      (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (AlgClosureLoc6 p)) - mvpolyPolyCoeffDef_56 (AlgClosureLoc6 p) r 0 =
      map (Int.castRingHom _) (Arithmetic2.WittSubspaceNs70.rel r 2) := by
    simp [Arithmetic2.WittSubspaceNs70.rel, mvpolyPolyCoeffDef_56]
  have e₁ : (![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] 1 : MvPolynomial
      (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (AlgClosureLoc6 p)) - mvpolyPolyCoeffDef_56 (AlgClosureLoc6 p) r 1 =
      map (Int.castRingHom _) (Arithmetic2.WittSubspaceNs70.rel r 4) + map (Int.castRingHom _) (Arithmetic2.WittSubspaceNs70.rel r 3) :=
          by
    simp [Arithmetic2.WittSubspaceNs70.rel, mvpolyPolyCoeffDef_56]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine matrix_linear_mem_of_ideal_lem_70 _ (by positivity) _ _
    (fun j => witt_subspace_mem_lem_182 (mvpoly_poly_mem_of_prime_lem_4 j) (le_add_of_nonneg_left r.cast_nonneg))
    witt_subspace_mem_of_prime_lem_12 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine submodule_mem_lem_314 _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact artin_galois_mem_of_prime_lem_2 p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (artin_galois_mem_of_prime_lem_2 p r m k 4 hk)
      (artin_galois_mem_of_prime_lem_2 p r m k 3 hk)

private theorem witt_subspace_prop_of_prime_lem_28 [Fact p.Prime] {Q : CoreArithmeticNs16 K (matrixLinearDef_1212 r m)}
    (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20}) A)
    (h₂ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) A)
    (h₃ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) B)
    (h₄ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}) B)
    (h₅ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104,
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) 0) :
    Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K τ (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 * A + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * A + τ
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * B + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ :=
      fun x => τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 * wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20} x + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} x +
    τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} x + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 * wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}
        x + S * wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10,
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, wittSubspaceDef_564]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, wittSubspaceDef_564, h₁, h₂, h₃, h₄] using hx
  refine supp_iff_lem_50.2 fun a ha => (sum_le_lem_1482 hle a).trans ?_
  have e : deg_ne_lem p w a = τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 * deg_ne_lem p (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20}) a + τ
      Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * deg_ne_lem p (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a +
      τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * deg_ne_lem p (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) a + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 * deg_ne_lem p (wittSubspaceDef_564
          {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}) a +
      S * deg_ne_lem p (wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10,
          Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) a := by
    simp only [hw, supp_sum_mem_lem_24, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₁ a ha) (hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20),
    mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₂ a ha) (hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104),
    mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₃ a ha) (hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10),
    mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₄ a ha) (hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44),
    mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₅ a ha) hS]

private theorem witt_subspace_prop_lem_640 [Fact p.Prime] (j : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (matrixLinearDef_1490 p (AlgClosureLoc6 p) r m j) := by
  have hu (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) y) :=
    (witt_subspace_mem_lem_172 Finset.univ y m).core_arithmetic_eq_lem_216 (by simp)
  fin_cases j
  · exact (((hu Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10).pow r).mul (hu Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20)).core_arithmetic_eq_lem_216 (by push_cast; ring)
  · exact (((hu Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44).pow r).mul (hu Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)).core_arithmetic_eq_lem_216 (by push_cast; ring)

private theorem submodule_mem_of_prime_lem_2 [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : matrixLinearDef_686 r s l m ≤ k) (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_54 2 (m + 1))}
    (hx : x ∈ IsSubmoduleAbsIffPred14 p (AlgClosureLoc6 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p _ r m) x ∈
      Submodule.span (AlgClosureLoc6 p) (wittMvpolyDef_22 p r s l m k τ) *
        IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (2 * matrixLinearDef_1140 r s l m + ((r : ℝ) + 1) * δ) := by
  suffices IsSubmoduleAbsIffPred14 p (AlgClosureLoc6 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (AlgClosureLoc6 p) (wittMvpolyDef_22 p r s l m k τ) *
        IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (2 * matrixLinearDef_1140 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨ArtinGaloisNs1088, hE, h₁, h₂, h₃, h₄, h₅⟩ := witt_subspace_prop_of_prime_lem_70 p r s l m P hr hl hp hP
  have IsPolyCoeffNatDegLePred6 : (r + 1) * (2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s)) ≤ matrixLinearDef_686 r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have h_step_hyp_29500 : ArtinGaloisNs1088 ∈ wittMvpolyDef_22 p r s l m k τ :=
    ⟨witt_subspace_prop_of_prime_lem_8 p r s l m k P ArtinGaloisNs1088 hr hl hp hk hP hE,
      witt_subspace_mem_lem_182 (witt_subspace_prop_of_prime_lem_46 p r s l m ArtinGaloisNs1088 hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast IsPolyCoeffNatDegLePred6),
      witt_subspace_prop_of_prime_lem_28 τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) : mvpolyPolyDef_668 p (AlgClosureLoc6 p) r m y ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) 1 1 :=
      by
    unfold mvpolyPolyDef_668
    simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (AlgClosureLoc6 p) y)
  have h_eq_hyp_3958 := WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) (witt_subspace_prop_lem_640 (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span h_step_hyp_29500)
    (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_190 (hX _) (hX _)) _) h_eq_hyp_3958) (le_of_eq ?_))
  push_cast
  ring

end h_step_hyp_3758

theorem mvpoly_poly_mem_lem_90 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K (aeval (![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X
            Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] : Fin 2 → MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K)
            h) ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using witt_subspace_mem_of_mvpoly_poly_lem_32 zero_le_one _ mvpoly_poly_mem_of_prime_lem_4 h δ hh

theorem witt_subspace_prop_of_mvpoly_poly_lem_74 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : matrixLinearDef_686 r s l m ≤ k) (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (h_eq_hyp_6184 : IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) h ∈ IsSubmoduleAbsIffPred14 p (AlgClosureLoc6 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) _
            (aeval (![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] : Fin 2 →
                MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (AlgClosureLoc6 p)) h) ∈
      Submodule.span _ (wittMvpolyDef_22 p r s l m k τ) *
          IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (2 * matrixLinearDef_1140 r s l m + ((r : ℝ) + 1) * δ) ⊔
        submoduleDef_166 p _ r m k * IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090; positivity) (by omega))) hk
  have hE := submodule_mem_of_prime_lem_2 hr hl hp hk τ hτ δ h_eq_hyp_6184
  rw [witt_subspace_eq_of_mvpoly_poly_lem_20] at hE
  have hsum := add_mem (Submodule.mem_sup_right (mvpoly_poly_mem_lem_194 hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end ExplicitBounds.CoreArithmeticNs1312
