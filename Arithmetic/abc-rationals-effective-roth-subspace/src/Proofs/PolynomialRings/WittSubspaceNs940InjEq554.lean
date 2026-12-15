import Proofs.ArtinGalois.WittSubspaceNs940MvpolyPoly380

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open MvPolynomial

private theorem inj_eq_lem_554 (s : ℕ) : Function.Injective (artinGaloisDef_46 (s := s)) := fun x y h ↦ by
  have h' : algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_666 s) x = algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_666 s) y :=
    congrArg Subtype.val h
  rw [IsScalarTower.algebraMap_apply (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s),
    IsScalarTower.algebraMap_apply (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (artinGaloisDef_666 s) y] at h'
  exact IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) ((algebraMap (artinGaloisDef_1536 s) _).injective h')

end ExplicitBounds.WittSubspaceNs940
open ExplicitBounds.WittSubspaceNs940 MvPolynomial in
theorem ExplicitBounds.WittSubspaceNs940.polynomial_rings_eq_lem_4200 : ExplicitBounds.WittSubspaceNs940.CombinatoricsGraphNs1104 := by
  intro s t
  let f : mvpolyPolyDef_380 s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  have := RingHom.ker_isPrime f
  obtain ⟨Q, hQ, hQf⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := artinGaloisDef_1112 s)
    (RingHom.ker f) (by simp [(RingHom.injective_iff_ker_eq_bot _).1 (inj_eq_lem_554 s)])
  let p := Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))
  have hp : ∀ a ∈ p, f a = 0 := fun a ha ↦ by
    rw [← RingHom.mem_ker, ← hQf]
    exact ha
  let : Algebra (mvpolyPolyDef_380 s ⧸ p) ℂ := (Ideal.Quotient.lift p f hp).toAlgebra
  have : Module.IsTorsionFree (mvpolyPolyDef_380 s ⧸ p) (artinGaloisDef_1112 s ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (mvpolyPolyDef_380 s ⧸ p) (artinGaloisDef_1112 s ⧸ Q) := Algebra.IsIntegral.quotient
  have : Algebra.IsAlgebraic (mvpolyPolyDef_380 s ⧸ p) (artinGaloisDef_1112 s ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (mvpolyPolyDef_380 s ⧸ p) ℂ := Module.isTorsionFree_iff_algebraMap_injective.2
    (RingHom.lift_injective_of_ker_le_ideal p hp hQf.ge)
  let φ : (artinGaloisDef_1112 s ⧸ Q) →ₐ[mvpolyPolyDef_380 s ⧸ p] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i ↦ ?_⟩
  change φ (algebraMap (mvpolyPolyDef_380 s ⧸ p) (artinGaloisDef_1112 s ⧸ Q) (Ideal.Quotient.mk p (X i))) = t i
  rw [φ.commutes]
  simp [RingHom.algebraMap_toAlgebra, f]

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open Polynomial

private theorem polynomial_rings_exists_of_inj_nat_deg_lem {R L : Type*} [CommRing R] [Field L] [IsAlgClosed L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L))
    (hint : ∀ z : L, IsIntegral R z → ∃ y : R, algebraMap R L y = z) {q : R[X]} (hq : q.Monic)
    (IsPolyCoeffNatDegLePred6 : q.natDegree ≠ 0) : ∃ y, q.IsRoot y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap R L)) <| by
    rw [degree_eq_natDegree (hq.map _).ne_zero, hq.natDegree_map]
    exact_mod_cast IsPolyCoeffNatDegLePred6
  obtain ⟨y, rfl⟩ := hint z ⟨q, hq, by rwa [IsRoot, eval_map] at hz⟩
  exact ⟨y, (map_eq_zero_iff _ hinj).1 (by rwa [IsRoot, eval_map, eval₂_at_apply] at hz)⟩

private theorem polynomial_rings_eq_lem_4508 (s : ℕ) (z : artinGaloisDef_666 s)
    (hz : IsIntegral (artinGaloisDef_1112 s) z) : ∃ y : artinGaloisDef_1112 s, algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s) y = z :=
  ⟨⟨z, isIntegral_trans z hz⟩, rfl⟩

theorem poly_nat_deg_exists_lem (s : ℕ) (χ : artinGaloisDef_1112 s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (artinGaloisDef_1112 s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q IsPolyCoeffNatDegLePred6 hq hc
    simp [eq_one_of_monic_natDegree_zero hq IsPolyCoeffNatDegLePred6] at hc
  | succ n ih =>
    intro q IsPolyCoeffNatDegLePred6 hq hc
    obtain ⟨y₀, hy₀⟩ := polynomial_rings_exists_of_inj_nat_deg_lem Subtype.val_injective
      (polynomial_rings_eq_lem_4508 s) hq (by omega)
    have hfac : (X - C y₀) * (q /ₘ (X - C y₀)) = q := mul_divByMonic_eq_iff_isRoot.2 hy₀
    have hq₁ : (q /ₘ (X - C y₀)).Monic :=
      (monic_X_sub_C y₀).of_mul_monic_left (by rw [hfac]; exact hq)
    rw [← hfac, Polynomial.map_mul, IsRoot, eval_mul] at hc
    rcases mul_eq_zero.1 hc with h | h
    · rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at h
      exact ⟨y₀, hy₀, (sub_eq_zero.1 h).symm⟩
    · obtain ⟨y, hy, rfl⟩ := ih _ (by rw [natDegree_divByMonic _ (monic_X_sub_C y₀), IsPolyCoeffNatDegLePred6,
        natDegree_X_sub_C, Nat.add_sub_cancel]) hq₁ h
      exact ⟨y, by rw [IsRoot, ← hfac, eval_mul, hy.eq_zero, mul_zero], rfl⟩

theorem nat_deg_eq_lem_72 : WittSubspaceNs704 := fun s q χ c hq hc ↦
  poly_nat_deg_exists_lem s χ c q.natDegree q rfl hq hc

private theorem prod_eq_of_inj_lem_10 {R L F : Type*} [CommRing R] [Field L] [IsAlgClosed L]
    [Algebra R L] [Field F] (hinj : Function.Injective (algebraMap R L))
    (hint : ∀ z : L, IsIntegral R z → ∃ y : R, algebraMap R L y = z) (χ : R →+* F) :
    ∀ (n : ℕ) (q : R[X]) (c : Fin n → F), q.Monic → q.map χ = ∏ i, (X - C (c i)) →
      ∃ y : Fin n → R, q = ∏ i, (X - C (y i)) ∧ ∀ i, χ (y i) = c i := by
  intro n
  induction n with
  | zero =>
    intro q c hq h
    refine ⟨Fin.elim0, ?_, fun i ↦ i.elim0⟩
    rw [Fin.prod_univ_zero] at h ⊢
    exact eq_one_of_monic_natDegree_zero hq (by rw [← hq.natDegree_map χ, h, natDegree_one])
  | succ n ih =>
    intro q c hq h
    obtain ⟨y₀, hy₀⟩ := polynomial_rings_exists_of_inj_nat_deg_lem hinj hint hq <| by
      rw [← hq.natDegree_map χ, h, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (c i)]
      simp
    have hfac : (X - C y₀) * (q /ₘ (X - C y₀)) = q := mul_divByMonic_eq_iff_isRoot.2 hy₀
    have hq₁ : (q /ₘ (X - C y₀)).Monic :=
      (monic_X_sub_C y₀).of_mul_monic_left (by rw [hfac]; exact hq)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (q.map χ).eval (χ y₀) = 0 := by rw [eval_map, eval₂_at_apply, hy₀.eq_zero, map_zero]
    rw [h, eval_prod] at matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 matrix_linear_eq_of_mvpoly_poly_lem_12
    have hcj : χ y₀ = c j := by simpa [sub_eq_zero] using hj
    have h₁ : (q /ₘ (X - C y₀)).map χ = ∏ i : Fin n, (X - C (c (j.succAbove i))) := by
      refine mul_left_cancel₀ (X_sub_C_ne_zero (c j)) ?_
      rw [← Fin.prod_univ_succAbove (fun i ↦ X - C (c i)) j, ← h, ← hcj]
      conv_rhs => rw [← hfac]
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    obtain ⟨y, hy, hχ⟩ := ih _ _ hq₁ h₁
    refine ⟨Fin.insertNth j y₀ y, ?_, fun i ↦ ?_⟩
    · rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      rw [← hy, hfac]
    · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · rw [Fin.insertNth_apply_same, hcj]
      · rw [Fin.insertNth_apply_succAbove, hχ]

end ExplicitBounds.WittSubspaceNs940

theorem ExplicitBounds.WittSubspaceNs940.core_arithmetic_eq_lem_23750 : ExplicitBounds.WittSubspaceNs940.IsPolyProdExistsPred2 := fun s n q χ c hq h ↦
  prod_eq_of_inj_lem_10 Subtype.val_injective (polynomial_rings_eq_lem_4508 s) χ n q c
    hq h

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open Polynomial
theorem core_arithmetic_le_lem_694 : IsPolyCoeffLePred := by
  intro X b s q y hX hq h_step_hyp_40776 hy χ r hr hT
  have h_step_hyp_62182 : (2 : ℝ) ≤ X * r := by
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hM : (1 : ℝ) ≤ (X * r) ^ b := one_le_pow₀ (by linarith)
  have hq' : (q.map χ).Monic := hq.map χ
  have hcb : cauchyBound (q.map χ) ≤ ⟨(X * r) ^ b, by positivity⟩ + 1 := by
    rw [cauchyBound, hq'.leadingCoeff, nnnorm_one, div_one]
    refine add_le_add (Finset.sup_le fun k _ ↦ ?_) le_rfl
    simp only [coeff_map]
    exact h_step_hyp_40776 k χ r hr hT
  have h1 : ‖χ y‖ < (X * r) ^ b + 1 := by
    exact_mod_cast (IsRoot.norm_lt_cauchyBound hq'.ne_zero (hy.map (f := χ))).trans_le hcb
  calc ‖χ y‖ ≤ (X * r) ^ b * (X * r) := by nlinarith
    _ = (X * r) ^ (b + 1) := (pow_succ _ _).symm

end ExplicitBounds.WittSubspaceNs940
