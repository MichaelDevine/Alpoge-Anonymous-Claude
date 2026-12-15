import Proofs.WittSubspace.CoreArithmeticNs1312MvpolyPolyEq
import Proofs.CoreArithmetic.CoreArithmeticNs1312CoreArithmeticLt

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Helpers

variable {p : ℕ}

private theorem witt_subspace_mem_of_submodule_lem_24 [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n}
    {j : ℕ} {x : CoreArithmeticNs16 K fun _ : ι => n} (h1 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic2.submoduleAbsDef_20 p K n k rr ⊔
      Arithmetic2.null p K n k rr τ γ U j) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem witt_subspace_mem_of_submodule_lem_22 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem matrix_linear_mem_of_submodule_prime_lem_4 [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (AlgClosureLoc6 p) (CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m))}
    {M' : Submodule (AlgClosureLoc6 p) (CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_132 d r m))}
    (hM : M.map (matrixLinearDef_244 p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)}
    (hx : x ∈ M * IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 a) :
    matrixLinearDef_244 p _ d r m i x ∈ M' * IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 a := by
  have hN : (IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) 1 a).map (matrixLinearDef_244 p _ d r m i).toLinearMap ≤
      IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => artin_galois_mem_of_prime_lem_12 p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (matrixLinearDef_244 p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact witt_subspace_mem_of_submodule_lem_22 hM hN hx'

private theorem submodule_mem_of_prime_lem [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m))) (a b : ℝ) {x : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)}
    (hx : x ∈ Submodule.span _ S * IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 a ⊔
      submoduleDef_166 p (AlgClosureLoc6 p) r m k * IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 b) :
    matrixLinearDef_244 p _ d r m i x ∈
      Submodule.span _ ((matrixLinearDef_244 p _ d r m i).toLinearMap '' S) *
          IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 a ⊔
        submoduleDef_300 p (AlgClosureLoc6 p) d r m k * IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 b := by
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (matrix_linear_mem_of_submodule_prime_lem_4 i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (matrix_linear_mem_of_submodule_prime_lem_4 i (artin_galois_le_of_prime_lem_24 p d r m k i) core_arithmetic_eq_lem_15176))

private theorem submodule_le_of_prime_lem [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (AlgClosureLoc6 p) {mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred ^ G} ⊔
        submoduleDef_166 p (AlgClosureLoc6 p) r m k).map (matrixLinearDef_244 p _ d r m i).toLinearMap ≤
      Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ G} ⊔
        submoduleDef_300 p (AlgClosureLoc6 p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (artin_galois_le_of_prime_lem_24 p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, mvpolyPolyDef_668, witt_subspace_eq_of_mvpoly_poly_lem_106, rename_X]

private theorem witt_subspace_prop_of_submodule_lem [Fact p.Prime] {d r s l m κ k : ℕ} (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ)
    (hk : d * (matrixLinearDef_686 r s l m + Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_132 d r m))
    (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (matrixLinearDef_686 r s l m) ∧
      g i ∈ IsSubmoduleAbsLePred p (primeDef_132 d r m) _ (fun x => τ x.1) (primeDef_114 r s l m τ) ∧
      g i ∈ (Submodule.span _
          {IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) (AlgClosureLoc6 p) (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090
              m * (l - (2 * s + 1)))} ⊔
        submoduleDef_300 p _ d r m k) *
          IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (matrixLinearDef_686 r s l m)) :
    ∏ i, g i ∈ Arithmetic2.WittSubspaceNs70.submodulePrimeDef_8 p (AlgClosureLoc6 p) d r m k τ (Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ τ) (Arithmetic2.WittSubspaceNs70.absSumAbsDef d s l m κ)
        1 := by
  classical
  set G := Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ matrixLinearDef_686 r s l m := Nat.cast_nonneg _
  have h_le_hyp_14672 : (d : ℝ) * (matrixLinearDef_686 r s l m + G) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) (AlgClosureLoc6 p) (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ G} ≤
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 G := fun i => by
    have hX : IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) (AlgClosureLoc6 p) (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ∈
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 1 := by
      simpa using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (AlgClosureLoc6 p) (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using abs_mem_lem_232 hX G)
  have hy : ∀ i, g i ∈ Submodule.span (AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) (AlgClosureLoc6 p) (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred, i)) ^ G} *
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (matrixLinearDef_686 r s l m) ⊔
      submoduleDef_300 p _ d r m k *
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (matrixLinearDef_686 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_300 p _ d r m k) _ g
    (β := G + matrixLinearDef_686 r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine witt_subspace_mem_of_submodule_lem_24 (rr := submoduleDef_154 p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hG]
  · refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432,
      primeDef_114]
    push_cast; ring
  · obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (witt_subspace_mem_of_submodule_lem_22 ?_ (witt_subspace_mem_lem_394 (by nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hG])) hu)
      (witt_subspace_mem_of_submodule_lem_22 (le_sup_right.trans le_sup_left) (witt_subspace_mem_lem_394 (by linarith)) core_arithmetic_eq_lem_15176)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem matrix_linear_prop_of_mvpoly_poly_lem_496 (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (h_eq_hyp_6184 : IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) h ∈ IsSubmoduleAbsIffPred14 p (AlgClosureLoc6 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ 0) ∈
      (Arithmetic2.WittSubspaceNs70.submodulePrimeDef_8 p (AlgClosureLoc6 p) d r m k τ (Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ τ) (Arithmetic2.WittSubspaceNs70.absSumAbsDef d s l m κ) 1 ⊔
          submoduleDef_300 p (AlgClosureLoc6 p) d r m k) *
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 ((Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨norm_le_lem_480, -, h_step_hyp_62032⟩ := combinatorics_graph_le_lem_2138 s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) _
    (aeval (![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a] : Fin 2 → MvPolynomial
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (AlgClosureLoc6 p)) h)
  have matrix_linear_le_lem_796 := witt_subspace_prop_of_mvpoly_poly_lem_74 p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    h_eq_hyp_6184
  have h_mem_hyp_2840 : IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ 0) =
      ∏ i, matrixLinearDef_244 p _ d r m i y := by
    simp [IsMvpolyPolyProdLePred, y, witt_subspace_eq_of_mvpoly_poly_lem_106, mvpoly_poly_eq_lem_276]
  rw [h_mem_hyp_2840]
  have hg0 : (0 : ℝ) ≤ matrixLinearDef_1140 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ matrixLinearDef_686 r s l m := Nat.cast_nonneg _
  have h_eq_hyp_1956 : (0 : ℝ) ≤ r * δ := by positivity
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (AlgClosureLoc6 p) ((matrixLinearDef_244 p _ d r m i).toLinearMap '' wittMvpolyDef_22 p r s l m k τ) ≤
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (matrixLinearDef_686 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact artin_galois_mem_of_prime_lem_12 p d r m i 1 _ Q hQ.2.1)
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_300 p _ d r m k)
    (fun i => Submodule.span _ ((matrixLinearDef_244 p _ d r m i).toLinearMap '' wittMvpolyDef_22 p r s l m k τ))
    (fun i => matrixLinearDef_244 p _ d r m i y)
    (β := matrixLinearDef_686 r s l m + (2 * matrixLinearDef_1140 r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => submodule_mem_of_prime_lem d r m k i _ _ _ matrix_linear_le_lem_796)
    (fun i => artin_galois_mem_of_prime_lem_12 p d r m i 1 _ _ (mvpoly_poly_mem_lem_90 p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (core_arithmetic_le_lem_6488 d r s l m κ δ hd hr hδ)
  push_cast at hb
  have zmodZmodDef_176 : ∏ i, Submodule.span (AlgClosureLoc6 p)
      ((matrixLinearDef_244 p _ d r m i).toLinearMap '' wittMvpolyDef_22 p r s l m k τ) ≤
        Arithmetic2.WittSubspaceNs70.submodulePrimeDef_8 p (AlgClosureLoc6 p) d r m k τ (Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ τ) (Arithmetic2.WittSubspaceNs70.absSumAbsDef d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine witt_subspace_prop_of_submodule_lem τ ((core_arithmetic_le_lem_2776 d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_eq_hyp_8364⟩ := hg (Finset.mem_univ i)
    rw [← h_eq_hyp_8364]
    exact ⟨artin_galois_mem_of_prime_lem_12 p d r m i 1 _ Q hQ.2.1, artin_galois_mem_of_prime_lem_12 p d r m i τ _ Q hQ.2.2,
      matrix_linear_mem_of_submodule_prime_lem_4 i (submodule_le_of_prime_lem d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (witt_subspace_mem_of_submodule_lem_22 (zmodZmodDef_176.trans le_sup_left) (witt_subspace_mem_lem_394 ?_) hu)
    (witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 ?_) core_arithmetic_eq_lem_15176)
  · nlinarith [mul_nonneg core_arithmetic_exists_lem_828 hK0]
  · nlinarith

end ExplicitBounds.CoreArithmeticNs1312
