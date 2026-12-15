import Proofs.MatrixLinear.CoreArithmeticNs1312MatrixLinear1212
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem
import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansion
import Proofs.WittSubspace.WittSubspaceNs1048Prime54

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open PlacedTensorLiouville.MatrixLinearNs1650 (sig)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex polynomial_rings_le_lem_380)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_400 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : ArtinGaloisNs1088 p ι S) (f : κ → MvPolynomial ι ℤ) (Q : CoreArithmeticNs16 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun k => ?_) Q
  rw [ArtinGaloisNs1088.map, polynomial_rings_eq_of_mvpoly_poly_lem_440, polynomial_rings_eq_of_mvpoly_poly_lem_440, polynomial_rings_eq_of_mvpoly_poly_lem_440]
  congr 2
  funext i
  exact witt_eq_lem_228 (K := K) (dep := fun _ : ι => n) z i

private theorem polynomial_rings_le_of_mvpoly_poly_lem_52 {ι : Type} {dep : ι → ℕ} {A : CoreArithmeticNs16 K dep} {v : ConvexMeasureNs106 dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : CombinatoricsGraphNs4 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := supp_exists_lem_20 ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem supp_mem_lem_84 {ι : Type} {dep : ι → ℕ} {Q : CoreArithmeticNs16 K dep}
    (v : ConvexMeasureNs106 dep) (k : ℕ) {a : CombinatoricsGraphNs4 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem coeff_dvd_lem_22 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : ArtinGaloisNs1088 p (Fin 3) S) {Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (hQ : ev K _ (wittSubspaceDef_382 p K m v e) Q ∈ IsSubmoduleAbsLePred14 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (primeDef_54 2 (m + 1)) (fun k => sig v e z (WittSubspaceNs372.matrixLinearDef_184 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (submoduleDef_8 m) ^ M ∣ ev K _ (wittSubspaceDef_382 p K m v e) Q := WittSubspaceNs372.witt_subspace_dvd_of_mvpoly_poly_lem_2 fun a ha => by
    have h2 : g ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (WittSubspaceNs372.matrixLinearDef_184 k)) =
        sig v e y (WittSubspaceNs372.matrixLinearDef_184 k) := fun y k => by
    simpa using WittSubspaceNs372.convex_measure_eq_lem_454 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : wittSubspaceDef_382 p K m v e = fun k => aeval (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (WittSubspaceNs372.matrixLinearDef_184 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (primeDef_54 3 (m + 1)) z) h1
  rw [map_pow, ideal_eq_lem_354, h3, witt_subspace_eq_of_mvpoly_poly_lem_400] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem coeff_eq_lem_426 (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y).coeff 0 = X (matrixLinearDef_1126 y) := by
  simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, matrixLinearDef_1126]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_464 (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    mvpolyPolyDef_668 p K r m y = X (matrixLinearDef_1126 y) ^ p ^ m := by
  rw [mvpolyPolyDef_668, IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_426]
  rfl

private theorem witt_subspace_eq_lem_2426 {y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r} (h0 : y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20) (h1
    : y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) :
    core_arithmetic_eq_lem_8322 p K r m (X (matrixLinearDef_1126 y)) = X (matrixLinearDef_1126 y) := by
  rw [core_arithmetic_eq_lem_8322, ideal_eq_lem_354]
  change (if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 then _ else if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then _ else threeSiteGhzOrWittVar p
      (matrixLinearDef_1212 r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, coeff_eq_lem_426]

variable (p K r m) in
private def wittSubspaceDef_1032 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K)
      (mvpolyPolyDef_336 r),
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) (mvpolyPolyPrimeDef_26
            r)]

private theorem witt_subspace_eq_lem_2990 (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    core_arithmetic_eq_lem_8322 p K r m (ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p K r m) P) =
      ev K (primeDef_54 2 (m + 1)) (wittSubspaceDef_1032 p K r m + matrixLinearDef_1490 p K r m) P := by
  have h1 : matrixLinearDef_1490 p K r m = fun k => aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K)
      ((![X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * X
          Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104] : Fin 2 → MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [matrixLinearDef_1490]
  conv_lhs => rw [h1, core_arithmetic_eq_lem_8322, witt_subspace_eq_of_mvpoly_poly_lem_400]
  congr 2
  funext k
  fin_cases k <;> simp [wittSubspaceDef_1032, matrixLinearDef_1490] <;> ring

private theorem witt_subspace_prop_lem_640 (k : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (matrixLinearDef_1212 r m) K (m + 1) {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} (0 :
        ArtinGaloisNs1088 p (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K)) (-1) m
      (matrixLinearDef_1490 p K r m k) := by
  have h : ∀ y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (matrixLinearDef_1212 r m) K (m + 1) {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20,
      Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}
      (0 : ArtinGaloisNs1088 p (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K)) (if y ∈ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset
          (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) then -1 else 0) m
      (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y) := fun y => by
    simpa [ArtinGaloisNs1088.map] using witt_subspace_mem_lem_446 (dep := matrixLinearDef_1212 r m) (K := K) (n := m + 1)
      {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} (0 : ArtinGaloisNs1088 p (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10).pow r).mul (h Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20)).core_arithmetic_eq_lem_216 (by simp)
  · exact (((h Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44).pow r).mul (h Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)).core_arithmetic_eq_lem_216 (by simp)

private theorem witt_subspace_eq_lem_2120 (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : ArtinGaloisNs1088 p (Fin 3) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)), z 1 = threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) ∧
      wittSubspaceDef_1032 p K r m = fun k => sig v (ex r j) z (WittSubspaceNs372.matrixLinearDef_184 k) := by
  set w := threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r v) = w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) ^ ex r j * c := by
    rw [Arithmetic2.WittSubspaceNs70.tensorPower, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have matrix_linear_eq_lem_13958 : aeval w (mvpolyPolyDef_336 r) = aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 0) *
      (aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 2) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 1) + w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w
          (Arithmetic2.WittSubspaceNs70.tensorPower r 1) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 2)) := by
    simp [mvpolyPolyDef_336]
  have artin_galois_le_lem_2990 : aeval w (mvpolyPolyPrimeDef_26 r) = aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 1) *
      (aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 2) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 0) - w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w
          (Arithmetic2.WittSubspaceNs70.tensorPower r 0) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 2)) := by
    simp [mvpolyPolyPrimeDef_26]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_1212 r m))),
      (fun k => sig 0 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (mvpolyPolyPrimeDef_26 r), w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u 0 j), c * w
      Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r *
      (aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 2) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 1) + w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w
          (Arithmetic2.WittSubspaceNs70.tensorPower r 1) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, wittSubspaceDef_1032, matrix_linear_eq_lem_13958, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w (mvpolyPolyDef_336 r), w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u 1 j), c *
      w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r *
      (aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 2) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 0) - w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w
          (Arithmetic2.WittSubspaceNs70.tensorPower r 0) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, wittSubspaceDef_1032, artin_galois_le_lem_2990, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (mvpolyPolyPrimeDef_26 r), w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u 2 j), c *
      (w Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 0) * w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 1) + w
          Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (Arithmetic2.WittSubspaceNs70.tensorPower r 1) *
        w (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, wittSubspaceDef_1032, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem witt_subspace_lt_lem_156 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem WittSubspaceNs324.witt_subspace_prop_lem_600 {s l : ℕ} {y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r}
    (h0 : y ∉ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))) (h1 : ∀ v j,
        y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) {N : ℕ}
    {a : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m)}
    (h : WittSubspaceNs324 p r s l m (Finsupp.single (matrixLinearDef_1126 y) N + a)) :
    WittSubspaceNs324 p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : deg_ne_lem p (wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)))
        (Finsupp.single (matrixLinearDef_1126 (m := m) y) N) = 0 := by
      rw [deg_ne_lem, Finsupp.weight_single]
      change N • (wittSubspaceDef_564 _ y * _) = 0
      simp [wittSubspaceDef_564, h0]
    rwa [witt_subspace_le_lem_1044, e, zero_add] at h
  · have ne : matrixLinearDef_1126 (m := m) (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) ≠ matrixLinearDef_1126 y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem witt_subspace_prop_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_54 2 (m + 1))) (ArtinGaloisNs1088 : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ TensorLiouvilleNs122 p (AlgClosureLoc6 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p (AlgClosureLoc6 p) r m) P =
      (mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_1140
          r s l m * ArtinGaloisNs1088) :
    ∀ a ∈ (core_arithmetic_eq_lem_8322 p (AlgClosureLoc6 p) r m ArtinGaloisNs1088).support, WittSubspaceNs324 p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (core_arithmetic_eq_lem_8322 p (AlgClosureLoc6 p) r m) hE
  rw [witt_subspace_eq_lem_2990, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ P subset_rfl, witt_subspace_eq_lem_464, witt_subspace_eq_lem_464, map_mul,
    map_pow, map_mul, map_pow, map_pow, witt_subspace_eq_lem_2426 (by simp) (by simp),
    witt_subspace_eq_lem_2426 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := supp_mem_lem_84 (matrixLinearDef_1126 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10)
    (p ^ m * matrixLinearDef_1140 r s l m)
    (supp_mem_lem_84 (matrixLinearDef_1126 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) (p ^ m * matrixLinearDef_1140 r s
        l m) ha)
  rw [← h1] at h2
  refine .witt_subspace_prop_lem_600 (y := Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) (N := p ^ m * matrixLinearDef_1140 r s l m)
      (by simp) (by simp)
    (.witt_subspace_prop_lem_600 (y := Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) (N := p ^ m * matrixLinearDef_1140 r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ deg_ne_lem p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := supp_exists_lem_20 hI
    have h3 := WittSubspaceNs372.witt_subspace_mem_lem_246 (dep := matrixLinearDef_1212 r m) (fun _ => le_rfl)
      (witt_subspace_prop_lem_640 (p := p) (K := AlgClosureLoc6 p) (r := r) (m := m)) I
    rw [matrix_linear_eq_zero_lem_934, AlgHom.id_apply] at h3
    have h4 := supp_iff_lem_72.1 h3 c hc
    have h5 := witt_subspace_le_lem_98 (p := p) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20,
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))) b
    rw [witt_subspace_le_lem_1044]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := witt_subspace_eq_lem_2120 (p := p) (K := AlgClosureLoc6 p) (m := m) v j
    have h3 := witt_subspace_iff_lem_34.1 ((witt_subspace_iff_lem_44.1 hP).2 v (ex r j) (by omega) (polynomial_rings_le_lem_380 (by omega) j).2) I
    have h4 := coeff_dvd_lem_22
      (M := (ex r j - 1) * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := witt_subspace_lt_lem_156 (T := Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          deg_ne_lem p 1 I)
        (by rw [Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, coeff_eq_lem_426, ← hb] at h4
    exact polynomial_rings_le_of_mvpoly_poly_lem_52 (h4.mul_right _) hI

end ExplicitBounds.CoreArithmeticNs1312
