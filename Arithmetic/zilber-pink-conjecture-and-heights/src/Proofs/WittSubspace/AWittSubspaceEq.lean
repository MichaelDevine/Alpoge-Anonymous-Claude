import Proofs.MatrixLinear.AMvpolyPoly726
import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansionPart2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650 (sig)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex polynomial_rings_le_lem_380)

namespace WittSubspaceNs870

theorem witt_subspace_eq_of_mvpoly_poly_lem_66 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_eq_of_mvpoly_poly_lem_442 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : ArtinGaloisNs1088 p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : CoreArithmeticNs16 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun k => ?_) Q
  rw [ArtinGaloisNs1088.map, witt_subspace_eq_of_mvpoly_poly_lem_66, witt_subspace_eq_of_mvpoly_poly_lem_66, witt_subspace_eq_of_mvpoly_poly_lem_66]
  congr 2
  funext i
  exact witt_eq_lem_228 (K := K) (dep := fun _ : ι => n) z i

theorem witt_subspace_le_of_supp_lem {ι : Type} {dep : ι → ℕ} {A : CoreArithmeticNs16 K dep} {v : ConvexMeasureNs106 dep} {M : ℕ} (h : X v ^ M ∣ A) {a : CombinatoricsGraphNs4 dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := supp_exists_lem_20 ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

theorem supp_mem_lem_34 {ι : Type} {dep : ι → ℕ} {Q : CoreArithmeticNs16 K dep} (v : ConvexMeasureNs106 dep) (k : ℕ) {a : CombinatoricsGraphNs4 dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

theorem coeff_dvd_lem_24 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : ArtinGaloisNs1088 p (Fin 3) S)
    {Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (hQ : ev K _ (wittSubspaceDef_382 p K m v e) Q ∈ IsSubmoduleAbsLePred14 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (primeDef_54 2 (m + 1)) (fun k => sig v e z (WittSubspaceNs372.matrixLinearDef_184 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (submoduleDef_8 m) ^ M ∣ ev K _ (wittSubspaceDef_382 p K m v e) Q := WittSubspaceNs372.witt_subspace_dvd_of_mvpoly_poly_lem_2 fun a ha => by
    have h2 : g ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (primeDef_54 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (WittSubspaceNs372.matrixLinearDef_184 k)) = sig v e y (WittSubspaceNs372.matrixLinearDef_184 k) := by
    intro A _ y k
    have := WittSubspaceNs372.convex_measure_eq_lem_454 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : wittSubspaceDef_382 p K m v e = fun k => aeval (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (WittSubspaceNs372.matrixLinearDef_184 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ideal_eq_lem_354, h3, witt_subspace_eq_of_mvpoly_poly_lem_442] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

theorem witt_coeff_eq_lem_62 (y : ArtinGaloisFramesNs r) : (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y).coeff 0 = X (matrixLinearDef_972 y) := by
  simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, matrixLinearDef_972]

theorem witt_subspace_ne_lem_40 (y : ArtinGaloisFramesNs r) : mvpolyPolyDef_868 p K r m y = X (matrixLinearDef_972 y) ^ p ^ m := by
  rw [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, aeval_X, witt_coeff_eq_lem_62]
  rfl

theorem poly_eq_lem_244 {y : ArtinGaloisFramesNs r} (h0 : y ≠ ArtinGaloisFramesNs.absDef_20) (h1 : y ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) : core_arithmetic_eq_lem_8322 p K r m (X (matrixLinearDef_972 y)) = X (matrixLinearDef_972 y) := by
  rw [core_arithmetic_eq_lem_8322, ideal_eq_lem_354]
  show (if y = ArtinGaloisFramesNs.absDef_20 then _ else if y = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then _ else threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, witt_coeff_eq_lem_62]

variable (p K r m) in
def ArtinGaloisStruct12 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyDef_726 r),
    threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyPrimeDef_4 r)]

theorem witt_subspace_eq_lem_3504 (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    core_arithmetic_eq_lem_8322 p K r m (ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p K r m) P) = ev K (primeDef_54 2 (m + 1)) (ArtinGaloisStruct12 p K r m + matrixLinearDef_766 p K r m) P := by
  have h1 : matrixLinearDef_766 p K r m = fun k => aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K)
      ((![X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * X ArtinGaloisFramesNs.absDef_20, X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104] : Fin 2 → MvPolynomial (ArtinGaloisFramesNs r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [matrixLinearDef_766]
  conv_lhs => rw [h1, core_arithmetic_eq_lem_8322, witt_subspace_eq_of_mvpoly_poly_lem_442]
  congr 2
  funext k
  fin_cases k
  · simp [ArtinGaloisStruct12, matrixLinearDef_766]
    ring
  · simp [ArtinGaloisStruct12, matrixLinearDef_766]
    ring

theorem witt_subspace_prop_lem_988 (k : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (matrixLinearDef_134 r m) K (m + 1) {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} (0 : ArtinGaloisNs1088 p (ArtinGaloisFramesNs r) K)) (-1) m (matrixLinearDef_766 p K r m k) := by
  have h : ∀ y : ArtinGaloisFramesNs r, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (matrixLinearDef_134 r m) K (m + 1) {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} (0 : ArtinGaloisNs1088 p (ArtinGaloisFramesNs r) K))
      (if y ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) then -1 else 0) m (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y) := fun y => by
    have := witt_subspace_mem_lem_446 (dep := matrixLinearDef_134 r m) (K := K) (n := m + 1) {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} (0 : ArtinGaloisNs1088 p (ArtinGaloisFramesNs r) K) y
      (Nat.lt_succ_self m)
    simpa [ArtinGaloisNs1088.map] using this
  fin_cases k
  · exact (((h ArtinGaloisFramesNs.polynomial_rings_exists_lem_10).pow r).mul (h ArtinGaloisFramesNs.absDef_20)).core_arithmetic_eq_lem_216 (by simp)
  · exact (((h ArtinGaloisFramesNs.artinGaloisDef_44).pow r).mul (h ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)).core_arithmetic_eq_lem_216 (by simp)

theorem witt_subspace_eq_lem_1962 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

theorem witt_subspace_eq_lem_3124 {A : Type} [CommRing A] (w : ArtinGaloisFramesNs r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (ArtinGaloisFramesNs.u v j) ∧ ![w ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w (mvpolyPolyDef_726 r), w ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (mvpolyPolyPrimeDef_4 r)] =
      fun k => sig v (ex r j) z (WittSubspaceNs372.matrixLinearDef_184 k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (tensorPower r v) = w (ArtinGaloisFramesNs.u v j) ^ ex r j * c := by
    rw [tensorPower, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have matrix_linear_eq_lem_13958 : aeval w (mvpolyPolyDef_726 r) = aeval w (tensorPower r 0) *
      (aeval w (tensorPower r 2) * w (ArtinGaloisFramesNs.q 1) + w ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (tensorPower r 1) * w (ArtinGaloisFramesNs.q 2)) := by
    simp only [mvpolyPolyDef_726, map_mul, map_add, map_pow, aeval_X]
  have artin_galois_le_lem_2990 : aeval w (mvpolyPolyPrimeDef_4 r) = aeval w (tensorPower r 1) *
      (aeval w (tensorPower r 2) * w (ArtinGaloisFramesNs.q 0) - w ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w (tensorPower r 0) * w (ArtinGaloisFramesNs.q 2)) := by
    simp only [mvpolyPolyPrimeDef_4, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (mvpolyPolyPrimeDef_4 r), w (ArtinGaloisFramesNs.u 0 j), c * w ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r *
      (aeval w (tensorPower r 2) * w (ArtinGaloisFramesNs.q 1) + w ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (tensorPower r 1) * w (ArtinGaloisFramesNs.q 2))], rfl, ?_⟩
    rw [(witt_subspace_eq_lem_1962 _ _ _ _).1]
    congr 1
    rw [matrix_linear_eq_lem_13958, hc]
    ring
  · refine ⟨![w ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w (mvpolyPolyDef_726 r), w (ArtinGaloisFramesNs.u 1 j), c * w ArtinGaloisFramesNs.artinGaloisDef_44 ^ r *
      (aeval w (tensorPower r 2) * w (ArtinGaloisFramesNs.q 0) - w ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w (tensorPower r 0) * w (ArtinGaloisFramesNs.q 2))], rfl, ?_⟩
    rw [(witt_subspace_eq_lem_1962 _ _ _ _).2.1]
    congr 2
    rw [artin_galois_le_lem_2990, hc]
    ring
  · refine ⟨![w ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (mvpolyPolyPrimeDef_4 r), w (ArtinGaloisFramesNs.u 2 j), c *
      (w ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval w (tensorPower r 0) * w (ArtinGaloisFramesNs.q 1) + w ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval w (tensorPower r 1) * w (ArtinGaloisFramesNs.q 0))], rfl, ?_⟩
    rw [(witt_subspace_eq_lem_1962 _ _ _ _).2.2]
    congr 1
    rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, hc]
    ring

theorem witt_subspace_eq_lem_3394 (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : ArtinGaloisNs1088 p (Fin 3) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
    z 1 = threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K (ArtinGaloisFramesNs.u v j) ∧ ArtinGaloisStruct12 p K r m = fun k => sig v (ex r j) z (WittSubspaceNs372.matrixLinearDef_184 k) :=
  witt_subspace_eq_lem_3124 (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) v j

theorem polynomial_rings_le_lem_198 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

theorem WittSubspaceNs426.witt_subspace_prop_lem_2 {s l : ℕ} {y : ArtinGaloisFramesNs r} (h0 : y ∉ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r))) (h1 : ∀ v j, y ≠ ArtinGaloisFramesNs.u v j)
    {N : ℕ} {a : CombinatoricsGraphNs4 (matrixLinearDef_134 r m)} (h : WittSubspaceNs426 p r s l m (Finsupp.single (matrixLinearDef_972 y) N + a)) : WittSubspaceNs426 p r s l m a := by
  rcases h with h | h
  · left
    have e : deg_ne_lem p (wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r))) (Finsupp.single (matrixLinearDef_972 (m := m) y) N) = 0 := by
      rw [deg_ne_lem, Finsupp.weight_single]
      show N • (wittSubspaceDef_564 _ y * _) = 0
      rw [wittSubspaceDef_564, if_neg h0, zero_mul, smul_zero]
    rwa [witt_subspace_le_lem_1044, e, zero_add] at h
  · right
    intro v j hj
    have ne : matrixLinearDef_972 (m := m) (ArtinGaloisFramesNs.u v j) ≠ matrixLinearDef_972 y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this

end WittSubspaceNs870
open WittSubspaceNs870

theorem witt_subspace_lt_lem_32 : IsPrimeLePred56 := by
  classical
  intro p _ r s l m P ArtinGaloisNs1088 hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m) hE
  rw [witt_subspace_eq_lem_3504, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ P subset_rfl, witt_subspace_ne_lem_40, witt_subspace_ne_lem_40, map_mul, map_pow, map_mul, map_pow, map_pow,
    poly_eq_lem_244 (by simp) (by simp), poly_eq_lem_244 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := supp_mem_lem_34 (matrixLinearDef_972 ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) (p ^ m * matrixLinearDef_364 r s l m)
    (supp_mem_lem_34 (matrixLinearDef_972 ArtinGaloisFramesNs.artinGaloisDef_44) (p ^ m * matrixLinearDef_364 r s l m) ha)
  rw [← h1] at h2
  refine WittSubspaceNs426.witt_subspace_prop_lem_2 (y := ArtinGaloisFramesNs.artinGaloisDef_44) (N := p ^ m * matrixLinearDef_364 r s l m) (by simp) (by simp)
    (WittSubspaceNs426.witt_subspace_prop_lem_2 (y := ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) (N := p ^ m * matrixLinearDef_364 r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (matrixLinearDef_972 ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) (p ^ m * matrixLinearDef_364 r s l m) + (Finsupp.single (matrixLinearDef_972 ArtinGaloisFramesNs.artinGaloisDef_44) (p ^ m * matrixLinearDef_364 r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ deg_ne_lem p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := supp_exists_lem_20 hI
    have h3 := WittSubspaceNs372.witt_subspace_mem_lem_246 (dep := matrixLinearDef_134 r m) (fun _ => le_rfl) (witt_subspace_prop_lem_988 (p := p)
      (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (r := r) (m := m)) I
    rw [matrix_linear_eq_zero_lem_934, AlgHom.id_apply] at h3
    have h4 := supp_iff_lem_72.1 h3 c hc
    have h5 := witt_subspace_le_lem_98 (p := p) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r))) b
    rw [witt_subspace_le_lem_1044]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := witt_subspace_eq_lem_3394 (p := p) (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (m := m) v j
    have h3 := witt_subspace_iff_lem_34.1 ((witt_subspace_iff_lem_44.1 hP).2 v (ex r j) (by omega) (polynomial_rings_le_lem_380 (by omega) j).2) I
    have h4 := coeff_dvd_lem_24 (M := (ex r j - 1) * (MatrixLinearNs1090 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := polynomial_rings_le_lem_198 (T := MatrixLinearNs1090 m) (e := ex r j) (l := l) (s := s) (m := m) (x := deg_ne_lem p 1 I)
        (by rw [MatrixLinearNs1090]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [MatrixLinearNs1090] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, witt_coeff_eq_lem_62, ← hb] at h4
    exact witt_subspace_le_of_supp_lem (h4.mul_right _) hI

end Arithmetic2.A
