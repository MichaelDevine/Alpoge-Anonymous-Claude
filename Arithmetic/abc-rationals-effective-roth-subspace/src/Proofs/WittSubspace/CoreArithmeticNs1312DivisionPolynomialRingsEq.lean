import Proofs.MatrixLinear.CoreArithmeticNs1312MatrixLinear1212
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem
import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansion
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open PlacedTensorLiouville.MatrixLinearNs1650 (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_482 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : ArtinGaloisNs1088 p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : CoreArithmeticNs16 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun k => ?_) Q
  rw [ArtinGaloisNs1088.map, polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  congr 2
  funext i
  exact witt_eq_lem_228 (K := K) (dep := fun _ : ι => n) z i

private theorem polynomial_rings_le_of_mvpoly_poly_lem_52 {ι : Type} {dep : ι → ℕ} {A : CoreArithmeticNs16 K dep} {v : ConvexMeasureNs106 dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : CombinatoricsGraphNs4 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := supp_exists_lem_20 ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem supp_mem_lem_84 {ι : Type} {dep : ι → ℕ} {Q : CoreArithmeticNs16 K dep}
    (v : ConvexMeasureNs106 dep) (k : ℕ) {a : CombinatoricsGraphNs4 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem coeff_dvd_lem_26 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : ArtinGaloisNs1088 p (Fin 3) S) {Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (hQ : ev K _ (wittSubspaceDef_382 p K m v e) Q ∈ IsSubmoduleAbsLePred14 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (primeDef_54 2 (m + 1)) (fun k => sig v e z (WittSubspaceNs372.matrixLinearDef_184 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (submoduleDef_8 m) ^ M ∣ ev K _ (wittSubspaceDef_382 p K m v e) Q := WittSubspaceNs372.witt_subspace_dvd_of_mvpoly_poly_lem_2 fun a ha => by
    have h2 : g ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (primeDef_54 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (WittSubspaceNs372.matrixLinearDef_184 k)) =
        sig v e y (WittSubspaceNs372.matrixLinearDef_184 k) := by
    intro A _ y k
    simpa using WittSubspaceNs372.convex_measure_eq_lem_454 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : wittSubspaceDef_382 p K m v e = fun k => aeval (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (WittSubspaceNs372.matrixLinearDef_184 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ideal_eq_lem_354, h3, witt_subspace_eq_of_mvpoly_poly_lem_482] at h2
  simp only [key] at h2
  exact h2

private theorem witt_subspace_eq_lem_3266 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (WittSubspaceNs372.matrixLinearDef_184 k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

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

private theorem witt_subspace_prop_lem_436 :
    (matrixLinearDef_1126 (m := m) (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) ≠ matrixLinearDef_1126
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 := by
  intro h
  have := congrArg (fun v : ConvexMeasureNs106 (matrixLinearDef_1212 r m) => v.1.1) h
  simp [matrixLinearDef_1126] at this

private theorem witt_subspace_dvd_lem_30 {M : ℕ} {g : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (core_arithmetic_eq_lem_15176 : P ∈ submoduleDef_190 p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (matrixLinearDef_1126 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) ^ M ∣ ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p K r m) P := by
  have h0 := witt_subspace_iff_lem_34.1 core_arithmetic_eq_lem_15176 0
  have hd : deg_ne_lem p (1 : Fin 2 → ℝ) (0 : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) = 0 := map_zero _
  rw [witt_subspace_eq_lem_1384, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_dvd_lem_26 (![matrixLinearDef_1490 p K r m 1, threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
      Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10,
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20] : ArtinGaloisNs1088 p (Fin 3) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m))) h0 hM
  rw [(witt_subspace_eq_lem_3266 r _ _ _).1] at h
  rw [← coeff_eq_lem_426 (p := p) (K := K)]
  exact h

private theorem witt_subspace_dvd_lem_28 {M : ℕ} {g : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (core_arithmetic_eq_lem_15176 : P ∈ submoduleDef_190 p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (matrixLinearDef_1126 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ^ M ∣ ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p K r m) P := by
  have h0 := witt_subspace_iff_lem_34.1 core_arithmetic_eq_lem_15176 0
  have hd : deg_ne_lem p (1 : Fin 2 → ℝ) (0 : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) = 0 := map_zero _
  rw [witt_subspace_eq_lem_1384, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_dvd_lem_26 (![matrixLinearDef_1490 p K r m 0, threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
      Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44,
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104] : ArtinGaloisNs1088 p (Fin 3) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m))) h0 hM
  rw [(witt_subspace_eq_lem_3266 r _ _ _).2] at h
  rw [← coeff_eq_lem_426 (p := p) (K := K)]
  exact h

private theorem witt_subspace_mem_lem_192 (U : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y) := by
  simpa [matrixLinearDef_1212] using
    witt_subspace_mem_lem_172 (p := p) (dep := matrixLinearDef_1212 r m) (K := K) (n := m + 1) U y m

private theorem witt_subspace_mem_lem_542 (U : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) (y y' : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y ^ r * threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y') :=
  ((witt_subspace_mem_lem_192 U y).pow r).mul (witt_subspace_mem_lem_192 U y')

private theorem witt_subspace_mem_lem_584 (U : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) (c0 c1 : ℕ)
    (h0 : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) U) (c0 : ℤ) m (matrixLinearDef_1490 p K r m 0))
    (h1 : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) U) (c1 : ℤ) m (matrixLinearDef_1490 p K r m 1))
    {B : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {i}) B) :
    ev K (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p K r m) P ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (wittSubspaceDef_564 U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (matrixLinearDef_1490 p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have h_step_hyp_57022 : ∀ a ∈ P.support, ∀ i : Fin 2, (absDef_436 p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := supp_iff_lem_50.1 (hP i) a ha
    rw [sum_eq_lem_1924, Finset.sum_eq_single i (fun b _ hb => by simp [wittSubspaceDef_564, hb]) (by simp)] at h
    simp only [wittSubspaceDef_564, Finset.mem_singleton_self, ↓reduceIte, one_mul, primeDef_54] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have h_eq_hyp_1016 := witt_subspace_mem_of_mono_supp_lem (Q := P) (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) U)
    WittSubspaceNs372.mono_mem_lem_16 WittSubspaceNs372.mono_mem_lem_4 (z := matrixLinearDef_1490 p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have linear_recurrence_eq_lem_96 := mul_le_mul_of_nonneg_left (h_step_hyp_57022 a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (h_step_hyp_57022 a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := WittSubspaceNs372.matrix_linear_mem_lem_2724 (fun _ => le_refl _) h_eq_hyp_1016
  refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem witt_subspace_prop_lem_552 (ω : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (g : ℕ) :
    deg_ne_lem p ω (Finsupp.single (matrixLinearDef_1126 (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [WittSubspaceNs372.polynomial_rings_eq_lem_1690, val_iff_lem_160]
  simp only [matrixLinearDef_1126, matrixLinearDef_1212, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem witt_subspace_prop_of_prime_lem_70 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_54 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ TensorLiouvilleNs122 p (AlgClosureLoc6 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ ArtinGaloisNs1088 : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m),
      ev (p := p) (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p (AlgClosureLoc6 p) r m) P =
      (mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_1140
          r s l m * ArtinGaloisNs1088 ∧
      ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s)
          : ℕ) : ℝ) ∧
      ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s)
          : ℕ) : ℝ) ∧
      ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104,
          Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := matrixLinearDef_1140 r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, matrixLinearDef_1140, Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have abs_sum_le_lem_246 := core_arithmetic_eq_lem_15176 0 r hr1 (by nlinarith)
  have hv1 := core_arithmetic_eq_lem_15176 1 r hr1 (by nlinarith)
  rw [hg] at abs_sum_le_lem_246 hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := witt_subspace_dvd_lem_30 abs_sum_le_lem_246 hM
  have h_step_hyp_48964 : ∀ b ∈ F.support, p ^ m * g ≤ b (matrixLinearDef_1126 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) := by
    intro b hb
    have h := polynomial_rings_le_of_mvpoly_poly_lem_52 (witt_subspace_dvd_lem_28 hv1 hM)
      (by rw [hF]; exact supp_mem_lem_84 _ _ hb)
    simpa [Finsupp.single_apply, witt_subspace_prop_lem_436] using h
  obtain ⟨ArtinGaloisNs1088, h_step_hyp_29500⟩ := WittSubspaceNs372.witt_subspace_dvd_of_mvpoly_poly_lem_2 h_step_hyp_48964
  rw [h_step_hyp_29500] at hF
  have hB : ∀ (U : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) (c0 c1 : ℕ),
      WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) (m + 1) U) (c0 : ℤ) m
        (matrixLinearDef_1490 p (AlgClosureLoc6 p) r m 0) →
      WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) (m + 1) U) (c1 : ℤ) m
        (matrixLinearDef_1490 p (AlgClosureLoc6 p) r m 1) →
      ∀ b ∈ ArtinGaloisNs1088.support, wittSubspaceDef_564 U Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * (g : ℝ) + (wittSubspaceDef_564 U Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 * (g : ℝ) +
          deg_ne_lem p (wittSubspaceDef_564 U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := supp_iff_lem_50.1 (witt_subspace_mem_lem_584 U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact supp_mem_lem_84 _ _ (supp_mem_lem_84 _ _ hb))
    rwa [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_prop_lem_552, witt_subspace_prop_lem_552] at h
  have eT : ∀ x : ℕ, ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090, Nat.cast_mul]
  refine ⟨ArtinGaloisNs1088, by rw [hF, witt_subspace_eq_lem_464, witt_subspace_eq_lem_464, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine supp_iff_lem_50.2 fun b hb => ?_
    have h := hB {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20} 1 0 ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20).core_arithmetic_eq_lem_216 (by simp))
      ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).core_arithmetic_eq_lem_216 (by simp)) b hb
    have core_arithmetic_le_lem_4728 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = 0 :=
        by simp [wittSubspaceDef_564]
    have core_arithmetic_le_lem_2850 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 = 0 :=
        by simp [wittSubspaceDef_564]
    rw [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine supp_iff_lem_50.2 fun b hb => ?_
    have h := hB {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} 0 1 ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20).core_arithmetic_eq_lem_216 (by simp))
      ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).core_arithmetic_eq_lem_216 (by simp)) b hb
    have core_arithmetic_le_lem_4728 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = 0 :=
        by simp [wittSubspaceDef_564]
    have core_arithmetic_le_lem_2850 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 = 0 :=
        by simp [wittSubspaceDef_564]
    rw [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine supp_iff_lem_50.2 fun b hb => ?_
    have h := hB {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} r 0 ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20).core_arithmetic_eq_lem_216 (by simp))
      ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).core_arithmetic_eq_lem_216 (by simp)) b hb
    have core_arithmetic_le_lem_4728 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = 1 :=
        by simp [wittSubspaceDef_564]
    have core_arithmetic_le_lem_2850 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 = 0 :=
        by simp [wittSubspaceDef_564]
    rw [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine supp_iff_lem_50.2 fun b hb => ?_
    have h := hB {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44} 0 r ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20).core_arithmetic_eq_lem_216 (by simp))
      ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).core_arithmetic_eq_lem_216 (by simp)) b hb
    have core_arithmetic_le_lem_4728 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = 0 :=
        by simp [wittSubspaceDef_564]
    have core_arithmetic_le_lem_2850 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 = 1 :=
        by simp [wittSubspaceDef_564]
    rw [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine supp_iff_lem_50.2 fun b hb => ?_
    have h := hB {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ
        0 0 ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20).core_arithmetic_eq_lem_216 (by simp))
      ((witt_subspace_mem_lem_542 _ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).core_arithmetic_eq_lem_216 (by simp)) b hb
    have core_arithmetic_le_lem_4728 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10,
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = 0 := by simp [wittSubspaceDef_564]
    have core_arithmetic_le_lem_2850 : wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10,
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 = 0 := by simp [wittSubspaceDef_564]
    rw [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850] at h
    push_cast at h
    linarith

theorem witt_subspace_eq_of_prime_lem_84 (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (ArtinGaloisNs1088 h_step_hyp_42750 : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m))
    (h : (mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ^ g * ArtinGaloisNs1088 =
      (mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ^ g * h_step_hyp_42750) : ArtinGaloisNs1088
          = h_step_hyp_42750 := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [witt_subspace_eq_lem_464, X_ne_zero]

private theorem witt_subspace_le_lem_1346 {r : ℕ} (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    (1 : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) y ≤ wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20} y + wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} y + wittSubspaceDef_564
        {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} y + wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44} y +
      wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) y :=
          by
  simp only [wittSubspaceDef_564, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem witt_subspace_le_lem_1102 {r : ℕ} (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) y ≤ wittSubspaceDef_564
        {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20} y + wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} y := by
  simp only [wittSubspaceDef_564, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem witt_subspace_eq_lem_3392 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (ω₁ + ω₂) a = deg_ne_lem p ω₁ a + deg_ne_lem p ω₂ a := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem witt_subspace_prop_of_prime_lem_46 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (ArtinGaloisNs1088 : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l +
        s) : ℕ) : ℝ))
    (h₂ : ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l +
        s) : ℕ) : ℝ))
    (h₃ : ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}) ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104,
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) 0) :
    ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (((r + 1) * (2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s)) : ℕ) : ℝ) ∧
      ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) ((2 *
          Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) := by
  have hA : Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) + Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) + Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l
      + 2 * s * r) + Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 * s * r) ≤
      (r + 1) * (2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m) key]
  refine ⟨supp_iff_lem_50.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩
  · have hm := sum_le_lem_1482 (p := p) witt_subspace_le_lem_1346 a
    simp only [← Pi.add_def, witt_subspace_eq_lem_3392] at hm
    have hA' : ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) + ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ)
        +
        ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) + ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [supp_iff_lem_50.1 h₁ a ha, supp_iff_lem_50.1 h₂ a ha, supp_iff_lem_50.1 h₃ a ha, supp_iff_lem_50.1 h₄ a ha,
      supp_iff_lem_50.1 h₅ a ha]
  · have hm := sum_le_lem_1482 (p := p) witt_subspace_le_lem_1102 a
    simp only [← Pi.add_def, witt_subspace_eq_lem_3392] at hm
    have hA' : ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) + ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ)
        =
        ((2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [supp_iff_lem_50.1 h₁ a ha, supp_iff_lem_50.1 h₂ a ha]

end ExplicitBounds.CoreArithmeticNs1312
