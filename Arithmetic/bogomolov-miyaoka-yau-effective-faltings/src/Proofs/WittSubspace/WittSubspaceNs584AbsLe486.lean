module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyPred106
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

public section
noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm.WittSubspaceNs584
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

theorem abs_le_lem_486 (hH : Arithmetic2.V.WittSubspaceNs60.InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) : ∀ n : ℕ, logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x
  | 0 => by
    have h := ((hH F).2 1 1).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one, artinGaloisDef, abs_one, max_self, Real.log_one] at h
    simp [h]
  | n + 1 => by
    rw [pow_succ]
    have h := ((hH F).2 (x ^ n) x).1
    have ih := abs_le_lem_486 hH x n
    push_cast
    linarith

theorem witt_prop_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {m : ℤ} (hp : ¬ (p : ℤ) ∣ m) :
    IsUnit ((m : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff _ ≠ 0
  rw [map_intCast]
  exact (CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p _).not.mpr hp

theorem witt_subspace_prop_of_witt_prime_lem_8 {F : Type} [Field F] [NumberField F] {d p : ℕ}
    [Fact p.Prime] (s : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (hs : ∀ y, ∏ i, s i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (y : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ y) (i : Fin d) : IsUnit (s i y) := by
  have hu := witt_prop_of_prime_lem_12 hp
  rw [← hs] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => s j y) (Finset.mem_univ i)) hu

theorem coeff_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {w : WittVector p K} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_88 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : aeval (fun l => f (x l)) P = f (aeval x P) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem coeff_eq_lem_564 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} (x : ArtinGaloisNs1088 p ι K)
    (v : ι) : ev K (fun _ : ι => 2) x (IsPolynomialRingsExistsPred102 p _ K (X v)) = (x v).coeff 0 ^ p := by
  simp only [IsPolynomialRingsExistsPred102, ev, threeSiteGhzOrWittVar, aeval_X, map_pow, WittVector.coeff_mk]
  erw [eval_X]
  simp

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_42 {ι κ F : Type} [Field F] [NumberField F] (ρ : κ → MvPolynomial ι ℤ)
    (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) (x : ι → 𝓞 F) (matrixDef_896 M : 𝓞 F)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hM : M = aeval x E * matrixDef_896) (q : κ ⊕ Fin 2) :
    eval (Sum.elim x ![matrixDef_896, M, x u ^ a * M ^ e]) (map (Int.castRingHom (𝓞 F)) (wittMvpolyDef_28 ρ E u a e q))
      = 0 := by
  rw [eval_map]
  rcases q with i | j
  · simpa [wittMvpolyDef_28, eval₂_rename, aeval_def, algebraMap_int_eq] using hρ i
  · fin_cases j
    · simp [wittMvpolyDef_28, eval₂_rename, aeval_def, algebraMap_int_eq, hM, mul_comm]
    · simp [wittMvpolyDef_28]

theorem witt_subspace_prop_of_mvpoly_poly_lem_102 {ι κ : Type} {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ}
    {c g : ℕ} (hρ : ∀ i, Bounded2 c (ρ i)) (hE : Bounded2 g E) (u : ι) (a e : ℕ) (q : κ ⊕ Fin 2) :
    Bounded2 (c + g + a + e + 2) (wittMvpolyDef_28 ρ E u a e q) := by
  have L := combinatorics_graph_eq_lem_6106 (ι ⊕ Fin 3) (ι ⊕ Fin 3)
  have hX : ∀ v : ι ⊕ Fin 3, Bounded2 1 (X v : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    (L 0 0 0 0).2.2.1
  have mono : ∀ {b b' : ℕ} {P : MvPolynomial (ι ⊕ Fin 3) ℤ}, b ≤ b' → Bounded2 b P → Bounded2 b' P :=
    fun h hP => (L _ _ _ 0).1 h hP
  have sub : ∀ {b : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded2 b P → Bounded2 b Q →
      Bounded2 (b + 1) (P - Q) := fun hP hQ => by
    rw [sub_eq_add_neg]
    exact (L _ 0 _ _).2.2.2.2.2.1 hP ((L _ 0 _ 0).2.2.2.2.1 hQ)
  have mul : ∀ {b b' : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded2 b P → Bounded2 b' Q →
      Bounded2 (b + b') (P * Q) := fun hP hQ => (L _ _ _ _).2.2.2.2.2.2.1 hP hQ
  have h_eq_hyp_9790 : ∀ {b : ℕ} {P : MvPolynomial ι ℤ}, Bounded2 b P →
      Bounded2 b (rename Sum.inl P : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun hP => (combinatorics_graph_eq_lem_6106 ι (ι ⊕ Fin 3) _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 hP Sum.inl
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (v : ι ⊕ Fin 3) (n : ℕ), Bounded2 n (X v ^ n : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun v n => by simpa using (L 1 0 (X v) 0).2.2.2.2.2.2.2.1 (hX v) n
  rcases q with i | j
  · exact mono (by omega) (h_eq_hyp_9790 (hρ i))
  · fin_cases j
    · exact mono (by omega) (sub (mono (by omega) (hX (.inr 1))) (mul (hX (.inr 0)) (h_eq_hyp_9790 hE)))
    · exact mono (by omega) (sub (b := a + e + 1) (mono (by omega) (hX (.inr 2)))
        (mono (by omega) (mul (deriv_coeff_nat_deg_le_lem_6 (.inl u) a) (deriv_coeff_nat_deg_le_lem_6 (.inr 1) e))))

theorem finrank_ne_zero_lem_12 (hH : Arithmetic2.V.WittSubspaceNs60.InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F]
    {y : 𝓞 F} (hy : y ≠ 0) {L : ℝ} (hL : logHeightFinrankDef_2 y ≤ L) :
    ∃ matrixDef_896 : 𝓞 F, ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = y * matrixDef_896 ∧ Algebra.norm ℤ y ≠ 0 ∧
      logHeightFinrankDef_2 ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = artinGaloisDef (Algebra.norm ℤ y) ∧
      artinGaloisDef (Algebra.norm ℤ y) ≤ finrank ℚ F * L ∧ logHeightFinrankDef_2 matrixDef_896 ≤ 2 * finrank ℚ F * L := by
  obtain ⟨matrixDef_896, h_step_hyp_40174⟩ : y ∣ ((Algebra.norm ℤ y : ℤ) : 𝓞 F) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) y
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hlh : logHeightFinrankDef_2 ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = artinGaloisDef (Algebra.norm ℤ y) :=
    ((hH F).2 0 0).2.2.2.2.2.2.2.2.2 _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hy0 : 0 ≤ logHeightFinrankDef_2 y := ((hH F).2 y y).2.2.2.1
  have hN : artinGaloisDef (Algebra.norm ℤ y) ≤ finrank ℚ F * L :=
    ((hH F).2 y 0).2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL hd)
  have h_eq_hyp_170 := ((hH F).2 matrixDef_896 y).2.2.2.2.1 hy
  rw [mul_comm, ← h_step_hyp_40174, hlh] at h_eq_hyp_170
  refine ⟨matrixDef_896, h_step_hyp_40174, Algebra.norm_ne_zero_iff.mpr hy, hlh, hN, ?_⟩
  have h1 : ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y ≤ finrank ℚ F * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  linarith

end Arithmetic2.CurveReduction.EffectiveForm.WittSubspaceNs584
