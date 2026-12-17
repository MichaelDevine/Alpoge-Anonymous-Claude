module
public import Proofs.NumberField.NumberFieldPlaceMvpoly55
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

public section
noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037.AuxNs3495
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

theorem aux_le_lem_2234 (hH : aux_sym_5167.V.aux_sym_309.numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) : ∀ n : ℕ, aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x
  | 0 => by
    have h := ((hH F).2 1 1).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one, aux_sym_17, abs_one, max_self, Real.log_one] at h
    simp [h]
  | n + 1 => by
    rw [pow_succ]
    have h := ((hH F).2 (x ^ n) x).1
    have ih := aux_le_lem_2234 hH x n
    push_cast
    linarith

theorem witt_of_prime_lem_5 {p : ℕ} [Fact p.Prime] {m : ℤ} (hp : ¬ (p : ℤ) ∣ m) :
    IsUnit ((m : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff _ ≠ 0
  rw [map_intCast]
  exact (CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p _).not.mpr hp

theorem of_witt_number_field_lem {F : Type} [Field F] [NumberField F] {d p : ℕ}
    [Fact p.Prime] (s : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (hs : ∀ y, ∏ i, s i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) (y : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ y) (i : Fin d) : IsUnit (s i y) := by
  have hu := witt_of_prime_lem_5 hp
  rw [← hs] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => s j y) (Finset.mem_univ i)) hu

theorem coeff_ne_zero_lem_13 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {w : WittVector p K} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

theorem aeval_eq_of_mvpoly_ring_hom_lem_33 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : aeval (fun l => f (x l)) P = f (aeval x P) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem coeff_eq_lem_109 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} (x : aux_sym_3628 p ι K)
    (v : ι) : ev K (fun _ : ι => 2) x (aux_sym_2528 p _ K (X v)) = (x v).coeff 0 ^ p := by
  simp only [aux_sym_2528, ev, aux_sym_3790, aeval_X, map_pow, WittVector.coeff_mk]
  erw [eval_X]
  simp

theorem eval_eq_zero_of_number_field_mvpoly_lem {ι κ F : Type} [Field F] [NumberField F] (ρ : κ → MvPolynomial ι ℤ)
    (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) (x : ι → 𝓞 F) (aux_sym_10622 M : 𝓞 F)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hM : M = aeval x E * aux_sym_10622) (q : κ ⊕ Fin 2) :
    eval (Sum.elim x ![aux_sym_10622, M, x u ^ a * M ^ e]) (map (Int.castRingHom (𝓞 F)) (mvpolyDef_226 ρ E u a e q))
      = 0 := by
  rw [eval_map]
  rcases q with i | j
  · simpa [mvpolyDef_226, eval₂_rename, aeval_def, algebraMap_int_eq] using hρ i
  · fin_cases j
    · simp [mvpolyDef_226, eval₂_rename, aeval_def, algebraMap_int_eq, hM, mul_comm]
    · simp [mvpolyDef_226]

theorem of_mvpoly_lem_133 {ι κ : Type} {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ}
    {c g : ℕ} (hρ : ∀ i, aux_sym_388 c (ρ i)) (hE : aux_sym_388 g E) (u : ι) (a e : ℕ) (q : κ ⊕ Fin 2) :
    aux_sym_388 (c + g + a + e + 2) (mvpolyDef_226 ρ E u a e q) := by
  have L := aux_lem_31905 (ι ⊕ Fin 3) (ι ⊕ Fin 3)
  have hX : ∀ v : ι ⊕ Fin 3, aux_sym_388 1 (X v : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    (L 0 0 0 0).2.2.1
  have mono : ∀ {b b' : ℕ} {P : MvPolynomial (ι ⊕ Fin 3) ℤ}, b ≤ b' → aux_sym_388 b P → aux_sym_388 b' P :=
    fun h hP => (L _ _ _ 0).1 h hP
  have sub : ∀ {b : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, aux_sym_388 b P → aux_sym_388 b Q →
      aux_sym_388 (b + 1) (P - Q) := fun hP hQ => by
    rw [sub_eq_add_neg]
    exact (L _ 0 _ _).2.2.2.2.2.1 hP ((L _ 0 _ 0).2.2.2.2.1 hQ)
  have mul : ∀ {b b' : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, aux_sym_388 b P → aux_sym_388 b' Q →
      aux_sym_388 (b + b') (P * Q) := fun hP hQ => (L _ _ _ _).2.2.2.2.2.2.1 hP hQ
  have h_step_55918 : ∀ {b : ℕ} {P : MvPolynomial ι ℤ}, aux_sym_388 b P →
      aux_sym_388 b (rename Sum.inl P : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun hP => (aux_lem_31905 ι (ι ⊕ Fin 3) _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 hP Sum.inl
  have aux_sym_5406 : ∀ (v : ι ⊕ Fin 3) (n : ℕ), aux_sym_388 n (X v ^ n : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun v n => by simpa using (L 1 0 (X v) 0).2.2.2.2.2.2.2.1 (hX v) n
  rcases q with i | j
  · exact mono (by omega) (h_step_55918 (hρ i))
  · fin_cases j
    · exact mono (by omega) (sub (mono (by omega) (hX (.inr 1))) (mul (hX (.inr 0)) (h_step_55918 hE)))
    · exact mono (by omega) (sub (b := a + e + 1) (mono (by omega) (hX (.inr 2)))
        (mono (by omega) (mul (aux_sym_5406 (.inl u) a) (aux_sym_5406 (.inr 1) e))))

theorem finrank_norm_ne_zero_of_number_field_lem (hH : aux_sym_5167.V.aux_sym_309.numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F]
    {y : 𝓞 F} (hy : y ≠ 0) {L : ℝ} (hL : aux_sym_2211 y ≤ L) :
    ∃ aux_sym_10622 : 𝓞 F, ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = y * aux_sym_10622 ∧ Algebra.norm ℤ y ≠ 0 ∧
      aux_sym_2211 ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = aux_sym_17 (Algebra.norm ℤ y) ∧
      aux_sym_17 (Algebra.norm ℤ y) ≤ finrank ℚ F * L ∧ aux_sym_2211 aux_sym_10622 ≤ 2 * finrank ℚ F * L := by
  obtain ⟨aux_sym_10622, h_step_35465⟩ : y ∣ ((Algebra.norm ℤ y : ℤ) : 𝓞 F) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) y
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hlh : aux_sym_2211 ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = aux_sym_17 (Algebra.norm ℤ y) :=
    ((hH F).2 0 0).2.2.2.2.2.2.2.2.2 _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hy0 : 0 ≤ aux_sym_2211 y := ((hH F).2 y y).2.2.2.1
  have hN : aux_sym_17 (Algebra.norm ℤ y) ≤ finrank ℚ F * L :=
    ((hH F).2 y 0).2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL hd)
  have h_step_1092 := ((hH F).2 aux_sym_10622 y).2.2.2.2.1 hy
  rw [mul_comm, ← h_step_35465, hlh] at h_step_1092
  refine ⟨aux_sym_10622, h_step_35465, Algebra.norm_ne_zero_iff.mpr hy, hlh, hN, ?_⟩
  have h1 : ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y ≤ finrank ℚ F * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  linarith

end aux_sym_5167.aux_sym_3096.aux_sym_7037.AuxNs3495
