import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolyMvpoly

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D

section Ring
variable {R : Type*} [CommRing R]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_98 (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyMvpolyDef_302 G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [mvpolyPolyMvpolyDef_302, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_56 (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mvpolyPolyMvpolyDef_302 G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_98, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem tot_deg_le_of_mvpoly_poly_lem_200 {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem mvpoly_poly_eq_lem_1118 {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyMvpolyDef_302 (G.map f) = (mvpolyPolyMvpolyDef_302 G).map (mapRingHom f) := by
  simp only [mvpolyPolyMvpolyDef_302]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_22 (G : MvPolynomial (Fin 2) R) : (mvpolyPolyMvpolyDef_302 G).natDegree ≤ G.totalDegree := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_98]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := tot_deg_le_of_mvpoly_poly_lem_200 hd; omega)

theorem coeff_nat_deg_le_of_mvpoly_poly_lem_22 {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) :
    ((mvpolyPolyMvpolyDef_302 G).coeff j).natDegree ≤ δ - j := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_56]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := tot_deg_le_of_mvpoly_poly_lem_200 hd; omega)
  · simp

private theorem nat_deg_le_lem_42 (δ : ℕ) (e : R) (p : R[X]) :
    (mvpolyPolyCoeffDef_32 δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have matrixLinearDef_1242 : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have deriv_coeff_nat_deg_le_lem_6 : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k matrixLinearDef_1242)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
          natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le deriv_coeff_nat_deg_le_lem_6))
            (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem coeff_sum_lt_lem_2 (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem deg_sum_lt_lem (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sum_lt_lem_2, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem mvpoly_poly_nat_deg_eq_lem_26 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (coeffNatDegSumDef_2 δ e G).Monic :=
  monic_X_pow_add (deg_sum_lt_lem _ _)

theorem nat_deg_eq_of_mvpoly_poly_lem_26 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (coeffNatDegSumDef_2 δ e G).natDegree = (mvpolyPolyMvpolyDef_302 G).natDegree := by
  rw [coeffNatDegSumDef_2, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact deg_sum_lt_lem _ _

theorem coeff_nat_deg_le_of_mvpoly_poly_lem_4 {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((coeffNatDegSumDef_2 δ e G).coeff i).natDegree ≤ δ * ((coeffNatDegSumDef_2 δ e G).natDegree - i) := by
  rw [nat_deg_eq_of_mvpoly_poly_lem_26, coeffNatDegSumDef_2, coeff_add, coeff_X_pow, coeff_sum_lt_lem_2]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (nat_deg_le_lem_42 _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (nat_deg_le_lem_42 _ _ _)))).trans ?_
    have : (mvpolyPolyMvpolyDef_302 G).natDegree - i = ((mvpolyPolyMvpolyDef_302 G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem artin_galois_eq_of_nat_deg_lem_12 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (mvpolyPolyCoeffDef_32 δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [mvpolyPolyCoeffDef_32, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem mvpoly_poly_eq_lem_2332 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (mvpolyPolyMvpolyDef_302 G).eval₂ (eval₂RingHom g x) y =
        MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (mvpolyPolyMvpolyDef_302 G) = _
  rw [mvpolyPolyMvpolyDef_302, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem sum_mem_lem_2160 {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N + ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem mvpoly_poly_nat_deg_eq_lem_6 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (mvpolyPolyMvpolyDef_302 G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (coeffNatDegSumDef_2 δ e G).eval₂ (eval₂RingHom g t) ((mvpolyPolyMvpolyDef_302 G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (mvpolyPolyMvpolyDef_302 G).natDegree) * (mvpolyPolyMvpolyDef_302 G).leadingCoeff.eval₂ g x ^ ((mvpolyPolyMvpolyDef_302 G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have IsPolyCoeffNatDegLePred6 : ∀ j, ((mvpolyPolyMvpolyDef_302 G).coeff j).natDegree ≤ δ :=
    fun j => (coeff_nat_deg_le_of_mvpoly_poly_lem_22 hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (mvpolyPolyCoeffDef_32 δ e ((mvpolyPolyMvpolyDef_302 G).coeff j)).eval₂ g t =
      t ^ δ * ((mvpolyPolyMvpolyDef_302 G).coeff j).eval₂ g x :=
    fun j => artin_galois_eq_of_nat_deg_lem_12 g e (IsPolyCoeffNatDegLePred6 j) ht
  have hsN : (mvpolyPolyCoeffDef_32 δ e (mvpolyPolyMvpolyDef_302 G).leadingCoeff).eval₂ g t =
      t ^ δ * (mvpolyPolyMvpolyDef_302 G).leadingCoeff.eval₂ g x :=
    artin_galois_eq_of_nat_deg_lem_12 g e (IsPolyCoeffNatDegLePred6 _) ht
  rw [← mvpoly_poly_eq_lem_2332, eval₂_eq_sum_range (p := mvpolyPolyMvpolyDef_302 G), Finset.sum_range_succ, coeffNatDegSumDef_2]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact sum_mem_lem_2160 hN (t ^ δ) _ y (fun j => ((mvpolyPolyMvpolyDef_302 G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem mvpoly_poly_nat_deg_eq_lem_16 {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (mvpolyPolyMvpolyDef_302 G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    value_2 φ t ((mvpolyPolyMvpolyDef_302 G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (coeffNatDegSumDef_2 δ (e : 𝓞 K) G₀) =
      t ^ (δ * (mvpolyPolyMvpolyDef_302 G₀).natDegree) * (mvpolyPolyMvpolyDef_302 G₀).leadingCoeff.eval₂
          (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((mvpolyPolyMvpolyDef_302 G₀).natDegree - 1) * MvPolynomial.eval₂
            (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact mvpoly_poly_nat_deg_eq_lem_6 _ G₀ hδ hN _ x y t hte

end ExplicitBounds.ArtinGaloisNs1930
