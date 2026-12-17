import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly134

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D

section Ring
variable {R : Type*} [CommRing R]

private theorem coeff_sum_eq_of_mvpoly_lem_43 (G : MvPolynomial (Fin 2) R) :
    aux_sym_7834 G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [aux_sym_7834, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem coeff_sum_eq_of_mvpoly_lem_27 (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (aux_sym_7834 G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [coeff_sum_eq_of_mvpoly_lem_43, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem mvpoly_le_lem_194 {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem eq_of_mvpoly_ring_hom_lem_26 {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    aux_sym_7834 (G.map f) = (aux_sym_7834 G).map (mapRingHom f) := by
  simp only [aux_sym_7834]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem mvpoly_poly_le_lem_43 (G : MvPolynomial (Fin 2) R) : (aux_sym_7834 G).natDegree ≤ G.totalDegree := by
  rw [coeff_sum_eq_of_mvpoly_lem_43]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mvpoly_le_lem_194 hd; omega)

theorem poly_coeff_le_of_mvpoly_lem_11 {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) :
    ((aux_sym_7834 G).coeff j).natDegree ≤ δ - j := by
  rw [coeff_sum_eq_of_mvpoly_lem_27]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mvpoly_le_lem_194 hd; omega)
  · simp

private theorem poly_le_lem_32 (δ : ℕ) (e : R) (p : R[X]) :
    (polyFinsetCoeffDef_16 δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have aux_sym_8385 : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have aux_sym_5406 : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k aux_sym_8385)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
          natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le aux_sym_5406))
            (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem poly_finset_lt_lem (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem poly_finset_lt_lem_2 (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [poly_finset_lt_lem, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem poly_of_mvpoly_lem_14 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (auxDef_1480 δ e G).Monic :=
  monic_X_pow_add (poly_finset_lt_lem_2 _ _)

theorem poly_eq_of_mvpoly_lem_29 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (auxDef_1480 δ e G).natDegree = (aux_sym_7834 G).natDegree := by
  rw [auxDef_1480, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact poly_finset_lt_lem_2 _ _

theorem poly_coeff_le_of_mvpoly_lem_5 {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((auxDef_1480 δ e G).coeff i).natDegree ≤ δ * ((auxDef_1480 δ e G).natDegree - i) := by
  rw [poly_eq_of_mvpoly_lem_29, auxDef_1480, coeff_add, coeff_X_pow, poly_finset_lt_lem]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (poly_le_lem_32 _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (poly_le_lem_32 _ _ _)))).trans ?_
    have : (aux_sym_7834 G).natDegree - i = ((aux_sym_7834 G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem eval_eq_of_poly_ring_hom_lem_4 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (polyFinsetCoeffDef_16 δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [polyFinsetCoeffDef_16, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem mvpoly_eval_lem_26 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (aux_sym_7834 G).eval₂ (eval₂RingHom g x) y =
        MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (aux_sym_7834 G) = _
  rw [aux_sym_7834, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem finset_sum_mem_lem_95 {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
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

private theorem mvpoly_poly_lem_20 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (aux_sym_7834 G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (auxDef_1480 δ e G).eval₂ (eval₂RingHom g t) ((aux_sym_7834 G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (aux_sym_7834 G).natDegree) * (aux_sym_7834 G).leadingCoeff.eval₂ g x ^ ((aux_sym_7834 G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have aux_sym_8921 : ∀ j, ((aux_sym_7834 G).coeff j).natDegree ≤ δ :=
    fun j => (poly_coeff_le_of_mvpoly_lem_11 hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (polyFinsetCoeffDef_16 δ e ((aux_sym_7834 G).coeff j)).eval₂ g t =
      t ^ δ * ((aux_sym_7834 G).coeff j).eval₂ g x :=
    fun j => eval_eq_of_poly_ring_hom_lem_4 g e (aux_sym_8921 j) ht
  have hsN : (polyFinsetCoeffDef_16 δ e (aux_sym_7834 G).leadingCoeff).eval₂ g t =
      t ^ δ * (aux_sym_7834 G).leadingCoeff.eval₂ g x :=
    eval_eq_of_poly_ring_hom_lem_4 g e (aux_sym_8921 _) ht
  rw [← mvpoly_eval_lem_26, eval₂_eq_sum_range (p := aux_sym_7834 G), Finset.sum_range_succ, auxDef_1480]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact finset_sum_mem_lem_95 hN (t ^ δ) _ y (fun j => ((aux_sym_7834 G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem mvpoly_poly_of_ring_hom_lem_2 {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (aux_sym_7834 G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    aux_sym_42 φ t ((aux_sym_7834 G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (auxDef_1480 δ (e : 𝓞 K) G₀) =
      t ^ (δ * (aux_sym_7834 G₀).natDegree) * (aux_sym_7834 G₀).leadingCoeff.eval₂
          (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((aux_sym_7834 G₀).natDegree - 1) * MvPolynomial.eval₂
            (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact mvpoly_poly_lem_20 _ G₀ hδ hN _ x y t hte

end aux_sym_4781.AuxNs4211
