module
public import Proofs.WittVector.WittMvpolyPoly13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

structure Cone.AuxNs844 (𝒞 : Cone) where
  I : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  le : 𝒞.I ≤ I
  aux_sym_6678 : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent 𝒞.aux_sym_257 m G ∈ I
  Δ : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous 𝒞.aux_sym_257 m
  dvd : ∀ α, 𝒞.Δ α ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (𝒞.eqn α))

def Cone.AuxNs844.aux_decl_194 {𝒞 : Cone} (E : 𝒞.AuxNs844) : Cone :=
  { 𝒞 with
    I := E.I
    aux_sym_6678 := E.aux_sym_6678
    integral := fun y => (𝒞.integral y).imp fun _ h => ⟨h.1, E.le h.2⟩
    aux_sym_4722 := fun α i => E.le (𝒞.aux_sym_4722 α i)
    Δ := E.Δ
    fld_2181 := E.homogeneous
    matrix_fld_6 := fun α => (𝒞.matrix_fld_6 α).trans (E.dvd α)
    span := E.span }

def Cone.idealDef_105 (𝒞 : Cone) (N : ℤ) : 𝒞.AuxNs844 where
  I := 𝒞.I
  le := le_rfl
  aux_sym_6678 := 𝒞.aux_sym_6678
  Δ α := C N * 𝒞.Δ α
  homogeneous α := (𝒞.fld_2181 α).imp fun _ h => h.C_mul N
  dvd _ := dvd_mul_left _ _
  span α G hG := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (𝒞.span α G hG)

namespace AuxNs3439

theorem witt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (k S : Type) [Field k] [CharP k p]
    [CommRing S] [Algebra k S] {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : WittVector p S) := by
  have h : IsUnit (N : WittVector p k) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p N).mp hN
  simpa using h.map (WittVector.map (algebraMap k S))

theorem aeval_eq_zero_of_mvpoly_ideal_lem_3 {p : ℕ} [Fact p.Prime] (k : Type) {S σ : Type} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] {N n : ℕ} (hN : ¬ p ∣ N)
    {J : Ideal (MvPolynomial σ ℤ)} {y : aux_sym_3628 p σ S} (hy : ∀ G ∈ J, aeval y G = 0)
    {G : MvPolynomial σ ℤ} (hG : (N : MvPolynomial σ ℤ) ^ n * G ∈ J) : aeval y G = 0 := by
  have h := hy _ hG
  rw [map_mul, map_pow, map_natCast] at h
  exact ((witt_of_prime_lem_4 k S hN).pow n).mul_right_eq_zero.mp h

theorem aux_lem_15645 {𝒞 : Cone} (E : 𝒞.AuxNs844) {c : ℕ}
    (h : 𝒞.mvpolyPolyEvalDef_13 c) : E.aux_decl_194.mvpolyPolyEvalDef_13 c := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, fun y hy => ⟨(hq y hy).1, E.le (hq y hy).2⟩, hsum⟩

theorem of_mvpoly_lem_389 {𝒞 : Cone} (E : 𝒞.AuxNs844) {N : ℕ} (hN : 0 < N)
    (h_step_32556 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n) {g e b : ℕ}
    {p₀ : ℕ → ℕ} (h : E.aux_decl_194.wittMvpolyPrimeDef_17 g e b p₀) :
    𝒞.wittMvpolyPrimeDef_17 g e b fun d => max (p₀ d) N := by
  intro d p _ hp x hx
  have h_step_13302 : ¬ p ∣ N := fun hdvd =>
    absurd (Nat.le_of_dvd hN hdvd) ((le_max_right _ _).trans_lt hp).not_ge
  have h_step_16316 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
      (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.aux_decl_954 y → E.aux_decl_194.aux_decl_954 y := by
    intro S _ _ y ⟨hI, α, hα⟩
    refine ⟨fun G hG => (h_step_32556 G hG).elim fun _ hn =>
      aeval_eq_zero_of_mvpoly_ideal_lem_3 (aux_sym_1256.aux_sym_7932 p) h_step_13302 hI hn, α, ?_⟩
    obtain ⟨n, hn⟩ := hΔ α
    have hdvd := map_dvd WittVector.constantCoeff (map_dvd (aeval y) hn)
    rw [map_pow, map_mul, map_natCast, map_pow, map_mul] at hdvd
    exact isUnit_of_dvd_unit hdvd
      ((((witt_of_prime_lem_4 (aux_sym_1256.aux_sym_7932 p) S h_step_13302).map _).mul hα).pow n)
  obtain ⟨P, aux_sym_8921, aux_sym_8036, h_step_25479⟩ := h d p ((le_max_left _ _).trans_lt hp) x
    fun j => h_step_16316 _ _ (hx j)
  exact ⟨P, aux_sym_8921, aux_sym_8036, fun S _ _ y hy => h_step_25479 S y (h_step_16316 S y hy)⟩

end AuxNs3439

end aux_sym_5167.aux_sym_6953
