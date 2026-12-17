module
public import Proofs.MvPolynomial.MvpolyMatrixDet101
public import Proofs.MvPolynomial.MvpolySubringPrimeEq
public import Proofs.Valuation.ValuationMatrixDetEq2
public import Proofs.Valuation.ValuationMvpolyPolyEq
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4786

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix Finset

section Transfer

variable {ι K S : Type} [Field K] [CommRing S] {w : ι → K} {x : ι → S}

theorem aeval_eq_of_mvpoly_lem_244 (hx : AuxNs3351 w x) {G H : MvPolynomial ι ℤ} (h : aeval w G = aeval w H) :
    aeval x G = aeval x H := by
  have := hx (G - H) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem mvpoly_aeval_eq_of_subring_lem {a : K} (h : a ∈ Subring.closure (Set.range w)) :
    ∃ q : MvPolynomial ι ℤ, aeval w q = a := by
  have h' : a ∈ Algebra.adjoin ℤ (Set.range w) := by rw [Algebra.adjoin_int]; exact h
  rw [Algebra.adjoin_range_eq_range_aeval] at h'
  obtain ⟨q, hq⟩ := h'
  exact ⟨q, hq⟩

theorem mvpoly_aeval_eq_lem_49 {F : MvPolynomial ι ℤ} (h : subringDef_23 w (aeval w F)) :
    ∃ q : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), AuxNs3351 w x → aeval x F * aeval x q = 1 := by
  obtain ⟨q, hq⟩ := mvpoly_aeval_eq_of_subring_lem h.2
  refine ⟨q, fun x hx => ?_⟩
  have := aeval_eq_of_mvpoly_lem_244 hx (G := F * q) (H := 1) (by rw [map_mul, hq, map_one, mul_inv_cancel₀ h.1])
  simpa using this

end Transfer

theorem det_aeval_eq_lem_2 {ι R S n : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (x : ι → S) (M : n → n → MvPolynomial ι R) :
    aeval x (Matrix.of M).det = (Matrix.of fun i j => aeval x (M i j)).det := by
  rw [AlgHom.map_det]; rfl

theorem sum_eq_lem_945 {E S : Type} [Fintype E] [DecidableEq E] [CommRing S] {g : ℕ} (fr : Fin g → E) (a : Fin g → S)
    (F : E → S) : ∑ e, (∑ j, if fr j = e then a j else 0) * F e = ∑ j, a j * F (fr j) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem lin_indep_sum_lem {K L : Type} [Field K] {g r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g)
    (v : Fin g → L → K) (aux_sym_6589 : LinearIndependent K v) (M : Fin r → Fin g → K)
    (hM : ∀ i i', M i (σ (.inl i')) = if i = i' then 1 else 0) (c : K) (hc : c ≠ 0) :
    LinearIndependent K fun i l => c * ∑ j, M i j * v j l := by
  rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
  intro a ha i'
  have hsum : ∀ l, ∑ j, (c * ∑ i, a i * M i j) * v j l = ∑ i, a i * (c * ∑ j, M i j * v j l) := fun l => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ j, (c * ∑ i, a i * M i j) • v j = 0 := by
    funext l
    have := congr_fun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [hsum l, this]
  have h2 := aux_sym_6589 _ h1 (σ (.inl i'))
  simp only [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

section AuxNs4832

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : aux_sym_3661 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] {w : ι → K} (Λ : MvpolyMatrixDetStruct4 𝓗 σ w τ) {S : Type} [CommRing S] {x : ι → S}

include Λ in
theorem aeval_eq_zero_lem_8 (hx : AuxNs3351 w x) : ∀ G ∈ 𝒞.I, aeval (x ∘ Λ.point) G = 0 := fun G hG => by
  rw [← aeval_rename]
  exact hx _ (by rw [aeval_rename]; exact Λ.relations G hG)

theorem aux_lem_13248 (hx : AuxNs3351 w x) (t : τ) : aux_sym_3661.AuxNs410 𝒞 (x ∘ Λ.point) (x ∘ Λ.tangent t) := by
  intro G hG
  have := aeval_eq_of_mvpoly_lem_244 hx (G := ∑ l, X (Λ.tangent t l) * rename Λ.point (pderiv l G)) (H := 0)
    (by simpa [aeval_rename] using Λ.isTangent t G hG)
  simpa [aeval_rename] using this

theorem sum_eq_zero_lem_27 (hx : AuxNs3351 w x) {a : 𝒞.θ}
    (aux_sym_5181 : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.aux_sym_71 (w ∘ Λ.point) a (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    (i : Fin r) (t : τ) (e : 𝓗.E) :
    ∑ j, x (Λ.ν i j) * 𝓗.aux_sym_71 (x ∘ Λ.point) a (x ∘ Λ.tangent t) (Λ.frame j) e = 0 := by
  have := aeval_eq_of_mvpoly_lem_244 hx (G := ∑ j, X (Λ.ν i j) * ∑ c, rename Λ.point (𝓗.R a (Λ.frame j) e c) * X (Λ.tangent t (.inl c)))
    (H := 0) (by simpa [aeval_rename, aux_sym_3661.aux_sym_71] using aux_sym_5181 i t e)
  simpa [aeval_rename, aux_sym_3661.aux_sym_71] using this

theorem aux_eq_lem_8596 (hx : AuxNs3351 w x) {i : ι} {n : ℤ} (h : w i = n) : x i = n := by
  simpa using aeval_eq_of_mvpoly_lem_244 hx (G := X i) (H := C n) (by simpa using h)

theorem aux_lem_13179 (hx : AuxNs3351 w x) (i i' : Fin r) : x (Λ.ν i (σ (.inl i'))) = if i = i' then 1 else 0 := by
  have h := Λ.split i i'
  split_ifs at h ⊢
  · exact_mod_cast aux_eq_lem_8596 hx (n := 1) (by simpa using h)
  · exact_mod_cast aux_eq_lem_8596 hx (n := 0) (by simpa using h)

theorem aeval_eq_lem_130 (hx : AuxNs3351 w x) (q : (Fin g → 𝓗.E) × 𝒞.Φ) :
    x (Λ.target q) = aeval (x ∘ Λ.point) (𝓗.D q.1 * 𝒞.W q.2 ^ r) := by
  rw [← aeval_rename]
  simpa using aeval_eq_of_mvpoly_lem_244 hx (G := X (Λ.target q)) (H := rename Λ.point (𝓗.D q.1 * 𝒞.W q.2 ^ r))
    (by simpa [aeval_rename] using Λ.target_eq q)

theorem matrix_det_eq_lem_74 (hx : AuxNs3351 w x) (I : Fin k → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ k * x (Λ.u I) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => Sum.elim (fun i => x ∘ Λ.ν i)
        (fun i => 𝓗.aux_sym_167 (x ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S), aeval y ((rename Λ.point (𝓗.D Λ.frame)) ^ k * X (Λ.u I)) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ k * y (Λ.u I) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i j => X (Λ.ν i j))
        (fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (I i)))) i (σ j)).det) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i => y ∘ Λ.ν i)
        (fun i => 𝓗.aux_sym_167 (y ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, det_aeval_eq_lem_2, aeval_rename]
    congr 2
    ext i j
    rcases i with i | i <;> simp [aeval_rename, aux_sym_3661.aux_sym_167]
  rw [← (key x).1, ← (key x).2]
  exact aeval_eq_of_mvpoly_lem_244 hx (by rw [(key w).1, (key w).2]; exact Λ.u_eq I)

end AuxNs4832

section AuxNs4590

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : aux_sym_3661 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] [Fintype τ] {w : ι → K} (Λ : MvpolyMatrixDetStruct4 𝓗 σ w τ) {p : ℕ} [Fact p.Prime]

theorem matrix_det_eq_lem_115 [CharZero K] (hL : 𝓗.AuxNs263) (hopen : 𝓗.aevalDef (w ∘ Λ.point)) {S : Type} [CommRing S] {x : ι → S}
    (hx : AuxNs3351 w x) (E : Fin g → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (x ∘ Λ.point) (𝓗.D E) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => 𝓗.aux_sym_167 (x ∘ Λ.point) Λ.frame (E i) j).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S),
      aeval y (rename Λ.point (𝓗.D Λ.frame) ^ g * rename Λ.point (𝓗.D E)) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (y ∘ Λ.point) (𝓗.D E) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) *
        (Matrix.of fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (E i)))).det) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => 𝓗.aux_sym_167 (y ∘ Λ.point) Λ.frame (E i) j).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, det_aeval_eq_lem_2, aeval_rename]
    simp [aeval_rename, aux_sym_3661.aux_sym_167]
  rw [← (key x).1, ← (key x).2]
  exact aeval_eq_of_mvpoly_lem_244 hx (by rw [(key w).1, (key w).2]; exact (hL K _ hopen).1 Λ.frame E)

theorem of_mvpoly_lem_20 {S : Type} [Field S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hδ : mvpolyIdealAlgHomDef_11 p (AuxNs2876.aux_decl_31 w) x δ) :
    mvpolyIdealAlgHomDef_11 p 𝒞.I (x ∘ Λ.point) fun G => δ (rename Λ.point G) := by
  refine ⟨?_, fun G hG => hδ.2 _ ?_⟩
  · have h := hδ.1.comp (rename Λ.point : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ι ℤ).toRingHom
    have e : (aeval (x ∘ Λ.point) : MvPolynomial _ ℤ →ₐ[ℤ] S).toRingHom =
        (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.comp (rename Λ.point).toRingHom :=
      RingHom.ext fun G => by simp [aeval_rename]
    rw [e]
    exact h
  · show aeval w (rename Λ.point G) = 0
    rw [aeval_rename]
    exact Λ.relations G hG

def row (P : 𝓗.AuxNs1227 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (h_step_44484 : MvPolynomial ι ℤ) (f₀ : 𝒞.Φ)
    (l : P.Label) (i : Fin r) : MvPolynomial ι (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) :=
  MvPolynomial.map (algebraMap ℤ _) h_step_44484 ^ p * ∑ j, X (Λ.ν i j) ^ p * (rename Λ.point (P.const l f₀ (Λ.frame j)) +
    ∑ c, rename Λ.point (P.lin l f₀ (Λ.frame j) c) * MvPolynomial.map (algebraMap ℤ _) (ξ c))

theorem aeval_sum_eq_of_mvpoly_lem_2 (P : 𝓗.AuxNs1227 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (h_step_44484 : MvPolynomial ι ℤ)
    (f₀ : 𝒞.Φ) (l : P.Label) (i : Fin r) {S : Type} [CommRing S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] (x : ι → S) :
    aeval x (row Λ P ξ h_step_44484 f₀ l i) = aeval x h_step_44484 ^ p *
      ∑ j, x (Λ.ν i j) ^ p * P.aux_sym_42 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) := by
  simp [row, aux_sym_3661.AuxNs1227.aux_sym_42, aeval_rename, aeval_map_algebraMap]

theorem aeval_sum_of_mvpoly_lem_2 (P : 𝓗.AuxNs1227 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (f₀ : 𝒞.Φ) {a₀ : 𝒞.θ}
    (aux_sym_5181 : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.aux_sym_71 (w ∘ Λ.point) a₀ (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    {S : Type} [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hx : AuxNs3351 w x) (h_step_25479 : P.AevalSumStruct p (x ∘ Λ.point))
    (hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)))
    (hξ : ∀ c, δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p)
    (l : P.Label) (i : Fin r) :
    ∑ j, x (Λ.ν i j) ^ p * P.aux_sym_42 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) =
      ∑ j, x (Λ.ν i j) ^ p * P.aux_sym_42 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ (Λ.frame j) := by
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S).injective p
  have aux_sym_10493 : ∀ t, ∑ j, x (Λ.ν i j) ^ p *
      ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    intro t
    have h := h_step_25479.flat (x ∘ Λ.tangent t) (aux_lem_13248 Λ hx t) a₀ f₀ Λ.frame hu
      (fun e => ∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0)
      (fun e' => by rw [sum_eq_lem_945]; exact sum_eq_zero_lem_27 Λ hx aux_sym_5181 i t e') l
    have hz : ∀ e, (∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0) ^ p =
        ∑ j, if Λ.frame j = e then x (Λ.ν i j) ^ p else 0 := fun e => by
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun j _ => by
        split_ifs
        · rfl
        · exact zero_pow (Fact.out : p.Prime).ne_zero
    simp only [hz, mul_assoc, ← Finset.mul_sum] at h
    rw [sum_eq_lem_945] at h
    exact h
  have aux_sym_6647 : ∑ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    have e : ∀ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p =
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * (x (Λ.ν i j) ^ p *
          ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p) := fun j => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, aux_sym_10493]
  rw [show (fun c => δ (X (Λ.point (.inl c)))) = fun c => aeval x (ξ c) +
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p from funext hξ]
  simp only [aux_sym_3661.AuxNs1227.aux_sym_42, mul_add, Finset.sum_add_distrib]
  rw [aux_sym_6647, add_zero]

end AuxNs4590

theorem matrix_det_le_of_prime_lem (hB : AuxNs3949) {S : Type} [Field S] (O : ValuationSubring S) {r k g : ℕ}
    (σ : Fin r ⊕ Fin k ≃ Fin g) {aux_sym_1288 aux_sym_2678 : Type} (p : ℕ) [Fact p.Prime] [CharP S p] (V aux_sym_4576 : aux_sym_1288 → aux_sym_2678 → S)
    (fr E : Fin g → aux_sym_2678) (nu : Fin r → Fin g → S) (coord : aux_sym_2678 → Fin g → S) (U : (Fin k → aux_sym_2678) → S)
    (W₀ aux_sym_7879 aux_sym_2924 D₀ h_step_43465 h_step_52887 T β : S) (col : Fin r → aux_sym_1288) (aux_sym_4644 : Fin r → Fin r → S)
    (hW : W₀ * aux_sym_2924 = 1) (hD : D₀ * h_step_43465 = 1) (h_step_9400 : ∀ l e, aux_sym_7879 ^ p * V l e = W₀ ^ p * aux_sym_4576 l e)
    (hR : ∀ i i', aux_sym_4644 i i' = aux_sym_2924 ^ p * ∑ j, nu i j ^ p * V (col i') (fr j))
    (h_step_52640 : ∀ l e, D₀ ^ p * aux_sym_4576 l e = ∑ j, coord e j ^ p * aux_sym_4576 l (fr j))
    (aux_sym_7917 : ∀ l e, O.valuation (aux_sym_4576 l e) ≤ O.valuation β)
    (h_step_25479 : D₀ ^ g * h_step_52887 = D₀ * (Matrix.of fun i j => coord (E i) j).det)
    (hu : ∀ I, D₀ ^ k * U I = D₀ * (Matrix.of fun i j => Sum.elim nu (fun i => coord (I i)) i (σ j)).det)
    (hT : T = h_step_52887 * aux_sym_7879 ^ r) :
    ∃ I : Fin k → aux_sym_2678, O.valuation ((Matrix.of aux_sym_4644).det * T ^ p) ≤ O.valuation (U I ^ p * β ^ r) := by
  have hWp : (W₀ * aux_sym_2924) ^ p = 1 := by rw [hW, one_pow]
  have h_step_13365 : (D₀ * h_step_43465) ^ p = 1 := by rw [hD, one_pow]
  have h_step_5815 : (D₀ * h_step_43465) ^ g = 1 := by rw [hD, one_pow]
  have h_step_41247 : (D₀ * h_step_43465) ^ k = 1 := by rw [hD, one_pow]
  have h_step_36781 : ∀ l e, aux_sym_2924 ^ p * aux_sym_7879 ^ p * V l e = aux_sym_4576 l e := fun l e => by
    linear_combination aux_sym_2924 ^ p * h_step_9400 l e + aux_sym_4576 l e * hWp
  have frob : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : n → n → S),
      (Matrix.of fun i j => M i j ^ p).det = (Matrix.of M).det ^ p := fun M => by
    calc (Matrix.of fun i j => M i j ^ p).det = ((frobenius S p).mapMatrix (Matrix.of M)).det := by
          congr 1
      _ = frobenius S p (Matrix.of M).det := (RingHom.map_det _ _).symm
      _ = _ := frobenius_def _ _
  let A : Fin r → Fin g → S := fun i j => aux_sym_4576 (col i) (fr j)
  let ν' : Fin r → Fin g → S := fun i j => nu i j ^ p
  let h : Fin g → Fin g → S := fun j' j => (h_step_43465 * coord (E j') j) ^ p
  have h_step_17840 : ∀ i e, A i ⬝ᵥ h e = aux_sym_4576 (col i) (E e) := by
    intro i e
    simp only [A, h, dotProduct, mul_pow]
    have := h_step_52640 (col i) (E e)
    calc ∑ j, aux_sym_4576 (col i) (fr j) * (h_step_43465 ^ p * coord (E e) j ^ p) =
          h_step_43465 ^ p * ∑ j, coord (E e) j ^ p * aux_sym_4576 (col i) (fr j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = aux_sym_4576 (col i) (E e) := by rw [← this]; linear_combination aux_sym_4576 (col i) (E e) * h_step_13365
  obtain ⟨E₂, h_step_26162⟩ := hB S O r k g σ ν' A h β fun i e => by rw [h_step_17840]; exact aux_sym_7917 _ _
  refine ⟨E ∘ E₂, ?_⟩
  have h_step_29142 : (Matrix.of h).det = (h_step_43465 * h_step_52887) ^ p := by
    rw [show Matrix.of h = Matrix.of fun j' j => (h_step_43465 * coord (E j') j) ^ p from rfl, frob]
    congr 1
    have := det_mul_column (fun _ : Fin g => h_step_43465) (Matrix.of fun i j => coord (E i) j)
    simp only [of_apply] at this
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linear_combination (-h_step_43465 ^ (g + 1)) * h_step_25479 - h_step_43465 ^ g * (Matrix.of fun i j => coord (E i) j).det * hD +
      h_step_43465 * h_step_52887 * h_step_5815
  have h_step_14768 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det = (h_step_43465 * U (E ∘ E₂)) ^ p := by
    have e1 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)) = Matrix.of fun i j =>
        (Sum.elim (fun _ => (1 : S)) (fun _ => h_step_43465) i *
          Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)) ^ p := by
      ext i j; rcases i with i | i <;> simp [ν', h]
    rw [e1, frob]
    congr 1
    have := det_mul_column (Sum.elim (fun _ => (1 : S)) (fun _ : Fin k => h_step_43465))
      (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j))
    simp only [of_apply] at this
    rw [this, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (-h_step_43465 ^ (k + 1)) * hu (E ∘ E₂) -
      h_step_43465 ^ k * (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)).det * hD +
      h_step_43465 * U (E ∘ E₂) * h_step_41247
  have hN : (aux_sym_7879 ^ p) ^ r * (Matrix.of aux_sym_4644).det = (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det := by
    rw [← det_transpose (Matrix.of fun i i' => A i ⬝ᵥ ν' i')]
    have := det_mul_column (fun _ : Fin r => aux_sym_7879 ^ p) (Matrix.of aux_sym_4644)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext i i'
    simp only [of_apply, transpose_apply, hR, A, ν', dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← h_step_36781]; ring
  have lhs : (Matrix.of aux_sym_4644).det * T ^ p =
      D₀ ^ p * ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det) := by
    rw [h_step_29142, ← hN, hT]
    linear_combination (-((aux_sym_7879 ^ p) ^ r * (Matrix.of aux_sym_4644).det * h_step_52887 ^ p)) * h_step_13365
  have rhs : U (E ∘ E₂) ^ p * β ^ r =
      D₀ ^ p * (β ^ r * (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det) := by
    rw [h_step_14768]
    linear_combination (-(U (E ∘ E₂) ^ p * β ^ r)) * h_step_13365
  rw [lhs, rhs, map_mul, map_mul]
  exact mul_le_mul' le_rfl h_step_26162

theorem aux_lem_24034 (hA : auxDef_10608) (hB : AuxNs3949) (hK : algHomPrimeDef_13) (hC : AuxNs4550)
    (hM : AuxNs330) (hN : matrixDetLinIndepDef_6) : auxDef_5925 := by
  intro aux_sym_5952 𝒞 g r k b s 𝓗 σ ι K τ _ _ _ _ w Λ hL hcol p _ hp d z hz
  obtain ⟨P, hwt, h_step_53332, hrank⟩ := hcol p hp
  obtain ⟨ξ, hξ⟩ := hA aux_sym_5952 𝒞 g r k 𝓗 σ ι K τ w Λ p
  obtain ⟨a₀, ha₀, aux_sym_5181⟩ := Λ.kernel
  obtain ⟨α, f₀, hunit⟩ := Λ.units
  rw [← aeval_rename] at hunit
  obtain ⟨q, hq⟩ := mvpoly_aeval_eq_lem_49 hunit
  have hq' : ∀ {S : Type} [CommRing S] (x : ι → S), AuxNs3351 w x →
      aeval (x ∘ Λ.point) (𝓗.U α) * aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval x q = 1 := by
    intro S _ x hx
    have h := hq x hx
    simp only [map_mul, aeval_rename] at h
    exact h
  obtain ⟨h_step_44484, hW⟩ : ∃ aux_sym_9454 : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), AuxNs3351 w x →
      aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval x aux_sym_9454 = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝓗.D Λ.frame) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  obtain ⟨h_step_20719, hD⟩ : ∃ aux_sym_4569 : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), AuxNs3351 w x →
      aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x aux_sym_4569 = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝒞.W f₀) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  have hopen : ∀ {S : Type} [CommRing S] (x : ι → S), AuxNs3351 w x → 𝓗.aevalDef (x ∘ Λ.point) := by
    intro S _ x hx
    exact ⟨aeval_eq_zero_lem_8 Λ hx, α, IsUnit.of_mul_eq_one
      (aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x q)
      (by linear_combination hq' x hx)⟩
  have h_step_4842 : 𝓗.aevalDef (w ∘ Λ.point) := hopen w fun _ h => h
  have aux_sym_8036 : ∀ j, aeval (z j ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame) ≠ 0 := by
    intro j h0
    have h1 := hq' (z j) (hz j)
    rw [map_mul] at h0
    have h2 : aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j ∘ Λ.point) (𝒞.W f₀) * aeval (z j ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval (z j) q = 0 := by
      linear_combination (aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j) q) * h0
    exact one_ne_zero (h1.symm.trans h2)
  have hli : ∀ j, LinearIndependent (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun i l => aeval (z j) (row Λ P ξ h_step_44484 f₀ l i) := by
    intro j
    have h := lin_indep_sum_lem σ _
      (hrank (z j ∘ Λ.point) (hopen _ (hz j)) f₀ Λ.frame (aux_sym_8036 j) fun c => aeval (z j) (ξ c))
      (fun i j' => z j (Λ.ν i j') ^ p)
      (fun i i' => by
        simp only [aux_lem_13179 Λ (hz j)]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
      (aeval (z j) h_step_44484 ^ p) (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (hW (z j) (hz j))))
    convert h using 1
    funext i l
    exact aeval_sum_eq_of_mvpoly_lem_2 Λ P ξ h_step_44484 f₀ l i (z j)
  choose col hcol using fun j => hN _ _ r _ (hli j)
  have heval : ∀ j (F : MvPolynomial ι (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)), eval (z j) F = aeval (z j) F := fun j F => rfl
  obtain ⟨lam, aux_sym_6910⟩ := hM _ ι d (fun j => (Matrix.of fun i i' => row Λ P ξ h_step_44484 f₀ (col j i') i).det) z
    fun j => by rw [heval, det_aeval_eq_lem_2]; exact hcol j
  refine ⟨∑ j', C (lam j') * (Matrix.of fun i i' => row Λ P ξ h_step_44484 f₀ (col j' i') i).det,
    fun j => by rw [← heval]; exact aux_sym_6910 j, ?_⟩
  intro S _ _ O x δ a hx hδ hint aux_sym_2003
  obtain ⟨E, f⟩ := aux_sym_2003
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S).injective p
  have h_step_31635 := of_mvpoly_lem_20 Λ hδ
  have h_step_25479 := h_step_53332 S (x ∘ Λ.point) (hopen x hx)
  have h_step_4490 := hξ S x δ (CharP.cast_eq_zero S p) hx hδ
  have hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)) := by
    rw [aux_eq_lem_8596 hx (n := 1) (by simpa using ha₀)]
    refine IsUnit.of_mul_eq_one (aeval (x ∘ Λ.point) (𝓗.U α) * aeval x q) ?_
    simp only [map_mul, Int.cast_one, one_mul]
    linear_combination hq' x hx
  have aux_sym_7917 := hC 𝒞 g 𝓗 b p P hwt S O (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) a (aeval_eq_zero_lem_8 Λ hx)
    h_step_25479.euler hint
  have key : ∀ j, ∃ I : Fin k → 𝓗.E, O.valuation
      ((Matrix.of fun i i' => aeval x (row Λ P ξ h_step_44484 f₀ (col j i') i)).det * x (Λ.target (E, f)) ^ p) ≤
      O.valuation (x (Λ.u I) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) := fun j =>
    matrix_det_le_of_prime_lem hB O σ p
      (fun l e => P.aux_sym_42 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ e)
      (fun l e => P.aux_sym_42 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f e)
      Λ.frame E (fun i j => x (Λ.ν i j)) (𝓗.aux_sym_167 (x ∘ Λ.point) Λ.frame) (fun I => x (Λ.u I))
      (aeval (x ∘ Λ.point) (𝒞.W f₀)) (aeval (x ∘ Λ.point) (𝒞.W f)) (aeval x h_step_44484)
      (aeval (x ∘ Λ.point) (𝓗.D Λ.frame)) (aeval x h_step_20719) (aeval (x ∘ Λ.point) (𝓗.D E)) (x (Λ.target (E, f)))
      (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) (col j)
      (fun i i' => aeval x (row Λ P ξ h_step_44484 f₀ (col j i') i)) (hW x hx) (hD x hx)
      (fun l e => by simpa only [rename_X] using h_step_25479.cross _ h_step_31635 l f₀ f e)
      (fun i i' => by rw [aeval_sum_eq_of_mvpoly_lem_2, aeval_sum_of_mvpoly_lem_2 Λ P ξ f₀ aux_sym_5181 hx h_step_25479 hu h_step_4490])
      (fun l e => h_step_25479.cramer _ l f e Λ.frame) (fun l e => aux_sym_7917 l f e) (matrix_det_eq_lem_115 Λ hL h_step_4842 hx E)
      (matrix_det_eq_lem_74 Λ hx) (by rw [aeval_eq_lem_130 Λ hx]; simp)
  choose I hI using key
  have hβ : (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r =
      x (Λ.point (.inl a)) ^ (p * (r * (𝒞.k₁ + 1)) + r * b) := by
    rw [← pow_mul]; congr 1; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨Λ.frame ∘ σ ∘ .inr, by simp⟩
  · obtain ⟨j₀, -, aux_sym_1391⟩ := Finset.exists_max_image Finset.univ
      (fun j => O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine ⟨I j₀, ?_⟩
    simp only [Function.comp_apply, ← hβ]
    rw [map_sum, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul (aeval x), aeval_C, mul_assoc, Valuation.map_mul, det_aeval_eq_lem_2]
    calc _ ≤ 1 * O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) :=
          mul_le_mul' (hK p S O (lam j)) (hI j)
      _ ≤ _ := by rw [one_mul]; exact aux_sym_1391 j (Finset.mem_univ _)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4786

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

public theorem aux_lem_25155 : auxDef_5925 :=
  AuxNs4786.aux_lem_24034 AuxNs4786.aux_lem_2177 AuxNs4786.aux_lem_18338 AuxNs4786.aux_lem_10438
    AuxNs4786.aux_lem_25000 AuxNs4786.aux_sym_5974 AuxNs4786.aux_lem_3290

end aux_sym_5167.aux_sym_6953.AuxNs6656
