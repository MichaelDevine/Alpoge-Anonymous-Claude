module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.WittVector.WittMvpolyPrimeLe

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Height Module AuxNs1303
  WittMvpolyNs12

private theorem coeff_aeval_ne_zero_of_mvpoly_lem_2 {𝒞 : Cone} {d₀ d' g e b a a' k p₁ p₂ : ℕ} {a₀ : 𝒞.θ}
    {α : 𝒞.A} {aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (h_step_26873 : Ideal.span (aux_sym_1281 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I)
    (hgp : mvpolyIdealPrimeDef_13) (hsplit : wittPolyPrimeDef) (h_step_31441 : wittPrimeCoeffDef_24)
    (aux_sym_8526 : primeCoeffAevalDef_2) (hnz : wittPolyPrimeDef_2)
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) (aux_sym_1256.aux_sym_7932 p), (∀ j, 𝒞.aux_decl_954 (x j)) →
        ∃ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P ∧
          ∀ j, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P →
        ∀ c : Bool, ∃ R, wittPolyPrimeDef_19 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (ζ : AuxNs1303 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : AuxNs1303 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, aux_sym_107 true l → τ l = τ₀) (h_step_13602 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hab : a * b ≤ k) (hka : a' + 2 ≤ k)
    (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : AuxNs1303 𝒞 d₀ d' => 2),
      P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧ P ∈ submoduleDef_45 p _ _ τ (a' * τ₀) ∧
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S),
        (∀ j, aeval x (mvpolyFinsetDef_6 (d₀ := d₀) (d' := d') aux_sym_1281 g e a a' j) = 0) →
        IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (aux_sym_1256.aux_sym_7932 p) _ x P = ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 2)) * R) := by
  classical
  set x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') (aux_sym_1256.aux_sym_7932 p) := wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ζ with hx
  have h_step_17762 : ∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, witt_aeval_eq_of_mvpoly_lem_2, hζ i, Int.cast_zero]
  have hunit : IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, witt_aeval_eq_of_mvpoly_lem_2, witt_coeff_eq_of_prime_lem_4, isUnit_iff_ne_zero]
    intro h
    exact hM ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p _).mp h)
  have h_step_49923 : (X (den true) : mvpolyDef_152 𝒞 d₀ d') ∣
      polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold polyAevalProdDef
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have h_step_41973 : auxDef_2382 (aux_sym_9797 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (auxDef_9411 true) (𝒞.Δ α))) ∣ polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold polyAevalProdDef
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := coeff_aeval_of_mvpoly_lem_13 h_step_49923 x hunit
    rwa [aeval_X] at this
  have hΔ := coeff_aeval_of_mvpoly_lem_13 h_step_41973 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (aux_sym_1256.aux_sym_7932 p) x hunit
  have aux_sym_5102 : ∀ σ, ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.aux_decl_954 (wittEvalDef true x (ρ σ)) := fun σ =>
    h_step_31441 𝒞 d₀ d' g α p (aux_sym_1256.aux_sym_7932 p) x (ρ σ) (fun i => h_step_17762 (Sum.inl (true, i))) hden hΔ
      (aux_sym_5102 σ)
  obtain ⟨P, h_step_54779, h_step_12843⟩ := hp₁ p (by omega) (fun σ => wittEvalDef true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P h_step_54779 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P h_step_54779 false
  have h_step_52356 : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, aux_sym_2528 p _ _ (X (aux_sym_195 4)) * aux_sym_2528 p _ _ (X (aux_sym_195 3)) * R' +
    aux_sym_2528 p _ _ (X (aux_sym_195 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact aux_sym_6652 (by linarith) hR.1
  · have h4 := aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (aux_sym_195 4 : AuxNs1303 𝒞 d₀ d')
    have h3 := aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (aux_sym_195 3 : AuxNs1303 𝒞 d₀ d')
    have h5 := aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (aux_sym_195 5 : AuxNs1303 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact aux_sym_6652 (by linarith)
        (WittMvpolyNs12.aux_sym_3570 (WittMvpolyNs12.aux_sym_3570 h4 h3) hR'.1)
    · exact aux_sym_6652 (by linarith) (WittMvpolyNs12.aux_sym_3570 h5 hR.1)
  · rw [mul_comm]
    exact aux_mem_lem_1158 hR.1 hR.2.1 hτ h_step_13602
  · exact hnz 𝒞 d₀ d' g e b a a' a₀ α p hab' P h_step_54779 R hR x ρ h_step_17762 hunit hρ h_step_12843
  · intro S _ _ y hy' hUy
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    have h_step_34879 : ∀ j, aeval y (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
      ((hgp 𝒞 d₀ d' g e a a' a₀ α aux_sym_1281 h_step_26873).2 p S y hUy).mpr hy'
    have h_step_16967 := aux_sym_8526 𝒞 d₀ d' g e b a a' a₀ α p hab' P h_step_54779 R R' hR hR' S y h_step_34879 hUy
    have h1 := h_step_34879 (Sum.inr (Sum.inr 1))
    have h2 := h_step_34879 (Sum.inr (Sum.inr 2))
    simp only [auxDef_3151, auxDef_5003, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h_step_48525 : (y (aux_sym_195 0)).coeff 0 = (y (aux_sym_195 2)).coeff 0 * (y (aux_sym_195 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (aux_sym_195 4)).coeff 0 * (y (aux_sym_195 1)).coeff 0 +
        (y (aux_sym_195 5)).coeff 0 * (y (aux_sym_195 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have h_step_34589 : ((y (aux_sym_195 4)).coeff 0) ^ p * ((y (aux_sym_195 1)).coeff 0) ^ p +
        ((y (aux_sym_195 5)).coeff 0) ^ p * ((y (aux_sym_195 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (aux_sym_195 0)).coeff 0) ^ p =
        ((y (aux_sym_195 2)).coeff 0) ^ p * ((y (aux_sym_195 3)).coeff 0) ^ p := by
      rw [h_step_48525, mul_pow]
    simp only [map_mul, map_add, coeff_eq_lem_109] at h_step_16967 ⊢
    linear_combination (-(ev (aux_sym_1256.aux_sym_7932 p) _ y R)) * h_step_34589 +
      ((y (aux_sym_195 4)).coeff 0) ^ p * h_step_16967 +
      ((y (aux_sym_195 4)).coeff 0) ^ p * (ev (aux_sym_1256.aux_sym_7932 p) _ y R') * h0p

private structure AuxNs4725 where
  fld_2447 : ℕ → ℕ
  aux_sym_1997 : ℕ → ℕ → ℕ → ℕ → ℕ
  fld_1883 : ℕ → ℕ → ℕ
  fld_463 : ℕ → ℕ → ℕ
  aux_sym_1228 : ℕ → ℕ → ℕ → ℕ
  aux_sym_5428 : ℕ → ℕ → ℕ
  fld_415 : ℕ → ℕ


private def AuxNs4725.aux_decl_196 (K : AuxNs4725) (n : ℕ) : ℕ := K.fld_2447 n + 1

private def AuxNs4725.auxDef_9520 (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  K.fld_1883 (N + d) (K.aux_decl_196 n)

private def AuxNs4725.auxDef_5128 (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  K.aux_sym_1997 (N + d) n (K.aux_decl_196 n) (K.auxDef_9520 N d n) + 1

private def AuxNs4725.size (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  K.aux_sym_1228 (N + d) (K.aux_decl_196 n) (K.auxDef_9520 N d n)

private def AuxNs4725.aux_sym_327 (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  1 + K.aux_decl_196 n * N + K.auxDef_9520 N d n + 2 + N + K.fld_463 (N + d) (K.aux_decl_196 n) + K.size N d n +
    K.size N d n * (K.size N d n + 1)

private def AuxNs4725.auxDef_1060 (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  K.aux_sym_327 N d n + K.size N d n

private def AuxNs4725.auxDef_3859 (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  64 * K.auxDef_5128 N d n * (n + 1) - 1

private def AuxNs4725.auxDef_26 (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  K.aux_sym_5428 (K.auxDef_1060 N d n) (K.auxDef_3859 N d n) +
    4 * (n + 1) * K.auxDef_9520 N d n * K.auxDef_5128 N d n + 1

private def AuxNs4725.bound (K : AuxNs4725) (N d n : ℕ) : ℕ :=
  K.aux_sym_1997 (N + d) n (K.aux_decl_196 n) (K.auxDef_9520 N d n) +
    N * (N * K.auxDef_26 N d n + K.fld_415 N)

private theorem AuxNs4725.computable_lem_816 (K : AuxNs4725)
    (h₁ : Computable K.fld_2447)
    (hC : Computable (fun x : ℕ × ℕ × ℕ × ℕ => K.aux_sym_1997 x.1 x.2.1 x.2.2.1 x.2.2.2))
    (ha : Computable₂ K.fld_1883) (hp : Computable₂ K.fld_463)
    (hF : Computable (fun x : ℕ × ℕ × ℕ => K.aux_sym_1228 x.1 x.2.1 x.2.2))
    (aux_sym_5952 : Computable₂ K.aux_sym_5428) (hc : Computable K.fld_415) :
    Computable (fun x : ℕ × ℕ × ℕ => K.bound x.1 x.2.1 x.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have cN : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have cd : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have cn : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have cc : ∀ c : ℕ, Computable (fun _ : ℕ × ℕ × ℕ => c) := fun c => Computable.const c
  have h_step_7131 : Computable (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1) := add.comp cN cd
  have cpow : Computable (fun x : ℕ × ℕ × ℕ => K.aux_decl_196 x.2.2) := add.comp (h₁.comp cn) (cc 1)
  have aux_sym_7613 : Computable (fun x : ℕ × ℕ × ℕ => K.auxDef_9520 x.1 x.2.1 x.2.2) := ha.comp h_step_7131 cpow
  have aux_sym_6769 : Computable (fun x : ℕ × ℕ × ℕ =>
      K.aux_sym_1997 (x.1 + x.2.1) x.2.2 (K.aux_decl_196 x.2.2) (K.auxDef_9520 x.1 x.2.1 x.2.2)) :=
    hC.comp (h_step_7131.pair (cn.pair (cpow.pair aux_sym_7613)))
  have h_step_44735 : Computable (fun x : ℕ × ℕ × ℕ => K.auxDef_5128 x.1 x.2.1 x.2.2) := add.comp aux_sym_6769 (cc 1)
  have aux_sym_2794 : Computable (fun x : ℕ × ℕ × ℕ => K.size x.1 x.2.1 x.2.2) :=
    hF.comp (h_step_7131.pair (cpow.pair aux_sym_7613))
  have cp : Computable (fun x : ℕ × ℕ × ℕ => K.fld_463 (x.1 + x.2.1) (K.aux_decl_196 x.2.2)) :=
    hp.comp h_step_7131 cpow
  have h_step_35883 : Computable (fun x : ℕ × ℕ × ℕ => K.aux_sym_327 x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (cc 1)
      (mul.comp cpow cN)) aux_sym_7613) (cc 2)) cN) cp) aux_sym_2794) (mul.comp aux_sym_2794 (add.comp aux_sym_2794 (cc 1)))
  have cls : Computable (fun x : ℕ × ℕ × ℕ => K.auxDef_1060 x.1 x.2.1 x.2.2) :=
    add.comp h_step_35883 aux_sym_2794
  have h_step_2930 : Computable (fun x : ℕ × ℕ × ℕ => K.auxDef_3859 x.1 x.2.1 x.2.2) :=
    sub.comp (mul.comp (mul.comp (cc 64) h_step_44735) (add.comp cn (cc 1))) (cc 1)
  have aux_sym_1924 : Computable (fun x : ℕ × ℕ × ℕ => K.auxDef_26 x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (aux_sym_5952.comp cls h_step_2930)
      (mul.comp (mul.comp (mul.comp (cc 4) (add.comp cn (cc 1))) aux_sym_7613) h_step_44735)) (cc 1)
  exact add.comp aux_sym_6769 (mul.comp cN (add.comp (mul.comp cN aux_sym_1924) (hc.comp cN)))


private theorem aux_lem_7999 {c C' J n a J₀ l v : ℝ} (hC' : 0 < C')
    (h_step_35628 : 0 ≤ J) (hn : 0 ≤ n) (ha : 1 ≤ a) (hJ₀ : 0 ≤ J₀)
    (h_step_2030 : v ≤ (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)))
    (h_step_9445 : c * l + a * J / (2 * (n + 1)) ≤ v)
    (aux_sym_5952 : J₀ + 4 * (n + 1) * c * C' + 1 < J) : False := by
  have hq : 0 < n + 1 := by linarith
  have hJ1 : 0 < J + 1 := by linarith
  have e1 : (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)) = c * (l + C') + (J + 1) / (4 * (n + 1)) := by
    field_simp; ring
  rw [e1] at h_step_2030
  set w := J / (4 * (n + 1)) with hw
  have hA : a * J / (2 * (n + 1)) = 2 * a * w := by rw [hw]; field_simp; ring
  have hB : (J + 1) / (4 * (n + 1)) = w + 1 / (4 * (n + 1)) := by rw [hw]; ring
  rw [hA] at h_step_9445
  rw [hB] at h_step_2030
  have hw0 : 0 ≤ w := div_nonneg h_step_35628 (by positivity)
  have h_step_14473 : 2 * w ≤ 2 * a * w := by
    have := mul_le_mul_of_nonneg_right ha hw0
    linarith
  have h1 : w ≤ c * C' + 1 / (4 * (n + 1)) := by linarith
  have h_step_34225 : J = 4 * (n + 1) * w := by rw [hw]; field_simp
  have hu : 4 * (n + 1) * (1 / (4 * (n + 1))) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n + 1) by positivity)
  have h2 : J ≤ 4 * (n + 1) * (c * C') + 1 := by linarith
  linarith

private theorem of_intermediate_field_number_field_lem_4 (K : AuxNs4725)
    (hJ₀ : mvpolyPrimeCoeffDef_16 K.aux_sym_5428)
    (hgp : mvpolyIdealPrimeDef_13) (hF : mvpolyFinsetCardDef_2 K.aux_sym_1228)
    (hsplit : wittPolyPrimeDef) (aux_sym_6672 : primeDef_136 K.fld_1883 K.fld_463)
    (aux_sym_8526 : primeCoeffAevalDef_2) (hnz : wittPolyPrimeDef_2)
    (h_step_31441 : wittPrimeCoeffDef_24) (aux_sym_1552 : intermediateFieldNumberFieldFinrankDef_57 K.fld_2447 K.aux_sym_1997)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.AuxNs597 N) (hg : 0 < g) (h_step_26496 : g ≤ N)
    (heN : e ≤ N) (h_step_20824 : b ≤ N) (h_step_6366 : 𝒞.wittMvpolyPrimeDef_17 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.aux_sym_1161 t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0)
    (aux_sym_5952 : (K.auxDef_26 N d n : ℝ) < logHeight t / finrank ℚ L)
    (aux_sym_6589 : (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) +
             g * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
             (K.aux_sym_1997 (N + d) n (K.aux_decl_196 n) (K.auxDef_9520 N d n) : ℝ) <
      g * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L')) : False := by
  classical
  have h_step_16552 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_50674 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_step_10217 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h_step_35628 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_step_16552.le
  obtain ⟨aux_sym_1281, q, h_step_26873, hcard, h_step_27057, -, hθ, hη, hΦ, -, hwt, hk₁, hW, hΔ, -⟩ := id hN
  have hN' : 𝒞.AuxNs597 (N + d) := aux_lem_14102 hN (Nat.le_add_right _ _)
  obtain ⟨ζ, h_step_22426, h_step_5890, h_step_16593, h_step_13502, h_step_26066, h_step_13609⟩ :=
    aux_sym_1552 𝒞 (N + d) g e d n hN' hg (by omega) (by omega) (by omega) (K.aux_decl_196 n)
      (by unfold AuxNs4725.aux_decl_196; omega) (finrank ℚ L) (finrank ℚ L') (K.auxDef_9520 N d n)
      a₀ α L L' rfl rfl hd t y hadj hrel hα ha₀ aux_sym_6589
  have aux_sym_2965 : mvpolyCardCoeffDef_2 (mvpolyFinsetDef_6 (d₀ := finrank ℚ L) (d' := finrank ℚ L') aux_sym_1281 g e
        (K.aux_decl_196 n) (K.auxDef_9520 N d n)) (K.size N d n) ∧
      (polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree ≤
        K.size N d n ∧
      ∀ m, |(polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).coeff m| ≤
        K.size N d n :=
    hF 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e (K.aux_decl_196 n) (K.auxDef_9520 N d n) a₀ α aux_sym_1281
      (by omega) (fun G hG => ⟨(h_step_27057 G hG).1.trans (by omega),
        fun m => ((h_step_27057 G hG).2 m).trans (by omega)⟩) (by omega) (by omega) (by omega)
      (by omega) (fun y => (hwt y).trans (by omega))
      (fun f => ⟨(hW f).1.trans (by omega), fun m => ((hW f).2 m).trans (by omega)⟩)
      ((hΔ α).1.trans (by omega)) (fun m => ((hΔ α).2 m).trans (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  have aux_sym_8036 : ∀ l, (X l : mvpolyDef_152 𝒞 (finrank ℚ L) (finrank ℚ L')) ∣
      polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α → ζ l ≠ 0 := by
    rintro l ⟨c, hc⟩ h0
    apply h_step_5890
    rw [hc, eval_mul, eval_X, h0, zero_mul]
  have hρ := ((hgp 𝒞 (finrank ℚ L) (finrank ℚ L') g e (K.aux_decl_196 n) (K.auxDef_9520 N d n) a₀ α aux_sym_1281
    h_step_26873).1 ζ
    (aux_sym_8036 _ (by unfold polyAevalProdDef; exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (aux_sym_8036 _ (by unfold polyAevalProdDef; exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (aux_sym_8036 _ (by unfold polyAevalProdDef; exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _)))).mp h_step_22426
  set J := logHeight t / finrank ℚ L with h_step_5234
  set aux_sym_2428 : ℝ := (K.aux_sym_1997 (N + d) n (K.aux_decl_196 n) (K.auxDef_9520 N d n) : ℝ) with h_step_49031
  set C' : ℝ := (K.auxDef_5128 N d n : ℝ) with h_step_49959
  have hC' : C' = aux_sym_2428 + 1 := by
    rw [h_step_49959, h_step_49031]; simp only [AuxNs4725.auxDef_5128]; push_cast; ring
  have h_step_45135 : 0 ≤ aux_sym_2428 := Nat.cast_nonneg _
  have h_step_25080 : 0 < C' := by linarith
  have h_step_22909 : ∀ l, aux_sym_5167.aux_sym_17 (ζ l) ≤ C' * (J + 1) := fun l =>
    (h_step_13502 l).trans (by rw [hC']; nlinarith)
  set J' : ℝ := 16 * C' * (J + 1) with h_step_24586
  have hJ1 : 0 < J + 1 := by linarith
  have h_step_13357 : 0 < J' := by positivity
  set τ₀ : ℝ := (aux_sym_5167.aux_sym_17 (ζ (den true)) + C') / J' with h_step_44793
  have h_step_26787 : τ₀ * J' = aux_sym_5167.aux_sym_17 (ζ (den true)) + C' := div_mul_cancel₀ _ h_step_13357.ne'
  have h_step_4471 := aux_le_lem_8631 (ζ (den true))
  have h_step_36499 : 0 ≤ τ₀ := div_nonneg (by linarith) h_step_13357.le
  set τ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℝ :=
    fun l => if aux_sym_107 true l then τ₀ else 1 / 8 with h_step_20118
  have hab : K.aux_decl_196 n * b ≤ K.aux_decl_196 n * N := Nat.mul_le_mul_left _ h_step_20824
  have h_step_23322 : 0 ≤ C' * J := mul_nonneg h_step_25080.le h_step_35628
  have h_step_2030 := hJ₀ (AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L'))
    (mvpolyFinsetDef_22 𝒞 (finrank ℚ L') aux_sym_1281)
    (mvpolyFinsetDef_6 (d₀ := finrank ℚ L) (d' := finrank ℚ L') aux_sym_1281 g e (K.aux_decl_196 n)
      (K.auxDef_9520 N d n)) (polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)
    (K.auxDef_1060 N d n) (K.aux_sym_327 N d n) (K.auxDef_3859 N d n)
    (of_mvpoly_lem_204 aux_sym_2965.1 (Nat.le_add_left _ _)) (aux_sym_2965.2.1.trans (Nat.le_add_left _ _))
    (fun m => (aux_sym_2965.2.2 m).trans (by unfold AuxNs4725.auxDef_1060; omega))
    (by unfold AuxNs4725.aux_sym_327; omega) (Nat.le_add_right _ _)
    J' ζ τ (aux_sym_195 2) (K.auxDef_9520 N d n * τ₀)
    (eval ζ (polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)) ?_ ?_ hρ h_step_16593
    (mul_nonneg (Nat.cast_nonneg _) h_step_36499) h_step_5890 dvd_rfl ?_ ?_
  rotate_left
  · have h1 : K.aux_sym_5428 (K.auxDef_1060 N d n) (K.auxDef_3859 N d n) ≤
        K.auxDef_26 N d n := by unfold AuxNs4725.auxDef_26; omega
    have h_step_48525 : (K.aux_sym_5428 (K.auxDef_1060 N d n) (K.auxDef_3859 N d n) : ℝ) ≤
        K.auxDef_26 N d n := by exact_mod_cast h1
    have h2 : J + 1 ≤ J' := by rw [h_step_24586]; nlinarith
    linarith
  · intro l
    by_cases hl : aux_sym_107 true l
    · simp only [h_step_20118, hl, ↓reduceIte]
      refine ⟨?_, h_step_36499, ?_⟩
      · rw [h_step_26787]; linarith [h_step_26066 l hl]
      · rw [div_le_iff₀ h_step_13357, h_step_24586]; linarith [h_step_22909 (den true)]
    · simp only [h_step_20118, hl, ↓reduceIte]
      refine ⟨?_, by norm_num, le_rfl⟩
      rw [h_step_24586]; linarith [h_step_22909 l]
  · have hB : 0 ≤ C' * (J + 1) := by positivity
    have aux_sym_2101 := eval_le_of_mvpoly_lem_2 (polyAevalProdDef  (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ζ
      _ hB h_step_22909
    have aux_sym_5417 := log_coeff_le_of_mvpoly_lem_2
      (polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) (K.size N d n)
      aux_sym_2965.1.1 aux_sym_2965.2.1 aux_sym_2965.2.2
    have aux_sym_8921 : ((polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree
        : ℝ) ≤ K.size N d n := by exact_mod_cast aux_sym_2965.2.1
    have aux_sym_6142 : K.size N d n + K.size N d n * (K.size N d n + 1) ≤ K.aux_sym_327 N d n := by
      unfold AuxNs4725.aux_sym_327; omega
    have hk : (K.size N d n : ℝ) + K.size N d n * (K.size N d n + 1) ≤ K.aux_sym_327 N d n := by
      exact_mod_cast aux_sym_6142
    have h_step_29197 : C' * (J + 1) ≤ J' := by rw [h_step_24586]; nlinarith
    have h_step_32607 : 1 ≤ J' := by rw [h_step_24586]; nlinarith
    have hs0 : (0 : ℝ) ≤ K.size N d n := Nat.cast_nonneg _
    have e1 := mul_le_mul aux_sym_8921 h_step_29197 hB hs0
    have e2 : (K.size N d n : ℝ) * (K.size N d n + 1) ≤
        K.size N d n * (K.size N d n + 1) * J' := le_mul_of_one_le_right (by positivity) h_step_32607
    have aux_sym_7858 := mul_le_mul_of_nonneg_right hk h_step_13357.le
    linarith
  · intro p _ hkp h_step_41104
    exact coeff_aeval_ne_zero_of_mvpoly_lem_2 (a' := K.auxDef_9520 N d n) h_step_26873 hgp hsplit h_step_31441 aux_sym_8526 hnz
      (prime_ne_zero_lem_2 h_step_6366 hd h_step_50674)
      (aux_sym_6672 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e b (K.aux_decl_196 n) a₀ (by omega) (by omega)
        (by omega) (by omega) (by omega))
      ζ h_step_22426 τ τ₀ (fun l hl => by simp only [h_step_20118, hl, ↓reduceIte]) h_step_36499
      (k := K.aux_sym_327 N d n) (by unfold AuxNs4725.aux_sym_327; omega)
      (by unfold AuxNs4725.aux_sym_327; omega)
      (le_trans hab (by unfold AuxNs4725.aux_sym_327; omega))
      (by unfold AuxNs4725.aux_sym_327; omega) p hkp h_step_41104
  have hn' : ((K.auxDef_3859 N d n : ℕ) : ℝ) + 1 = 64 * C' * (n + 1) := by
    have hpos : 1 ≤ 64 * K.auxDef_5128 N d n * (n + 1) := by
      unfold AuxNs4725.auxDef_5128; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : K.auxDef_3859 N d n + 1 = 64 * K.auxDef_5128 N d n * (n + 1) := by
      unfold AuxNs4725.auxDef_3859; omega
    rw [h_step_49959]; exact_mod_cast h
  rw [hn', log_eq_lem_33 h_step_16593] at h_step_2030
  have h_step_10907 : (1 : ℝ) ≤ K.aux_decl_196 n := by
    have : 1 ≤ K.aux_decl_196 n := by unfold AuxNs4725.aux_decl_196; omega
    exact_mod_cast this
  have h_step_16030 : (K.auxDef_26 N d n : ℝ) =
      K.aux_sym_5428 (K.auxDef_1060 N d n) (K.auxDef_3859 N d n) +
        4 * (n + 1) * K.auxDef_9520 N d n * C' + 1 := by
    rw [h_step_49959]; simp only [AuxNs4725.auxDef_26]; push_cast; ring
  rw [h_step_16030] at aux_sym_5952
  exact aux_lem_7999 h_step_25080 h_step_35628 (Nat.cast_nonneg n) h_step_10907 (Nat.cast_nonneg _) h_step_2030 h_step_13609 aux_sym_5952

private theorem finrank_log_le_of_intermediate_field_lem_4 (K : AuxNs4725) (hJ₀ : mvpolyPrimeCoeffDef_16 K.aux_sym_5428)
    (hgp : mvpolyIdealPrimeDef_13) (hF : mvpolyFinsetCardDef_2 K.aux_sym_1228)
    (hsplit : wittPolyPrimeDef) (aux_sym_6672 : primeDef_136 K.fld_1883 K.fld_463)
    (aux_sym_8526 : primeCoeffAevalDef_2) (hnz : wittPolyPrimeDef_2)
    (h_step_31441 : wittPrimeCoeffDef_24) (aux_sym_1552 : intermediateFieldNumberFieldFinrankDef_57 K.fld_2447 K.aux_sym_1997)
    (h_step_21227 : numberFieldFinrankAevalDef K.fld_415)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.AuxNs597 N) (hg : 0 < g) (h_step_26496 : g ≤ N)
    (heN : e ≤ N) (h_step_20824 : b ≤ N) (h_step_6366 : 𝒞.wittMvpolyPrimeDef_17 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.aux_sym_1161 t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0) :
    g * logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L' ≤
      (e + 1 / (n + 1 : ℝ)) * logHeight t / finrank ℚ L +
        (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + (K.bound N d n : ℝ)) := by
  classical
  have h_step_16552 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_50674 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_step_10217 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h_step_35628 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_step_16552.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_step_16552.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_step_21868 : 0 ≤ logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L' :=
    div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hbound : ((K.bound N d n : ℕ) : ℝ) =
      (K.aux_sym_1997 (N + d) n (K.aux_decl_196 n) (K.auxDef_9520 N d n) : ℝ) +
        N * (N * (K.auxDef_26 N d n : ℝ) + K.fld_415 N) := by
    simp only [AuxNs4725.bound]; push_cast; ring
  have aux_sym_9176 : (0 : ℝ) ≤ (K.aux_sym_1997 (N + d) n (K.aux_decl_196 n) (K.auxDef_9520 N d n) : ℝ) :=
    Nat.cast_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  by_cases aux_sym_5952 : logHeight t / finrank ℚ L ≤ K.auxDef_26 N d n
  · have h1 := h_step_21227 𝒞 N hN L L' t y hrel
    rw [mul_div_assoc] at h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_53469, -, -, -⟩ := id hN
    have hk₁ : (𝒞.k₁ : ℝ) ≤ N := by exact_mod_cast h_step_53469
    have h_step_7884 : (g : ℝ) ≤ N := by exact_mod_cast h_step_26496
    have h2 : (𝒞.k₁ : ℝ) * (logHeight t / finrank ℚ L) ≤ N * K.auxDef_26 N d n :=
      mul_le_mul hk₁ aux_sym_5952 h_step_35628 (Nat.cast_nonneg _)
    have h3 : logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L' ≤
        N * K.auxDef_26 N d n + K.fld_415 N := by linarith
    have h4 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) /
        finrank ℚ L') ≤ N * (N * K.auxDef_26 N d n + K.fld_415 N) :=
      mul_le_mul h_step_7884 h3 h_step_21868 (Nat.cast_nonneg _)
    have h5 : 0 ≤ (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) :=
      mul_nonneg (by positivity) h_step_35628
    have aux_sym_10106 := mul_nonneg hg0 hdisc
    rw [hbound]
    linarith
  · push Not at aux_sym_5952
    by_contra h_step_38176
    push Not at h_step_38176
    have h7 : (0 : ℝ) ≤ N * (N * (K.auxDef_26 N d n : ℝ) + K.fld_415 N) := by positivity
    rw [hbound] at h_step_38176
    exact of_intermediate_field_number_field_lem_4 K hJ₀ hgp hF hsplit aux_sym_6672 aux_sym_8526 hnz h_step_31441 aux_sym_1552 hN hg h_step_26496 heN h_step_20824 h_step_6366 hp₀
      L L' hd t y hadj hrel hα ha₀ aux_sym_5952 (by linarith)

theorem aux_lem_7657 : auxDef_6533 := by
  intro hL hgp hsize hsplit hnorm aux_sym_8526 hnz h_step_31441 h_step_5677 hgen hcone
  obtain ⟨J₀, h_step_1910, hJ₀⟩ := hL
  obtain ⟨F, hFc, hF⟩ := hsize
  obtain ⟨a', p₀, h_step_40167, h_step_33607, aux_sym_6672⟩ := hnorm
  obtain ⟨a₁, C, h_step_32805, h_step_10688, aux_sym_1552⟩ := h_step_5677
  obtain ⟨aux_sym_6941, h_step_43870, h_step_21227⟩ := hcone
  let K : AuxNs4725 := ⟨a₁, C, a', p₀, F, J₀, aux_sym_6941⟩
  refine ⟨K.bound, K.computable_lem_816 h_step_32805 h_step_10688 h_step_40167 h_step_33607 hFc h_step_1910 h_step_43870, ?_⟩
  intro 𝒞 g e b N h_step_48543 hN hg h_step_26496 heN h_step_20824 h_step_6366 d n h_step_10167
  refine hgen 𝒞 g e d _ _ ?_
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  exact finrank_log_le_of_intermediate_field_lem_4 K hJ₀ hgp hF hsplit aux_sym_6672 aux_sym_8526 hnz h_step_31441 aux_sym_1552 h_step_21227 hN hg h_step_26496 heN h_step_20824 h_step_6366 h_step_10167
    L L' hd' t y hadj hrel hα ha₀

end aux_sym_5167.aux_sym_6953
