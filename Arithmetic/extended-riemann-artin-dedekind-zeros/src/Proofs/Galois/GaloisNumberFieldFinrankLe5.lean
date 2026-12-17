module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.Galois.GaloisNumberFieldFinrank6
public import Proofs.Galois.GaloisNumberFieldFinrankMem
public import Proofs.NumberField.NumberFieldFinrankIdealEq3

@[expose] public section

namespace aux_sym_10207.AuxNs135

open NumberField IsDedekindDomain AuxNs5868

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem ideal_alg_hom_le_of_galois_lem {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : 1 ≤ n) :
    complexSumDef_3 (K := ℚ) (subgroup_complex_aux (algHomSubgroupDef_2 K M) (complexDef_201 φ)) p n / n =
      ∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n),
        complexSumDef_3 φ vj.1 vj.2 / vj.2 := by
  classical
  set X := idealAlgHomCardDef_3 (K := ℚ) (L := M) p n with h_step_47152
  have h_step_35875 : X.Finite := aux_lem_20533 p n
  set H := algHomSubgroupDef_2 K M
  let g : Gal(M/ℚ) → ℂ := fun σ => if h : σ ∈ H then complexDef_201 φ ⟨σ, h⟩ else 0
  set S := {vj : HeightOneSpectrum (𝓞 K) × ℕ |
    vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
      Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n} with h_step_38171
  have h_step_24276 : S.Finite := by
    refine ((aux_lem_22786 K p).prod (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ n))).subset ?_
    rintro ⟨v, j⟩ ⟨aux_sym_6589, -, hN⟩
    refine ⟨aux_sym_6589, ?_⟩
    change j ≤ Ideal.absNorm p.asIdeal ^ n
    rw [← hN]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (aux_sym_4864 v) j)
  have hA : ∑ᶠ x ∈ X, subgroup_complex_aux H (complexDef_201 φ) x.2 =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * ∑ᶠ x ∈ X, g x.2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_step_35875, finsum_mem_eq_finite_toFinset_sum _ h_step_35875]
    have key : ∀ τ : Gal(M/ℚ), ∑ x ∈ h_step_35875.toFinset, g (τ⁻¹ * x.2 * τ) =
        ∑ x ∈ h_step_35875.toFinset, g x.2 := by
      intro τ
      refine Finset.sum_nbij'
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ), τ⁻¹ * x.2 * τ))
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ⁻¹), τ * x.2 * τ⁻¹))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        simpa using aux_mem_lem_12 hx τ⁻¹
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        exact aux_mem_lem_12 hx τ
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        rfl
    calc ∑ x ∈ h_step_35875.toFinset, subgroup_complex_aux H (complexDef_201 φ) x.2
        = ∑ x ∈ h_step_35875.toFinset, (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), g (τ⁻¹ * x.2 * τ) := rfl
      _ = (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), ∑ x ∈ h_step_35875.toFinset, g (τ⁻¹ * x.2 * τ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ h_step_19962 : Gal(M/ℚ), ∑ x ∈ h_step_35875.toFinset, g x.2 := by
        simp_rw [key]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hC : ∀ vj ∈ S, ((idealAlgHomCardDef_3 (L := M) vj.1 vj.2).ncard : ℂ)⁻¹ * (vj.2 : ℂ)⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
    rintro ⟨v, j⟩ ⟨aux_sym_6589, hj, hN⟩
    dsimp only at aux_sym_6589 hj hN ⊢
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, h_step_14988⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) v.asIdeal ⊥
      (Ideal.comap_bot_le_of_injective _ (RingOfIntegers.algebraMap.injective (K := K) (L := M)))
    have h_step_40344 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := h_step_14988
    have hQp : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal := by
      rw [← alg_hom_eq_lem (K := K) (M := M), ← Ideal.comap_comap, h_step_40344, aux_sym_6589]
    have h1 := finrank_card_of_galois_lem (K := K) (L := M) v j Q hQ h_step_40344
    have h2 := finrank_card_of_galois_lem (K := ℚ) (L := M) p n Q hQ hQp
    rw [ideal_card_eq_lem_5] at h1 h2
    rw [← h_step_47152] at h2
    set a := Ideal.absNorm p.asIdeal
    set b := Ideal.absNorm v.asIdeal
    set c := Nat.card (𝓞 M ⧸ Q)
    set A := (idealAlgHomCardDef_3 (L := M) v j).ncard
    set x := X.ncard
    set aux_sym_7216 := Module.finrank K M
    set d := Module.finrank ℚ M
    have ha : 2 ≤ a := aux_sym_4864 p
    have hd : 0 < d := Module.finrank_pos
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have key : n * x * aux_sym_7216 = d * A * j := by
      apply Nat.pow_right_injective ha
      dsimp only
      calc a ^ (n * x * aux_sym_7216) = (a ^ n) ^ (x * aux_sym_7216) := by rw [← pow_mul, mul_assoc]
        _ = (b ^ aux_sym_7216) ^ (j * x) := by rw [← hN, ← pow_mul,    ← pow_mul]; ring_nf
        _ = (c ^ x) ^ (A * j) := by rw [h1, ← pow_mul, ←          pow_mul]; ring_nf
        _ = a ^ (d * A * j) := by rw [← h2, ← pow_mul, mul_assoc]
    have h_step_2288 : 0 < aux_sym_7216 := Module.finrank_pos
    have h_step_37854 : A ≠ 0 := by
      intro h0; rw [h0] at key; simp at key; omega
    have hj0 : j ≠ 0 := by omega
    rw [finrank_card_eq_of_galois_lem, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    have h_step_15977 : (n : ℂ) * x * aux_sym_7216 = d * A * j := by exact_mod_cast key
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h3 : (aux_sym_7216 : ℂ) ≠ 0 := by exact_mod_cast h_step_2288.ne'
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast h_step_37854
    have h5 : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    rw [← mul_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ h1, mul_inv_eq_iff_eq_mul₀ h2, inv_mul_eq_iff_eq_mul₀ h3]
    rw [eq_comm, ← sub_eq_zero]
    have aux_sym_10106 : (A : ℂ) * j ≠ 0 := mul_ne_zero h4 h5
    field_simp
    linear_combination h_step_15977
  have hD : ∑ᶠ x ∈ X, g x.2 = ∑ᶠ vj ∈ S, ∑ᶠ y ∈ idealAlgHomCardDef_3 (L := M) vj.1 vj.2, φ y.2 := by
    have h_step_275 : ∀ vj : HeightOneSpectrum (𝓞 K) × ℕ,
        (idealAlgHomCardDef_3 (L := M) vj.1 vj.2).Finite := fun vj => aux_lem_20533 _ _
    rw [finsum_mem_eq_finite_toFinset_sum _ h_step_35875, finsum_mem_eq_finite_toFinset_sum _ h_step_24276]
    rw [Finset.sum_congr rfl fun vj _ => finsum_mem_eq_finite_toFinset_sum _ (h_step_275 vj)]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.2 ∈ H)
      (fun x _ hx => by by_contra h; exact hx (dif_neg h))]
    symm
    refine Finset.sum_bij (fun z _ => (z.2.1, algHomDef_164 z.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz
      obtain ⟨⟨aux_sym_6589, -, hN⟩, hQ, h_step_40344, hf⟩ := hz
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hQ, ?_, fun y => ?_⟩, aux_mem_lem_576 h⟩
      · change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal
        rw [← alg_hom_eq_lem (K := K) (M := M), ← Ideal.comap_comap, h_step_40344, aux_sym_6589]
      · rw [aux_eq_lem_557, ideal_card_eq_lem_5, ← hN, ← ideal_card_eq_lem_5]
        exact hf y
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz ⟨⟨v', j'⟩, ⟨Q', h'⟩⟩ hz' he
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz hz'
      obtain ⟨⟨-, -, hN⟩, -, h_step_40344, -⟩ := hz
      obtain ⟨⟨-, -, hN'⟩, -, h_step_14988, -⟩ := hz'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hh : h = h' := AlgEquiv.ext fun y => congrArg (fun σ : Gal(M/ℚ) => σ y) he
      have h_step_51869 : v = v' := HeightOneSpectrum.ext (h_step_40344.symm.trans h_step_14988)
      subst hh h_step_51869
      have h_step_34372 : j = j' := Nat.pow_right_injective (aux_sym_4864 v) (hN.trans hN'.symm)
      subst h_step_34372
      rfl
    · rintro ⟨Q, σ⟩ hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨⟨hQ, hQp, hf⟩, hσ⟩ := hx
      have aux_sym_8036 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
        intro hbot
        apply p.ne_bot
        change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal at hQp
        rw [← hQp, ← alg_hom_eq_lem (K := K) (M := M), ← Ideal.comap_comap, hbot]
        exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective ℚ K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q.comap (algebraMap (𝓞 K) (𝓞 M)), Ideal.IsPrime.comap _, aux_sym_8036⟩
      have hvp : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
        change (Q.comap _).comap _ = _
        rw [Ideal.comap_comap, alg_hom_eq_lem (K := K) (M := M)]
        exact hQp
      have hfix : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal := by
        intro z
        change algebraMap (𝓞 K) (𝓞 M) _ ∈ Q
        have h1 := hf (algebraMap (𝓞 K) (𝓞 M) z)
        have h2 : σ • algebraMap (𝓞 K) (𝓞 M) z = algebraMap (𝓞 K) (𝓞 M) z :=
          RingOfIntegers.ext (hσ (z : K))
        rw [h2] at h1
        rw [map_sub, map_pow, ← neg_sub]
        exact Q.neg_mem_iff.mpr h1
      obtain ⟨j, hj⟩ := card_eq_of_alg_hom_comap_lem v p hvp n hfix
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pow_zero, ideal_card_eq_lem_5] at hj
          have h2 : 2 ≤ Ideal.absNorm p.asIdeal ^ n :=
            (aux_sym_4864 p).trans (Nat.le_self_pow (by omega) _)
          omega
        · exact h0
      refine ⟨⟨(v, j), (Q, algHomDef_183 ⟨σ, hσ⟩)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨hvp, hj1, ?_⟩, hQ, rfl, fun y => ?_⟩
        · rw [← ideal_card_eq_lem_5, ← ideal_card_eq_lem_5]
          exact hj
        · rw [aux_eq_lem_1816, hj]
          exact hf y
      · exact Prod.ext rfl (aux_eq_lem_2987 ⟨σ, hσ⟩)
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ -
      change φ h = (if h' : algHomDef_164 h ∈ H then complexDef_201 φ ⟨algHomDef_164 h, h'⟩ else 0)
      rw [dif_pos (aux_mem_lem_576 h)]
      exact (congrArg φ (aux_eq_lem_9737 h)).symm
  change complexSumDef_3 (K := ℚ) (subgroup_complex_aux H (complexDef_201 φ)) p n / n = ∑ᶠ vj ∈ S, complexSumDef_3 φ vj.1 vj.2 / vj.2
  have hR : ∑ᶠ vj ∈ S, complexSumDef_3 φ vj.1 vj.2 / vj.2 = ∑ᶠ vj ∈ S,
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ∑ᶠ y ∈ idealAlgHomCardDef_3 (L := M) vj.1 vj.2, φ y.2 := by
    refine finsum_mem_congr rfl fun vj h_step_20349 => ?_
    rw [← hC vj h_step_20349, complexSumDef_3]
    ring
  rw [hR, ← mul_finsum_mem, ← hD, complexSumDef_3, hA]
  ring

end aux_sym_10207.AuxNs135
