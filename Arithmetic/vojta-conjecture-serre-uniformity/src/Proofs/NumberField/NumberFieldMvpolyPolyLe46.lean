import Proofs.NumberField.NumberFieldPlaceMvpolyLe24

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_5167.D aux_sym_5167.D.AuxNs312 aux_sym_5167.D.AuxNs6858

variable {F : Type} [Field F] [NumberField F]

theorem mvpoly_coeff_le_lem_39 (p : AuxStruct153 F) (m : F) (j c : ℕ) :
    coeffSumDef_10 (MvPolynomial.C (m ^ c) * mvpolyAlgHomAevalDef_29 m (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [mvpoly_coeff_eq_lem_62]
  refine (sum_le_of_finset_lem_119 _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (aux_le_lem_1523 _ _).trans ?_
  rw [MvPolynomial.C_apply, mvpoly_eq_lem_131]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
  refine (aux_le_lem_1523 _ _).trans ?_
  have h1 := (aux_le_lem_6478 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) (e 0)).trans
    (pow_le_pow_left₀ (aux_le_lem_1823 _) (mvpoly_le_lem_248 j) _)
  have h2 : coeffSumDef_10 ((MvPolynomial.X 1 : AuxStruct153 F) ^ e 1) ≤ 1 :=
    (aux_le_lem_6478 _ _).trans (by rw [mvpoly_eq_lem_88, one_pow])
  calc coeffSumDef_10 ((MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ^ e 0) *
        coeffSumDef_10 ((MvPolynomial.X 1 : AuxStruct153 F) ^ e 1) ≤ (1 + (j : ℝ)) ^ e 0 * 1 :=
        mul_le_mul h1 h2 (aux_le_lem_1823 _) (by positivity)
    _ = (1 + (j : ℝ)) ^ e 0 := mul_one _

theorem mvpoly_alg_hom_mem_of_coeff_lem_2 (p : AuxStruct153 F) (m : 𝓞 F) (j c : ℕ)
    (hint : ∀ e ∈ p.support, (m : F) * p.coeff e ∈ (algebraMap (𝓞 F) F).range)
    (hpos : ∀ e ∈ p.support, 1 ≤ e 0 + e 1 + c) :
    MvPolynomial.C ((m : F) ^ c) * mvpolyAlgHomAevalDef_29 (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [mvpoly_coeff_eq_lem_62]
  refine Subring.sum_mem _ fun e he => Subring.mul_mem _ ?_ (Subring.mul_mem _ (Subring.pow_mem _ ?_ _)
    (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := RingHom.mem_range.1 (hint e he)
    obtain ⟨k, hk⟩ : ∃ k, e 0 + e 1 + c = k + 1 := ⟨e 0 + e 1 + c - 1, by have := hpos e he; omega⟩
    refine ⟨MvPolynomial.C (y * m ^ k), ?_⟩
    rw [MvPolynomial.map_C, map_mul, map_pow, hy, hk, pow_succ]
    congr 1
    change (m : F) * p.coeff e * (m : F) ^ k = p.coeff e * ((m : F) ^ k * (m : F))
    ring
  · exact ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, by simp⟩
  · exact ⟨MvPolynomial.X 1, by simp⟩

theorem mvpoly_log_le_lem {p : AuxStruct153 F} {n : ℕ} (hp : p.IsHomogeneous n) (m : F) (j c : ℕ)
    (hnc : 1 ≤ n + c) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (hm : Real.log (max 1 (house m)) ≤ B)
    (aux_sym_6094 : ∀ e, Real.log (max 1 (house (m * p.coeff e))) ≤ B) (hj : Real.log (1 + j) ≤ ℓ) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((MvPolynomial.C (m ^ c) * mvpolyAlgHomAevalDef_29 m (j : F) p).coeff e'))) ≤
      n + (n + c) * B + n * ℓ := by
  have h_step_9677 : house m ≤ Real.exp B := exp_le_lem_292 hm
  have h_step_55949 : 1 + (j : ℝ) ≤ Real.exp ℓ := (Real.log_le_iff_le_exp (by positivity)).1 hj
  have h_step_12338 : ∀ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤
      Real.exp ((n + c) * B + n * ℓ) := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    rw [finsupp_eq_lem_137] at hw
    rw [hw]
    obtain ⟨k, hk⟩ : ∃ k, n + c = k + 1 := ⟨n + c - 1, by omega⟩
    have h1 : house (p.coeff e * m ^ (n + c)) ≤ Real.exp B ^ (n + c) := by
      rw [hk, pow_succ, pow_succ, show p.coeff e * (m ^ k * m) = (m * p.coeff e) * m ^ k by ring]
      calc house ((m * p.coeff e) * m ^ k) ≤ house (m * p.coeff e) * house (m ^ k) := house_mul_le _ _
        _ ≤ Real.exp B * Real.exp B ^ k :=
            mul_le_mul (exp_le_lem_292 (aux_sym_6094 e)) ((house_pow _ _).le.trans
              (pow_le_pow_left₀ (house_nonneg _) h_step_9677 _)) (house_nonneg _) (Real.exp_pos _).le
        _ = Real.exp B ^ k * Real.exp B := mul_comm _ _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ n :=
      calc (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ e 0 := pow_le_pow_left₀ (by positivity) h_step_55949 _
        _ ≤ Real.exp ℓ ^ n := pow_le_pow_right₀ (Real.one_le_exp hℓ) (by omega)
    calc house (p.coeff e * m ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ Real.exp B ^ (n + c) * Real.exp ℓ ^ n := mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = Real.exp ((n + c) * B + n * ℓ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hsum := mvpoly_coeff_le_lem_39 p m j c
  have hcard := card_le_lem_406 hp
  have hT : 0 ≤ (n : ℝ) + (n + c) * B + n * ℓ := by positivity
  refine log_le_of_exp_lem_30 hT ?_
  refine (coeff_le_lem_21 _ _).trans (hsum.trans ?_)
  calc ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ ∑ e ∈ p.support, Real.exp ((n + c) * B + n * ℓ) := Finset.sum_le_sum h_step_12338
    _ = p.support.card * Real.exp ((n + c) * B + n * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp n * Real.exp ((n + c) * B + n * ℓ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (p.support.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
          _ ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    _ = Real.exp (n + (n + c) * B + n * ℓ) := by rw [← Real.exp_add]; ring_nf

end aux_sym_5167.aux_sym_10058
