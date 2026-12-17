import Proofs.MvPolynomial.MvpolyPolyTraceInjective
import Proofs.MvPolynomial.MvpolyPolyLinearMap3

open aux_sym_5167.AuxNs5459 aux_sym_5167.V.aux_sym_956 MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs2899

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ} {ξ : Fin (m + 1) → K}
  [Algebra (MvPolynomial (Fin (m + 1)) k) K] [Field F] [Algebra (MvPolynomial (Fin (m + 1)) k) F]
  [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin (m + 1)) k) F K] [FiniteDimensional F K]

omit [CharZero k] [Algebra k K] [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F]
  [FiniteDimensional F K] in
theorem trace_alg_hom_lem (q : MvPolynomial (Fin (m + 1)) k) (w : K) :
    Algebra.trace F K (algebraMap (MvPolynomial (Fin (m + 1)) k) K q * w) =
      algebraMap (MvPolynomial (Fin (m + 1)) k) F q * Algebra.trace F K w := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) k) F K, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

theorem card_le_of_mvpoly_trace_lem (h_step_7549 : mvpolyPolyCoeffDef_24) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p)
    {ι : Type} [Fintype ι] (bv : ι → K) (Δ : MvPolynomial (Fin (m + 1)) k) (hΔ : Δ ≠ 0)
    (h_step_35907 : ∀ z : K, (∀ a, Algebra.trace F K (z * bv a) ∈
      (algebraMap (MvPolynomial (Fin (m + 1)) k) F).range) →
        IsIntegral (MvPolynomial (Fin (m + 1)) k)
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * z))
    {C0 : ℕ} (aux_sym_9176 : ∀ a, AuxNs4074 k ξ C0 (bv a)) (Y : AuxNs400 k K) (h : MvPolynomial (Fin (m + 1)) k)
    (aux_sym_8602 : h ≠ 0) (hhx : ∀ b, IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b))
    {E j i r : ℕ} (s : Fin r → K) (h0 : ∀ t, AuxNs6166 k Y.x ξ E j t → t = 0)
    (aux_sym_8385 : LinearIndependent k s) (hs : ∀ a, AuxNs6166 k Y.x ξ E (j + i) (s a)) :
    r ≤ Fintype.card ι * (i * (j + i + C0 + 1) ^ m) := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hinj := mvpoly_alg_hom_injective_of_aeval_lem hξ hφ
  have h_step_53468 := IsFractionRing.injective (MvPolynomial (Fin (m + 1)) k) F
  obtain ⟨a, ha⟩ := mvpoly_exists_lem_2 (mul_ne_zero hΔ aux_sym_8602)
  have aux_sym_2101 : Prime (X 0 - C a : MvPolynomial (Fin (m + 1)) k) := mvpoly_prime_lem_2 a
  have hlg : ¬ (X 0 - C a) ∣ Δ * h ^ E := by
    intro hd
    rcases aux_sym_2101.dvd_or_dvd hd with h1 | h1
    · exact ha (dvd_mul_of_dvd_left h1 _)
    · exact ha (dvd_mul_of_dvd_right (aux_sym_2101.dvd_of_dvd_pow h1) _)
  have aux_sym_6778 : ∀ w, AuxNs4074 k ξ (j + i) w → ∀ e, ∃ p : MvPolynomial (Fin (m + 1)) k,
      p.totalDegree ≤ j + i + C0 ∧ Algebra.trace F K (w * bv e) =
        algebraMap (MvPolynomial (Fin (m + 1)) k) F p :=
    fun w hw e => mvpoly_trace_le_of_aeval_lem h_step_7549 hξ hφ (hw.mul (aux_sym_9176 e))
  choose p hpdeg hp using fun α => aux_sym_6778 (s α) (AuxNs6166.aux_sym_94 Y (hs α))
  let v : Fin r → (ι × (Fin i × (Fin m → Fin (j + i + C0 + 1))) → k) :=
    fun α aux_sym_4369 => mvpolyDef_48 a i (j + i + C0) (p α aux_sym_4369.1) aux_sym_4369.2
  by_contra hr
  rw [not_le] at hr
  have hnot : ¬ LinearIndependent k v := by
    intro aux_sym_6589
    have := aux_sym_6589.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun] at this
    omega
  obtain ⟨c, hc, α0, hα0⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hzs : AuxNs6166 k Y.x ξ E (j + i) (∑ α, algebraMap k K (c α) * s α) :=
    AuxNs6166.alg_hom_sum_lem_10 c s hs
  have h_step_18726 : ∑ α, algebraMap k K (c α) * s α ≠ 0 := by
    intro hz
    have := Fintype.linearIndependent_iff.1 aux_sym_8385 c (by simpa [Algebra.smul_def] using hz)
    exact hα0 (this α0)
  choose aux_sym_874 h_step_30634 hpz using aux_sym_6778 _ (AuxNs6166.aux_sym_94 Y hzs)
  have h_step_47369 : ∀ c : k, algebraMap k K c = algebraMap (MvPolynomial (Fin (m + 1)) k) K (C c) :=
    fun c => by rw [hφ, aeval_C]
  have h_step_13724 : ∀ e, aux_sym_874 e = ∑ α, C (c α) * p α e := by
    intro e
    apply h_step_53468
    rw [← hpz e, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RingHom.map_mul (algebraMap _ F), ← hp α e, h_step_47369, mul_assoc, trace_alg_hom_lem]
  have aux_sym_8976 : ∀ e, mvpolyDef_48 a i (j + i + C0) (aux_sym_874 e) = 0 := by
    intro e
    funext t
    have := congrFun hc (e, t)
    rw [h_step_13724 e, map_sum]
    simpa [v, C_mul', map_smul] using this
  have hdvd : ∀ e, (X 0 - C a) ^ i ∣ aux_sym_874 e := fun e => mvpoly_lem_111 (h_step_30634 e) (aux_sym_8976 e)
  choose q hq using hdvd
  have h_step_17229 : algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 aux_sym_2101.ne_zero
  set z := ∑ α, algebraMap k K (c α) * s α with h_step_16160
  set u := (algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i)⁻¹ * z with h_step_24134
  have hzu : z = algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i * u := by
    rw [h_step_24134, mul_inv_cancel_left₀ (pow_ne_zero _ h_step_17229)]
  have h_step_46145 : IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) := by
    apply h_step_35907
    intro e
    refine ⟨q e, ?_⟩
    have h1 := hpz e
    rw [hq e, RingHom.map_mul (algebraMap _ F), hzu, mul_assoc, ← map_pow (algebraMap _ K),
      trace_alg_hom_lem] at h1
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ h_step_53468).2 (pow_ne_zero _ aux_sym_2101.ne_zero)) h1).symm
  have hus : AuxNs6166 k Y.x ξ E j u := by
    intro b
    change AuxNs4074 k ξ j _
    refine of_mvpoly_alg_hom_lem_10 (F := F) h_step_7549 hξ hφ aux_sym_2101 (mvpoly_eq_lem_49 a) hlg (i := i) ?_ ?_
    · have := hzs b
      rw [hzu, mul_assoc] at this
      exact this
    · have : algebraMap (MvPolynomial (Fin (m + 1)) k) K (Δ * h ^ E) * (u * Y.x b ^ E) =
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) *
            (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b) ^ E := by
        rw [map_mul, map_pow]
        ring
      rw [this]
      exact h_step_46145.mul ((hhx b).pow E)
  apply h_step_18726
  rw [hzu, h0 u hus, mul_zero]

end aux_sym_5167.AuxNs5459.AuxNs2899
