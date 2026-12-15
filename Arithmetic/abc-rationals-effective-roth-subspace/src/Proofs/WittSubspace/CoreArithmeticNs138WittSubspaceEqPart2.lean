import Proofs.WittSubspace.CoreArithmeticNs138Matrix532Part2
import Proofs.CombinatoricsGraph.WittSubspaceNs360LocalMatrixLinearEq
import Proofs.WittSubspace.WittSubspaceNs410WittSubspaceEq
import Proofs.ArtinGalois.WittSubspaceNs360ArtinGaloisMem
import Proofs.CoreArithmetic.CoreArithmeticNs1682WittSubspaceNs338

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open NumberField IsDedekindDomain PolynomialRingsNs1930.AbelianHeightsNs338
  PolynomialRingsNs1930.WittSubspaceNs360

namespace WittSubspaceNs700

open CombinatoricsGraphLocalNs

theorem witt_subspace_eq_lem_1676 {F : Type} [Field F] [NumberField F] {P : WittSubspaceNs940.primeSpectrumDef_62 F} {q q' : ℕ} (h
    : WittSubspaceNs940.LiesOver2 P q)
    (h' : WittSubspaceNs940.LiesOver2 P q') :
    q = q' := by
  by_contra coeff_ne_zero_of_val_lem
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 coeff_ne_zero_of_val_lem)
  obtain ⟨u, u', h_step_hyp_24928⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← h_step_hyp_24928]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem abs_le_of_fin_place_lem_2 (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : WittSubspaceNs940.primeSpectrumDef_62 F, WittSubspaceNs940.LiesOver2 P q ∧ WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | WittSubspaceNs940.LiesOver2 P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (witt_subspace_eq_lem_1676 hq hq')
  · rintro q ⟨P, hP, coeff_ne_zero_of_val_lem⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro h_nat_deg_hyp_74
    apply coeff_ne_zero_of_val_lem
    rw [WittSubspaceNs360.ArtinGaloisNs2298.padic_val_eq_lem_18 P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem val_eq_of_prime_lem_18 {L : Type} [Field L] [NumberField L] {y : L} {w :
    WittSubspaceNs940.primeSpectrumDef_62 L}
    {q : Nat.Primes}
    (hw : WittSubspaceNs940.LiesOver2 w q) (hq : q ∉ WittSubspaceNs360.ArtinGaloisNs540.IsPrimeValAbsExistsPred2 y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← WittSubspaceNs360.ArtinGaloisNs540.val_eq_lem_442]
  by_contra h
  exact hq ⟨WittSubspaceNs360.ArtinGaloisNs540.primeSpectrumDef_6 g w, WittSubspaceNs360.ArtinGaloisNs540.val_iff_lem_140 g hw,
      h⟩

theorem det_eq_lem_22 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (matrixDef_532 x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (matrixDef_532 x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem val_eq_lem_102 {F : Type} [Field F] [NumberField F] (P : WittSubspaceNs940.primeSpectrumDef_62 F) (q : ℕ) (x₀ :
    F) :
    valPrimeSpectrumDef_2 P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) : ℝ) else 1 := by
  unfold valPrimeSpectrumDef_2
  split_ifs <;> rfl

theorem card_sum_le_lem_102 {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem log_le_lem_704 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_eq_hyp_1048 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem padic_val_le_of_prime_lem {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem padic_val_log_le_of_prime_lem {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (h_step_hyp_9328 : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_log_hyp_354 : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have h_log_le_hyp_130 : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast h_step_hyp_9328
    linarith
  have core_arithmetic_eq_lem_15176 : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast padic_val_le_of_prime_lem hq d
  have hK := log_le_lem_704 hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← h_log_hyp_354]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have abs_sum_le_lem_246 : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' h_log_le_hyp_130 hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul core_arithmetic_eq_lem_15176 h_log_le_hyp_130 hlq.le (by linarith)
  have matrix_linear_le_lem_2088 : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have matrix_linear_lt_lem_352 : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul matrix_linear_le_lem_2088 t2 (mul_nonneg abs_sum_le_lem_246 hlq.le) (by positivity)
  have matrix_linear_eq_lem_12402 : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul matrix_linear_le_lem_2088 hK hK0 (by positivity)
  have h_diff_on_diff_hyp_6 : (1 : ℝ) ≤ d * d := by nlinarith
  have has_deriv_eq_lem_62 : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left h_diff_on_diff_hyp_6 (by positivity)
      _ = d ^ 4 := by ring
  have h_poly_hyp_102 : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem abelian_heights_le_lem_6 {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (wittSubspaceDef_38 d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := log_le_lem_704 hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have h_eq_hyp_6764 : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have core_arithmetic_ne_zero_lem_70 : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have matrix_linear_le_lem_512 : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have matrix_linear_eq_lem_9940 : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine h_eq_hyp_6764.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have h_le_hyp_7720 : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have witt_subspace_eq_lem_336 : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left h_le_hyp_7720 5
    have core_arithmetic_exists_lem_182 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have matrix_linear_ne_zero_lem_334 : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold wittSubspaceDef_38
  exact_mod_cast key

end WittSubspaceNs700

open WittSubspaceNs700 CombinatoricsGraphLocalNs in
theorem witt_subspace_eq_lem_1608 : WittSubspaceNs700 := by
  intro h_le_hyp_14450 hSM h_le_hyp_6800 h_eq_hyp_4060 h_ne_zero_hyp_538 h_subset_hyp_140 hCA h_eq_hyp_2550 h_step_hyp_33864 h_step_hyp_11562 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli h_step_hyp_44144 hsym
  have h_mem_hyp_568 : IsMatrixPropPred12 d s e x₀ v x V := ⟨hd, hx0, hx1, hli, h_step_hyp_44144, hsym⟩
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have artin_galois_eq_lem_3870 : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := h_le_hyp_14450 F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := h_step_hyp_44144 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (matrixDef_532 x₀ (fun a => σ (A a)) v).det
  have prop_fld_1538 : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have h_det_eq_hyp_12 : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (matrixDef_532 x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [h_le_hyp_6800 F L d s x₀ (ψ g) C v]
    exact congrArg _ (det_eq_lem_22 x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have h_le_hyp_15442 : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 prop_fld_1538
  have h_step_hyp_612 : ∀ g, (matrixDef_532 x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (matrixDef_532 x₀ (ψ g) v).det = g M from det_eq_lem_22 x₀ (fun a => σ (A a)) v g]
    exact h_le_hyp_15442 g
  have h_step_hyp_6214 : ∀ q : Nat.Primes, ∃ w : WittSubspaceNs940.primeSpectrumDef_62 L, WittSubspaceNs940.LiesOver2 w q :=
      fun q => WittSubspaceNs360.ArtinGaloisNs540.prime_spectrum_ideal_prop_lem q.2
  choose w hw using h_step_hyp_6214
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h_exists_hyp_354 :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          WittSubspaceNs360.ArtinGaloisNs540.val_iff_lem_112 (ψ g a) (hw q)
  choose P hP using h_exists_hyp_354
  have h_le_hyp_11494 : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, WittSubspaceNs360.ArtinGaloisNs540.IsPrimeValAbsExistsPred2 (σ (A a) x₀) ∪
      WittSubspaceNs360.ArtinGaloisNs540.IsPrimeValAbsExistsPred2
          (1 - σ (A a) x₀)) ∪ WittSubspaceNs360.ArtinGaloisNs540.IsPrimeValAbsExistsPred2 M ∪
      {q : Nat.Primes | ∃ Q : WittSubspaceNs940.primeSpectrumDef_62 F, WittSubspaceNs940.LiesOver2 Q q ∧ WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (WittSubspaceNs360.ArtinGaloisNs540.prime_spectrum_prime_abs_mem_lem (h_le_hyp_11494 a)).union
            (WittSubspaceNs360.ArtinGaloisNs540.prime_spectrum_prime_abs_mem_lem (hσ1 a))).union
      (WittSubspaceNs360.ArtinGaloisNs540.prime_spectrum_prime_abs_mem_lem prop_fld_1538)).union (abs_le_of_fin_place_lem_2 F)
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ WittSubspaceNs360.ArtinGaloisNs540.IsPrimeValAbsExistsPred2 (σ (A a) x₀) ∧
      q ∉ WittSubspaceNs360.ArtinGaloisNs540.IsPrimeValAbsExistsPred2 (1 - σ (A a) x₀)) ∧ q ∉
          WittSubspaceNs360.ArtinGaloisNs540.IsPrimeValAbsExistsPred2 M ∧ ∀ Q : WittSubspaceNs940.primeSpectrumDef_62 F,
              WittSubspaceNs940.LiesOver2 Q q →
          WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (h_step_hyp_43226 ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (h_step_hyp_43226 ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have h_prime_eq_hyp_12 := fun q : Nat.Primes => PolynomialRingsNs1930.WittSubspaceNs1140.witt_subspace_lt_lem_166 L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨val_eq_of_prime_lem_18 (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact val_eq_of_prime_lem_18 (hw q) ((hoff q hq).2.1 a).2 g
  let matrix_linear_le_of_mvpoly_poly_lem_2 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 (w q) q) (g (σ (A a) x₀))
  let IsLogPrimeEqPred : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, valPrimeSpectrumDef_2 (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let mvpolyPolyDef_182 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => WittSubspaceNs940.wittSubspaceDef_478 (w q) q (g M)
  let IsWittSubspaceExistsPred284 : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let polynomial_rings_eq_lem : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, IsIdealNormIdealMatrixExistsPred q x ((C * V) a)) → matrix_linear_le_of_mvpoly_poly_lem_2 q g - IsLogPrimeEqPred q g - mvpolyPolyDef_182 q g ≤ padicValRat q C.det := by
    intro q g C hC h_step_hyp_7594
    have hb : matrix_linear_le_of_mvpoly_poly_lem_2 q g - IsLogPrimeEqPred q g ≤ WittSubspaceNs940.wittSubspaceDef_478 (w q) q (matrixDef_532 x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := h_eq_hyp_4060 F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C h_mem_hyp_568 (hw q) hq (hP q g)
            (h_step_hyp_612 g) hC h_step_hyp_7594
        simp only [IsLogPrimeEqPred, ite_eq_left hq, matrix_linear_le_of_mvpoly_poly_lem_2, ← Finset.sum_sub_distrib]
        exact this
      · have := h_ne_zero_hyp_538 F L ι d s e x₀ v x V (ψ g) (w q) q C h_mem_hyp_568 (hw q) (h_step_hyp_612 g) hC h_step_hyp_7594
        simp only [IsLogPrimeEqPred, ite_eq_right hq, matrix_linear_le_of_mvpoly_poly_lem_2]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [h_det_eq_hyp_12, (h_prime_eq_hyp_12 q).2.1 _ _ hC' (h_le_hyp_15442 g), (h_prime_eq_hyp_12 q).1 _ hC] at hb
    simp only [mvpolyPolyDef_182]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      IsWittSubspaceExistsPred284 g - K - polynomial_rings_eq_lem g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC polynomial_rings_eq_of_mvpoly_poly_lem_560
    have := h_subset_hyp_140 F L ι d s e x₀ v x V (ψ g) τ C h_mem_hyp_568 (h_step_hyp_612 g) hC polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (h_le_hyp_15442 g))
    rw [h_det_eq_hyp_12, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [IsWittSubspaceExistsPred284, polynomial_rings_eq_lem]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (matrix_linear_le_of_mvpoly_poly_lem_2 q g - IsLogPrimeEqPred q g - mvpolyPolyDef_182 q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (IsWittSubspaceExistsPred284 g - K - polynomial_rings_eq_lem g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q h_step_hyp_7594 => ?_, fun polynomial_rings_eq_of_mvpoly_poly_lem_560 => ?_⟩⟩
  rotate_left
  · by_cases h_mem_hyp_2486 : q ∈ S
    · simp only [o, ite_eq_left h_mem_hyp_2486]
      exact card_sum_le_lem_102 _ fun g => hloc q g C hC h_step_hyp_7594
    · simp only [o, ite_eq_right h_mem_hyp_2486]
      have h := hloc q 1 C hC h_step_hyp_7594
      obtain ⟨h_step_hyp_9328, -, hMq, h_sum_eq_zero_hyp⟩ := hoff q h_mem_hyp_2486
      have hc : matrix_linear_le_of_mvpoly_poly_lem_2 q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q h_mem_hyp_2486 1 a
        have h0 := ((h_prime_eq_hyp_12 q).2.2 _ ((map_ne_zero _).2 (h_le_hyp_11494 a))).2.1 hu.1
        have h1 := ((h_prime_eq_hyp_12 q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [WittSubspaceNs940.linearRecurrenceDef_36, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : IsLogPrimeEqPred q 1 = 0 := by
        simp only [IsLogPrimeEqPred, ite_eq_left h_step_hyp_9328]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have val_fld_1804 : WittSubspaceNs940.LiesOver2 (P q 1 a) q := ⟨q.2,
            (WittSubspaceNs360.ArtinGaloisNs540.ideal_val_iff_lem _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (WittSubspaceNs360.ArtinGaloisNs540.ideal_val_iff_lem _ q).2 (hw q).2))⟩
        have abs_sum_le_lem_246 : (P q 1 a).valuation F x₀ = 1 :=
            (WittSubspaceNs360.ArtinGaloisNs540.val_iff_lem_70 hPa hx0).2 (hunit q h_mem_hyp_2486 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (WittSubspaceNs360.ArtinGaloisNs540.val_iff_lem_70 hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q h_mem_hyp_2486 1 a).2
        rw [val_eq_lem_102, ite_eq_left ⟨abs_sum_le_lem_246, hv1⟩, h_sum_eq_zero_hyp _ val_fld_1804]
        simp
      have hm : mvpolyPolyDef_182 q 1 = 0 := by
        simp only [mvpolyPolyDef_182, AlgEquiv.one_apply]
        exact WittSubspaceNs360.ArtinGaloisNs540.artin_galois_eq_zero_of_prime_lem_6 (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact card_sum_le_lem_102 _ fun g => hinf g C hC polynomial_rings_eq_of_mvpoly_poly_lem_560
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S
            (fun q g => matrix_linear_le_of_mvpoly_poly_lem_2 q g - IsLogPrimeEqPred q g - mvpolyPolyDef_182 q g) (fun g => IsWittSubspaceExistsPred284 g - K - polynomial_rings_eq_lem g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S
        (fun q g => matrix_linear_le_of_mvpoly_poly_lem_2 q g - IsLogPrimeEqPred q g - mvpolyPolyDef_182 q g) (fun g => IsWittSubspaceExistsPred284 g - K - polynomial_rings_eq_lem g) =
        WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S matrix_linear_le_of_mvpoly_poly_lem_2 IsWittSubspaceExistsPred284 - ∑ q ∈ S, ∑ g, IsLogPrimeEqPred q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S mvpolyPolyDef_182 polynomial_rings_eq_lem := by
      simp only [WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S matrix_linear_le_of_mvpoly_poly_lem_2 IsWittSubspaceExistsPred284 := by
      have he : WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S matrix_linear_le_of_mvpoly_poly_lem_2 IsWittSubspaceExistsPred284 = ∑ a,
          WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S
              (fun q g => WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 (w q) q) (g (σ (A a) x₀)))
          (fun g => WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← WittSubspaceNs360.CombinatoricsGraphLocalNs.sum_mem_of_prime_lem_16 S Finset.univ
            (fun a q g => WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 (w q) q) (g (σ (A a) x₀)))
          (fun a g => WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [matrix_linear_le_of_mvpoly_poly_lem_2, Finset.sum_apply]
        · funext g
          simp [IsWittSubspaceExistsPred284, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S
              (fun q g => WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 (w q) q) (g (σ (A a) x₀)))
            (fun g => WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, IsLogPrimeEqPred q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            valPrimeSpectrumDef_2 (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := h_step_hyp_11562 h_step_hyp_33864 L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [val_eq_lem_102]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, IsLogPrimeEqPred q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                valPrimeSpectrumDef_2 (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [IsLogPrimeEqPred, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                valPrimeSpectrumDef_2 (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                valPrimeSpectrumDef_2 (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, IsLogPrimeEqPred q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have h_step_hyp_9328 := (Finset.mem_filter.1 hq).2
              simp only [IsLogPrimeEqPred, ite_eq_right h_step_hyp_9328, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (padic_val_log_le_of_prime_lem core_arithmetic_eq_lem_3242 artin_galois_eq_lem_3870 q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : WittSubspaceNs360.CombinatoricsGraphLocalNs.matrix_linear_eq_lem_60 S mvpolyPolyDef_182 polynomial_rings_eq_lem = 0 := by
      have := WittSubspaceNs360.CombinatoricsGraphLocalNs.log_card_eq_of_prime_lem w τ id M S fun q hq g => by
        rw [id, ← WittSubspaceNs360.ArtinGaloisNs540.artin_galois_eq_lem_8538]
        exact WittSubspaceNs360.ArtinGaloisNs540.artin_galois_eq_zero_of_prime_lem_6
            (WittSubspaceNs360.ArtinGaloisNs540.val_iff_lem_140 g (hw q)) (hoff q hq).2.2.1
      rw [h_eq_hyp_2550 L w τ M hw prop_fld_1538, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (abelian_heights_le_lem_6 core_arithmetic_eq_lem_3242 artin_galois_eq_lem_3870) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
