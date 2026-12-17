import Proofs.Galois.GaloisNumberFieldMvpoly12
import Proofs.NumberField.NumberFieldValuationMatrix5
import Proofs.NumberField.NumberFieldValuationIdealEq7
import Proofs.Galois.GaloisNumberFieldIdealMem3
import Proofs.General.OptionSum

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open NumberField IsDedekindDomain aux_sym_9190.AuxNs4048
  aux_sym_9190.AuxNs2209

namespace AuxNs4108

open NumberFieldValuationNs

theorem aux_sym_5340 {F : Type} [Field F] [NumberField F] {P : aux_sym_8528.numberFieldDef_206 F} {q q' : ℕ} (h
    : aux_sym_8528.auxDef_100 P q)
    (h' : aux_sym_8528.auxDef_100 P q') :
    q = q' := by
  by_contra aux_sym_8036
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 aux_sym_8036)
  obtain ⟨u, u', h_step_22072⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← h_step_22072]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem aux_lem_20938 (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : aux_sym_8528.numberFieldDef_206 F, aux_sym_8528.auxDef_100 P q ∧ aux_sym_8528.aux_sym_5622 P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | aux_sym_8528.auxDef_100 P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (aux_sym_5340 hq hq')
  · rintro q ⟨P, hP, aux_sym_8036⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro h_step_51652
    apply aux_sym_8036
    rw [AuxNs2209.GaloisNumberFieldNs94.aux_eq_lem_7705 P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem eq_of_number_field_alg_hom_lem_5 {L : Type} [Field L] [NumberField L] {y : L} {w :
    aux_sym_8528.numberFieldDef_206 L}
    {q : Nat.Primes}
    (hw : aux_sym_8528.auxDef_100 w q) (hq : q ∉ AuxNs2209.AuxNs1358.auxDef_10676 y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← AuxNs2209.AuxNs1358.aux_lem_31913]
  by_contra h
  exact hq ⟨AuxNs2209.AuxNs1358.aux_sym_1199 g w, AuxNs2209.AuxNs1358.aux_lem_8768 g hw,
      h⟩

theorem det_alg_hom_eq_of_number_field_lem {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (numberFieldMatrixAlgHomDef_2 x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (numberFieldMatrixAlgHomDef_2 x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem eq_of_number_field_lem_10 {F : Type} [Field F] [NumberField F] (P : aux_sym_8528.numberFieldDef_206 F) (q : ℕ) (x₀ :
    F) :
    numberFieldDef_115 P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (aux_sym_8528.aux_sym_5622 P (q : F) : ℝ) else 1 := by
  unfold numberFieldDef_115
  split_ifs <;> rfl

theorem aux_le_lem_6359 {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem log_le_lem_364 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_step_6129 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem le_of_prime_lem {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem aux_le_lem_1742 {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (h_step_8192 : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_step_37051 : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have h_step_5936 : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast h_step_8192
    linarith
  have aux_sym_6589 : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast le_of_prime_lem hq d
  have hK := log_le_lem_364 hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← h_step_37051]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have aux_sym_10642 : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' h_step_5936 hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul aux_sym_6589 h_step_5936 hlq.le (by linarith)
  have aux_sym_9222 : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have aux_sym_8421 : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul aux_sym_9222 t2 (mul_nonneg aux_sym_10642 hlq.le) (by positivity)
  have aux_sym_9739 : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul aux_sym_9222 hK hK0 (by positivity)
  have h_step_12493 : (1 : ℝ) ≤ d * d := by nlinarith
  have aux_sym_5488 : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left h_step_12493 (by positivity)
      _ = d ^ 4 := by ring
  have h_step_56180 : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem aux_le_lem_15 {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (aux_sym_471 d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := log_le_lem_364 hd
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
  have h_step_38824 : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have aux_sym_838 : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have aux_sym_2364 : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have aux_sym_7858 : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine h_step_38824.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have h_step_27621 : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have aux_sym_1323 : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left h_step_27621 5
    have aux_sym_1492 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have aux_sym_4257 : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold aux_sym_471
  exact_mod_cast key

end AuxNs4108

open AuxNs4108 NumberFieldValuationNs in
theorem aux_lem_15100 : AuxNs4108 := by
  intro h_step_52251 hSM h_step_24407 h_step_22934 h_step_15425 h_step_26352 hCA h_step_14678 h_step_29835 h_step_10155 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli h_step_38998 hsym
  have h_step_6957 : numberFieldMvpolyMatrixDef_13 d s e x₀ v x V := ⟨hd, hx0, hx1, hli, h_step_38998, hsym⟩
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have aux_sym_4289 : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := h_step_52251 F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := h_step_38998 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (numberFieldMatrixAlgHomDef_2 x₀ (fun a => σ (A a)) v).det
  have aux_sym_7333 : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have h_step_33330 : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (numberFieldMatrixAlgHomDef_2 x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [h_step_24407 F L d s x₀ (ψ g) C v]
    exact congrArg _ (det_alg_hom_eq_of_number_field_lem x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have h_step_56129 : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 aux_sym_7333
  have h_step_490 : ∀ g, (numberFieldMatrixAlgHomDef_2 x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (numberFieldMatrixAlgHomDef_2 x₀ (ψ g) v).det = g M from det_alg_hom_eq_of_number_field_lem x₀ (fun a => σ (A a)) v g]
    exact h_step_56129 g
  have h_step_5418 : ∀ q : Nat.Primes, ∃ w : aux_sym_8528.numberFieldDef_206 L, aux_sym_8528.auxDef_100 w q :=
      fun q => AuxNs2209.AuxNs1358.aux_lem_5192 q.2
  choose w hw using h_step_5418
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h_step_44394 :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          AuxNs2209.AuxNs1358.aux_lem_6134 (ψ g a) (hw q)
  choose P hP using h_step_44394
  have h_step_41279 : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, AuxNs2209.AuxNs1358.auxDef_10676 (σ (A a) x₀) ∪
      AuxNs2209.AuxNs1358.auxDef_10676
          (1 - σ (A a) x₀)) ∪ AuxNs2209.AuxNs1358.auxDef_10676 M ∪
      {q : Nat.Primes | ∃ Q : aux_sym_8528.numberFieldDef_206 F, aux_sym_8528.auxDef_100 Q q ∧ aux_sym_8528.aux_sym_5622
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (AuxNs2209.AuxNs1358.aux_lem_13993 (h_step_41279 a)).union
            (AuxNs2209.AuxNs1358.aux_lem_13993 (hσ1 a))).union
      (AuxNs2209.AuxNs1358.aux_lem_13993 aux_sym_7333)).union (aux_lem_20938 F)
  obtain ⟨S, h_step_38171⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ AuxNs2209.AuxNs1358.auxDef_10676 (σ (A a) x₀) ∧
      q ∉ AuxNs2209.AuxNs1358.auxDef_10676 (1 - σ (A a) x₀)) ∧ q ∉
          AuxNs2209.AuxNs1358.auxDef_10676 M ∧ ∀ Q : aux_sym_8528.numberFieldDef_206 F,
              aux_sym_8528.auxDef_100 Q q →
          aux_sym_8528.aux_sym_5622 Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (h_step_38171 ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (h_step_38171 ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have h_step_39403 := fun q : Nat.Primes => aux_sym_9190.AuxNs6470.aux_lem_28689 L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨eq_of_number_field_alg_hom_lem_5 (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact eq_of_number_field_alg_hom_lem_5 (hw q) ((hoff q hq).2.1 a).2 g
  let aux_sym_554 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 (w q) q) (g (σ (A a) x₀))
  let aux_sym_7170 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, numberFieldDef_115 (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let aux_sym_1403 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => aux_sym_8528.aux_sym_4704 (w q) q (g M)
  let aux_sym_9910 : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let aux_sym_3 : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, auxDef_12480 q x ((C * V) a)) → aux_sym_554 q g - aux_sym_7170 q g - aux_sym_1403 q g ≤ padicValRat q C.det := by
    intro q g C hC h_step_6662
    have hb : aux_sym_554 q g - aux_sym_7170 q g ≤ aux_sym_8528.aux_sym_4704 (w q) q (numberFieldMatrixAlgHomDef_2 x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := h_step_22934 F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C h_step_6957 (hw q) hq (hP q g)
            (h_step_490 g) hC h_step_6662
        simp only [aux_sym_7170, ite_eq_left hq, aux_sym_554, ← Finset.sum_sub_distrib]
        exact this
      · have := h_step_15425 F L ι d s e x₀ v x V (ψ g) (w q) q C h_step_6957 (hw q) (h_step_490 g) hC h_step_6662
        simp only [aux_sym_7170, ite_eq_right hq, aux_sym_554]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [h_step_33330, (h_step_39403 q).2.1 _ _ hC' (h_step_56129 g), (h_step_39403 q).1 _ hC] at hb
    simp only [aux_sym_1403]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      aux_sym_9910 g - K - aux_sym_3 g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC aux_sym_4595
    have := h_step_26352 F L ι d s e x₀ v x V (ψ g) τ C h_step_6957 (h_step_490 g) hC aux_sym_4595
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (h_step_56129 g))
    rw [h_step_33330, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [aux_sym_9910, aux_sym_3]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (aux_sym_554 q g - aux_sym_7170 q g - aux_sym_1403 q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (aux_sym_9910 g - K - aux_sym_3 g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q h_step_6662 => ?_, fun aux_sym_4595 => ?_⟩⟩
  rotate_left
  · by_cases h_step_32101 : q ∈ S
    · simp only [o, ite_eq_left h_step_32101]
      exact aux_le_lem_6359 _ fun g => hloc q g C hC h_step_6662
    · simp only [o, ite_eq_right h_step_32101]
      have h := hloc q 1 C hC h_step_6662
      obtain ⟨h_step_8192, -, hMq, h_step_5122⟩ := hoff q h_step_32101
      have hc : aux_sym_554 q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q h_step_32101 1 a
        have h0 := ((h_step_39403 q).2.2 _ ((map_ne_zero _).2 (h_step_41279 a))).2.1 hu.1
        have h1 := ((h_step_39403 q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [aux_sym_8528.auxDef_2750, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : aux_sym_7170 q 1 = 0 := by
        simp only [aux_sym_7170, ite_eq_left h_step_8192]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have aux_sym_3171 : aux_sym_8528.auxDef_100 (P q 1 a) q := ⟨q.2,
            (AuxNs2209.AuxNs1358.aux_iff_lem_177 _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (AuxNs2209.AuxNs1358.aux_iff_lem_177 _ q).2 (hw q).2))⟩
        have aux_sym_10642 : (P q 1 a).valuation F x₀ = 1 :=
            (AuxNs2209.AuxNs1358.iff_of_alg_hom_lem_4 hPa hx0).2 (hunit q h_step_32101 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (AuxNs2209.AuxNs1358.iff_of_alg_hom_lem_4 hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q h_step_32101 1 a).2
        rw [eq_of_number_field_lem_10, ite_eq_left ⟨aux_sym_10642, hv1⟩, h_step_5122 _ aux_sym_3171]
        simp
      have hm : aux_sym_1403 q 1 = 0 := by
        simp only [aux_sym_1403, AlgEquiv.one_apply]
        exact AuxNs2209.AuxNs1358.aux_eq_zero_lem_771 (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact aux_le_lem_6359 _ fun g => hinf g C hC aux_sym_4595
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        AuxNs2209.NumberFieldValuationNs.aux_sym_134 S
            (fun q g => aux_sym_554 q g - aux_sym_7170 q g - aux_sym_1403 q g) (fun g => aux_sym_9910 g - K - aux_sym_3 g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [AuxNs2209.NumberFieldValuationNs.aux_sym_134, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : AuxNs2209.NumberFieldValuationNs.aux_sym_134 S
        (fun q g => aux_sym_554 q g - aux_sym_7170 q g - aux_sym_1403 q g) (fun g => aux_sym_9910 g - K - aux_sym_3 g) =
        AuxNs2209.NumberFieldValuationNs.aux_sym_134 S aux_sym_554 aux_sym_9910 - ∑ q ∈ S, ∑ g, aux_sym_7170 q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          AuxNs2209.NumberFieldValuationNs.aux_sym_134 S aux_sym_1403 aux_sym_3 := by
      simp only [AuxNs2209.NumberFieldValuationNs.aux_sym_134, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((aux_sym_4157.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        AuxNs2209.NumberFieldValuationNs.aux_sym_134 S aux_sym_554 aux_sym_9910 := by
      have he : AuxNs2209.NumberFieldValuationNs.aux_sym_134 S aux_sym_554 aux_sym_9910 = ∑ a,
          AuxNs2209.NumberFieldValuationNs.aux_sym_134 S
              (fun q g => aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 (w q) q) (g (σ (A a) x₀)))
          (fun g => aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← AuxNs2209.NumberFieldValuationNs.sum_eq_of_alg_hom_finset_lem_2 S Finset.univ
            (fun a q g => aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 (w q) q) (g (σ (A a) x₀)))
          (fun a g => aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [aux_sym_554, Finset.sum_apply]
        · funext g
          simp [aux_sym_9910, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (aux_sym_4157.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          AuxNs2209.NumberFieldValuationNs.aux_sym_134 S
              (fun q g => aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 (w q) q) (g (σ (A a) x₀)))
            (fun g => aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((aux_sym_4157.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (aux_sym_4157.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, aux_sym_7170 q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            numberFieldDef_115 (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := h_step_10155 h_step_29835 L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [eq_of_number_field_lem_10]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, aux_sym_7170 q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                numberFieldDef_115 (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [aux_sym_7170, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                numberFieldDef_115 (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                numberFieldDef_115 (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d) :=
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
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, aux_sym_7170 q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have h_step_8192 := (Finset.mem_filter.1 hq).2
              simp only [aux_sym_7170, ite_eq_right h_step_8192, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (aux_le_lem_1742 aux_sym_1538 aux_sym_4289 q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : AuxNs2209.NumberFieldValuationNs.aux_sym_134 S aux_sym_1403 aux_sym_3 = 0 := by
      have := AuxNs2209.NumberFieldValuationNs.alg_hom_norm_of_ring_hom_lem w τ id M S fun q hq g => by
        rw [id, ← AuxNs2209.AuxNs1358.aux_eq_lem_13412]
        exact AuxNs2209.AuxNs1358.aux_eq_zero_lem_771
            (AuxNs2209.AuxNs1358.aux_lem_8768 g (hw q)) (hoff q hq).2.2.1
      rw [h_step_14678 L w τ M hw aux_sym_7333, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (aux_le_lem_15 aux_sym_1538 aux_sym_4289) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end aux_sym_4781.aux_sym_9190.AuxNs276
