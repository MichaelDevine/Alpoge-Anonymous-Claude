import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq21
set_option autoImplicit false

open MvPolynomial NumberField aux_sym_4033

namespace aux_sym_7646
namespace IntermediateFieldNumberFieldNs12
open aux_sym_4033.aux_sym_5752 AuxNs3133

attribute [local irreducible] finsetSumDef_19 sumDef_192 aux_sym_6299

theorem aux_sym_90 (aux_sym_6682 : derivationMvpolyMatrixDef_5) (gg : algHomDef_56) {s N n d a b : ℕ} {K : Type} [Field K] [CharZero K]
    (x : finsetSumDef_19 s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (aux_sym_10535 : ¬ AuxNs2921 n d a b (sumDef_192 x)) :
    ∃ u : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : finsetSumDef_19 s N d → F),
      (∀ P : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ AuxNs2921 n d a b (sumDef_192 y) := by
  let f : MvPolynomial (finsetSumDef_19 s N d) ℚ →+* K := (aeval x : MvPolynomial (finsetSumDef_19 s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K (sumDef_192 fun α => Ideal.Quotient.mk _ (X α))
    ((aux_sym_6682 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ aux_sym_7755 y h ne p => aux_sym_10535 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (finsetSumDef_19 s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne (by
    rw [aux_sym_2417]
    exact (congrArg (fun t : finsetSumDef_19 s N d → F => AuxNs2921 n d a b (sumDef_192 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [aux_sym_2417] at r
  exact (congrArg (fun t : finsetSumDef_19 s N d → K => AuxNs2921 n d a b (sumDef_192 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem aux_sym_1126 {K ι : Type} [Field K] [CharZero K] {p : ℕ} {x : ι → K} (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (τ : Fin p → K) :
    ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ ∀ a, aeval x (w a) = aeval x u * τ a := by
  have h : ∀ a, ∃ P Q : MvPolynomial ι ℚ, aeval x Q ≠ 0 ∧ aeval x P = aeval x Q * τ a := fun a => by
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (τ a)).1 (top.ge trivial)
    by_cases z : aeval x Q = 0
    · exact ⟨0, 1, by simp, by rw [e, z, div_zero, mul_zero, map_zero]⟩
    · exact ⟨P, Q, z, by rw [e, mul_div_cancel₀ _ z]⟩
  choose P Q q0 e using h
  refine ⟨∏ a, Q a, fun a => P a * ∏ i ∈ Finset.univ.erase a, Q i, ?_, fun a => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => q0 a
  · rw [← Finset.mul_prod_erase _ Q (Finset.mem_univ a), map_mul, map_mul, e, mul_right_comm]

theorem aux_decl_381 (sh : numberFieldFinrankAlgHomDef_4) {F : Type} [Field F] [NumberField F] {S : ℝ} (S1 : 1 ≤ S) {y : F} (h : AuxNs32 S y) :
    Height.logHeight₁ y ≤ 3 * Module.finrank ℚ F * Real.log S := by
  obtain ⟨⟨b, aux_sym_3389, aux_sym_9270, i⟩, c⟩ := h
  have S0 : S ≠ 0 := (zero_lt_one.trans_le S1).ne'
  have n : ∀ ι : F →+* ℂ, ‖ι (b : F)‖ ≤ S := fun ι => by rwa [map_natCast, Complex.norm_natCast]
  have h1 := (sh F b).2.1 S S1 ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (b : ℤ)), n⟩
  have h2 := (sh F (b * y)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (n ι) (c ι) (norm_nonneg _) (zero_le_one.trans S1)⟩
  have h3 := Height.logHeight₁_mul_le (b : F)⁻¹ (b * y)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 aux_sym_3389.ne'), Height.logHeight₁_inv] at h3
  rw [Real.log_mul S0 S0] at h2
  linarith

theorem aux_sym_225 {T b : ℕ} {H : ℝ} (H1 : 1 ≤ H) : 1 ≤ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ∧ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ^ b ≤ H := by
  have l := Real.log_nonneg H1
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le H1), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

end IntermediateFieldNumberFieldNs12
open AuxNs3133 aux_sym_4033.aux_sym_5752

theorem aux_lem_30784 : AuxStruct3 → intermediateFieldAlgHomCoeffDef → numberFieldMvpolyFinrankDef_9 → numberFieldFinrankCoeffDef_3 := by
  intro o fb aux_sym_5344 s N n d a b r J a0 aux_sym_3389
  have aux_sym_6682 := o.aux_sym_6299
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, aux_sym_1573⟩ := elim aux_sym_6682 o.fld_1699 s N (N - (n + 1)) d
  obtain ⟨c, hc⟩ := o.aux_sym_2625 (finsetSumDef_19 s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → AuxNs2921 n d a b (sumDef_192 y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → AuxNs6688 (N - (n + 1)) d O (sumDef_192 y)) → ∃ c₀ ≤ c, ∀ H : ℝ, 1 ≤ H →
      (∀ α, AuxNs32 (H ^ J c₀) ((sumDef_192 y).coeff α)) → numberFieldFinrankAlgHomDef_6 c₀ (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c * H) (sumDef_192 y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨c₀, aux_sym_7933, h⟩ := h hr M M0 p go
      refine ⟨c₀, aux_sym_7933.trans le, fun H H1 sz => ?_⟩
      obtain ⟨L, _, _, _, γ, l, z⟩ := h H H1 sz
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l, fun α => aux_sym_1403 (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (zero_le_one.trans H1)) (z α)⟩) (by
    intro K _ _ x top
    by_cases aux_sym_3843 : AuxNs2921 n d a b (sumDef_192 x)
    swap
    · obtain ⟨u, u0, h⟩ := IntermediateFieldNumberFieldNs12.aux_sym_90 aux_sym_6682 o.fld_1633 x top aux_sym_3843
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, aux_sym_7407]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, aux_sym_208 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, π, g, ind, aux_sym_1305, al, fr⟩ := fb s N n d a b K (sumDef_192 x) _ a0 aux_sym_3389 aux_sym_3843 ((Set.toFinite _).image _) fun T u O o v => ⟨sumDef_192 x, 1,
      (aux_sym_1573 K O x).2 ((tt O o).1 ⟨T, u, v⟩), (aux_sym_6682 s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw⟩ := IntermediateFieldNumberFieldNs12.aux_sym_1126 top τ
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := o.aux_sym_9076 s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = Fintype.card (finsetSumDef_19 s N d) * (3 * r * J b') := ⟨_, rfl⟩
    obtain ⟨u', a', aux_sym_8753, h1⟩ := aux_sym_5344 K _ q p m x ψ τ π top ind aux_sym_1305 (fun O o => by simpa only [tt O o] using fr O o) u₀ w r (T * b') hw
    obtain ⟨c, h_step_42661, h3⟩ := aux_sym_373 a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 aux_sym_8753) u0, fun F _ _ y h ne hr M M0 _ go => ⟨b', h_step_42661, fun H H1 sz => ?_⟩⟩
    rw [map_mul, map_mul] at ne
    obtain ⟨H', H2, l1, aux_sym_1247⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨e1, e2⟩ := IntermediateFieldNumberFieldNs12.aux_sym_225 (T := T) (b := b') H1
    have aux_sym_10448 : ∑ i, Height.logHeight₁ (y i) ≤ T * Real.log H := by
      refine (Finset.sum_le_card_nsmul _ _ (3 * r * Real.log (H ^ J b')) fun i _ => ?_).trans (le_of_eq ?_)
      · have := IntermediateFieldNumberFieldNs12.aux_decl_381 o.fld_2969 (one_le_pow₀ H1) (sz i.1)
        rwa [((aux_sym_6682 s N F 0).2.2.2.2.1 d y).2 i, hr] at this
      · rw [hT, Real.log_pow, nsmul_eq_mul, Finset.card_univ]
        push_cast
        ring
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y _ hr (one_le_mul_of_one_le_of_one_le H2 e1) h
      (by rw [map_mul]; exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne)) fun j => aux_sym_1403 (by
        have k := (h1 F y M hr M0 h (by rw [map_mul]; exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne))
          (fun O v => (aux_sym_1573 F O y).1 (go O v)) j).trans (add_le_add le_rfl (div_le_div_of_nonneg_right aux_sym_10448 (by positivity)))
        have aux_sym_5555 := l1 _ (sub_le_iff_le_add.2 k)
        rwa [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at aux_sym_5555) (o.fld_2969 F _).1
    refine ⟨L, _, ‹_›, _, g', rk, fun α => aux_sym_1403 ?_ (z' α)⟩
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul aux_sym_1247 e2 (by positivity) (by positivity))
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : finsetSumDef_19 s N d → K, sumDef_192 y = F := ⟨_, ((aux_sym_6682 s N K F).2.2.2.1 d p.aux_sym_3079).2.2.2⟩
  exact hc K y hr M M0 p go
end aux_sym_7646
