import Proofs.WittVector.WittMatrixPrimeIff2
import Proofs.Prime.PrimeLogFinsupp
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)

namespace AuxNs5797
theorem aux_lem_6 {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem of_number_field_norm_lem {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem aux_eq_lem_6018 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    auxDef_2502 (fun α => if ∃ β, bot β = α then t else 1) (auxDef_653 top bot (fun _ => t * N) w) =
      auxDef_653 top bot (fun _ => N) (auxDef_2502 (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [auxDef_2502, auxDef_653, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}
theorem aux_sym_9480 (h : L.AuxNs220) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + aux_sym_10964 L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ aux_sym_10964 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := AuxNs4601.aux_sym_9480 h
  obtain ⟨aux_sym_5923, -, h_step_50741, -⟩ := AuxNs3618.aux_sym_9480 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, h_step_53784⟩ := un.range
  have h_step_34740 := un.aux_sym_5341.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, aux_sym_9945, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, aux_sym_9049, h_step_17050⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have aux_sym_4540 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ aux_sym_4540 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ aux_sym_4540
  have aux_sym_5328 : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have aux_sym_7269 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) aux_sym_5328
  have h_step_16186 : (1 : ℝ) ≤ L.ρ := aux_sym_7269.trans (Nat.le_ceil _)
  have aux_sym_5470 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.aux_sym_8186.nonneg
  have aux_sym_8380 := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [aux_sym_1884.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans aux_sym_5328) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans aux_sym_5328)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) aux_sym_5328, one 3]
  · have h_step_17225 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.aux_sym_4644 := by exact_mod_cast aux_sym_5923
    have h_step_14877 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.aux_sym_4644 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         aux_sym_4540 (by norm_num)) (by positivity)).trans h_step_17225
    have aux_sym_6736 : (1 : ℝ) ≤ L.S.aux_sym_4644 := by exact_mod_cast L.S.one_le
    have aux_sym_2679 : 0 ≤ L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3 := by positivity
    have aux_sym_8091 : L.J ≤ L.top := by
      rw [aux_sym_1884.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le aux_sym_4540 (one_le_pow₀ aux_sym_5328))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.aux_sym_4644 : ℝ) ^ 2 by
        linarith [le_self_pow₀ aux_sym_6736 two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_step_14877 c0) (by positivity))).trans_eq (by ring)
    have t₂ : aux_sym_10964 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ)    ^ 3)) := by
      rw [aux_sym_10964]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left h_step_17225
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_step_17225 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have aux_sym_5341 : 12 * L.S.aux_sym_9049 ≤ L.S.aux_sym_5341 := by
      have aux_sym_1531 : 0 ≤ L.S.aux_sym_9049 := le_trans (by positivity) aux_sym_9049
      rw [AuxNs218.aux_sym_5341, le_div_iff₀ L.S.fld_2681, AuxNs218.aux_sym_9945]
      linarith [mul_le_of_le_one_right aux_sym_1531 h_step_17050, show 0 ≤ L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w aux_sym_2679 (show 0 < 60 by norm_num), w aux_sym_2679 (show 26 < 60 by norm_num),
        w aux_sym_8380 (show 0 < 50 by norm_num),
      w aux_sym_8380 (show 6 < 50 by norm_num), w aux_sym_8380 (show 26 < 50 by norm_num),
          w aux_sym_8380 (show 32 < 50 by norm_num)]
  · rw [aux_sym_10964]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) h_step_16186)))
end AuxNs5797
open AuxNs5797

theorem aux_lem_13356 : auxDef_13866 := by
  intro aux_sym_1167 house move aux_sym_1260 metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c aux_sym_662 aux_sym_7415 h_step_24890
    aux_sym_6569 obj rep aux_sym_7052 hY h_step_20171 ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, AuxNs4601.AuxNs4519 L K k := ⟨_, _, AuxNs4601.aux_sym_9480 hN⟩
  obtain ⟨aux_sym_5923, aux_sym_9049, h_step_50741, -⟩ := AuxNs3618.aux_sym_9480 hN
  obtain ⟨space, root, one, total, aux_sym_2476⟩ := aux_sym_9480 hN
  obtain ⟨𝒬, aux_sym_4563, many⟩ := hN.aux
  have M := aux_sym_1167 L.S
  obtain ⟨h0, -, hT, -, -, -, -, aux_sym_3388⟩ := un.height
  obtain ⟨-, -, -, x1, h_step_53784⟩ := un.range
  have h_step_34740 := un.aux_sym_5341.2.2.1
  have h_step_47251 := hN.aux_sym_10912.1
  have h_step_49238 := un.aux_sym_3494.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.aux_sym_9825.1
  have h_step_53079 : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_24890) (by linarith)
  have aux_sym_1713 : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_24890) (by linarith)
  have aux_sym_425 : L.S.AuxStruct302 Z (95 * L.π) := fun P hP =>
      ((aux_sym_1260 Z _ L.x aux_sym_662).1 L.S aux_sym_7415.aux_sym_7269 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left aux_sym_7415.card))
      zero_le_two) (Real.exp_pos _).le).trans un.aux_sym_10912).trans (by linarith))⟩
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.aux_eq_lem_9841 _ 0, A.aux_sym_2338, NNReal.coe_natCast]
  have aux_sym_864 : ∀ a : aux_sym_4202, A.D (a • y) = A.D y := fun a => A.aux_eq_lem_5493 a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      aux_sym_2669 f ((L.U : ℝ) ^ 13 * L.top + aux_sym_10964 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.AuxStruct4, u = fun α => if ∃ β, bot β = α then (t i : A.AuxStruct4) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.AuxStruct4) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.AuxNs4076 P Z (auxDef_2502 u w) (aux_sym_3699 o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.AuxNs4076 P Z (auxDef_653 top bot (fun _ => N) (auxDef_2502 u w)) (aux_sym_3699 o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP aux_sym_7415.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := aux_sym_7052 (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ aux_sym_662.1 o₁ o₂
      rw [hu, ← aux_eq_lem_6018 aux_sym_6569.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP aux_sym_7415.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (auxDef_2502 u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ aux_sym_7415.order
      (le_of_add_le_left aux_sym_7415.sum) aux_sym_6569 obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : aux_sym_4202), (N : ℝ) ≤ Real.exp Y →
        L.S.AuxNs5071 Z (auxDef_653 top bot (fun _ => (N : A.AuxStruct4)) (auxDef_2502 u w))
        (aux_sym_3699 o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.aux_sym_347 N))
            ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨h_step_53153, h_step_3035⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have aux_sym_6434 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ aux_sym_425
        ⟨h_step_53153.1, h_step_53153.2.1.mono aux_sym_5923, h_step_53153.2.2.trans aux_sym_9049⟩
        ⟨(obj.1.aux_sym_192 a).smul _, ((AuxNs2793.aux_lem_1490 obj.2.1 a).smul _).mono aux_sym_5923, by
          rw [scale, aux_sym_864]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans aux_sym_9049⟩ h_step_3035
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at aux_sym_6434
      refine ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ _).1.trans ((aux_sym_6440.dist_le_lem_184 hm _ _).trans ?_)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← aux_sym_10020.dist_eq_of_nnreal_lem, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine aux_sym_6434.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.aux_sym_8186.aux_sym_5632.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small aux_sym_1480 => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => aux_sym_864 _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show auxDef_653 top bot (fun _ => ((0 : ℕ) : A.AuxStruct4)) (auxDef_2502 u w) =
            auxDef_2502 u w by
          funext α l; simp [auxDef_653]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans aux_sym_1480)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.AuxStruct4)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f aux_sym_10018 aux_sym_3679 using steps
  have aux_sym_4637 : 0 < L.U ^ 6 := pow_pos (by have := hN.aux_sym_9825.1; omega) 6
  have h_step_53722 := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.aux_sym_8186.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos aux_sym_4637 (by have := un.weight.2.2.2; omega)) h_step_53722 obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ aux_sym_4637))).1
  have d1 := A.aux_sym_10455
  obtain ⟨q, hq, small⟩ := aux_lem_6 (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.aux_sym_139 q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (aux_sym_10018 i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have aux_sym_8380 := h0.trans hT
        linarith [A.aux_sym_3481 (h_step_53722.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast h_step_20171)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + aux_sym_10964 L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (log_lem (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left h_step_50741 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (aux_sym_10018 i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (aux_sym_4563 q hq).1, (aux_sym_4563 q hq).2, of_number_field_norm_lem sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    aux_sym_3679 i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (aux_sym_10018 i).1 q)
                                (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.aux_sym_68 q).b ((m : ℝ≥0) • y') ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) - aux_sym_6129 ((m : ℝ≥0) • y).aux_sym_2728
      ((m : ℝ≥0) • y').aux_sym_2728 ≤ _ :=
    L.S.aux_sym_8186.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 aux_sym_4637
  rw [← aux_sym_6440.aux_eq_lem_6083 ((m : ℝ≥0) • y'), (A.aux_sym_68 q).aux_sym_1544, aux_sym_6440.aux_eq_lem_6083, aux_sym_6440.eq_of_nnreal_lem_268,
      aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_3973, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : aux_sym_2804 y'.aux_sym_2728 ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (aux_sym_6881 _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs3586

theorem dist_nnreal_le_lem_20 {A : AuxStruct6} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • x)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ _).1.trans ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.aux_sym_68 q).aux_sym_1852 x y) (Nat.cast_nonneg m)

theorem dist_nnreal_eq_lem_5 {A : AuxStruct6} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_nnreal_le_lem_15 {A : AuxStruct6} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_nnreal_eq_lem_5 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul aux_sym_6640 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem aux_lem_13978 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.aux_sym_5656 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.aux_le_lem_971 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.aux_sym_5339.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.aux_le_lem_971 45)) hK.aux_sym_5339.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have aux_sym_10106 := hK.aux_sym_5339.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end AuxNs3586

open AuxNs3586 in
theorem aux_lem_9498 : auxDef_12264 := by
  intro aux_sym_4862 aux_sym_8249 aux_sym_9045 aux_sym_9893 aux_sym_7655 aux_sym_4745 aux_sym_2161 A n K hK σ _ _ _ Z z α γ a y hc
    h_step_37400 hcard aux_sym_8036 h_step_45076 aux_sym_3898 h_step_10209 hrp aux_sym_5033
  have hM := aux_sym_4862 K.S
  have aux_sym_10077 := (aux_sym_9893 K).1 σ
  have aux_sym_903 := (aux_sym_7655 K hK).2 Z z hc hcard
  have hL := aux_sym_9045 K hK Z (K.aux_sym_6674 σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_step_36173, -, -⟩ := aux_sym_8249 (F := A.F) 0 0
  have aux_sym_6640 : 1 ≤ K.k := le_trans (hK.aux_le_lem_971 122) hK.nodes.1
  have aux_sym_969 : 2 ≤ K.k := by
    have := hK.aux_le_lem_7539 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_step_53081 : (0 : ℝ) < K.k := by exact_mod_cast aux_sym_6640
  have he1 : 1 ≤ K.aux_sym_5656 60 := hK.aux_le_lem_8983 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.aux_sym_10912.1.le (hK.aux_le_lem_73 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.aux_le_lem_7539 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have aux_sym_10797 : K.S.AuxStruct302 Z ((10 : ℕ) * K.π) := aux_sym_903.1 h_step_37400 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_step_24864 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_step_45128 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_step_41110 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_step_21714 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.aux_sym_10236) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.aux_sym_10236 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_step_41110 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.aux_sym_10236) ≤ Real.exp K.aux_sym_10236 * Real.exp (z γ + K.aux_sym_10236) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.aux_sym_10236) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 aux_sym_3898
  choose g hg using fun v => aux_sym_903.2.1 α γ (N v) aux_sym_8036 (h_step_21714 v)
  obtain ⟨C, h_step_4946, h_step_23817⟩ := aux_sym_2161 K hK Z (K.aux_sym_6674 σ) (K.aux_sym_6674 σ) α γ a y N g
    (fun v => aux_sym_805 (auxDef_2226 α γ (N v))) hloc aux_sym_8036 aux_sym_5033 h_step_45128 h_step_41110 h_step_10209 hrp aux_sym_10077.frame
    fun v => ⟨le_trans (hg v) hπ, aux_sym_10077.add α γ (N v) aux_sym_8036 h_step_45076⟩
  obtain ⟨G, h_step_26399, h_step_39015⟩ := K.S.aux_sym_8186.aux_sym_5632.step C aux_sym_969 h_step_24864
  rw [h_step_4946] at h_step_26399
  have h_step_8417 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.aux_sym_5339.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.aux_le_lem_971 45)) hK.aux_sym_5339.1)
    exact_mod_cast this
  have h_step_49640 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_step_50292 := hM.of_prime h_step_26399 h_step_49640
  have hX :
      2 * (K.k * A.D y + aux_sym_10964 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_step_19176 := hK.aux_lt_lem_780
    have h1 : K.k * A.D y + aux_sym_10964 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left h_step_10209.2.2 h_step_53081.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_step_34656 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_step_41701 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.aux_le_lem_2126 (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.aux_sym_5341.2.2
      have hη := hK.aux_le_lem_2487
      have hμ := hK.aux_le_lem_9047
      have h_step_42903 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_step_41701
      nlinarith [mul_le_mul_of_nonneg_right h_step_34656 h_step_19176.le]
    rw [div_le_iff₀ h_step_49640, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_step_12079 : (1 : ℝ) ≤ K.k := by exact_mod_cast aux_sym_6640
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.aux_le_lem_9047 h_step_12079
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_step_50292 hX fun P _ hP m hm h_step_24254 => ?_
  have aux_sym_1386 : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have aux_sym_5417 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg aux_sym_1386.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_step_24655 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.aux_sym_10236) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := aux_sym_903.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) aux_sym_8036 h_step_24655
  refine ⟨g', hg', ?_⟩
  have hy : K.aux_sym_8586 Z (K.aux_sym_6674 σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.aux_sym_5656 60) 100 1 :=
    hL.aux_sym_5339 a y (K.aux_sym_5656 60) 100 h_step_10209 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.AuxStruct4) ≠ (N v : A.AuxStruct4) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [h_step_24864 v]
  have h_step_2540 : aux_sym_2211 (0 : A.AuxStruct4) ≤ 3 * K.J := by
    have := h_step_36173 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.aux_lt_lem_956]
  have h0 := h_step_23817 0 h_step_2540 (by simpa using hsN 0 le_rfl)
  have h_step_31340 :
      auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.AuxStruct4)) (K.aux_sym_6674 σ) = K.aux_sym_6674 σ := by
    funext β l
    simp [auxDef_653]
  rw [h_step_31340] at h0
  have d0 := aux_sym_4745 K hK Z _ _ _ _ _ _ _ 100 99 1 2 aux_sym_10797 hy h0 (by norm_num) (by norm_num) hcc
  have aux_sym_2105 : dist y ((K.k : ℝ≥0)⁻¹ • C.aux_sym_347 0) ≤ 4 * K.aux_sym_5656 60 := by
    refine dist_nnreal_le_lem_15 aux_sym_6640 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_step_19705 : aux_sym_2211 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.AuxStruct4) ≤ 3 * K.J := by
    have := h_step_36173 _ _ aux_sym_5417 hu.le
    linarith [hK.aux_lt_lem_956]
  have hU := h_step_23817 _ h_step_19705 (hsN _ (by positivity))
  have hgy := hL.carry Z (aux_sym_805 (auxDef_2226 α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (aux_sym_10077.add α γ _ aux_sym_8036 h_step_45076) hy
  have d1 := aux_sym_4745 K hK Z _ _ _ _ _ _ _ 99 99 1 2 aux_sym_10797 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toAuxStruct53.eq_of_nnreal_lem_290 g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.aux_sym_347 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.AuxStruct4)) ≤ 4 * K.aux_sym_5656 60 := by
    refine dist_nnreal_le_lem_15 aux_sym_6640 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_step_13830 : g' • (A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • y) = (A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.aux_eq_lem_8588 P.1 g' ((m : ℝ≥0) • y) 0 AuxNs423.o).1]
    exact congrArg _ (A.toAuxStruct53.eq_of_nnreal_lem_290 g' _ y)
  have aux_sym_5024 := (h_step_39015 P.1 m).trans (aux_lem_13978 hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.AuxStruct4) = ((P.1 : ℕ) : A.AuxStruct4) ^ m := by push_cast; rfl
  have e1 := (dist_nnreal_le_lem_20 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have aux_sym_7858 := (dist_nnreal_le_lem_20 P.1 m y _).trans (mul_le_mul_of_nonneg_left aux_sym_2105 (Nat.cast_nonneg m))
  rw [dist_comm] at aux_sym_7858 aux_sym_5024
  rw [hcast] at e1
  have h_step_34948 := mul_le_mul_of_nonneg_left (hK.aux_le_lem_760 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_step_2717 : 0 ≤ (m : ℝ) * K.aux_sym_5656 60 := mul_nonneg (Nat.cast_nonneg m) (hK.aux_lt_lem_457 60).le
  rw [h_step_13830]
  calc _ ≤ _ := dist_triangle4 _
        ((A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.aux_sym_347 (((P.1 : ℕ) : A.AuxStruct4) ^ m)))
        ((A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.aux_sym_347 0)) _
    _ ≤ m * (4 * K.aux_sym_5656 60) + m * K.aux_sym_5656 60 + m * (4 * K.aux_sym_5656 60) := add_le_add (add_le_add e1 aux_sym_5024) aux_sym_7858
    _ ≤ m * K.aux_sym_5656 59 := by linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
