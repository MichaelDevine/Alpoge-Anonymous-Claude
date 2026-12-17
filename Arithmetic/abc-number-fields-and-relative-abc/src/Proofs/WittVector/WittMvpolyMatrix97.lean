import Proofs.WittVector.WittMvpolySubmodule119
import Proofs.WittVector.WittMvpolyRingHom47

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs4758

abbrev aux_sym_1010 (r m : ℕ) (y : AuxNs4792 r) : aux_sym_384 (auxDef_994 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_of_prime_lem_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r) :
    auxDef_8307 p K r m y = X (aux_sym_1010 r m y) ^ p ^ m := by
  simp [auxDef_8307, aux_sym_2528, aux_sym_3790, auxDef_994, aux_sym_1010]

theorem finsupp_eq_of_prime_lem_7 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r)
    (N : ℕ) :
    auxDef_8307 p K r m y ^ N = monomial (Finsupp.single (aux_sym_1010 r m y) (p ^ m * N)) 1 := by
  rw [eq_of_prime_lem_25, ← pow_mul, X_pow_eq_monomial]

theorem finsupp_eq_lem_4 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : AuxNs4792 r) (N : ℕ)
    (ω : AuxNs4792 r → ℝ) :
    aux_sym_377 p ω (Finsupp.single (aux_sym_1010 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  simp only [aux_sym_3308, auxDef_994]
  push_cast
  field_simp
  ring

end AuxNs4758

open AuxNs4758 in
theorem aux_lem_16363 : AuxNs4758 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [submoduleDef_45, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (aux_sym_1010 r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, finsupp_eq_of_prime_lem_7, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have aux_sym_8921 : aux_sym_377 p ω (Finsupp.single (aux_sym_1010 r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [aux_lem_25787, finsupp_eq_lem_4] at aux_sym_8921
  show aux_sym_377 p ω a ≤ γ - N * ω y
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477.aux_sym_9507 (aux_decl_96)

namespace AuxNs4567

theorem witt_ring_hom_of_mvpoly_lem_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) f) =
      (eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (AuxStruct4 K (auxDef_994 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (AuxStruct4 K (auxDef_994 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (aux_sym_2528 p (auxDef_994 r m) K).toRingHom.comp (map (aux_decl_96 p K m)) =
      (iterateFrobenius (AuxStruct4 K (auxDef_994 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [aux_decl_96, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [aux_sym_2528, iterateFrobenius_def, WittVector.constantCoeff_apply, auxDef_994]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem finsupp_eq_lem_4 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : aux_sym_384 (fun _ : ι => m + 1))
    (aux_sym_6589 : v.1.2 = 0) : aux_sym_377 p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, nsmul_eq_mul, Nat.cast_pow, aux_sym_6589, zero_add]
  field_simp
  ring

end AuxNs4567

open AuxNs4567 in
theorem aux_lem_3763 : AuxNs4567 := by
  intro p _ K _ _ r m k ρ j hk
  let v : aux_sym_384 (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : AuxStruct4 K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have aux_sym_8921 := finsupp_eq_lem_4 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (aux_iff_lem_1923 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact aux_sym_8921.ge
  · refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [aux_sym_8921]
    exact_mod_cast hk
  · rw [witt_ring_hom_of_mvpoly_lem_3]
    simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleIInfDef auxDef_10147 auxDef_7454 auxDef_11499 auxDef_2895 auxDef_79 aux_decl_644 auxDef_12073 auxDef_4798
  wittSubmoduleComapDef mvpolySumDef)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs3318 AuxNs4905 AuxNs2962 aux_sym_8158 auxDef_2477 primeSumDef_3 aux_decl_96)

namespace AuxNs1224
open AuxNs5319

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem aux_eq_lem_14175 (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_377 p 1 a = (Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, aux_sym_8158, aux_sym_3308, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [auxDef_2553]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem aux_ne_zero_lem_600 {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀) :
    P ∈ submoduleDef_45 p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ submoduleDef_45 p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have aux_sym_8921 : ∀ a ∈ P.support, aux_sym_377 p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [aux_eq_lem_14175, hP (mem_support_iff.1 ha)]
  refine ⟨aux_sym_6919.2 fun a ha => (aux_sym_8921 a ha).le, fun D aux_sym_8036 hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => aux_sym_8036 (support_eq_empty.1 h)
  have h := aux_sym_6919.1 hD a ha
  rw [aux_sym_8921 a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem aux_mem_lem_1052 (ω : AuxNs4792 r → ℝ) (y : AuxNs4792 r) :
    auxDef_8307 p K r m y ∈ submoduleDef_45 p (auxDef_994 r m) K ω (ω y) := by
  have h := AuxNs4758.finsupp_eq_of_prime_lem_7 p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), AuxNs4758.finsupp_eq_lem_4]
  simp

theorem aeval_mem_of_mvpoly_lem_55 {q : ℕ} {τ : AuxNs4792 r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) ∈
      submoduleDef_45 p (auxDef_994 r m) K τ (n * auxDef_3049 q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_1052 τ AuxNs4792.aux_sym_1845) (d 0))
    (aux_mem_lem_1507 (aux_mem_lem_1052 τ AuxNs4792.aux_decl_84) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [aux_le_lem_6325 (q := q) (τ := τ), aux_le_lem_7881 (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem mem_of_submodule_lem_123 {I : Submodule K (AuxStruct4 K (auxDef_994 r m))} {a b : ℝ} {x H : AuxStruct4 K (auxDef_994 r m)}
    (hx : x ∈ I * submoduleDef_45 p (auxDef_994 r m) K 1 a) (hH : H ∈ submoduleDef_45 p (auxDef_994 r m) K 1 b) :
    H * x ∈ I * submoduleDef_45 p (auxDef_994 r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact aux_sym_3570 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section AuxNs4519

theorem aux_le_lem_9021 {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * auxDef_12073 s l m ≤ auxDef_10147 q s l m := by
  unfold auxDef_12073 auxDef_79 auxDef_10147 auxDef_2895 auxDef_11499
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * aux_sym_4230 m * (l + s))) = q * (m + 1) * aux_sym_4230 m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * aux_sym_4230 m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (aux_sym_4230 m * (l - (2 * s + 1))) := by ring

theorem aux_le_lem_3362 {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (auxDef_7454 r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold auxDef_7454 aux_sym_4230
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem aux_le_lem_632 {q r : ℕ} (hq : 1 ≤ q) : auxDef_3049 q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold auxDef_3049
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem aux_le_lem_3690 {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (auxDef_12073 s l m + auxDef_10147 q s l m) ≤ auxDef_2477 q r s l m κ := by
  unfold auxDef_2477
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold aux_decl_644
  have hle : auxDef_12073 s l m + auxDef_10147 q s l m ≤
      auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (auxDef_12073 s l m + auxDef_10147 q s l m) * 16
      = q * (48 * (r + 1)) * (auxDef_12073 s l m + auxDef_10147 q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ
        (1 + 1)) := by
      ring

end AuxNs4519

section finrankEventuallyLogDef

theorem aux_le_lem_8173 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r 1 + m * (((q : ℝ) - 1) * auxDef_3049 q r 1) +
        (m + 1) * q) *
          (auxDef_79 s l m : ℝ) +
        ((auxDef_10147 q s l m - (q - 1) * auxDef_12073 s l m : ℕ) : ℝ) * auxDef_3049 q r 1 ≤
            auxDef_2477 q r s l m κ ∧
      (auxDef_10147 q s l m + auxDef_79 s l m : ℝ) * auxDef_3049 q r 1 ≤ auxDef_2477 q r s l m κ := by
  have hχ : auxDef_3049 q r 1 ≤ r + 1 := aux_le_lem_632 hq
  have h_step_30991 : 0 ≤ auxDef_3049 q r 1 := aux_le_lem_9091 fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (auxDef_12073 s l m + auxDef_10147 q s l m) : ℕ) : ℝ) ≤
      auxDef_2477 q r s l m κ := by
    exact_mod_cast aux_le_lem_3690 hr
  have hK : ((auxDef_10147 q s l m - (q - 1) * auxDef_12073 s l m : ℕ) : ℝ) ≤ auxDef_10147 q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (auxDef_12073 s l m : ℝ) = (m + 1) * auxDef_79 s l m := by
    unfold auxDef_12073
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ auxDef_79 s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxDef_10147 q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * auxDef_3049 q r 1 := mul_le_mul_of_nonneg_right h h_step_30991
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * auxDef_3049 q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * auxDef_3049 q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have aux_sym_7858 : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have aux_sym_755 : ((auxDef_10147 q s l m - (q - 1) * auxDef_12073 s l m : ℕ) : ℝ) * auxDef_3049 q r 1 ≤
      auxDef_10147 q s l m * (r + 1) :=
    mul_le_mul hK hχ h_step_30991 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (auxDef_79 s l m : ℝ) + auxDef_10147 q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) aux_sym_755
      _ ≤ 3 * q * (r + 1) * ((m + 1) * auxDef_79 s l m + auxDef_10147 q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ auxDef_2477 q r s l m κ := hcap
  · calc (auxDef_10147 q s l m + auxDef_79 s l m : ℝ) * auxDef_3049 q r 1 ≤
          (auxDef_10147 q s l m + auxDef_79 s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * auxDef_79 s l m + auxDef_10147 q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ auxDef_2477 q r s l m κ := hcap

theorem aux_le_lem_5355 {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : aux_decl_644 1 q r s l m κ ≤ k) :
    auxDef_79 s l m ≤ k := by
  have h1 := aux_le_lem_3690 (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : auxDef_2477 q r s l m κ ≤ aux_decl_644 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : auxDef_79 s l m ≤ auxDef_12073 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : auxDef_12073 s l m + auxDef_10147 q s l m ≤ 3 * q * (r + 1) * (auxDef_12073 s l m + auxDef_10147 q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end finrankEventuallyLogDef

end AuxNs1224

open AuxNs1224 AuxNs5319 in
theorem aux_lem_17702 : AuxNs1224 := by
  intro hInv hW hRoot h_step_16022 h_step_10764 h_step_2529 h_step_50015 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ submoduleDef_45 p _ K 1 ((auxDef_79 s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((auxDef_79 s l m : ℕ) : ℝ) := by
      unfold auxDef_79 aux_sym_4230
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ wittSubmoduleComapDef p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨h_step_5868, h_step_49761⟩ := aux_ne_zero_lem_600 hhom
  have hN : N₀ ≤ p ^ m * auxDef_79 s l m := h_step_49761 _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (AuxStruct4 K (auxDef_994 r m)),
      Y = WittVector.map C c' * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.beta ^ r * aux_sym_3790 p
          (auxDef_994 r m) K AuxNs4792.aux_sym_216 := ⟨_, rfl⟩
  have h_step_36684 : ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) → AuxNs2886 p K r m τ (q * auxDef_3049 q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact witt_lem_59 hW hτ hq c'
  have hsplit : wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * auxDef_7047 p K r m
          (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [witt_prod_lem_3, hY]
    linear_combination (-wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 aux_sym_5848 h_step_26305 using fun v => aux_lem_713 (r := r) (m := m) hInv
      (wittFinsetProdDef p K r m g₀ θ v)
  have h_step_20886 : ∀ v, wittFinsetProdDef p K r m g₀ θ v ∈ wittSubringDef p K r m := fun v =>
    Subring.mul_mem _ (witt_ring_hom_mem_lem_4 g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aux_mem_lem_1595 (by simp)) (Subring.mul_mem _ (witt_ring_hom_mem_lem_4 _) (aux_mem_lem_1595 (by simp))))
  have aux_sym_2075 : ∀ v, ∃ R, primeSumDef_3 p K m P
      ![WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) * aux_sym_3790 p
          (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) + Y * w v]
      ![0, WittVector.map C c' * auxDef_7047 p K r m
          (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 0 * w v] =
        auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m * R := by
    intro v
    have h_step_35996 : Y * w v = aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.beta ^ r *
        (WittVector.map C c' * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_216 * w v) := by
      rw [hY]
      ring
    rw [h_step_35996]
    have hc : (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : aux_sym_384 (auxDef_994 r m) | x ≠ auxDef_13727 r m} :=
      Subalgebra.pow_mem _ (coeff_iff_of_witt_lem_2.1 (h_step_20886 v) 0) _
    have hL := Subring.mul_mem _ (witt_mem_lem_2 hc)
        (aux_mem_lem_1595 (p := p) (K := K) (r := r) (m := m)
      (l := AuxNs4792.aux_sym_1845) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (witt_ring_hom_mem_lem_4 c')
        (aux_mem_lem_1595 (p := p) (K := K)
      (r := r) (m := m) (l := AuxNs4792.aux_sym_216) (by simp))) (h_step_26305 v (h_step_20886 v))
    exact h_step_16022 p K r m (θ v) r _ P AuxNs4792.beta _ _ _ (auxDef_7454 r s l m) (hframe v) (aux_le_lem_3362 hr hl)
      fun j _ => ⟨coeff_of_witt_lem_11 hL j, coeff_of_witt_lem_11 hU j⟩
  choose R hR using aux_sym_2075
  have aux_sym_1386 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h_step_51560 : ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxDef_79 s l m - N₀) * R v ∈
        submoduleDef_45 p (auxDef_994 r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (auxDef_79 s l m : ℝ)) + auxDef_79 s l m) *
          auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta) := by
    intro τ hτ v
    have hy := of_witt_lem_11 (m := m) hW hτ hq g₀ θ v
    have aux_sym_8921 := witt_coeff_mem_lem hW h_step_10764 hτ hq (θ v) hy
      (aux_sym_5848 v τ _ (mul_nonneg aux_sym_1386 (aux_le_lem_9091 hτ)) hτ hy)
      (h_step_36684 τ hτ) (witt_lem_45 hW hτ hq (auxDef_2895 q m) c' g₀ θ s₀ n₀ M)
      P N₀ (auxDef_79 s l m) h_step_5868 hN
    refine h_step_2529 p K r m AuxNs4792.beta (auxDef_7454 r s l m) _ _ τ _ ?_ aux_sym_8921
    rw [hR v]
    ring
  have hg' : aux_decl_96 p K m g₀ ≠ 0 := (hg₀.map (aux_decl_96 p K m)).ne_zero
  have h_step_23956 : Function.Injective fun v => aux_decl_96 p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, h_step_28323, hsum⟩ := h_step_50015 K q (auxDef_12073 s l m) (auxDef_10147 q s l m) (aux_decl_96 p K m g₀)
    (fun v => aux_decl_96 p K m (θ v)) hq hg' h_step_23956 (aux_le_lem_9021 hl) (X 0 ^ auxDef_10147 q s l m)
        (isHomogeneous_X_pow _ _)
  have h_step_36098 : auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m = ∑ v, aux_sym_2528 p (auxDef_994 r m) K
      (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
        (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxDef_79 s l m)) := by
    have h := congrArg (fun f => aux_sym_2528 p (auxDef_994 r m) K
        (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, coeff_aeval_of_witt_lem] at h
    rw [auxDef_8307, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, auxDef_12073]
  obtain ⟨h_step_25190, h_step_26779⟩ := aux_le_lem_8173 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * auxDef_12073 s l m ≤ auxDef_10147 q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (aux_le_lem_9021 hl)
  have h_step_24103 : ((auxDef_10147 q s l m - (q - 1) * auxDef_12073 s l m : ℕ) : ℝ) =
      auxDef_10147 q s l m - ((q : ℝ) - 1) * ((m + 1) * auxDef_79 s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold auxDef_12073
    push_cast
    ring
  have h_step_42632 : ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
          (((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxDef_79 s l
              m - N₀) * R v) ∈
        submoduleDef_45 p (auxDef_994 r m) K τ ((auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ -
          auxDef_7454 r s l m * τ AuxNs4792.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        aux_sym_6652 (aux_sym_3570 (aeval_mem_of_mvpoly_lem_55 (q := q) (h_step_28323 v)) (h_step_51560 τ hτ v)) ?_
    rw [h_step_24103]
    nlinarith
  refine ⟨_, ?_, aux_sym_6652 (h_step_42632 1 fun _ => zero_le_one) ?_, h_step_42632⟩
  · rw [h_step_36098, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : AuxNs4792 r, (0 : ℝ) ≤ (1 : AuxNs4792 r → ℝ) l := fun _ => zero_le_one
    have hy := of_witt_lem_11 (m := m) hW hτ1 hq g₀ θ v
    have hw := aux_sym_5848 v 1 _ (mul_nonneg aux_sym_1386 (aux_le_lem_9091 hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := witt_coeff_mem_lem_2 hW hτ1 hq (θ v) hy hw (h_step_36684 1 hτ1)
      (witt_lem_45 hW hτ1 hq (auxDef_2895 q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (auxDef_79 s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast aux_le_lem_5355 hq hr hk)
      (mul_nonneg (by nlinarith) (aux_le_lem_9091 hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg aux_sym_1386 (aux_le_lem_9091 hτ1))) hL hx1 hw
    have h2 := mem_of_submodule_lem_123 h1 (aeval_mem_of_mvpoly_lem_55 (q := q) (τ := 1) (h_step_28323 v))
    have h3 : aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
        (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxDef_79 s l m)) *
          ev K (auxDef_2553 2 (m + 1)) (auxDef_6697 p K r m) P -
        auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m *
          (aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
            (((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxDef_79 s l
                m - N₀) * R v)) =
        aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
          ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxDef_79 s l m)) *
            ev K (auxDef_2553 2 (m + 1)) (auxDef_6697 p K r m) P -
          ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxDef_79 s l m - N₀) *
            primeSumDef_3 p K m P
              ![WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) + Y * w v]
              ![0, WittVector.map C c' * auxDef_7047 p K r m
                  (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => aux_sym_6652 hx h_step_25190
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ auxDef_7454 r s l m := Nat.cast_nonneg _
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end
