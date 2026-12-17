import Proofs.WittVector.WittMvpolySubmodule119
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem13
import Proofs.WittVector.WittMvpolySubmoduleLe23
import Proofs.WittVector.WittMvpolyMatrix97
import Proofs.WittVector.WittMvpolyMatrix93
import Proofs.WittVector.WittMvpolySubmoduleEq56

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (wittSubmoduleDef_3 auxDef_10147 auxDef_7454 auxDef_79 auxDef_11499 auxDef_2895 aux_decl_644 auxDef_13068)
open aux_sym_5167.AuxNs477.aux_sym_9507 (auxDef_2477)
open aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs1623 (aux_sym_3449 mem_of_submodule_lem_58 aux_sym_6652 aux_mem_lem_2213
  mem_of_submodule_lem_63 aux_le_lem_6101)

private theorem aux_lem_32415 (q r s l m κ : ℕ) (τ : AuxNs4792 r → ℝ) :
    auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r) 0 =
      (auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta := by
  simp only [auxDef_13068, aux_sym_5167.AuxNs477.auxDef_3049, auxDef_3049, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

theorem aux_lem_3216 : primeDef_193 := by
  intro h_step_37681 h_step_39765 h_step_33449 h_step_22260 h_step_17529 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ h_step_36098 τ hτ
  obtain ⟨-, hS2, -⟩ := aux_le_lem_6101 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, aux_sym_3628, A, h1, h2⟩ := h_step_17529 h_step_37681 h_step_39765 h_step_33449 h_step_22260 q s l m κ r k hq hr hl hk p
      (aux_sym_1256.aux_sym_7932 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_step_36098
  have hc : 16 * auxDef_2477 q r s l m κ ≤ aux_decl_644 1 q r s l m κ := by unfold auxDef_2477; omega
  have h_step_54076 : (4 * auxDef_2477 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * auxDef_2477 q r s l m κ ≤ k by omega)
  have hN : (2 * auxDef_2477 q r s l m κ : ℝ) + auxDef_7454 r s l m + κ ≤
      ((aux_decl_644 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * auxDef_2477 q r s l m κ + auxDef_7454 r s l m + κ ≤
        aux_decl_644 1 q r s l m κ / 2 by omega)
  have h_step_26073 : ∀ j, aux_sym_3628 j ∈ aux_decl_887 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_step_3369, hlead⟩ := h2 j
    refine mem_of_submodule_lem_63 (j := 0) (γ := auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r))
      (aux_sym_3449 hd (by linarith)) ?_ fun _ => mem_of_submodule_lem_58 le_sup_left (aux_sym_6652 h_step_54076) hlead
    rw [aux_lem_32415]
    exact h_step_3369 τ hτ
  have hy : aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
        aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) =
      auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
        aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 j * A j)]
  refine add_mem (mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 j * A j =
    aux_sym_3628 j * (auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.beta ^ auxDef_7454 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_step_26073 j))
    (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2213 m AuxNs4792.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open MvPolynomial aux_sym_5167.aux_sym_10058.AuxNs781

namespace AuxNs1456

theorem aeval_eq_of_mvpoly_lem_34 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem aux_eq_lem_15623 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_sym_1845 = AuxNs4792.aux_sym_1845 := rfl

theorem aux_eq_lem_6817 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_decl_84 = AuxNs4792.aux_decl_84 := rfl

theorem aux_eq_lem_15526 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_sym_1180 = AuxNs4792.aux_sym_1180 := rfl

theorem aux_eq_lem_7027 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_sym_2686 = AuxNs4792.aux_sym_2686 := rfl

end AuxNs1456

open AuxNs1456 in
theorem aux_lem_19183 : AuxNs1456 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    aux_sym_5167.AuxNs477.aux_sym_9507.aux_lem_7237 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => auxDef_8719 r y.1) Q₁, rename (fun y => auxDef_8719 r y.1) Q₂,
    rename (fun y => auxDef_8719 r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : AuxNs477.AuxNs4792 r × Fin 1 => auxDef_8719 r y.1)) hQ
  simp only [aux_sym_5167.AuxNs477.aux_sym_9507.aux_sym_4367, aux_sym_5167.AuxNs477.aux_sym_9507.mvpolyDef_27, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, aeval_eq_of_mvpoly_lem_34, aux_eq_lem_15623, aux_eq_lem_6817, aux_eq_lem_15526,
    aux_eq_lem_7027] at hR
  have aux_sym_6589 : (fun i => rename (fun y : AuxNs477.AuxNs4792 r × Fin 1 => auxDef_8719 r y.1)
      (![X (AuxNs477.AuxNs4792.aux_sym_1845, 0), X (AuxNs477.AuxNs4792.aux_decl_84, 0)] i)) =
      ![(X AuxNs4792.aux_sym_1845 : MvPolynomial (AuxNs4792 r) K), X AuxNs4792.aux_decl_84] := by
    funext i
    fin_cases i <;> simp [aux_eq_lem_15623, aux_eq_lem_6817]
  rw [aux_sym_6589] at hR
  exact hR

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (auxDef_10147 aux_decl_644 auxDef_4798 auxDef_9390 auxDef_2895)
open aux_sym_5167.AuxNs477.aux_sym_9507 (aux_decl_96)

namespace AuxNs4280

theorem aux_mem_lem_212 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (AuxNs4792 r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : aux_sym_2528 p (auxDef_994 r m) K f ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine aux_sym_6919.2 fun b hb => ?_
  rw [aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem mem_of_mvpoly_submodule_lem {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (AuxStruct4 K (auxDef_994 r m))}
    {x f : MvPolynomial (AuxNs4792 r) K} {n : ℕ} (hx : aux_sym_2528 p (auxDef_994 r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    aux_sym_2528 p (auxDef_994 r m) K (x * f) ∈ S * submoduleDef_45 p (auxDef_994 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (aux_mem_lem_212 f hf)

theorem mvpoly_le_lem_109 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem aux_le_lem_6101 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    auxDef_10827 q s l m κ 1 = 8 * auxDef_9390 q s l m κ ∧ 24 * auxDef_9390 q s l m κ ≤
        aux_decl_644 1 q r s l m κ / 2 := by
  refine ⟨by simp [auxDef_10827, auxDef_4798], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold aux_decl_644
  simp only [auxDef_4798]
  set T := auxDef_2895 q m + AuxNs477.auxDef_12073 s l m + auxDef_10147 q s l m
  set S := auxDef_9390 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end AuxNs4280

open AuxNs4280 in
theorem aux_lem_19625 : AuxNs4280 := by
  intro aux_sym_9300 h_step_14704 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := aux_le_lem_6101 q s l m κ r hq hr
  set aux_sym_7932 := aux_sym_1256.aux_sym_7932 p
  set aux_sym_7430 := auxDef_10147 q s l m with h_step_42067
  set B := auxDef_9390 q s l m κ with hB
  set G := auxDef_10827 q s l m κ 1
  set N := aux_decl_644 1 q r s l m κ / 2
  set c := aux_decl_96 p aux_sym_7932 m M
  have hc : c ≠ 0 := (hM.map (aux_decl_96 p aux_sym_7932 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_step_14704 aux_sym_7932 r h δ G c h0 hh hc
  set a := (X AuxNs4792.aux_sym_1845 : MvPolynomial (AuxNs4792 r) aux_sym_7932)
  set u := (C c⁻¹ ^ G : MvPolynomial (AuxNs4792 r) aux_sym_7932) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (aux_sym_7430 + δ) = a ^ aux_sym_7430 * aeval ![a, X AuxNs4792.aux_decl_84] h * (u * Q₁) + a ^ G *
      (u * a ^ aux_sym_7430 * Q₂) +
      (X AuxNs4792.aux_sym_1180 * a + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C c) * (u * a ^ aux_sym_7430 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ aux_sym_7430) * hE - (a ^ δ * a ^ aux_sym_7430) * hu1
  have hB1 : aux_sym_7430 + κ + 1 ≤ B := by rw [h_step_42067, hB, auxDef_9390]
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_20222 : aux_sym_2528 p (auxDef_994 r m) aux_sym_7932 (X AuxNs4792.aux_sym_1180 * a + X AuxNs4792.aux_sym_2686 * X
      AuxNs4792.aux_decl_84 - C c) ∈
      submoduleDef_98 p aux_sym_7932 r m k (wittMvpolyProdDef_2 p aux_sym_7932 r (auxDef_2895 q m) g₀ θ s₀ n₀ M) := by
    have e : (X AuxNs4792.aux_sym_1180 * a + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C c :
        MvPolynomial (AuxNs4792 r) aux_sym_7932) =
        map (aux_decl_96 p aux_sym_7932 m) (wittMvpolyProdDef_2 p aux_sym_7932 r (auxDef_2895 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, wittMvpolyProdDef_2, mvpolyDef_215]
    rw [e]
    exact aux_sym_9300 p aux_sym_7932 r m k _ 4 aux_sym_6640
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ aux_sym_7430).totalDegree ≤ aux_sym_7430 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (mem_of_mvpoly_submodule_lem ?_ ?_) (mem_of_mvpoly_submodule_lem ?_ ?_)) (mem_of_mvpoly_submodule_lem ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := mvpoly_le_lem_109 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := mvpoly_le_lem_109 (mvpoly_le_lem_109 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right h_step_20222)
  · have := mvpoly_le_lem_109 (mvpoly_le_lem_109 hu0 haK) h3
    omega

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (auxDef_10147 aux_decl_644 auxDef_13068)

namespace AuxNs3159

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev auxDef_8091 (r m : ℕ) (y : AuxNs4792 r) : aux_sym_384 (auxDef_994 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_131 (y : AuxNs4792 r) (N : ℕ) :
    aux_sym_2528 p (auxDef_994 r m) K (X y ^ N) = monomial (Finsupp.single (auxDef_8091 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [aux_sym_2528, aux_sym_3790, auxDef_994, auxDef_8091, ← pow_mul]

private theorem finsupp_eq_lem_38 (y : AuxNs4792 r) (N : ℕ) (ω : AuxNs4792 r → ℝ) :
    aux_sym_377 p ω (Finsupp.single (auxDef_8091 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  simp only [aux_sym_3308, auxDef_994]
  push_cast
  field_simp
  ring

private theorem aux_mem_lem_1425 (y : AuxNs4792 r) (N : ℕ) {ω : AuxNs4792 r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    aux_sym_2528 p (auxDef_994 r m) K (X y ^ N) ∈ submoduleDef_45 p (auxDef_994 r m) K ω γ := by
  rw [finsupp_eq_lem_131]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_lem_38]
  exact h

private theorem aux_le_lem_7836 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    auxDef_10147 q s l m + κ ≤ aux_decl_644 1 q r s l m κ := by
  unfold aux_decl_644
  have h_step_45546 : 0 < r ^ 4 := by positivity
  have hst : auxDef_10147 q s l m + κ ≤ aux_sym_5167.AuxNs477.auxDef_4798 1 q s l m κ (1 + 1) := by
    simp only [aux_sym_5167.AuxNs477.auxDef_4798, aux_sym_5167.AuxNs477.auxDef_9390]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h_step_45546
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end AuxNs3159

open AuxNs3159 in
theorem aux_lem_5730 : AuxNs3159 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : auxDef_10147 q s l m + δ ≤ auxDef_10147 q s l m + κ := by omega
  have hS := aux_le_lem_7836 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨aux_mem_lem_1425 _ _ ?_, aux_mem_lem_1425 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ AuxNs4792.aux_sym_1845 ≤ aux_sym_5167.AuxNs477.auxDef_3049 q r (τ ∘ auxDef_8719 r) := le_max_left _ _
    have h0 : 0 ≤ τ AuxNs4792.aux_sym_1845 := hτ _
    have hN' : ((auxDef_10147 q s l m + δ : ℕ) : ℝ) ≤ (auxDef_10147 q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [auxDef_13068, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

theorem aux_lem_31665 : primeCoeffDef_5 :=
  aux_lem_12296 aux_sym_5167.AuxNs477.aux_sym_9507.aux_lem_22338 aux_lem_17702 aux_lem_5694 aux_lem_3763 aux_lem_20773 aux_lem_3216
      aux_lem_19183
    aux_lem_19625 aux_lem_5730

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
