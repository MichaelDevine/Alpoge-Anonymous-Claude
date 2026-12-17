module
public import Proofs.MvPolynomial.Mvpoly11
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem7
import Proofs.MvPolynomial.MvpolySubmodulePrime8

public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs4563

section AuxNs1889
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_mem_lem_966 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem alg_hom_mem_lem_40 (ω : ι → ℝ) (c : K) : algebraMap K (AuxStruct4 K dep) c ∈ submoduleDef_45 p dep K ω 0 := by
  have h := aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem of_submodule_lem_3 (N : Submodule K (AuxStruct4 K dep)) {c c' : ℝ} (h : c ≤ c') {x : AuxStruct4 K dep}
    (hx : x ∈ N * submoduleDef_45 p dep K 1 c) : x ∈ N * submoduleDef_45 p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ aux_sym_6589 => Submodule.mul_mem_mul hu (aux_mem_lem_966 h aux_sym_6589)) hx

omit [Fact p.Prime] in
theorem mem_of_submodule_lem_68 (N N' : Submodule K (AuxStruct4 K dep)) {c : ℝ} {x : AuxStruct4 K dep} (hx : x ∈ N * submoduleDef_45 p dep K 1 c) :
    x ∈ (N' ⊔ N) * submoduleDef_45 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ aux_sym_6589 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) aux_sym_6589) hx

theorem mem_of_submodule_lem_61 (N : Submodule K (AuxStruct4 K dep)) {c c' : ℝ} {x y : AuxStruct4 K dep}
    (hx : x ∈ N * submoduleDef_45 p dep K 1 c) (hy : y ∈ submoduleDef_45 p dep K 1 c') : x * y ∈ N * submoduleDef_45 p dep K 1 (c + c') := by
  have h : N * submoduleDef_45 p dep K 1 c * submoduleDef_45 p dep K 1 c' ≤ N * submoduleDef_45 p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v aux_sym_6589 =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => aux_sym_3570 hf hg) aux_sym_6589)
  exact h (Submodule.mul_mem_mul hx hy)

theorem finset_sum_mem_lem_34 {x y : AuxStruct4 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ submoduleDef_45 p dep K 1 c)
    (hy : y ∈ submoduleDef_45 p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ submoduleDef_45 p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine aux_mem_lem_966 ?_ (aux_sym_3570 (aux_mem_lem_1507 hx i) (aux_mem_lem_1507 hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end AuxNs1889

section AuxNs5180
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_mem_of_alg_hom_lem {N : Submodule K (AuxStruct4 K dep)} {a z b φ ψ aux_sym_3628 E : AuxStruct4 K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ submoduleDef_45 p dep K 1 1) (hz : z ∈ submoduleDef_45 p dep K 1 1) (hb : b ∈ submoduleDef_45 p dep K 1 1)
    (hφ : φ ∈ submoduleDef_45 p dep K 1 1) (hψ : ψ ∈ submoduleDef_45 p dep K 1 Ψ) (h_step_26073 : aux_sym_3628 ∈ submoduleDef_45 p dep K 1 c)
    (hzb : z * b - algebraMap K (AuxStruct4 K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * aux_sym_3628 ∈ N * submoduleDef_45 p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * submoduleDef_45 p dep K 1 c) :
    aux_sym_3628 ∈ (Submodule.span K {φ ^ G} ⊔ N) * submoduleDef_45 p dep K 1 (c + 2 * g + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (AuxStruct4 K dep) s with hxs
  set B : ℝ := c + 2 * g + K' * G + G * (K' + Ψ + 1) with hB
  have h_step_4415 : (0 : ℝ) ≤ K' * G := by positivity
  have h_step_22637 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have aux_sym_4939 := geom_sum₂_mul x (z * b) g
  have aux_sym_7803 := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range g, x ^ i * (z * b) ^ (g - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ g * aux_sym_3628 = (z * b - x) * -(S₁ * aux_sym_3628) + -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * aux_sym_3628) * z ^ g) +
      e * (z ^ g * a ^ (K' * G)) + (φ - a ^ K' * ψ) * -(S₂ * (z ^ g * d)) + φ ^ G * (z ^ g * d) := by
    rw [pow_mul]
    linear_combination (-aux_sym_3628) * aux_sym_4939 - (z ^ g * d) * aux_sym_7803
  have h_step_15531 : aux_sym_3628 = (s ^ g)⁻¹ • (x ^ g * aux_sym_3628) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero g hs), map_one,
      one_mul]
  have hx0 : x ∈ submoduleDef_45 p dep K 1 2 := aux_mem_lem_966 (by norm_num) (alg_hom_mem_lem_40 1 s)
  have h_step_5981 : z * b ∈ submoduleDef_45 p dep K 1 2 := by
    have := aux_sym_3570 hz hb
    norm_num at this
    exact this
  have h_step_52450 : z ^ g ∈ submoduleDef_45 p dep K 1 g := by simpa using aux_mem_lem_1507 hz g
  have haK : a ^ (K' * G) ∈ submoduleDef_45 p dep K 1 (K' * G) := by simpa using aux_mem_lem_1507 ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have h_step_55045 : a ^ K' * ψ ∈ submoduleDef_45 p dep K 1 (K' + Ψ + 1) :=
    by
    have h1 : a ^ K' ∈ submoduleDef_45 p dep K 1 K' := by simpa using aux_mem_lem_1507 ha K'
    exact aux_mem_lem_966 (by linarith) (aux_sym_3570 h1 hψ)
  have hφ' : φ ∈ submoduleDef_45 p dep K 1 (K' + Ψ + 1) := aux_mem_lem_966 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  rw [h_step_15531, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine mem_of_submodule_lem_68 _ _ (Submodule.mul_mem_mul hzb (aux_mem_lem_966 ?_ (neg_mem (aux_sym_3570
      (finset_sum_mem_lem_34 (by norm_num) hx0 h_step_5981 g) h_step_26073))))
    linarith
  · exact mem_of_submodule_lem_68 _ _ (neg_mem (of_submodule_lem_3 _ (by linarith) (mem_of_submodule_lem_61 _ hx h_step_52450)))
  · exact mem_of_submodule_lem_68 _ _ (of_submodule_lem_3 _ (by linarith) (mem_of_submodule_lem_61 _ he (aux_sym_3570 h_step_52450 haK)))
  · refine mem_of_submodule_lem_68 _ _ (Submodule.mul_mem_mul hφψ (aux_mem_lem_966 ?_ (neg_mem (aux_sym_3570
      (finset_sum_mem_lem_34 hC h_step_55045 hφ' G) (aux_sym_3570 h_step_52450 hd)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (aux_mem_lem_966 (by linarith) (aux_sym_3570 h_step_52450 hd))

end AuxNs5180

section AuxNs4832
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem aeval_of_mvpoly_lem_31 (h : MvPolynomial (Fin 2) K) :
    ev K _ (auxDef_6697 p K r m) (aux_sym_2528 p (auxDef_2553 2 (m + 1)) K h) =
      aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) := by
  have e : (ev K _ (auxDef_6697 p K r m)).comp (aux_sym_2528 p (auxDef_2553 2 (m + 1)) K) =
      (aux_sym_2528 p (auxDef_994 r m) K).comp (aeval ![(X AuxNs4792.aux_sym_1845 : MvPolynomial (AuxNs4792 r) K), X AuxNs4792.aux_decl_84]) := by
    have hu : ∀ l : Fin 2, (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [aux_sym_3790, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, aux_sym_2528, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem coeff_mem_lem_63 (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (auxDef_6697 p K r m i).coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have aux_sym_6589 : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (auxDef_6697 p K r m i).coeff j =
      X (⟨(![AuxNs4792.aux_sym_1845, AuxNs4792.aux_decl_84] i, j), aux_sym_6589⟩ : aux_sym_384 (auxDef_994 r m)) := by
    fin_cases i <;> simp [auxDef_6697, aux_sym_3790, hj] <;> rfl
  rw [e]
  refine aux_sym_6919.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show aux_sym_377 p 1 (Finsupp.single _ 1) ≤ _
  simp only [aux_sym_377, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, one_smul, auxDef_994, pow_succ]
  field_simp
  rfl

theorem aux_mem_lem_2224 {γ : ℝ} {Q : AuxStruct4 K (auxDef_2553 2 (m + 1))} (hQ : Q ∈ submoduleDef_45 p _ K 1 γ) :
    ev K _ (auxDef_6697 p K r m) Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 γ := by
  simpa using aux_lem_25417 p K (auxDef_994 r m) m 1 2 (auxDef_6697 p K r m) 1 γ Q zero_le_one (fun _ => zero_le_one)
    (fun i j hj => coeff_mem_lem_63 i hj) hQ

theorem aux_mem_lem_1492 (y : AuxNs4792 r) : auxDef_8307 p K r m y ∈ submoduleDef_45 p (auxDef_994 r m) K 1 1 := by
  have h := AuxNs5599.aux_mem_lem_212 (p := p) (dep := auxDef_994 r m) (fun _ => Nat.succ_pos m)
    (X y : MvPolynomial (AuxNs4792 r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem aux_mem_lem_2322 :
    aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine AuxNs5599.aux_mem_lem_212 (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (AuxNs4792.aux_decl_365 j) ^ (aux_sym_4249.AuxNs4096.CoprimeLogNs.ex r j - 1) :
      MvPolynomial (AuxNs4792 r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold aux_sym_4249.AuxNs4096.CoprimeLogNs.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end AuxNs4832

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem alg_hom_of_witt_lem (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) (wittMvpolyProdDef_2 p K r K' g₀ θ s₀ n₀ M 2)) =
      auxDef_8307 p K r m AuxNs4792.zeta * auxDef_8307 p K r m AuxNs4792.beta - algebraMap K _ (aux_decl_96 p K m s₀) := by
  simp [wittMvpolyProdDef_2, aux_sym_282, auxDef_8307]

theorem of_witt_lem_47 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) (wittMvpolyProdDef_2 p K r K' g₀ θ s₀ n₀ M 3)) =
      auxDef_8307 p K r m AuxNs4792.lead - auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ K' * aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) := by
  simp [wittMvpolyProdDef_2, aux_sym_282, auxDef_8307, mvpolyProdDef_8]

end Relations

theorem aux_le_lem_6547 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * auxDef_7454 r s l m + auxDef_2895 q m * auxDef_11499 s l m +
        auxDef_11499 s l m * (auxDef_2895 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ auxDef_2477 q r s l m κ := by
  unfold auxDef_2477
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : auxDef_7454 r s l m ≤ aux_sym_4230 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : auxDef_11499 s l m ≤ aux_sym_4230 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (aux_sym_4230 m * l) ≤ auxDef_12073 s l m := by
    unfold auxDef_12073 auxDef_79
    nlinarith [Nat.zero_le (aux_sym_4230 m * s)]
  have h_step_45546 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_step_9877 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * auxDef_7454 r s l m ≤ r ^ 4 * auxDef_12073 s l m := by
    calc 2 * auxDef_7454 r s l m ≤ r * (2 * (aux_sym_4230 m * l)) := by nlinarith
      _ ≤ r ^ 4 * auxDef_12073 s l m := Nat.mul_le_mul h_step_45546 hC
  have h2 : auxDef_11499 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * auxDef_12073 s l m := by
    calc auxDef_11499 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ aux_sym_4230 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (aux_sym_4230 m * l)) := by ring
      _ ≤ r ^ 4 * auxDef_12073 s l m := Nat.mul_le_mul_left _ hC
  have h3 : auxDef_11499 s l m ≤ r ^ 4 * auxDef_12073 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ h_step_9877)
  set Y := auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1) with hY
  have hY' : auxDef_4798 1 q s l m κ (1 + 1) = 64 * (auxDef_10147 q s l m + κ + 1) := by
    simp [auxDef_4798, auxDef_9390]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h_step_40752 : r ^ 4 * auxDef_12073 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * auxDef_12073 s l m ≤ q * r ^ 4 * auxDef_12073 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have h_step_33477 : auxDef_10147 q s l m + κ ≤ q * r ^ 4 * Y := (show auxDef_10147 q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : auxDef_2895 q m * auxDef_11499 s l m = auxDef_10147 q s l m := rfl
  have e : auxDef_11499 s l m * (auxDef_2895 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      auxDef_10147 q s l m + auxDef_11499 s l m * ((r ^ 2 + 1) * r ^ 2) + auxDef_11499 s l m := by
    rw [← hA]; ring
  rw [hA, e, show aux_decl_644 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold aux_decl_644; ring]
  omega

end AuxNs4563

open AuxNs4563 in
theorem aux_lem_24340 : AuxNs4563 := by
  intro h_step_28962 h_step_36338 hRoot h_step_17744 h_step_43364 h_step_12623 h_step_33728 h_step_50015 h_step_37681 h_step_39765 h_step_33449 aux_sym_9300 q s l m κ r k hq hr hl hk
    p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M)
  set aux_sym_8227 := auxDef_2477 q r s l m κ
  set w := aux_sym_8158 p (auxDef_2553 2 (m + 1))
  have hcap := aux_le_lem_6547 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have h_step_7022 : (aux_sym_8227 : ℝ) + 2 * (auxDef_7454 r s l m : ℕ) + (auxDef_2895 q m : ℕ) * (auxDef_11499 s l m : ℕ) +
      (auxDef_11499 s l m : ℕ) * ((auxDef_2895 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) + κ ≤ 2 * aux_sym_8227 := by
    have h := (Nat.cast_le (α := ℝ)).2 hcap
    push_cast at h ⊢
    linarith
  have aux_sym_6640 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold aux_decl_644 auxDef_2895
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : auxDef_8307 p K r m AuxNs4792.zeta * auxDef_8307 p K r m AuxNs4792.beta - algebraMap K _ (aux_decl_96 p K m s₀) ∈ I := by
    rw [← alg_hom_of_witt_lem (auxDef_2895 q m) g₀ θ s₀ n₀ M]
    exact aux_sym_9300 p K r m k _ 2 aux_sym_6640
  have hφψ : auxDef_8307 p K r m AuxNs4792.lead -
      auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_2895 q m * aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ∈ I := by
    rw [← of_witt_lem_47 (auxDef_2895 q m) g₀ θ s₀ n₀ M]
    exact aux_sym_9300 p K r m k _ 3 aux_sym_6640
  have hs : aux_decl_96 p K m s₀ ≠ 0 := (hs₀.map (aux_decl_96 p K m)).ne_zero
  have aux_sym_11019 : ∀ P' : AuxStruct4 K (auxDef_2553 2 (m + 1)), P' ∈ wittSubmoduleIInfDef p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ aux_sym_3628 : AuxStruct4 K (auxDef_994 r m),
        auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * ev K _ (auxDef_6697 p K r m) P' -
            auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 ∈ I * submoduleDef_45 p (auxDef_994 r m) K 1 (aux_sym_8227 : ℝ) ∧
          aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (2 * aux_sym_8227 : ℝ) ∧
          (∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
            aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) K τ
              ((auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta)) ∧
          aux_sym_3628 ∈ (Submodule.span K {auxDef_8307 p K r m AuxNs4792.lead ^ auxDef_11499 s l m} ⊔ I) *
            submoduleDef_45 p (auxDef_994 r m) K 1 (2 * aux_sym_8227 : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨aux_sym_3628, hx, h_step_26073, hτ⟩ := h_step_39765 h_step_28962 h_step_36338 hRoot h_step_17744 h_step_43364 h_step_12623 h_step_50015 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := h_step_33449 h_step_28962 h_step_36338 hRoot h_step_17744 h_step_33728 h_step_50015 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀
      hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ aux_sym_8227 := Nat.cast_nonneg _
    refine ⟨aux_sym_3628, hx, aux_mem_lem_966 (by linarith) h_step_26073, hτ, ?_⟩
    exact of_submodule_lem_3 _ (by linarith) (submodule_mem_of_alg_hom_lem (K' := auxDef_2895 q m) (G := auxDef_11499 s l m)
      (g := auxDef_7454 r s l m) hs (Nat.cast_nonneg _) (aux_mem_lem_1492 _) (aux_mem_lem_1492 _) (aux_mem_lem_1492 _) (aux_mem_lem_1492 _)
      aux_mem_lem_2322 h_step_26073 hzb hφψ hx hE)
  obtain ⟨n, f, aux_sym_3946, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA h_step_13420 using fun i => (aux_sym_3946 i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have h_step_32314 : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_step_44574
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => h_step_44574 ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose aux_sym_3628 h_step_26073 using fun x : Fin n × S => aux_sym_11019 _ (h_step_37681 _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → AuxStruct4 K (auxDef_994 r m) := fun x => f x.1 • ev K _ (auxDef_6697 p K r m) (A x.1) with h_step_29228
  have hA' : ∀ x, A' x ∈ submoduleDef_45 p (auxDef_994 r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (aux_mem_lem_2224 (aux_mem_lem_966 (Nat.cast_le.2 hδ) (hA x.1)))
  have h_step_36098 : auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
      aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) =
      ∑ x : Fin n × S, auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
        ev K _ (auxDef_6697 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← aeval_of_mvpoly_lem_31, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_step_13420 i, map_mul]
    conv_lhs => rw [← h_step_32314 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [h_step_29228, Algebra.smul_def]
    ring
  have hdiff : auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
      aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) -
      ∑ x : Fin n × S, auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 x * A' x ∈
        I * submoduleDef_45 p (auxDef_994 r m) K 1 (2 * aux_sym_8227 : ℝ) := by
    rw [h_step_36098, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact of_submodule_lem_3 _ (by linarith) (mem_of_submodule_lem_61 _ (h_step_26073 x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => aux_sym_3628 (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (h_step_26073 (e j)).2.1, (h_step_26073 (e j)).2.2.1, (h_step_26073 (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 x * A' x)

end aux_sym_5167.AuxNs477.aux_sym_9507
