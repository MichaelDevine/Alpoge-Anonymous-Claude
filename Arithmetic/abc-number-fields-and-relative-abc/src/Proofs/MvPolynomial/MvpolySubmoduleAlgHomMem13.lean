import Proofs.WittVector.WittMvpolySubmodule99
import Proofs.WittVector.WittMvpolySubmoduleMem25
import Proofs.WittVector.WittMvpolyPrimeEq9
import Proofs.WittVector.WittMvpolyAlgHom5

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs989

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_mem_lem_778 {m N₀ D : ℕ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ submoduleDef_45 p _ K 1 D := by
  refine aux_sym_6919.2 fun a ha => ?_
  have hw : Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [aux_sym_8158, smul_eq_mul]
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [AuxNs3940.sum_eq_lem_154]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ aux_sym_6094]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem mem_of_submodule_lem_61 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (AuxStruct4 K dep)} {A B : ℝ}
    {s t : AuxStruct4 K dep} (hs : s ∈ submoduleDef_45 p dep K ω B) (ht : t ∈ I * submoduleDef_45 p dep K ω A) :
    s * t ∈ I * submoduleDef_45 p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact aux_sym_3570 hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end AuxNs989

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3318

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def auxDef_5967 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F γ := (submoduleDef_45 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := aux_mem_lem_1507 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (submoduleDef_45 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := aux_sym_3570 (p := p) ha hb
    show a * b ∈ submoduleDef_45 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def finsetDef_443 (u : aux_sym_384 dep) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end AuxNs3318

theorem aux_lem_674 : AuxNs3318 := by
  intro p _ K _ _ ι dep m y
  refine ⟨aux_sym_5167.aux_sym_10678.AuxNs2322.wittPrimeFinsetDef_7 (m + 1) y, ?_, ?_, ?_⟩
  · rw [aux_sym_5167.aux_sym_10678.AuxNs2322.witt_coeff_lem_14]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : aux_sym_6310.aux_sym_3264 (AuxNs3318.auxDef_5967 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ submoduleDef_45 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := aux_sym_5167.aux_sym_10678.AuxNs2322.of_witt_lem_42 (m + 1) hI j hj
    change _ ∈ submoduleDef_45 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact aux_sym_5167.aux_sym_10678.AuxNs2322.of_witt_lem_42 (Φ := AuxNs3318.finsetDef_443 K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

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
theorem mem_of_submodule_lem_68 (N N' : Submodule K (AuxStruct4 K dep)) {c : ℝ} {x : AuxStruct4 K dep}
    (hx : x ∈ N * submoduleDef_45 p dep K 1 c) :
    x ∈ (N' ⊔ N) * submoduleDef_45 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ aux_sym_6589 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) aux_sym_6589) hx

theorem mem_of_submodule_lem_61 (N : Submodule K (AuxStruct4 K dep)) {c c' : ℝ} {x y : AuxStruct4 K dep}
    (hx : x ∈ N * submoduleDef_45 p dep K 1 c) (hy : y ∈ submoduleDef_45 p dep K 1 c') :
        x * y ∈ N * submoduleDef_45 p dep K 1 (c + c') := by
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
  have h_step_33477 : auxDef_10147 q s l m + κ ≤ q * r ^ 4 * Y :=
      (show auxDef_10147 q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : auxDef_2895 q m * auxDef_11499 s l m = auxDef_10147 q s l m := rfl
  have e : auxDef_11499 s l m * (auxDef_2895 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      auxDef_10147 q s l m + auxDef_11499 s l m * ((r ^ 2 + 1) * r ^ 2) + auxDef_11499 s l m := by
    rw [← hA]; ring
  rw [hA, e, show aux_decl_644 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold aux_decl_644; ring]
  omega

end AuxNs4563

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs1623

section aux_sym_2811
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aux_sym_3449 {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) :
    Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem mem_of_submodule_lem_58 {M M' N N' : Submodule K (AuxStruct4 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : AuxStruct4 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem aux_sym_6652 {x y : ℝ} (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y :=
  fun _ hQ => aux_sym_3449 hQ h

end aux_sym_2811

section aux_sym_5050
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_mem_lem_2213 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X y) ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using AuxNs2270.aux_mem_lem_382 (mem_of_mvpoly_lem_114 (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end aux_sym_5050

section matrix_trace_eq_zero_of_intermediate_field_lem
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem mem_of_submodule_lem_63 {ι κ φ : Type} {n k : ℕ} {rr : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} {j : ℕ} {x : AuxStruct4 K fun _ : ι => n}
    (h1 : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 k) (h2 : x ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U j) *
      submoduleDef_45 p (fun _ : ι => n) K 1 k) :
    x ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) := by
  rw [aux_sym_5167.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end matrix_trace_eq_zero_of_intermediate_field_lem

theorem aux_le_lem_6101 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * aux_decl_644 1 q r s l m κ ≤ aux_decl_644 d q r s l m κ ∧
    2 * auxDef_2477 q r s l m κ + auxDef_7454 r s l m + κ + auxDef_10147 q s l m ≤ aux_decl_644 1 q r s l m κ / 2 ∧
    auxDef_11499 s l m + 2 * auxDef_2477 q r s l m κ ≤ aux_decl_644 1 q r s l m κ := by
  have hB : auxDef_4798 1 q s l m κ (1 + 1) ≤ auxDef_4798 d q s l m κ (d + 1) := by
    simp only [auxDef_4798]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ auxDef_4798 1 q s l m κ (1 + 1) := by
    simp only [auxDef_4798, auxDef_9390]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : auxDef_11499 s l m ≤ auxDef_10147 q s l m := by
    unfold auxDef_10147 auxDef_2895; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_29826 : auxDef_7454 r s l m ≤ r * auxDef_12073 s l m := by
    have h1 : auxDef_7454 r s l m ≤ r * (aux_sym_4230 m * l) := by
      unfold auxDef_7454
      calc aux_sym_4230 m * ((r - 1) * l - (s + 1) * r) ≤ aux_sym_4230 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (aux_sym_4230 m * l) := by ring
    have h2 : aux_sym_4230 m * l ≤ auxDef_12073 s l m := by
      unfold auxDef_12073 auxDef_79
      have e : 2 * aux_sym_4230 m * (l + s) = aux_sym_4230 m * l + (aux_sym_4230 m * l + 2 * aux_sym_4230 m * s) := by ring
      calc aux_sym_4230 m * l ≤ 2 * aux_sym_4230 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * aux_sym_4230 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1) with hX₁
  have h_step_45546 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_step_29513 : auxDef_7454 r s l m ≤ r ^ 4 * X₁ := h_step_29826.trans (Nat.mul_le_mul h_step_45546 (by omega))
  have h_step_52942 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_8840 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : aux_decl_644 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [aux_decl_644, hX₁]; ring
  have hSd : aux_decl_644 d q r s l m κ = 100 * d * q * r ^ 4 *
      (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold auxDef_2477; rw [hS1]; omega
  · unfold auxDef_2477; rw [hS1]; omega

end AuxNs1623

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end
