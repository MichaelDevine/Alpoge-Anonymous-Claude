import Proofs.WittVector.WittNumberFieldMvpoly31
import Proofs.MvPolynomial.MvpolyPrimeFinset6
import Proofs.WittVector.WittMvpolySubmoduleMem3

noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs3318 AuxNs4905)

namespace AuxNs1535

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
def AuxNs2886 (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (AuxStruct4 K (auxDef_9428 ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω (lam * p ^ j / p ^ m)

theorem aux_sym_6652 {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K (auxDef_9428 ι m)} (h : Q ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

theorem AuxNs2886.mono {ω : ι → ℝ} {lam h_step_53604 : ℝ} {x : WittVector p (AuxStruct4 K (auxDef_9428 ι m))}
    (h : AuxNs2886 p K ι m ω lam x) (hle : lam ≤ h_step_53604) : AuxNs2886 p K ι m ω h_step_53604 x := fun j hj =>
  aux_sym_6652 (h j hj) (by gcongr)

variable {ω : ι → ℝ}

theorem AuxNs2886.mul (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (AuxStruct4 K (auxDef_9428 ι m))}
    (aux_sym_6910 : 0 ≤ lam) (h_step_53620 : 0 ≤ mu) (hx : AuxNs2886 p K ι m ω lam x) (hy : AuxNs2886 p K ι m ω mu y) :
    AuxNs2886 p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (auxDef_9428 ι m) m ω hω).1 x y lam mu aux_sym_6910 h_step_53620 hx hy j hj).1

theorem AuxNs2886.add (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (AuxStruct4 K (auxDef_9428 ι m))}
    (aux_sym_6910 : 0 ≤ lam) (h_step_53620 : 0 ≤ mu) (hx : AuxNs2886 p K ι m ω lam x) (hy : AuxNs2886 p K ι m ω mu y) :
    AuxNs2886 p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (auxDef_9428 ι m) m ω hω).1 x y lam mu aux_sym_6910 h_step_53620 hx hy j hj).2.1

theorem AuxNs2886.aux_sym_60 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (AuxStruct4 K (auxDef_9428 ι m))}
    (aux_sym_6910 : 0 ≤ lam) (h_step_53620 : 0 ≤ mu) (hx : AuxNs2886 p K ι m ω lam x) (hy : AuxNs2886 p K ι m ω mu y) :
    AuxNs2886 p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (auxDef_9428 ι m) m ω hω).1 x y lam mu aux_sym_6910 h_step_53620 hx hy j hj).2.2

theorem AuxNs2886.const (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    AuxNs2886 p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (auxDef_9428 ι m) m ω hω).2.2.1 c j

theorem AuxNs2886.aux_sym_3790 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    AuxNs2886 p K ι m ω (ω l) (aux_sym_3790 p (auxDef_9428 ι m) K l) :=
  (hW p K (auxDef_9428 ι m) m ω hω).2.2.2 l rfl

theorem AuxNs2886.aux_sym_8355 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam) {c : AuxStruct4 K (auxDef_9428 ι m)}
    (hc : c ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω (lam / p ^ m)) : AuxNs2886 p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (auxDef_9428 ι m) m ω hω).2.1 c lam aux_sym_6910 hc

omit [Fact p.Prime] in
theorem AuxNs2886.aux_lem_572 {lam : ℝ} {x : WittVector p (AuxStruct4 K (auxDef_9428 ι m))} (h : AuxNs2886 p K ι m ω lam x) :
    x.coeff 0 ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem AuxNs2886.pow (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam)
    {x : WittVector p (AuxStruct4 K (auxDef_9428 ι m))} (hx : AuxNs2886 p K ι m ω lam x) (n : ℕ) :
    AuxNs2886 p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := AuxNs2886.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) aux_sym_6910 hx

theorem AuxNs2886.aux_decl_100 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (AuxStruct4 K (auxDef_9428 ι m))) (hf : ∀ i ∈ s, AuxNs2886 p K ι m ω lam (f i)) :
    AuxNs2886 p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := AuxNs2886.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω aux_sym_6910 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem aux_lem_713 [CharP K p] (hInv : AuxNs3318) (y : WittVector p (AuxStruct4 K (auxDef_9428 ι m))) :
    ∃ w : WittVector p (AuxStruct4 K (auxDef_9428 ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → AuxNs2886 p K ι m ω lam y →
        AuxNs2886 p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (auxDef_9428 ι m) m y
  exact ⟨w, h1, fun ω lam aux_sym_6910 hω hy j hj => h2 ω lam aux_sym_6910 hω hy j hj⟩

end Algebra

section h_step_11505
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
abbrev aux_sym_1010 (y : ι) : aux_sym_384 (auxDef_9428 ι m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem finsupp_lem_13 (y : ι) (N : ℕ) :
    aux_sym_2528 p (auxDef_9428 ι m) K (X y) ^ N =
      monomial (Finsupp.single (aux_sym_1010 ι m y) (p ^ m * N)) 1 := by
  have h : aux_sym_2528 p (auxDef_9428 ι m) K (X y) = X (aux_sym_1010 ι m y) ^ p ^ m := by
    simp [aux_sym_2528, aux_sym_3790, auxDef_9428, aux_sym_1010]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem finsupp_eq_lem_4 [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    aux_sym_377 p ω (Finsupp.single (aux_sym_1010 ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  simp only [aux_sym_3308, auxDef_9428, aux_sym_1010]
  push_cast
  field_simp
  ring

theorem aux_mem_lem_212 (ω : ι → ℝ) (y : ι) : aux_sym_2528 p (auxDef_9428 ι m) K (X y) ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω (ω y) := by
  have h := finsupp_lem_13 (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_lem_4]
  simp

theorem aux_mem_lem_1736 (y : ι) (N : ℕ) {Q R : AuxStruct4 K (auxDef_9428 ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = aux_sym_2528 p (auxDef_9428 ι m) K (X y) ^ N * R) (hmem : Q ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω γ) :
    R ∈ submoduleDef_45 p (auxDef_9428 ι m) K ω (γ - N * ω y) := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (aux_sym_1010 ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, finsupp_lem_13, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have aux_sym_8921 : aux_sym_377 p ω (Finsupp.single (aux_sym_1010 ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [aux_lem_25787, finsupp_eq_lem_4] at aux_sym_8921
  show aux_sym_377 p ω a ≤ γ - N * ω y
  linarith

end h_step_11505

end AuxNs1535
end aux_sym_5167.Flat.One
