import Proofs.WittVector.WittRingHomPrime2
import Proofs.WittVector.WittMvpolySubmodule86

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def aux_sym_8158 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem aux_eq_lem_8795 {ι : Type} (I : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 I = (aux_sym_8158 p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem aux_le_lem_6004 {ι : Type} (hn : 0 < n) {I : aux_sym_87 fun _ : ι => n} {k : ℕ}
    (h : aux_sym_377 p 1 I ≤ k) : aux_sym_8158 p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [aux_eq_lem_8795, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def primeFinsetDef_4 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (aux_sym_87 dep) :=
  (aux_le_lem_6122 (p := p) (dep := dep) b).toFinset

def primeFinsetDef_9 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (aux_sym_87 dep) :=
  (primeFinsetDef_4 p dep t).filter fun I => aux_sym_377 p 1 I < t

theorem aux_iff_lem_1524 {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : aux_sym_87 dep} :
    I ∈ primeFinsetDef_4 p dep b ↔ aux_sym_377 p 1 I ≤ b := by
  rw [primeFinsetDef_4, Set.Finite.mem_toFinset]
  rfl

theorem aux_iff_lem_1590 {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : aux_sym_87 dep} :
    I ∈ primeFinsetDef_9 p dep t ↔ aux_sym_377 p 1 I < t := by
  rw [primeFinsetDef_9, Finset.mem_filter, aux_iff_lem_1524]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem aux_eq_zero_lem_345 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem aux_eq_zero_lem_948 (ω : ι → ℝ) : aux_sym_377 p ω (0 : aux_sym_87 dep) = 0 := by
  rw [aux_sym_377, map_zero]

theorem aux_eq_lem_12342 (ω : ι → ℝ) (a b : aux_sym_87 dep) : aux_sym_377 p ω (a + b) = aux_sym_377 p ω a + aux_sym_377 p ω b := by
  rw [aux_sym_377, aux_sym_377, aux_sym_377, map_add]

theorem finsupp_eq_lem_179 (v : aux_sym_384 dep) : aux_sym_377 p 1 (Finsupp.single v 1) = aux_sym_3308 p v := by
  simp [aux_sym_377, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem aux_mem_lem_2473 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun a ha => by rwa [aux_eq_zero_lem_345 ha, aux_eq_zero_lem_948]

theorem aux_mem_lem_42 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω γ :=
  aux_iff_lem_1923.2 fun a ha => by rwa [aux_eq_zero_lem_345 ha, aux_eq_zero_lem_948]

theorem aux_mem_lem_2416 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ := by
  simpa using aux_mem_lem_2473 (1 : K) hγ

theorem aux_mem_lem_1655 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω γ := by
  simpa using aux_mem_lem_42 (1 : K) hγ

theorem aux_mem_lem_2330 [Nontrivial K] {γ : ℝ} (v : aux_sym_384 dep) (h : aux_sym_3308 p v ≤ γ) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 γ :=
  aux_sym_6919.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, finsupp_eq_lem_179]

theorem aux_mem_lem_2564 [Nontrivial K] {γ : ℝ} (v : aux_sym_384 dep) (h : γ ≤ aux_sym_3308 p v) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K 1 γ :=
  aux_iff_lem_1923.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, finsupp_eq_lem_179]

theorem aux_sym_6652 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_lem_8183 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : submoduleDef_52 p dep K ω γ ≤ submoduleDef_52 p dep K ω γ' :=
  fun _ hQ => aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def auxDef_11805 {ι : Type} (ω : ι → ℝ) (u : ℝ) : aux_sym_6310.aux_sym_6440 (aux_sym_8528.auxDef_4972 K n ι) where
  F x := (submoduleDef_45 p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : aux_sym_8528.auxDef_4972 K n ι) ∈ submoduleDef_45 p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [aux_eq_zero_lem_345 ha, Set.mem_ofPred_eq, aux_eq_zero_lem_948]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ submoduleDef_45 p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, aux_eq_lem_12342, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem aux_iff_lem_1935 {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : aux_sym_8528.auxDef_4972 K n ι} :
    A ∈ (auxDef_11805 p K n ω u).F x ↔ A ∈ submoduleDef_45 p _ K ω (x * u) := Iff.rfl

theorem aux_mono_lem_96 {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (auxDef_11805 p K n ω u).F :=
  fun _ _ hxy _ hA => aux_sym_6652 (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def aux_decl_485 {ζ : Type} (k : ℕ) (R : aux_sym_8528.auxDef_4972 K n ζ) :
    aux_sym_8528.auxDef_4972 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aux_sym_3790 p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - aux_sym_8158 p a)) *
    ev K _ (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K (some w) *
      wittFinsetCoeffDef_5 n (aux_sym_3790 p (fun _ : Option ζ => n) K none)) (monomial a 1))

def aux_decl_745 {ι κ : Type} (w : ℝ) (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)) :
    Submodule K (aux_sym_8528.auxDef_4972 K n ι) :=
  (submoduleDef_85 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def wittDef_5 : WittVector p (aux_sym_8528.auxDef_4972 K n (α ⊕ β)) :=
  aux_sym_8528.wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den

def auxDef_224 : aux_sym_3628 p (α ⊕ β) (aux_sym_8528.auxDef_4972 K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    aux_sym_8528.auxDef_402 p K n den num l * -wittFinsetCoeffDef_5 n (wittDef_5 p K n den)

def linearMapCoeffSumDef [Finite α] [Finite β] (t : ℕ) :
    aux_sym_8528.auxDef_4972 K n (α ⊕ β) →ₗ[K] aux_sym_8528.auxDef_4972 K n (α ⊕ β) :=
  ∑ I ∈ primeFinsetDef_9 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittDef_5 p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - aux_sym_8158 p I)) *
      ev K _ (auxDef_224 p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem coeff_sum_mem_lem_5 [Finite α] [Finite β] (t : ℕ)
    (A : aux_sym_8528.auxDef_4972 K n (α ⊕ β)) :
    linearMapCoeffSumDef p K n den num t A =
      ∑ I ∈ primeFinsetDef_9 p (fun _ : α ⊕ β => n) t, D p K I A *
        ((wittDef_5 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - aux_sym_8158 p I)) *
          ev K _ (auxDef_224 p K n den num) (monomial I 1)) := by
  simp [linearMapCoeffSumDef, LinearMap.sum_apply, mul_assoc]

def submoduleLinearMapDef_8 {ι : Type} (T : aux_sym_8528.auxDef_4972 K n ι →ₗ[K] aux_sym_8528.auxDef_4972 K n ι)
    (θ a : ℕ) (P : aux_sym_8528.auxDef_4972 K n ι) :
    Submodule K (aux_sym_8528.auxDef_4972 K n ι) :=
  Submodule.span K
    {x | ∃ I : aux_sym_87 fun _ : ι => n, aux_sym_377 p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def auxDef_1877 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def auxDef_9472 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def auxDef_9655 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def auxDef_9889 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def auxDef_5785 (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def auxDef_8055 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def mvpolyPrimeDef (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : AuxStruct4 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ submoduleDef_85 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q

end aux_sym_4781.AuxNs5543
