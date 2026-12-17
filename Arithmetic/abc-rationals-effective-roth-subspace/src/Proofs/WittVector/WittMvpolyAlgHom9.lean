import Proofs.WittVector.WittMvpolySubmodule79
import Proofs.WittVector.WittMvpolySubmoduleMem19

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section h_step_8141

omit [CharP K p] in
private theorem aux_lem_6668 (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem of_witt_coeff_lem_2 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (aux_sym_8528.auxDef_4972 K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    aux_sym_6310.aux_sym_3264 (auxDef_11805 p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (wittFinsetCoeffDef_5 n D) := by
  refine of_witt_lem_7 n fun i hi => ?_
  rw [aux_iff_lem_1935, aux_lem_6668 hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem aux_mem_lem_1141 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : aux_sym_8528.auxDef_4972 K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (auxDef_11805 p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ submoduleDef_45 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [aux_iff_lem_1935, aux_lem_6668 (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem coeff_mem_of_witt_lem_18 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (aux_sym_8528.auxDef_4972 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (wittFinsetCoeffDef_5 n D).coeff j ∈
      submoduleDef_45 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  aux_mem_lem_1141 hj
    (of_witt_coeff_lem_2 (by omega) hD j (by omega))

omit [CharP K p] in
theorem coeff_mem_of_witt_lem_17 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (aux_sym_8528.auxDef_4972 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-wittFinsetCoeffDef_5 n D).coeff j ∈
      submoduleDef_45 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  aux_mem_lem_1141 hj
    ((of_witt_coeff_lem_2 (by omega) hD).aux_sym_191 j (by omega))

end h_step_8141

section Relations

omit [CharP K p] in
private theorem aux_lem_12700 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    aux_sym_6310.aux_sym_3264 (auxDef_11805 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (aux_sym_3790 p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : aux_sym_384 fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (aux_sym_3790 p (fun _ : ι => n) K l).coeff j = X v := AuxNs5079.coeff_lem_88 v
  rw [aux_iff_lem_1935, hX]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [aux_sym_377, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem alg_hom_mem_lem_71 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (aux_sym_8528.auxDef_4972 K n ι) r ∈ (auxDef_11805 p K n τ u).F 0 := by
  rw [aux_iff_lem_1935, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact aux_mem_lem_2473 r le_rfl

omit [CharP K p] in
private theorem of_witt_mvpoly_lem_22 {σ S : Type} [CommRing S] [Algebra K S] {Φ : aux_sym_6310.aux_sym_6440 S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, aux_sym_6310.aux_sym_3264 Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    aux_sym_6310.aux_sym_3264 Φ e m (aux_sym_8528.wittMvpolyRingHomDef p K x P) := by
  rw [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_eq]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  refine ((aux_sym_6310.aux_sym_3264.aux_sym_2745 hK (P.coeff a)).mul (prod_of_witt_lem_2 _ x a fun i _ => hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem aux_mem_lem_234 {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : aux_sym_8528.auxDef_4972 K n ι}
    (h : A ∈ (auxDef_11805 p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ submoduleDef_45 p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [aux_iff_lem_1935] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem coeff_mem_of_witt_mvpoly_lem_2 (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (wittDef_5 p K n (β := β) den).coeff j ∈
      submoduleDef_45 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  aux_mem_lem_234 (Int.cast_natCast c)
    (of_witt_mvpoly_lem_22 (aux_mono_lem_96 τ (by positivity)) (alg_hom_mem_lem_71 τ _)
      (fun a => aux_lem_12700 (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem coeff_mem_of_witt_mvpoly_lem_4 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (aux_sym_8528.auxDef_402 p K n den num l).coeff j ∈
      submoduleDef_45 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (auxDef_11805 p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    aux_mono_lem_96 τ (by positivity)
  have huni : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_11805 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (aux_sym_3790 p (fun _ : α ⊕ β => n) K l) := fun l =>
    aux_lem_12700 (fun l => (hτ l).2) l hj
  have hK := alg_hom_mem_lem_71 (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have h_step_33510 := of_witt_mvpoly_lem_22 hΦ hK (fun a => huni (.inl a)) hden
  have h_step_45989 := of_witt_mvpoly_lem_22 hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : aux_sym_6310.aux_sym_3264 (auxDef_11805 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (aux_sym_8528.auxDef_402 p K n den num l) := by
    simp only [aux_sym_8528.auxDef_402, sub_eq_add_neg]
    exact (h_step_33510.mul (huni (.inr l))).add (h_step_45989.aux_sym_191.mono hΦ (by omega))
  exact aux_mem_lem_234 (by norm_num) (hrel j le_rfl)

end Relations

end aux_sym_4781.AuxNs5543
