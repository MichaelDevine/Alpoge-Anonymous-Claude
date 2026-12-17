import Proofs.WittVector.WittMvpolySubmodule79
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

private theorem eq_of_mvpoly_coeff_lem_11 {R σ : Type} [CommRing R] [CharP R p]
    (k : ℕ) (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) :
    ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, (ite_ne_right_iff.1 hm).1.symm⟩

private theorem aux_eq_lem_11442 (hn : 0 < n) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← Nat.sub_add_cancel hn, pow_succ, Nat.add_sub_cancel]
  field_simp

private theorem aux_le_lem_1892 (I : aux_sym_87 fun _ : ι => n) : 0 ≤ aux_sym_377 p 1 I :=
  aux_le_lem_931 (fun _ => zero_le_one) I

private theorem aux_le_lem_9329 (hn : 0 < n) {m : aux_sym_87 fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * aux_sym_377 p 1 m := by
  have hw : 1 ≤ aux_sym_8158 p m := by
    obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.1 hm
    calc 1 ≤ p ^ v.1.2 * m v := Nat.one_le_iff_ne_zero.2
          (mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) aux_sym_6589)
      _ ≤ aux_sym_8158 p m := by
        rw [aux_sym_8158, Finsupp.weight_apply, mul_comm]
        exact Finset.single_le_sum (f := fun v ↦ m v • p ^ v.1.2) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.2 aux_sym_6589)
  rw [aux_eq_lem_8795, mul_left_comm, aux_eq_lem_11442 hn, mul_one]
  exact_mod_cast hw

private theorem aux_sym_7130 [CharP K p] (hn : 0 < n) (Z : AuxStruct4 K fun _ : ι => n)
    {J : aux_sym_87 fun _ : ι => n} (aux_sym_5952 : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) :
    1 ≤ aux_sym_377 p 1 J := by
  rw [aux_eq_lem_4613, map_pow] at h
  obtain ⟨m, rfl⟩ := eq_of_mvpoly_coeff_lem_11 (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact aux_sym_5952 (smul_zero _)
  have e : aux_sym_377 p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * aux_sym_377 p 1 m := by
    rw [aux_sym_377, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact aux_le_lem_9329 hn hm

private theorem mvpoly_eval_mem_of_witt_lem {σ : Type} (φ : WittVector p K →+* AuxStruct4 K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ submoduleDef_45 p (fun _ : ι => n) K 1 0) (x : σ → AuxStruct4 K fun _ : ι => n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ l, x l ∈ submoduleDef_45 p (fun _ : ι => n) K 1 δ)
    (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [eval₂Hom_monomial]
  have aux_sym_8200 : ∀ t : Finset σ,
      ∏ i ∈ t, x i ^ s i ∈ submoduleDef_45 p (fun _ : ι => n) K 1 ((∑ i ∈ t, s i : ℕ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact aux_sym_3570 (aux_mem_lem_1507 (hx i) (s i)) ih
  refine aux_sym_6652 ?_ (aux_sym_3570 (hφ (F.coeff s)) (aux_sym_8200 s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

private theorem coeff_mem_of_witt_mvpoly_lem_5 [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ} (hF : F.totalDegree ≤ c) :
    (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDef_45 p (fun _ : ι => n) K 1 c := by
  classical
  have hx : ∀ l, WittVector.constantCoeff (aux_sym_3790 p (fun _ : ι => n) K l) ∈
      submoduleDef_45 p (fun _ : ι => n) K 1 ((p : ℝ) / (p : ℝ) ^ n) := fun l ↦ by
    refine aux_sym_6919.2 fun a ha ↦ ?_
    rw [show WittVector.constantCoeff (aux_sym_3790 p (fun _ : ι => n) K l) =
        (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 from rfl,
      AuxNs5079.coeff_eq_lem_45 (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [aux_sym_377, Finsupp.weight_single]
    simp [aux_sym_3308, AuxNs5079.auxDef_156]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (AuxStruct4 K fun _ : ι => n)))) a ∈ submoduleDef_45 p (fun _ : ι => n) K 1 0 :=
    fun a ↦ by
      refine aux_sym_6919.2 fun m hm ↦ ?_
      rw [RingHom.comp_apply, show ∀ y : WittVector p (AuxStruct4 K fun _ : ι => n),
          WittVector.constantCoeff y = y.coeff 0 from fun _ ↦ rfl, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq] at hm
      simp [aux_eq_zero_lem_345 hm, aux_eq_zero_lem_948]
  have hF' := mvpoly_eval_mem_of_witt_lem _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine aux_sym_6652 ?_ (aux_mem_lem_1507 hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, aux_eq_lem_11442 hn, mul_one]
  exact_mod_cast hF

private theorem mem_of_submodule_lem_61 {N : Submodule K (AuxStruct4 K fun _ : ι => n)} {x y : AuxStruct4 K fun _ : ι => n}
    {γ δ : ℝ} (hx : x ∈ N * submoduleDef_45 p (fun _ : ι => n) K 1 γ)
    (hy : y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * submoduleDef_45 p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ aux_sym_3570 ha hb) h

omit [Fact p.Prime] in
private theorem submodule_mem_lem_29 {y : AuxStruct4 K fun _ : ι => n} {γ : ℝ}
    (hy : y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : AuxStruct4 K fun _ : ι => n)} * submoduleDef_45 p (fun _ : ι => n) K 1 γ := by
  rwa [← Submodule.one_eq_span, one_mul]

variable [Finite ι] {g : AuxStruct4 K fun _ : ι => n} {c : ℕ}

private theorem submodule_lem_12 (hg : g ∈ submoduleDef_45 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : aux_sym_87 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ aux_sym_377 p 1 J) :
    ∀ (N k : ℕ) (I : aux_sym_87 fun _ : ι => n), k ≤ N → aux_sym_377 p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * submoduleDef_45 p (fun _ : ι => n) K 1 (c * k) := by
  classical
  have := Fintype.ofFinite ι
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact submodule_mem_lem_29 (aux_sym_6652 (sub_le_self _ (aux_le_lem_1892 I))
      (aux_mem_lem_2196 I (aux_mem_lem_2416 le_rfl)))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', aux_lem_3213]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have aux_sym_8921 : aux_sym_377 p 1 I = aux_sym_377 p 1 q.1 + aux_sym_377 p 1 q.2 := by rw [← hq, aux_lem_25787]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, aux_lem_13119, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
          (ih k I (by omega) hI)
        rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ',
          show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine submodule_mem_lem_29         (aux_sym_6652 ?_ (aux_sym_3570 hg (aux_mem_lem_2196 I (aux_mem_lem_1507 hg N))))
        have := aux_le_lem_1892        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      have h1 := hD q.1 h0 hz
      have h2 := aux_le_lem_1892 (p := p) q.2
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
        refine Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ?_)
        linarith
      have h4 := ih k q.2 (by omega) (by push_cast at hI; linarith)
      rw [show N - k = N + 1 - (k + 1) by omega] at h4
      rw [mul_comm (D p K q.1 g)]
      refine mul_le_mul' le_rfl (aux_sym_6652 ?_) (mem_of_submodule_lem_61 h4 (aux_mem_lem_2196 q.1 hg))
      push_cast
      linarith

private theorem aux_sym_10376 (hg : g ∈ submoduleDef_45 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : aux_sym_87 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ aux_sym_377 p 1 J) (a e : ℕ) (b : ℝ)
    {A : AuxStruct4 K fun _ : ι => n} (hA : A ∈ submoduleDef_45 p (fun _ : ι => n) K 1 b) (I : aux_sym_87 fun _ : ι => n)
    (hI : aux_sym_377 p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈
      Submodule.span K {g ^ a} * submoduleDef_45 p (fun _ : ι => n) K 1 (b + c * e) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 :=
    Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ((aux_le_lem_1892 I).trans_lt hI))
  rw [aux_lem_3213]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have aux_sym_8921 : aux_sym_377 p 1 I = aux_sym_377 p 1 q.1 + aux_sym_377 p 1 q.2 := by rw [← hq, aux_lem_25787]
  have h0 := aux_le_lem_1892 (p := p) q.2
  have h1 := submodule_lem_12 hg hD (a + (k + 1)) k q.1 (by omega) (by push_cast at hI; linarith)
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ, ← Set.singleton_mul_singleton,
    ← Submodule.span_mul_span, mul_assoc] at h1
  have h2 := mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy ↦ aux_sym_3570
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 hg) hx) hy) h1
  refine mul_le_mul' le_rfl (aux_sym_6652 ?_) (mem_of_submodule_lem_61 h2 (aux_mem_lem_2196 q.2 hA))
  push_cast
  linarith

private theorem submodule_le_lem_7 (hg : g ∈ submoduleDef_45 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : aux_sym_87 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ aux_sym_377 p 1 J)
    (A : AuxStruct4 K fun _ : ι => n) :
    ∀ (e : ℕ) (I : aux_sym_87 fun _ : ι => n), aux_sym_377 p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ aux_sym_377 p 1 I ∧
        x = D p K I' (g * A)} * submoduleDef_45 p (fun _ : ι => n) K 1 (c * e) := by
  classical
  have := Fintype.ofFinite ι
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact aux_le_lem_1892 I))
  | succ e ih =>
    intro I hI
    have key := aux_lem_3213 (p := p) I g A
    have hmem : ((0 : aux_sym_87 fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [aux_lem_13119, Module.End.one_apply] at key
    rw [pow_succ, mul_assoc, eq_sub_of_add_eq key.symm, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq ↦ ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span ⟨I, le_rfl, rfl⟩)
        (aux_sym_6652 ?_ (aux_mem_lem_1507 hg e))
      push_cast
      nlinarith
    obtain ⟨aux_sym_8036, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have aux_sym_8921 : aux_sym_377 p 1 I = aux_sym_377 p 1 q.1 + aux_sym_377 p 1 q.2 := by rw [← hq, aux_lem_25787]
    have h0 : q.1 ≠ 0 := fun h ↦ aux_sym_8036 (Prod.ext h (by rw [← hq, h, zero_add]))
    by_cases hz : D p K q.1 g = 0
    · rw [hz, zero_mul, mul_zero]
      exact Submodule.zero_mem _
    have h1 := hD q.1 h0 hz
    have h4 := ih q.2 (by push_cast at hI; linarith)
    have h5 : Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ aux_sym_377 p 1 q.2 ∧ x = D p K I' (g * A)} ≤
        Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ aux_sym_377 p 1 I ∧ x = D p K I' (g * A)} :=
      Submodule.span_mono fun x ⟨I', hI', hx⟩ ↦ ⟨I', by linarith, hx⟩
    rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = g ^ e * D p K q.2 A * D p K q.1 g by ring]
    refine mul_le_mul' le_rfl (aux_sym_6652 ?_)
      (mem_of_submodule_lem_61 (mul_le_mul' h5 le_rfl h4) (aux_mem_lem_2196 q.1 hg))
    push_cast
    linarith

theorem aux_lem_13761 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    aux_sym_8528.wittMvpolySubmoduleDef_9 p K n := by
  intro ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ submoduleDef_45 p (fun _ : ι => n) K 1 c := coeff_mem_of_witt_mvpoly_lem_5 hn F hF
  have hD : ∀ J : aux_sym_87 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ aux_sym_377 p 1 J :=
    fun J aux_sym_5952 h ↦ aux_sym_7130 hn _ aux_sym_5952 h
  refine ⟨?_, fun a b hA ↦ aux_sym_10376 hg hD a e b hA I hI⟩
  exact_mod_cast submodule_le_lem_7 hg hD A e I hI

end aux_sym_4781.AuxNs5543
