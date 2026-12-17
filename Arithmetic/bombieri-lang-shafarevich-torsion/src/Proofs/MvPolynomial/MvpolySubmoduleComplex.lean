import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpolyEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs831

open MvPowerSeries aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs4676 aux_sym_8266.aux_sym_6392.AuxNs1321

noncomputable section

def aux_sym_176 (a b : Fin 4 → ℕ) : aux_sym_7951 := ∏ i, aux_sym_1878 i ^ a i * aux_sym_5721 i ^ b i

def finsetDef_175 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def aux_sym_1797 (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ aux_sym_7951 :=
  Submodule.span ℂ {q | ∃ a b, finsetDef_175 J K a b ∧ q = aux_sym_176 a b}

theorem aux_eq_lem_2993 (a b a' b' : Fin 4 → ℕ) : aux_sym_176 (a + a') (b + b') = aux_sym_176 a b * aux_sym_176 a' b' := by
  rw [aux_sym_176, aux_sym_176, aux_sym_176, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem aux_lem_11527 : aux_sym_176 0 0 = 1 := by
  simp [aux_sym_176]

theorem aux_eq_lem_7259 (i : Fin 4) (a b : ℕ) :
    aux_sym_176 (Pi.single i a) (Pi.single i b) = aux_sym_1878 i ^ a * aux_sym_5721 i ^ b := by
  rw [aux_sym_176, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem aux_mem_lem_1651 {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : finsetDef_175 J K a b) :
    aux_sym_176 a b ∈ aux_sym_1797 J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem mono_of_finset_lem_2 (J : Finset (Fin 4)) : Monotone (aux_sym_1797 J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem mem_of_finset_lem_68 (J : Finset (Fin 4)) (K K' : ℕ) (x y : aux_sym_7951) (hx : x ∈ aux_sym_1797 J K) (hy : y ∈ aux_sym_1797 J K') :
    x * y ∈ aux_sym_1797 J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [aux_sym_1797, aux_sym_1797, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨aux_sym_4153, aux_sym_2090⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (aux_eq_lem_2993 a b a' b').symm⟩
  · simp [(aux_sym_4153 i hi).1, (aux_sym_4153 i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := aux_sym_2090 i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem mem_of_finset_lem_24 (J : Finset (Fin 4)) : (1 : aux_sym_7951) ∈ aux_sym_1797 J 0 := by
  rw [← aux_lem_11527]
  exact aux_mem_lem_1651 ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem mvpoly_mem_of_complex_finset_lem (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ aux_sym_1797 J K := by
  have : MvPolynomial.C c = c • (1 : aux_sym_7951) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (mono_of_finset_lem_2 J (Nat.zero_le K) (mem_of_finset_lem_24 J))

theorem mem_of_finset_lem_110 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : aux_sym_1878 i ∈ aux_sym_1797 J 2 := by
  have := aux_eq_lem_7259 i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine aux_mem_lem_1651 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem mem_of_finset_lem_51 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : aux_sym_5721 i ∈ aux_sym_1797 J 3 := by
  have := aux_eq_lem_7259 i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine aux_mem_lem_1651 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem eq_of_finset_lem_418 (J : Finset (Fin 4)) (K : ℕ) (x : aux_sym_7951) (hx : x ∈ aux_sym_1797 J K) :
    ∀ n : ℕ, x ^ n ∈ aux_sym_1797 J (K * n)
  | 0 => by simpa using mem_of_finset_lem_24 J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact mem_of_finset_lem_68 J _ _ _ _ (eq_of_finset_lem_418 J K x hx n) hx

theorem card_prod_mem_of_finset_lem_8 {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → aux_sym_7951) (hf : ∀ j ∈ s, f j ∈ aux_sym_1797 J K) : ∏ j ∈ s, f j ∈ aux_sym_1797 J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using mem_of_finset_lem_24 J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact mem_of_finset_lem_68 J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem mem_of_finset_lem_102 (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ aux_sym_10930 J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem mem_of_finset_lem_25 (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ aux_sym_10930 J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem mvpoly_complex_lem_32 (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      aux_sym_176 (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, aux_sym_176, Finset.prod_mul_distrib]
  rfl

theorem mem_of_mvpoly_complex_lem_15 (J : Finset (Fin 4)) (d : ℕ) (b : aux_sym_7951)
    (hb : b ∈ MvPolynomial.supported ℂ (aux_sym_10930 J)) (hd : b.totalDegree ≤ d) : b ∈ aux_sym_1797 J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v aux_sym_6589 => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [mvpoly_complex_lem_32]
  have h_step_11800 : ∀ k, v k ≠ 0 → k ∈ aux_sym_10930 J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, aux_sym_6589, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree aux_sym_6589
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have aux_sym_8036 : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair aux_sym_8036]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine aux_mem_lem_1651 ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (mem_of_finset_lem_102 J i (h_step_11800 _ h))
  · by_contra h
    exact hi (mem_of_finset_lem_25 J i (h_step_11800 _ h))
  · have := hsum i
    simp only
    omega

end

end aux_sym_8266.aux_sym_6392.AuxNs831
