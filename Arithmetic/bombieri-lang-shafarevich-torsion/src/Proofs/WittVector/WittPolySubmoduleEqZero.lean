module
public import Proofs.WittVector.WittMvpolySubmoduleMono
public import Mathlib

@[expose] public section

namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_coeff_eq_zero_lem_8 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem witt_coeff_eq_lem_19 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem witt_lem_54 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem witt_coeff_eq_lem_44 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def aux_sym_1769 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def aux_sym_1342 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem eq_of_witt_lem_17 (a : WittVector p S) (j : ℕ) : aux_sym_1769 a j + aux_sym_1342 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [aux_sym_1769, aux_sym_1342, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [aux_sym_1769, aux_sym_1342, WittVector.coeff_mk]; split_ifs <;> simp

theorem witt_eq_lem (a : WittVector p S) (j : ℕ) :
    aux_sym_1342 a j = (⇑WittVector.verschiebung)^[j] ((aux_sym_1342 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [aux_sym_1342, WittVector.coeff_mk, hi]

theorem witt_coeff_lem_2 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      aux_sym_1769 y j + (⇑WittVector.verschiebung)^[j] ((aux_sym_1342 y j).shift j + e) := by
    rw [iterate_map_add, ← witt_eq_lem, ← add_assoc, eq_of_witt_lem_17]
  rw [hsum, WittVector.coeff_add_of_disjoint, witt_coeff_eq_lem_19, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [aux_sym_1769, aux_sym_1342, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (witt_coeff_eq_zero_lem_8 _ hi)
    · exact Or.inl (by simp [aux_sym_1769, WittVector.coeff_mk, hi])

theorem coeff_eval_eq_of_witt_lem_6 (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]

theorem coeff_eval_of_witt_lem_2 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (aux_sym_1769 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have aux_sym_6035 : (aux_sym_1342 θ j).coeff 0 = 0 := by simp [aux_sym_1342, WittVector.coeff_mk, hj]
  have hd : ((aux_sym_1342 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, aux_sym_1342, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (aux_sym_1769 θ j) (aux_sym_1342 θ j)
  have key : g.eval θ = g.eval (aux_sym_1769 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (aux_sym_1769 θ j) + k * aux_sym_1342 θ j) *
        (aux_sym_1342 θ j).shift j) := by
    rw [← witt_lem_54, ← witt_eq_lem]
    conv_lhs => rw [← eq_of_witt_lem_17 θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (aux_sym_1769 θ j) + k * aux_sym_1342 θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, aux_sym_6035, mul_zero, add_zero]
    exact coeff_eval_eq_of_witt_lem_6 _ (by simp [aux_sym_1769, WittVector.coeff_mk, hj])
  rw [key, witt_coeff_lem_2, WittVector.mul_coeff_zero, witt_coeff_eq_lem_44, hd, hw]

end Witt

def aux_decl_717 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * aux_decl_717 G c j

theorem aux_mono_lem_123 (G c : ℕ) : Monotone (aux_decl_717 G c) :=
  monotone_nat_of_le_succ fun j => by
    show aux_decl_717 G c j ≤ 2 * c + (G + 1) * aux_decl_717 G c j
    nlinarith [Nat.zero_le (aux_decl_717 G c j), Nat.zero_le G]

theorem aux_lem_9540 (hs : wittPrimeDef_11) : wittPolyPrimeDef_9 := by
  intro G c n
  refine ⟨aux_decl_717 G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg aux_sym_5102 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_step_29763, -, int, h_step_18727, mulI, -⟩ := hs p K n η S x
  have h_step_39732 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → AuxNs1362 p K n x a z → AuxNs1362 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_step_13964 : ∀ a : ℕ, AuxNs1362 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_step_49828 : ∀ {a : ℕ} {z : WittVector p S}, AuxNs1362 p K n x a z → ∀ m : ℕ,
      AuxNs1362 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have aux_sym_10013 : ∀ {a : ℝ} {y : S}, y ∈ submoduleDef_114 p K n x a → ∀ m : ℕ, y ^ m ∈ submoduleDef_114 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_step_29763 _ _ _ _ ih hy
  have h_step_50944 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, AuxNs1362 p K n x C (f k)) →
      AuxNs1362 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (AuxNs1362 p K n x C) (fun a b ha hb => (h_step_18727 C a b ha hb).1) (h_step_13964 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submoduleDef_114 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := aux_sym_10013 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submoduleDef_114 p K n x (aux_decl_717 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show aux_decl_717 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_step_23956 : AuxNs1362 p K n x (aux_decl_717 G c i) (aux_sym_1769 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [aux_sym_1769, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast aux_mono_lem_123 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [aux_sym_1769, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have aux_sym_398 : AuxNs1362 p K n x (c + G * aux_decl_717 G c i : ℕ) (g.eval (aux_sym_1769 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_step_50944 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_step_39732 (by gcongr) (mulI _ _ _ _ (hg k) (h_step_49828 h_step_23956 k))
      have aux_sym_8526 := coeff_eval_of_witt_lem_2 (j := i + 1) g θ (by omega)
      rw [aux_sym_5102] at aux_sym_8526
      simp only [WittVector.zero_coeff] at aux_sym_8526
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_step_37815 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (aux_sym_1769 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * aux_sym_8526.symm - θ.coeff (i + 1) * hD
      rw [h_step_37815]
      refine Submodule.neg_mem _ ?_
      have hm := h_step_29763 _ _ _ _ (hu0 (i + 1) hj) (aux_sym_398 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * aux_decl_717 G c i) ≤ aux_decl_717 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * aux_decl_717 G c i
        nlinarith [Nat.zero_le (aux_decl_717 G c i)]
      calc _ = ((c + (c + G * aux_decl_717 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast aux_mono_lem_123 G c hj.le) (main j hj)

theorem aux_lem_12563 : wittPolyPrimeDef_9 := aux_lem_9540 aux_sym_10562

end aux_sym_5167.V.aux_sym_280
