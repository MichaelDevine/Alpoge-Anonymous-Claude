import Proofs.WittVector.WittMvpolyMatrix79
import Proofs.WittVector.WittMvpolyLocalization3
import Proofs.General.AuxLeLemmas155

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

namespace AuxNs6489

private def wittSubmoduleDef_2 (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  submoduleDef_114 p K (m + 1) w ((n : ℝ) / p ^ m)

private def auxDef_4189 (p m D : ℕ) {κ : Type} (v : aux_sym_384 fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)

private theorem le_of_witt_prime_lem_4 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (wittSubmoduleDef_2 p m K w) ∧ (1 : S) ∈ wittSubmoduleDef_2 p m K w 0 ∧
      ∀ a b, wittSubmoduleDef_2 p m K w a * wittSubmoduleDef_2 p m K w b ≤ wittSubmoduleDef_2 p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [wittSubmoduleDef_2] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [wittSubmoduleDef_2, Int.cast_add] at this ⊢
    rwa [add_div]

private def AuxNs427 (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    wittSubmoduleDef_2 p m K w (Finsupp.weight (auxDef_4189 p m D) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem AuxNs427.mono (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (ha : AuxNs427 p m D K w γ a) :
    AuxNs427 p m D K w γ' a := by
  intro j hj I
  refine (le_of_witt_prime_lem_4 aux_sym_9614 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem aux_lem_15746 (γ : ℤ) :
    AuxNs427 p m D K w γ (0 : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem aux_lem_20515 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) :
    AuxNs427 p m D K w 0 (1 : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [wittSubmoduleDef_2] using (aux_sym_9614 p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]

private theorem witt_ring_hom_lem_4 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {e : ℕ} {s : WittVector p S}
    (hs : AuxNs1362 p K (m + 1) w (e : ℝ) s) :
    AuxNs427 p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((aux_sym_9614 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ aux_sym_6094.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _

private theorem aux_lem_22968 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (a : κ) :
    AuxNs427 p m D K w (D : ℤ) (aux_sym_3790 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aux_sym_3790, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : aux_sym_384 fun _ : κ => m + 1,
        Finsupp.weight (auxDef_4189 p m D) (Finsupp.single v 1) = auxDef_4189 p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [auxDef_4189, sub_self]
    simpa [wittSubmoduleDef_2] using (aux_sym_9614 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded

section AuxStruct121
variable (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include aux_sym_9614 hSub

private theorem witt_lem_23 :
    (∀ γ (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 p m D K w γ a →
      AuxNs427 p m D K w γ b → AuxNs427 p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 p m D K w γ a →
      AuxNs427 p m D K w γ' b → AuxNs427 p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := le_of_witt_prime_lem_4 (p := p) (m := m) (K := K) aux_sym_9614 w
  obtain ⟨aux_sym_1264, aux_sym_8200, -⟩ := hSub p m K S κ (wittSubmoduleDef_2 p m K w) (auxDef_4189 p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (aux_sym_1264 γ a b ha hb).1, aux_sym_8200⟩

private theorem sum_mem_of_witt_finset_lem_5 {α : Type} (γ : ℤ) (f : α → WittVector p (AuxStruct4 S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, AuxNs427 p m D K w γ (f i)) :
    AuxNs427 p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_15746 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (witt_lem_23 aux_sym_9614 hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem aux_lem_11829 (a : κ) (n : ℕ) :
    AuxNs427 p m D K w ((D : ℤ) * n) (aux_sym_3790 p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using aux_lem_20515 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) aux_sym_9614
  | succ n ih =>
    rw [pow_succ]
    refine AuxNs427.mono aux_sym_9614 (le_of_eq ?_)
      ((witt_lem_23 aux_sym_9614 hSub).2 _ _ _ _ ih (aux_lem_22968 (D := D) (K := K) (w := w) aux_sym_9614 a))
    push_cast
    ring

private theorem sum_prod_mem_of_finset_lem_39 (e : κ →₀ ℕ) (s : Finset κ) :
    AuxNs427 p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, aux_sym_3790 p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_20515 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) aux_sym_9614
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine AuxNs427.mono aux_sym_9614 (le_of_eq ?_)
      ((witt_lem_23 aux_sym_9614 hSub).2 _ _ _ _ (aux_lem_11829 aux_sym_9614 hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring

private theorem witt_eval_of_mvpoly_lem_11 [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, AuxNs1362 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    AuxNs427 p m D K w 0 (eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine sum_mem_of_witt_finset_lem_5 aux_sym_9614 hSub _ _ _ fun a _ => ?_
  refine AuxNs427.mono aux_sym_9614 (le_of_eq ?_)
    ((witt_lem_23 aux_sym_9614 hSub).2 _ _ _ _ (witt_ring_hom_lem_4 aux_sym_9614 (hf a))
      (sum_prod_mem_of_finset_lem_39 aux_sym_9614 hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end AuxStruct121

private theorem of_witt_mvpoly_lem_6 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : aux_sym_3628 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, AuxNs1362 p K (m + 1) w c (x l))
    (hg : ∀ l a, AuxNs1362 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    AuxNs427 p m D K w (-(c : ℤ)) (wittMvpolyEvalDef p m x g l) := by
  have h := (witt_lem_23 aux_sym_9614 hSub).1 _ _ _ (witt_ring_hom_lem_4 (D := D) aux_sym_9614 (hx l))
    (AuxNs427.mono aux_sym_9614 (by omega) (witt_eval_of_mvpoly_lem_11 aux_sym_9614 hSub (g l) (hg l)))
  exact h

private theorem finsupp_le_lem_10 {p m D : ℕ} {κ : Type} (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (auxDef_4189 p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : aux_sym_384 fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, auxDef_4189]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]

private theorem finsupp_le_lem_29 {p m : ℕ} {ι : Type} (c : ℕ) (I : aux_sym_87 fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem finsupp_le_lem_19 {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : aux_sym_87 fun _ : ι => m + 1) (h : aux_sym_377 p 1 I ≤ k) :
    Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      aux_sym_377 p 1 I * p ^ m := by
    simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h aux_sym_6094.le
  exact_mod_cast this

private theorem finsupp_le_lem_8 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : aux_sym_384 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private theorem aux_le_lem_3311 {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring

end AuxNs6489

open AuxNs6489 in
theorem aux_lem_7379 : AuxNs6489 := by
  intro aux_sym_9614 hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := le_of_witt_prime_lem_4 (p := p) (m := m) (K := K) aux_sym_9614 w
  obtain ⟨-, -, h_step_16576⟩ := hSub p m K S (σ ⊕ ν) (wittSubmoduleDef_2 p m K w)
    (auxDef_4189 p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have aux_sym_2202 := fun l => of_witt_mvpoly_lem_6 aux_sym_9614 hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := h_step_16576 (σ ⊕ ν) (fun _ => -(c : ℤ)) _ aux_sym_2202
  have h_step_39144 : Finsupp.weight (fun v : aux_sym_384 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (finsupp_le_lem_8 (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have h_step_8791 : Finsupp.weight (auxDef_4189 p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (finsupp_le_lem_10 I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h_step_39144) (by positivity))
  have aux_sym_9143 : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (aux_le_lem_3311 aux_sym_9143)
  have hfin : wittSubmoduleDef_2 p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      submoduleDef_114 p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [wittSubmoduleDef_2]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have h_step_29511 := finsupp_le_lem_19 (p := p) (m := m) (k := k) I' (hB hI')
  have hn := finsupp_le_lem_29 (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left h_step_29511 hA
  push_cast at hbound h_step_8791 hB' hn ⊢
  nlinarith

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs6526

private theorem of_witt_lem_48 {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (submoduleDef_114 p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : AuxNs1362 p K n w c a) (hc : c ≤ c') : AuxNs1362 p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem sum_le_lem_111 {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end AuxNs6526

open AuxNs6526 in
theorem aux_lem_14013 : AuxNs6526 := by
  intro aux_sym_9614 h_step_15425 h_step_45528 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁
      hjs h_step_12634
  have h_step_55047 : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, aux_sym_1264, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.aux_sym_900 z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.aux_sym_900 z j with h_step_6211
  have hcol : ν * a = P.aux_sym_900 z j := by rw [h_step_6211, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have aux_sym_6647 : ∀ c : ℕ, AuxNs1362 p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact of_witt_lem_48 hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, AuxNs1362 p K (m + 1) w c (f l)) →
      AuxNs1362 p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (AuxNs1362 p K (m + 1) w c) (fun x y hx hy => (aux_sym_1264 c x y hx hy).1)
        (aux_sym_6647 c)
      fun l _ => hf l
  have hx := hC.elements.1
  have h_step_1308 : ∀ l i, AuxNs1362 p K (m + 1) w (g + g : ℕ) (P.aux_sym_900 z j l i) := by
    intro l i
    have hfr : AuxNs1362 p K (m + 1) w g (P.aux_sym_288 z j l i) := by
      unfold aux_sym_3711.aux_sym_288
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact of_witt_lem_48 hmono h1 (Nat.cast_nonneg _)
      · exact aux_sym_6647 g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, AuxNs1362 p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [h_step_6211, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (h_step_1308 l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have h_step_51745 : ∀ l, P.aux_sym_900 z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, aux_sym_3711.aux_sym_900, aux_sym_3711.aux_sym_288, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [h_step_6211, Matrix.mul_apply, h_step_51745]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have h_step_40646 : ∀ I : aux_sym_87 fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, aux_sym_8248 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.AuxNs3129 p m T (j + 1) I := by
    intro I hd
    by_cases h_step_25186 : ∃ k, T * p ^ m ≤ aux_sym_8248 p I k
    · exact Or.inl h_step_25186
    push Not at h_step_25186
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, aux_sym_8248 p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [sum_le_lem_111 h_step_55047] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : aux_sym_8248 p I ⟨j, h_step_55047⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.aux_sym_9480.2.2.2.2.2.1 ⟨j, h_step_55047⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, h_step_55047⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, h_step_55047⟩, σ k * aux_sym_8248 p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, h_step_55047⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (h_step_25186 k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * aux_sym_8248 p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, h_step_55047⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, h_step_55047⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have h_step_13601 := Nat.mul_le_mul_left (σ ⟨j, h_step_55047⟩) hd'
    have h_step_38524 := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have h_step_35776 : ∀ I : aux_sym_87 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, aux_sym_8248 p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m →
          (aux_sym_6637 p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact h_step_12634 ⟨I, hI, h_step_40646 I (by omega), rfl⟩
  intro I hI aux_sym_4595
  have h := h_step_45528 aux_sym_9614 h_step_15425 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g))
      ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat h_step_35776 I hI
        (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have aux_sym_10106 : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end aux_sym_5167.AuxNs1036

end
