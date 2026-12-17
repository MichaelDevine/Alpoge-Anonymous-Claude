import Proofs.WittVector.WittMvpolyIdeal5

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
