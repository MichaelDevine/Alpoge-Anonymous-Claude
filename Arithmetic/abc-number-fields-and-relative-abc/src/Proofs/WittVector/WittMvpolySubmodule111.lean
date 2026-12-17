import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittMvpolyLocalization3
import Proofs.General.AuxLeLemmas155
import Proofs.WittVector.WittMvpolySubmodule114
import Proofs.WittVector.WittMvpolyMatrix77
import Proofs.WittVector.WittMvpolySubmodule116
import Proofs.WittVector.WittMvpolyPoly75
import Proofs.WittVector.WittMvpolyMatrix85
import Proofs.WittVector.WittMvpolyMatrix96
import Proofs.WittVector.WittMvpolySubmodule121
import Proofs.WittVector.WittMvpolyMatrix78
import Proofs.WittVector.WittMvpolyMatrix79

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

private def auxDef_1737 (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  submoduleDef_114 p K (m + 1) w (c * n / p ^ m)

private def auxDef_2409 (p m Γ : ℕ) {κ : Type} (v : aux_sym_384 fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem le_of_witt_prime_lem_2 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (auxDef_1737 p m c K w) ∧ (1 : S) ∈ auxDef_1737 p m c K w 0 ∧
      ∀ a b, auxDef_1737 p m c K w a * auxDef_1737 p m c K w b ≤ auxDef_1737 p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [auxDef_1737] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [auxDef_1737, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def AuxNs427 (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    auxDef_1737 p m c K w (Finsupp.weight (auxDef_2409 p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem AuxNs427.mono (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (ha : AuxNs427 p m Γ c K w γ a) :
    AuxNs427 p m Γ c K w γ' a := by
  intro j hj I
  refine (le_of_witt_prime_lem_2 aux_sym_9614 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem aux_lem_15746 (γ : ℤ) :
    AuxNs427 p m Γ c K w γ (0 : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem witt_ring_hom_lem_4 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : AuxNs1362 p K (m + 1) w D s) :
    AuxNs427 p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((aux_sym_9614 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ aux_sym_6094.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem aux_lem_20515 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) :
    AuxNs427 p m Γ c K w 0 (1 : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) := by
  have h := witt_ring_hom_lem_4 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) aux_sym_9614 (by simp) (s := ((1 : ℤ) : WittVector p S)) ((aux_sym_9614 p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem sum_mem_of_witt_finset_lem_5 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (AuxStruct4 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, AuxNs427 p m Γ c K w γ (f i)) : AuxNs427 p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := le_of_witt_prime_lem_2 (p := p) (m := m) (c := c) (K := K) aux_sym_9614 w
  obtain ⟨aux_sym_1264, -, -⟩ := hSub p m K S κ (auxDef_1737 p m c K w) (auxDef_2409 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_15746 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux_sym_1264 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem prod_mem_lem_15 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (AuxStruct4 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, AuxNs427 p m Γ c K w (γ i) (f i)) :
    AuxNs427 p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := le_of_witt_prime_lem_2 (p := p) (m := m) (c := c) (K := K) aux_sym_9614 w
  obtain ⟨-, aux_sym_8200, -⟩ := hSub p m K S κ (auxDef_1737 p m c K w) (auxDef_2409 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_20515 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) aux_sym_9614
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact aux_sym_8200 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem of_witt_lem_32 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {γ : ℤ}
    {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (ha : AuxNs427 p m Γ c K w γ a) (e : ℕ) :
    AuxNs427 p m Γ c K w (e * γ) (a ^ e) := by
  have h := prod_mem_lem_15 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) aux_sym_9614 hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem aux_lem_22968 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (a : κ) :
    AuxNs427 p m Γ c K w (Γ : ℤ) (aux_sym_3790 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aux_sym_3790, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : aux_sym_384 fun _ : κ => m + 1,
        Finsupp.weight (auxDef_2409 p m Γ) (Finsupp.single v 1) = auxDef_2409 p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [auxDef_2409, sub_self]
    simpa [auxDef_1737] using (aux_sym_9614 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem prod_mem_lem_27 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) (d : κ →₀ ℕ) :
    AuxNs427 p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, aux_sym_3790 p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := prod_mem_lem_15 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) aux_sym_9614 hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => of_witt_lem_32 aux_sym_9614 hSub (aux_lem_22968 aux_sym_9614 i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem of_witt_mvpoly_lem_6 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : aux_sym_3628 p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, AuxNs1362 p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, AuxNs1362 p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    AuxNs427 p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := le_of_witt_prime_lem_2 (p := p) (m := m) (c := c) (K := K) aux_sym_9614 w
  obtain ⟨aux_sym_1264, aux_sym_8200, -⟩ := hSub p m K S ι (auxDef_1737 p m c K w) (auxDef_2409 p m Γ) hmono h1 hmul
  have hxl : AuxNs427 p m Γ c K w (-1) (WittVector.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) (x l)) := by
    simpa using witt_ring_hom_lem_4 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') aux_sym_9614 (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (aux_sym_1264 _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine sum_mem_of_witt_finset_lem_5 aux_sym_9614 hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have aux_sym_8921 : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have h_step_36023 := witt_ring_hom_lem_4 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) aux_sym_9614 (by push_cast; rfl) ((hg l).2 a)
  refine AuxNs427.mono aux_sym_9614 ?_ (aux_sym_8200 _ _ _ _ h_step_36023 (prod_mem_lem_27 aux_sym_9614 hSub a))
  have h_step_48525 : (1 : ℤ) ≤ a.degree := by exact_mod_cast aux_sym_8921
  have h_step_55945 : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem finsupp_le_lem_19 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : aux_sym_87 fun _ : ι => m + 1) (h : aux_sym_377 p 1 I ≤ k) :
    (Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      aux_sym_377 p 1 I * p ^ m := by
    simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h aux_sym_6094.le

private theorem finsupp_le_lem_29 {p m : ℕ} {ι : Type} (I : aux_sym_87 fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem coeff_finsupp_mem_of_witt_lem (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1))
    (hy : ∀ l, AuxNs427 p m Γ c K w (-1) (y l)) (Q : AuxNs536 K (m + 1) ι) (hQ : Q ∈ submoduleDef_45 p _ K 1 k)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ auxDef_1737 p m c K w
      (Finsupp.weight (auxDef_2409 p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := le_of_witt_prime_lem_2 (p := p) (m := m) (c := c) (K := K) aux_sym_9614 w
  obtain ⟨-, -, h_step_16576⟩ := hSub p m K S κ (auxDef_1737 p m c K w) (auxDef_2409 p m Γ) hmono h1 hmul
  have hm := h_step_16576 ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have aux_sym_8921 : aux_sym_377 p 1 I' ≤ k := hQ hI'
  have hw := finsupp_le_lem_19 I' aux_sym_8921
  have hw' : Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := finsupp_le_lem_29 (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem finsupp_eq_lem_82 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (auxDef_2409 p m Γ) I := by
  simp only [index, auxDef_2409, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem aux_lem_13295 : auxDef_1226 := by
  intro aux_sym_9614 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have h_step_43568 : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have aux_sym_2202 := of_witt_mvpoly_lem_6 (Γ := Γ) (c := (c + k + 2) ^ 4) aux_sym_9614 hSub (by omega) h_step_43568 x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := coeff_finsupp_mem_of_witt_lem aux_sym_9614 hSub _ aux_sym_2202 Q hQ I'
  unfold auxDef_1737 at hmem
  refine (aux_sym_9614 p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (auxDef_2409 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← finsupp_eq_lem_82 (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_step_25227 : (((Finsupp.weight (auxDef_2409 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have h_step_8939 : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (auxDef_2409 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (h_step_25227.trans (mul_le_mul_of_nonneg_right h_step_8939 hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_25173 : auxDef_5923 := fun span sub _ inverse =>
  aux_lem_19351 (aux_lem_6691 span inverse) (aux_lem_12769 span sub)
    (aux_lem_4813 aux_lem_29058 aux_lem_1902
        aux_lem_7379
      aux_lem_33031 span sub)
    (aux_lem_32374 span (aux_lem_13295 span sub)
        (aux_lem_10527 span sub)
      (aux_lem_29306 span sub))
    aux_lem_22838

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma aux_le_lem_5885 (hS : aux_sym_280.wittPrimeDef_11) (a b : ℝ) :
    submoduleDef_114 p K n x a * submoduleDef_114 p K n x b ≤ submoduleDef_114 p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma mem_of_submodule_lem_92 (hS : aux_sym_280.wittPrimeDef_11) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * submoduleDef_114 p K n x a) (hz : z ∈ submoduleDef_114 p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * submoduleDef_114 p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((aux_le_lem_5885 hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma aux_le_lem_3869 {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem aux_lem_28273 : aux_sym_280.wittPrimeDef_11 → wittMatrixPrimeDef_8 → wittMatrixSubmoduleDef_3 →
    wittMatrixSubmoduleDef_5 → wittMatrixSubmoduleDef_4 := by
  intro hS h_step_19766 hBe h_step_7433 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk
      hQ h_step_41530 hδ
    ht hx aux_sym_6589 hu hxs aux_sym_3988 h_step_16022 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have h_step_10179 : wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, h_step_41530, hδ, ht, hx, aux_sym_6589, hu, hxs, aux_sym_3988⟩
  obtain ⟨M, hsum, hidx, hw, h_step_34892⟩ := h_step_19766 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w
      h_step_10179 hu₁
  have aux_sym_8976 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_step_10179 hu₁ h_step_16022
  have h_step_44887 := h_step_7433 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_step_10179 hu₁ aux_sym_8976
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h_step_35146 : N + δ ≤ k + 1 := by omega
  have h_step_3053 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have h_step_13688 : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    aux_le_lem_3869 (by omega) (by norm_num) (by norm_num)
  have h_step_36089 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    aux_le_lem_3869 (by omega) (by norm_num) (by norm_num)
  have h_step_42629 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    aux_le_lem_3869 (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases aux_sym_5952 : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := aux_sym_8976 J aux_sym_5952
    have h2 := hw J I (N + δ) h_step_35146
    rw [mul_left_comm]
    exact mem_of_submodule_lem_92 hS h1 h2 (by exact_mod_cast h_step_13688)
  · push_neg at aux_sym_5952
    have h1 := h_step_44887 J (lt_of_le_of_lt hJI hI)
    have h2 := h_step_34892 J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (wittOptionDef_2 p m Q x u₁ e δ
            ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (mem_of_submodule_lem_92 hS ha h2 (by exact_mod_cast h_step_42629))
      (mem_of_submodule_lem_92 hS hb h3 (by exact_mod_cast h_step_36089))

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs5563

lemma aux_lem_31203 {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma sum_eq_zero_of_prime_lem_2 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : AuxNs38 ι) (D W : ℕ)
    (P₀ : Prop)
    (hL : κ.auxDef_3529 W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.aux_sym_308 D W ∧ AuxNs75 p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩,
        Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [AuxNs38.aux_sym_308, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [AuxNs38.aux_sym_308, h]
    · exact aux_lem_31203 (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [AuxNs38.aux_sym_308, h]

end AuxNs5563

open AuxNs5563 in
theorem aux_lem_6994 : AuxNs5563 := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ
      hk h_step_16022 hI
  obtain ⟨hxu, -, aux_sym_4852⟩ := hC.aux_sym_1605.2 f
  obtain ⟨hy0, -, -, -⟩ := aux_sym_4852 j
  have hsize := hC.size
  have h_step_24382 := hC.degree_lt
  have h_step_38855 := hC.aux_sym_9480.2.2.2.1 f
  obtain ⟨N, δ, h_step_9379, h_step_45076, hδ, hN⟩ := sum_eq_zero_of_prime_lem_2 p (P.shape f) D W _ h_step_38855
      (by have := hC.fld_477; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W :=
          Finset.sum_le_sum fun l _ => h_step_38855.1 l
      _ = (s + r) * W := by simp
  have h_step_48380 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_step_25156 : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_step_32201 : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [h_step_32201] at hk
  have hQ : Q ∈ submoduleDef_45 p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.aux_sym_1567.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have h_step_41530 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.aux_sym_1567.2.2.2 _ _ N h_step_45076)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have h_step_206 : ∀ l a, z.u (P.shape f).real * P.aux_sym_7565 z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f
          (none, a)) := by
    intro l a
    simp only [aux_sym_3711.aux_sym_7565]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have h_step_3053 := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x
      (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.aux_sym_7565 z j f) w 𝔅 I hΓ
        (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ h_step_41530 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) h_step_206 hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) h_step_16022 hI
  rw [h_step_9379] at h_step_3053
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) h_step_3053
  have hsub := (hL p K (m + 1) _ S (P.aux_sym_201 z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f))
        (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.aux_sym_201 z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end aux_sym_5167.AuxNs1036

end
