import Proofs.WittVector.WittMvpolyMatrix14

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
