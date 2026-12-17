import Proofs.WittVector.WittMvpolySubmodule85

noncomputable section

namespace aux_sym_4781.AuxNs6450.AuxNs4568
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Ideal
variable {p : ℕ} {S : Type} [CommRing S] {n : ℕ}

def aux_sym_7156 (p n : ℕ) (a : aux_sym_87 (fun _ : Unit => n)) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 (fun _ : Unit => n) => p ^ v.1.2) a

def wittCoeffProdDef (n : ℕ) (f : WittVector p S) (a : aux_sym_87 (fun _ : Unit => n)) : S :=
    a.prod fun v e => f.coeff v.1.2 ^ e

def wittSubmoduleIdealDef (n : ℕ) (f : WittVector p S) (w : ℕ) : Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ aux_sym_7156 p n a ∧ r = wittCoeffProdDef n f a}

theorem aux_eq_lem_3904 (a b : aux_sym_87 (fun _ : Unit => n)) :
    aux_sym_7156 p n (a + b) = aux_sym_7156 p n a + aux_sym_7156 p n b := by
  unfold aux_sym_7156; exact map_add _ a b

theorem finsupp_eq_lem_182 (v : aux_sym_384 (fun _ : Unit => n)) (e : ℕ) :
    aux_sym_7156 p n (Finsupp.single v e) = e * p ^ v.1.2 := by
  unfold aux_sym_7156
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

theorem eq_of_witt_lem_11 (f : WittVector p S) (a b : aux_sym_87 (fun _ : Unit => n)) :
    wittCoeffProdDef n f (a + b) = wittCoeffProdDef n f a * wittCoeffProdDef n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem eq_of_witt_lem_8 (f : WittVector p S) : wittCoeffProdDef n f 0 = 1 := Finsupp.prod_zero_index

theorem coeff_finsupp_eq_of_witt_lem (f : WittVector p S) (v : aux_sym_384 (fun _ : Unit => n)) (e : ℕ) :
    wittCoeffProdDef n f (Finsupp.single v e) = f.coeff v.1.2 ^ e :=
  Finsupp.prod_single_index (pow_zero _)

theorem aux_sym_10339 (f : WittVector p S) (x : S) : x ∈ wittSubmoduleIdealDef (p := p) n f 0 := by
  have h1 : (1 : S) ∈ wittSubmoduleIdealDef (p := p) n f 0 :=
      Submodule.subset_span ⟨0, Nat.zero_le _, (eq_of_witt_lem_8 f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1

theorem le_of_witt_lem_7 (f : WittVector p S) {w w' : ℕ} (h : w ≤ w') :
    wittSubmoduleIdealDef (p := p) n f w' ≤ wittSubmoduleIdealDef n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩

theorem coeff_mem_of_witt_lem_3 (f : WittVector p S) {j : ℕ} (hj : j < n) (e : ℕ) :
    f.coeff j ^ e ∈ wittSubmoduleIdealDef (p := p) n f (e * p ^ j) :=
  Submodule.subset_span
      ⟨Finsupp.single ⟨((), j), hj⟩ e, (finsupp_eq_lem_182 (p := p) ⟨((), j), hj⟩ e).ge,
    (coeff_finsupp_eq_of_witt_lem f ⟨((), j), hj⟩ e).symm⟩

theorem mem_of_witt_lem_10 (f : WittVector p S) {w w' : ℕ} {x y : S} (hx : x ∈ wittSubmoduleIdealDef (p := p) n f w)
    (hy : y ∈ wittSubmoduleIdealDef (p := p) n f w') : x * y ∈ wittSubmoduleIdealDef (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ wittSubmoduleIdealDef (p := p) n f (w + w')) ?_ ?_
      ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction
        (p := fun y _ => wittCoeffProdDef n f a * y ∈ wittSubmoduleIdealDef (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [aux_eq_lem_3904]; omega, (eq_of_witt_lem_11 f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

theorem mem_of_witt_lem_17 (f : WittVector p S) {w : ℕ} {x : S} (hx : x ∈ wittSubmoduleIdealDef (p := p) n f w)
    (k : ℕ) :
    x ^ k ∈ wittSubmoduleIdealDef (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact aux_sym_10339 f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mem_of_witt_lem_10 f ih hx

theorem sum_prod_mem_of_witt_lem_2 {ι : Type} (f : WittVector p S) (s : Finset ι) (g : ι → S) (w : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ wittSubmoduleIdealDef (p := p) n f (w i)) : ∏ i ∈ s, g i ∈ wittSubmoduleIdealDef (p := p) n f
        (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_10339 (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact mem_of_witt_lem_10 f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [Fact p.Prime]

theorem aux_eq_lem_2221 (hn : 1 ≤ n) (a : aux_sym_87 (fun _ : Unit => n)) :
    aux_sym_377 p (1 : Unit → ℝ) a * (p : ℝ) ^ (n - 1) = (aux_sym_7156 p n a : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold aux_sym_377 aux_sym_7156
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul,
      Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [aux_sym_3308, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.add_sub_cancel]
  field_simp
  ring

theorem aux_sym_6387 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} (hn : 1 ≤ n)
    (f : WittVector p (AuxStruct4 K dep))
    (t : ℕ) : wittIdealPrimeDef p K dep n f t = wittSubmoduleIdealDef n f (t * p ^ (n - 1)) := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have aux_sym_8921 : ∀ a : aux_sym_87 (fun _ : Unit => n), (t : ℝ) ≤ aux_sym_377 p 1 a ↔ t * p ^
      (n - 1) ≤ aux_sym_7156 p n a := by
    intro a
    have h := aux_eq_lem_2221 (p := p) hn a
    constructor
    · intro ht
      have := mul_le_mul_of_nonneg_right ht hpos.le
      rw [h] at this
      exact_mod_cast this
    · intro hw
      by_contra hlt
      push_neg at hlt
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [h] at this
      have hw' : ((t * p ^ (n - 1) : ℕ) : ℝ) ≤ aux_sym_7156 p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have aux_sym_398 : ∀ a : aux_sym_87 (fun _ : Unit => n), ev K (fun _ : Unit => n) (fun _ => f)
      (monomial a 1) = wittCoeffProdDef n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP' : P ∈ Submodule.span K
        ((fun a => monomial a (1 : K)) '' {a | (t : ℝ) ≤ aux_sym_377 p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction
        (p := fun P _ => ev K (fun _ : Unit => n) (fun _ => f) P ∈ wittSubmoduleIdealDef n f
      (t * p ^ (n - 1))) ?_ ?_ ?_ ?_ hP'
    · rintro _ ⟨a, ha, rfl⟩
      rw [aux_sym_398]
      exact Submodule.subset_span ⟨a, (aux_sym_8921 a).mp ha, rfl⟩
    · simp
    · intro x y _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro c x _ h; rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Ideal.subset_span (Submodule.mem_map.mpr ⟨monomial a 1, ?_, ?_⟩)
    · show monomial a 1 ∈ restrictSupport K {a | (t : ℝ) ≤ aux_sym_377 p 1 a}
      rw [restrictSupport_eq_span]
      exact Submodule.subset_span ⟨a, (aux_sym_8921 a).mpr ha, rfl⟩
    · rw [AlgHom.toLinearMap_apply, aux_sym_398]

end Ideal

section Transfer
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] {n : ℕ}

theorem coeff_mem_of_witt_lem_4 (l U : WittVector p S) {j : ℕ} (hj : j < n) :
    U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j ∈ wittSubmoduleIdealDef n (l * U) (p ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF : (l * U).coeff j ∈ wittSubmoduleIdealDef n (l * U) (p ^ j) := by
    simpa using coeff_mem_of_witt_lem_3 (l * U) hj 1
  have aux_sym_8976 : ∀ a ∈ wittPrimeFinsetDef_6 p j, U.coeff 0 ^ (j * p ^ j) *
      wittCoeffAevalDef l U a ((WittVector.wittMul p j).coeff a) ∈ wittSubmoduleIdealDef n (l * U) (p ^ j) := by
    intro a ha
    rw [wittPrimeFinsetDef_6, Finset.mem_filter] at ha
    have hw := sum_eq_of_witt_lem p ha.1
    have hu : U.coeff 0 ^ (j * p ^ j) = ∏ x ∈ a.support,
        (U.coeff 0 ^ (j * auxDef_992 p 0 x)) ^ a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [wittCoeffAevalDef, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := sum_prod_mem_of_witt_lem_2 (n := n) (l * U) a.support
      (fun x => (U.coeff 0 ^ (j * auxDef_992 p 0 x)) ^ a x
          * Function.uncurry ![l.coeff, U.coeff] x ^ a x)
      (fun x => a x * auxDef_992 p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine mem_of_witt_lem_17 _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi : p ^ i ≤ a (0, i) * p ^ i := by
        simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij : i ≤ j := aux_le_lem_5067 p (le_trans hpi (le_of_witt_lem_5 p ha.1 hai))
      have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have aux_sym_8919 : U.coeff 0 ^ (j * auxDef_992 p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff]
          (0, i) =
          U.coeff 0 ^ ((j - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [auxDef_992]
      rw [aux_sym_8919, show auxDef_992 p 0 (0, i) = p ^ i by simp [auxDef_992]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact aux_sym_10339 _ _
  have heq : U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j = U.coeff 0 ^ (j * p ^ j) * (l * U).coeff j -
      ∑ a ∈ wittPrimeFinsetDef_6 p j, U.coeff 0 ^ (j * p ^ j) * wittCoeffAevalDef l U a
          ((WittVector.wittMul p j).coeff a) := by
    rw [witt_coeff_eq_lem_17 l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ aux_sym_8976)

theorem aux_le_lem_1769 (hn : 1 ≤ n) (w : ℕ) :
    ∀ k (a : aux_sym_87 (fun _ : Unit => n)), aux_sym_7156 p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ aux_sym_7156 p n b ∧ aux_sym_7156 p n b < w + p ^ (n - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk hw
  by_cases hlt : k < w + p ^ (n - 1)
  · exact ⟨a, le_rfl, hk ▸ hw, hk ▸ hlt⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN : 0 < p ^ (n - 1) := pow_pos hp _
  have ha : a ≠ 0 := by
    rintro rfl
    have : aux_sym_7156 p n (0 : aux_sym_87 (fun _ : Unit => n)) = 0 :=
        by unfold aux_sym_7156; exact map_zero _
    omega
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp aux_sym_6589))
  have hsplit : aux_sym_7156 p n a = aux_sym_7156 p n (a - Finsupp.single v 1) + p ^ v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [aux_eq_lem_3904, finsupp_eq_lem_182, one_mul]
  have hv1 : p ^ v.1.2 ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp
      (by have h := v.2; change v.1.2 < n at h; omega)
  have aux_sym_10642 : 0 < p ^ v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩

theorem coeff_mem_of_witt_lem_15 (hn : 1 ≤ n) (l U : WittVector p S) (t : ℕ) {Q : S}
    (hQ : Q ∈ wittSubmoduleIdealDef n l (t * p ^ (n - 1))) :
    U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ wittSubmoduleIdealDef n (l * U) (t * p ^ (n - 1)) := by
  have h_step_40667 : ∀ i, i < n → U.coeff 0 ^ (n * p ^ i) * l.coeff i ∈ wittSubmoduleIdealDef n (l * U) (p ^ i) := by
    intro i hi
    have h := coeff_mem_of_witt_lem_4 l U hi
    have : U.coeff 0 ^ (n * p ^ i) * l.coeff i =
        U.coeff 0 ^ ((n - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega : i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have h_step_16576 : ∀ b : aux_sym_87 (fun _ : Unit => n),
      U.coeff 0 ^ (n * aux_sym_7156 p n b) * wittCoeffProdDef n l b ∈ wittSubmoduleIdealDef n (l * U)
          (aux_sym_7156 p n b) := by
    intro b
    have hw : aux_sym_7156 p n b = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
      unfold aux_sym_7156
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := sum_prod_mem_of_witt_lem_2 (n := n) (l * U) b.support
      (fun v => (U.coeff 0 ^ (n * p ^ v.1.2) * l.coeff v.1.2) ^ b v) (fun v => b v * p ^ v.1.2)
      fun v _ => mem_of_witt_lem_17 _ (h_step_40667 v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [wittCoeffProdDef, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * x ∈ wittSubmoduleIdealDef n (l * U)
        (t * p ^ (n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := aux_le_lem_1769 (p := p) hn _ _ a rfl ha
    have hab : wittCoeffProdDef n l a = wittCoeffProdDef n l b * wittCoeffProdDef n l (a - b) := by
      rw [← eq_of_witt_lem_11, add_tsub_cancel_of_le hb]
    have h_step_52102 : aux_sym_7156 p n b ≤ p ^ (n - 1) * (t + 1) := by
      have : p ^ (n - 1) * (t + 1) = t * p ^ (n - 1) + p ^ (n - 1) := by ring
      rw [this]; exact hb2.le
    have aux_sym_4200 : n * aux_sym_7156 p n b ≤ n * p ^ (n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n h_step_52102
    have : U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * wittCoeffProdDef n l a =
        (U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * aux_sym_7156 p n b) * wittCoeffProdDef n l (a - b)) *
          (U.coeff 0 ^ (n * aux_sym_7156 p n b) * wittCoeffProdDef n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^
          (n * p ^ (n - 1) * (t + 1) - n * aux_sym_7156 p n b + n * aux_sym_7156 p n b) *
            (wittCoeffProdDef n l b * wittCoeffProdDef n l (a - b)) := by rw [Nat.sub_add_cancel aux_sym_4200]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (le_of_witt_lem_7 _ hb1 (h_step_16576 b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

end Transfer

end aux_sym_4781.AuxNs6450.AuxNs4568

end
