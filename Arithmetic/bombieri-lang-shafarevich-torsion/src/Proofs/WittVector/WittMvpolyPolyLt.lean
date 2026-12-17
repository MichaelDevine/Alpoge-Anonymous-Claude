module
public import Proofs.WittVector.WittMvpolyMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

section h_step_32649
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem witt_coeff_lt_lem_5 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private theorem witt_lem_62 (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private def wittCoeffDef_3 (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem witt_eq_lem_26 (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (wittCoeffDef_3 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [witt_coeff_lt_lem_5]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, wittCoeffDef_3, WittVector.coeff_mk]
  · intro k
    rw [witt_coeff_lt_lem_5]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem witt_coeff_eq_lem_8 (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [witt_eq_lem_26 x n]
  rw [add_assoc, ← witt_lem_62, WittVector.coeff_add_of_disjoint]
  · simp only [witt_coeff_lt_lem_5, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (wittCoeffDef_3 n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, wittCoeffDef_3, WittVector.coeff_mk, zero_add]
  · intro k
    rw [witt_coeff_lt_lem_5]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem witt_coeff_eq_lem_37 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := witt_lem_62 (wittCoeffDef_3 n a) (wittCoeffDef_3 n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (wittCoeffDef_3 n a + wittCoeffDef_3 n b) := by
    conv_lhs => rw [witt_eq_lem_26 a n, witt_eq_lem_26 b n]
    rw [hV]; ring
  rw [e, witt_coeff_eq_lem_8, WittVector.add_coeff_zero, wittCoeffDef_3, wittCoeffDef_3,
    WittVector.coeff_mk, WittVector.coeff_mk, zero_add]
  ring

private theorem witt_coeff_eq_lem_27 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [witt_coeff_lt_lem_5, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem witt_coeff_eq_lem_22 (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [witt_coeff_lt_lem_5, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

variable [CharP R p]

private theorem witt_coeff_eq_lem_23 (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := witt_eq_lem_26 g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [witt_coeff_lt_lem_5]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * wittCoeffDef_3 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (wittCoeffDef_3 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, wittCoeffDef_3,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

end h_step_32649

section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

private theorem aux_lem_19149 (P : AuxStruct4 S fun _ : ι => m + 1) : AuxNs4698 p m 0 P :=
  fun _ _ => Nat.zero_le _

private theorem AuxNs4698.mono {e e' : ℕ} {P : AuxStruct4 S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : AuxNs4698 p m e P) : AuxNs4698 p m e' P :=
  fun a ha => h.trans (hP a ha)

private theorem aux_lem_26577 (e : ℕ) : AuxNs4698 p m e (0 : AuxStruct4 S fun _ : ι => m + 1) := by
  simp [AuxNs4698]

private theorem AuxNs4698.add {e : ℕ} {P Q : AuxStruct4 S fun _ : ι => m + 1} (hP : AuxNs4698 p m e P)
    (hQ : AuxNs4698 p m e Q) : AuxNs4698 p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

private theorem AuxNs4698.mul {e e' : ℕ} {P Q : AuxStruct4 S fun _ : ι => m + 1} (hP : AuxNs4698 p m e P)
    (hQ : AuxNs4698 p m e' Q) : AuxNs4698 p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private theorem AuxNs4698.pow {e : ℕ} {P : AuxStruct4 S fun _ : ι => m + 1} (hP : AuxNs4698 p m e P) (n : ℕ) :
    AuxNs4698 p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using aux_lem_19149 (p := p) (1 : AuxStruct4 S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

private theorem AuxNs4698.aux_lem_454 {e : ℕ} (Q : AuxStruct4 S fun _ : ι => m + 1) {P : AuxStruct4 S fun _ : ι => m + 1}
    (hP : AuxNs4698 p m e P) : AuxNs4698 p m e (Q * P) := by
  simpa using (aux_lem_19149 (p := p) Q).mul hP

private theorem AuxNs4698.aux_lem_129 {e : ℕ} {P : AuxStruct4 S fun _ : ι => m + 1} (hP : AuxNs4698 p m e P)
    (Q : AuxStruct4 S fun _ : ι => m + 1) : AuxNs4698 p m e (P * Q) := by
  simpa using hP.mul (aux_lem_19149 (p := p) Q)

private theorem sum_mem_of_finset_lem_74 {α : Type} {e : ℕ} (s : Finset α) (f : α → AuxStruct4 S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, AuxNs4698 p m e (f i)) : AuxNs4698 p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_26577 (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem aux_lem_17678 (v : aux_sym_384 fun _ : ι => m + 1) :
    AuxNs4698 p m (aux_sym_8158 p m v.1.2) (X v : AuxStruct4 S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]

variable (p m) in
private def aux_sym_226 : (AuxStruct4 S fun _ : ι => m + 1) →ₐ[S] Polynomial (AuxStruct4 S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ aux_sym_8158 p m v.1.2

private theorem aux_eq_lem_14538 (u : aux_sym_384 (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    aux_sym_226 p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => aux_sym_8158 p m v.1.2) u := by
  rw [aux_sym_226, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

private theorem coeff_lem_17 (P : AuxStruct4 S fun _ : ι => m + 1) (d : ℕ) :
    (aux_sym_226 p m P).coeff d = weightedHomogeneousComponent (fun v => aux_sym_8158 p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [aux_eq_lem_14538, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]

private theorem poly_iff_lem_5 (e : ℕ) (P : AuxStruct4 S fun _ : ι => m + 1) :
    AuxNs4698 p m e P ↔ (Polynomial.X : Polynomial (AuxStruct4 S fun _ : ι => m + 1)) ^ e ∣ aux_sym_226 p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [coeff_lem_17]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra aux_sym_8036
      exact absurd (h a (mem_support_iff.2 (by simpa using aux_sym_8036))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : AuxStruct4 S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)

end Weights

section Taylor
private theorem mvpoly_eval_mem_of_ideal_lem {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs

end Taylor

section Main

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]

private def AuxNs215 (c : ℕ) (h : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ i, AuxNs4698 p m (c * p ^ i) (h.coeff i)

private theorem witt_poly_iff_lem (c : ℕ) (h : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) :
    AuxNs215 c h ↔ ∃ g, WittVector.map (aux_sym_226 p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (poly_iff_lem_5 _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, witt_coeff_eq_lem_23, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [poly_iff_lem_5]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, witt_coeff_eq_lem_23, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _

private theorem AuxNs215.add {c : ℕ} {a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (ha : AuxNs215 c a)
    (hb : AuxNs215 c b) : AuxNs215 c (a + b) := by
  obtain ⟨g, hg⟩ := (witt_poly_iff_lem c a).1 ha
  obtain ⟨g', hg'⟩ := (witt_poly_iff_lem c b).1 hb
  exact (witt_poly_iff_lem c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩

private theorem AuxNs215.aux_lem_454 {c : ℕ} {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (ha : AuxNs215 c a)
    (y : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : AuxNs215 c (y * a) := by
  obtain ⟨g, hg⟩ := (witt_poly_iff_lem c a).1 ha
  exact (witt_poly_iff_lem c _).2 ⟨WittVector.map (aux_sym_226 p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩

private theorem AuxNs215.mul {c d : ℕ} {a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (ha : AuxNs215 c a)
    (hb : AuxNs215 d b) : AuxNs215 (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (witt_poly_iff_lem c a).1 ha
  obtain ⟨g', hg'⟩ := (witt_poly_iff_lem d b).1 hb
  refine (witt_poly_iff_lem _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring

omit [CharP S p] hp in
private theorem witt_of_coeff_lem_2 {c n : ℕ} {x : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (h : ∀ i < n, AuxNs4698 p m (c * p ^ i) (x.coeff i)) : AuxNs215 c (WittVector.init n x) := by
  intro i
  rw [witt_coeff_lt_lem_5]
  split_ifs with hi
  · exact h i hi
  · exact aux_lem_26577 _

omit [CharP S p] hp in
private theorem aux_le_lem_3247 {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ aux_sym_8158 p m i := by
  rw [aux_sym_8158, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [CharP S p] hp in
private theorem aux_eq_lem_6820 (n : ℕ) : aux_sym_8158 p m n = (m + 1 - n) * p ^ n := by
  rw [aux_sym_8158, mul_comm]

omit [CharP S p] hp in
private theorem aux_le_lem_3897 {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ aux_sym_8158 p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (aux_le_lem_3247 (n := j - 1) (by omega))

omit [CharP S p] in
private theorem aux_le_lem_4649 {j : ℕ} (hj : j ≤ m) :
    aux_sym_8158 p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, aux_sym_8158, mul_comm]
  omega

omit [CharP S p] in
private theorem aux_le_lem_2739 {j : ℕ} (hj : j ≤ m) :
    aux_sym_8158 p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (aux_le_lem_4649 hj).trans (Nat.mul_le_mul_right _ (by omega))

variable (p m S κ) in
private def aux_sym_9881 : Ideal (WittVector p (AuxStruct4 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ i, AuxNs4698 p m (aux_sym_8158 p m i) (h.coeff i)}
  add_mem' {a b} ha hb n := by
    rw [witt_coeff_eq_lem_27]
    have hs := (witt_of_coeff_lem_2 (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (aux_le_lem_3247 (n := n) (by omega))).add
      (witt_of_coeff_lem_2 (c := m + 1 - n) (n := n + 1) (x := b)
        fun i hi => (hb i).mono (aux_le_lem_3247 (n := n) (by omega)))
    exact (hs n).mono (aux_eq_lem_6820 n).le
  zero_mem' n := by rw [WittVector.zero_coeff]; exact aux_lem_26577 _
  smul_mem' y a ha n := by
    rw [smul_eq_mul, witt_coeff_eq_lem_22]
    have hs := (witt_of_coeff_lem_2 (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (aux_le_lem_3247 (n := n) (by omega))).aux_lem_454
        (WittVector.init (n + 1) y)
    exact (hs n).mono (aux_eq_lem_6820 n).le

private theorem mem_of_witt_coeff_lem {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + 1) (a.coeff j)) : a ∈ aux_sym_9881 p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [aux_eq_lem_6820, show m + 1 - i = 0 by omega, zero_mul]; exact aux_lem_19149 _

private theorem witt_coeff_lem_8 {a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (ha : a ∈ aux_sym_9881 p m S κ) (hb : b ∈ aux_sym_9881 p m S κ) {j : ℕ} (hj : j ≤ m) :
    AuxNs4698 p m (aux_sym_8158 p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => aux_le_lem_3897 (p := p) (m := m) hi
  have hs := (witt_of_coeff_lem_2 (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (witt_of_coeff_lem_2 fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (aux_le_lem_4649 hj)

private theorem coeff_of_witt_lem_9 {a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (ha : a ∈ aux_sym_9881 p m S κ) (hb : b ∈ aux_sym_9881 p m S κ) {j : ℕ} (hj : j ≤ m) :
    AuxNs4698 p m (aux_sym_8158 p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [witt_coeff_eq_lem_37, add_sub_cancel_left]
  exact witt_coeff_lem_8 ha hb hj

variable (p m S κ) in
private def aux_sym_6862 : Ideal (WittVector p (AuxStruct4 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + 1) (h.coeff j)}
  add_mem' {a b} ha hb j hj := by
    rw [witt_coeff_eq_lem_37]
    exact ((ha j hj).add (hb j hj)).add (witt_coeff_lem_8 (mem_of_witt_coeff_lem ha) (mem_of_witt_coeff_lem hb) hj)
  zero_mem' j _ := by rw [WittVector.zero_coeff]; exact aux_lem_26577 _
  smul_mem' y a ha j hj := by
    have ha' := mem_of_witt_coeff_lem ha
    rw [smul_eq_mul, witt_eq_lem_26 a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
      WittVector.iterate_verschiebung_mul_left, witt_coeff_eq_lem_8, WittVector.mul_coeff_zero]
    have hl := fun i (hi : i < j) => aux_le_lem_3897 (p := p) (m := m) hi
    have hs := (witt_of_coeff_lem_2 (c := m + 2 - j) (n := j) (x := a)
      fun i hi => (ha' i).mono (hl i hi)).aux_lem_454 y
    refine ((hs j).mono (aux_le_lem_4649 hj)).add (AuxNs4698.aux_lem_129 ?_ _)
    simpa [wittCoeffDef_3] using ha j hj

private theorem coeff_of_witt_lem_16 (A : WittVector p (AuxStruct4 S fun _ : κ => m + 1))
    {δ : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (hδ : δ ∈ aux_sym_9881 p m S κ) {j : ℕ} (hj : j ≤ m) :
    AuxNs4698 p m (aux_sym_8158 p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (wittCoeffDef_3 1 A) * δ := by
    rw [← add_mul, ← witt_eq_lem_26]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [witt_coeff_lt_lem_5]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := coeff_of_witt_lem_9 ((aux_sym_9881 p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((aux_sym_9881 p m S κ).mul_mem_left (WittVector.verschiebung^[1] (wittCoeffDef_3 1 A)) hδ) hj
  rw [← hA, hT, witt_coeff_eq_lem_23] at h1
  have h2 : AuxNs4698 p m (aux_sym_8158 p m j + 1)
      ((WittVector.verschiebung^[1] (wittCoeffDef_3 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact aux_lem_26577 _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, witt_coeff_eq_lem_22]
      have hF : AuxNs215 (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine witt_of_coeff_lem_2 fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [aux_eq_lem_6820, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.aux_lem_454 (WittVector.init (j' + 1) (wittCoeffDef_3 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [aux_eq_lem_6820, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        add_mul, one_mul]
      omega
  convert h1.add h2 using 1
  ring

private theorem mem_of_witt_lem_18 {a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (ha : a ∈ aux_sym_9881 p m S κ) (hb : b ∈ aux_sym_9881 p m S κ) : a * b ∈ aux_sym_6862 p m S κ := by
  intro j hj
  rw [witt_coeff_eq_lem_22]
  have hs := (witt_of_coeff_lem_2 (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (aux_le_lem_3247 (n := j) (by omega))).mul
    (witt_of_coeff_lem_2 (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (aux_le_lem_3247 (n := j) (by omega)))
  exact (hs j).mono (aux_le_lem_2739 hj)

private theorem coeff_sum_mem_of_witt_lem_3 {α : Type} (s : Finset α)
    (u : α → WittVector p (AuxStruct4 S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ aux_sym_9881 p m S κ) {j : ℕ} (hj : j ≤ m) :
    AuxNs4698 p m (aux_sym_8158 p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_26577 (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := coeff_of_witt_lem_9 (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring

end Main

theorem aux_lem_18265 : sumDef_148 := by
  intro p _ m S ι κ _ _ _ _ x J
  have h_step_16798 : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      aux_sym_378 p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * aux_sym_3790 p (fun _ : κ => m + 1) S k ∈
        aux_sym_9881 p m S κ := by
      intro k i
      rw [witt_coeff_eq_lem_23]
      simp only [aux_sym_3790, WittVector.coeff_mk]
      split_ifs with hi
      · exact AuxNs4698.aux_lem_454 _ (aux_lem_17678 (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact aux_lem_26577 _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * aux_sym_3790 p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [witt_coeff_eq_lem_23]; simp [aux_sym_3790, WittVector.coeff_mk, hjm, map_pow]
    rw [h_step_16798, ← Finset.sum_congr rfl fun k _ => hc k]
    exact coeff_sum_mem_of_witt_lem_3 _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (AuxStruct4 S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ aux_sym_9881 p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : AuxNs4698 p m (aux_sym_8158 p m i') (aux_sym_378 p m J (X ⟨(l, i'), hi⟩)) := by
          rw [h_step_16798]
          exact sum_mem_of_finset_lem_74 _ _ fun k _ => AuxNs4698.aux_lem_454 _ (aux_lem_17678 (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [aux_eq_lem_6820, show m + 1 - i' = 0 by omega, zero_mul]; exact aux_lem_19149 _
    have h_step_2136 : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have aux_sym_398 : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := mvpoly_eval_mem_of_ideal_lem (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (aux_sym_9881 p m S κ) hδ (f i)
    rw [← h_step_2136] at hT
    simp only [aux_sym_398] at hT
    have aux_sym_10464 := Ideal.mul_le.2 (fun a ha b hb => mem_of_witt_lem_18 ha hb) hT
    set A : ι → WittVector p (AuxStruct4 S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with h_step_53407
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with h_step_41183
    have h_step_5812 : ∑ l, A l * δ l ∈ aux_sym_9881 p m S κ :=
      Ideal.sum_mem _ fun l _ => (aux_sym_9881 p m S κ).mul_mem_left _ (hδ l)
    have n1 := coeff_of_witt_lem_9 h_step_5812 (mem_of_witt_coeff_lem aux_sym_10464) hjm
    have aux_sym_6544 := aux_sym_10464 j hjm
    have aux_sym_1186 := coeff_sum_mem_of_witt_lem_3 Finset.univ (fun l => A l * δ l)
      (fun l => (aux_sym_9881 p m S κ).mul_mem_left _ (hδ l)) hjm
    have aux_sym_9071 := fun l => coeff_of_witt_lem_16 (A l) (hδ l) hjm
    have aux_sym_9878 := fun l => AuxNs4698.aux_lem_454 ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        aux_sym_378 p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * aux_sym_378 p m J (X ⟨(l, j), hj⟩) := by
      rw [h_step_16798]
      simp only [h_step_16798, h_step_53407, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [h_step_41183]; ring
    rw [hD, hfin]
    convert (((n1.add aux_sym_6544).add aux_sym_1186).add (sum_mem_of_finset_lem_74 Finset.univ _ fun l _ => aux_sym_9071 l)).add
      (sum_mem_of_finset_lem_74 Finset.univ _ fun l _ => aux_sym_9878 l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring

end aux_sym_5167.V.AuxNs391
