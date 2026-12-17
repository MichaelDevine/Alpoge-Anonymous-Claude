import Proofs.General.AuxLemmas707

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93

variable {L : Type} [Field L]

private def AuxNs4372 (d : ℤ) (c : L⸨X⸩) : Prop := ∀ n, c.coeff n ≠ 0 → -d ≤ n ∧ n ≤ 0

private lemma laurent_lem_3 (d : ℤ) : AuxNs4372 d (0 : L⸨X⸩) := by
  intro n hn
  simp at hn

private lemma AuxNs4372.add {d : ℤ} {c c' : L⸨X⸩} (h : AuxNs4372 d c) (h' : AuxNs4372 d c') :
    AuxNs4372 d (c + c') := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h1 : c.coeff n = 0
  · rw [h1, zero_add] at hn
    exact h' n hn
  · exact h n h1

private lemma AuxNs4372.aux_sym_191 {d : ℤ} {c : L⸨X⸩} (h : AuxNs4372 d c) : AuxNs4372 d (-c) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact h n hn

private lemma AuxNs4372.mono {d d' : ℤ} (hd : d ≤ d') {c : L⸨X⸩} (h : AuxNs4372 d c) :
    AuxNs4372 d' c := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨by linarith, h2⟩

private lemma AuxNs4372.mul {d d' : ℤ} {c c' : L⸨X⸩} (h : AuxNs4372 d c) (h' : AuxNs4372 d' c') :
    AuxNs4372 (d + d') (c * c') := by
  intro n hn
  obtain ⟨p, hp, q, hq, hpq⟩ := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).2 hn)
  obtain ⟨hp1, hp2⟩ := h p hp
  obtain ⟨aux_sym_1386, aux_sym_5010⟩ := h' q hq
  subst hpq
  constructor <;> linarith

private lemma AuxNs4372.smul (r : L) {d : ℤ} {c : L⸨X⸩} (h : AuxNs4372 d c) :
    AuxNs4372 d (r • c) := by
  intro n hn
  rw [HahnSeries.coeff_smul, smul_eq_mul] at hn
  exact h n (right_ne_zero_of_mul hn)

private lemma laurent_lem_15 (k : ℕ) (r : L) :
    AuxNs4372 k (HahnSeries.single (-(k : ℤ)) r : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_single] at hn
  split_ifs at hn with h
  · subst h
    constructor <;> simp
  · exact absurd rfl hn

private lemma laurent_lem_12 : AuxNs4372 0 (1 : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_one] at hn
  split_ifs at hn with h
  · subst h
    simp
  · exact absurd rfl hn

private def AuxNs951 {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (d : ℤ) (z : L⸨X⸩) :
    Prop :=
  ∃ c : ι → L⸨X⸩, z = ∑ i, c i * m i ∧ ∀ i, AuxNs4372 (d - w i) (c i)

private def laurentDef_10 {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) : Prop :=
  ∀ i j, AuxNs951 m w (w i + w j) (m i * m j)

section Span

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ}

private lemma aux_lem_11792 (d : ℤ) : AuxNs951 m w d 0 := by
  exact ⟨0, by simp, fun _ => laurent_lem_3 _⟩

private lemma AuxNs951.add {d : ℤ} {z z' : L⸨X⸩} (h : AuxNs951 m w d z)
    (h' : AuxNs951 m w d z') : AuxNs951 m w d (z + z') := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib], fun i => (hc i).add (hc' i)⟩

private lemma AuxNs951.aux_sym_191 {d : ℤ} {z : L⸨X⸩} (h : AuxNs951 m w d z) :
    AuxNs951 m w d (-z) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨-c, by simp [Finset.sum_neg_distrib], fun i => (hc i).aux_sym_191⟩

private lemma AuxNs951.aux_sym_60 {d : ℤ} {z z' : L⸨X⸩} (h : AuxNs951 m w d z)
    (h' : AuxNs951 m w d z') : AuxNs951 m w d (z - z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.aux_sym_191

private lemma AuxNs951.mono {d d' : ℤ} (hd : d ≤ d') {z : L⸨X⸩} (h : AuxNs951 m w d z) :
    AuxNs951 m w d' z := by
  obtain ⟨c, hz, hc⟩ := h
  exact ⟨c, hz, fun i => (hc i).mono (by linarith)⟩

private lemma AuxNs951.smul (r : L) {d : ℤ} {z : L⸨X⸩} (h : AuxNs951 m w d z) :
    AuxNs951 m w d (r • z) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨r • c, ?_, fun i => (hc i).smul r⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

private lemma AuxNs951.aux_sym_39 {κ : Type} (s : Finset κ) {d : ℤ} (z : κ → L⸨X⸩)
    (h : ∀ k ∈ s, AuxNs951 m w d (z k)) : AuxNs951 m w d (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_11792 d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma AuxNs951.of_laurent_lem_34 {a d : ℤ} {p z : L⸨X⸩} (hp : AuxNs4372 a p)
    (hz : AuxNs951 m w d z) : AuxNs951 m w (a + d) (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  refine ⟨fun i => p * c i, by simp [Finset.mul_sum, mul_assoc], fun i => ?_⟩
  have := hp.mul (hc i)
  rwa [← add_sub_assoc] at this

private lemma aux_lem_22686 (i : ι) : AuxNs951 m w (w i) (m i) := by
  classical
  refine ⟨Pi.single i 1, by simp [Pi.single_apply], fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using laurent_lem_12
  · rw [Pi.single_eq_of_ne hj]
    exact laurent_lem_3 _

private lemma AuxNs951.mul (hm : laurentDef_10 m w) {d d' : ℤ} {z z' : L⸨X⸩}
    (hz : AuxNs951 m w d z) (hz' : AuxNs951 m w d' z') :
    AuxNs951 m w (d + d') (z * z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  rw [Finset.sum_mul_sum]
  refine AuxNs951.aux_sym_39 _ _ fun i _ => AuxNs951.aux_sym_39 _ _ fun j _ => ?_
  have h := AuxNs951.of_laurent_lem_34 ((hc i).mul (hc' j)) (hm i j)
  have e : c i * m i * (c' j * m j) = c i * c' j * (m i * m j) := by ring
  rw [e]
  exact h.mono (by linarith)

private lemma AuxNs951.pow (hm : laurentDef_10 m w) (h1 : AuxNs951 m w 0 1)
    {d : ℤ} {z : L⸨X⸩} (hz : AuxNs951 m w d z) (n : ℕ) :
    AuxNs951 m w (n * d) (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact (AuxNs951.mul hm ih hz).mono (by push_cast; linarith)

end Span

private structure AuxNs6765 (L : Type) [Field L] where
  ι : Type
  [fintype : Fintype ι]
  m : ι → L⸨X⸩
  w : ι → ℕ
  fld_1979 : laurentDef_10 m w
  one_mem : AuxNs951 m w 0 1

attribute [local instance] AuxNs6765.fintype

private def AuxNs6765.auxDef_76 (F : AuxNs6765 L) (d : ℤ) (z : L⸨X⸩) : Prop :=
  AuxNs951 F.m F.w d z

private lemma laurent_card_eq_lem :
    ∃ F : AuxNs6765 L, Fintype.card F.ι = 1 ∧
      ∀ k : ℕ, F.auxDef_76 k (HahnSeries.single (-(k : ℤ)) 1 : L⸨X⸩) := by
  have h1 : AuxNs951 (fun _ : Unit => (1 : L⸨X⸩)) (fun _ => 0) 0 1 :=
    ⟨fun _ => 1, by simp, fun _ => by simpa using laurent_lem_12⟩
  refine ⟨AuxNs6765.mk Unit (fun _ => 1) (fun _ => 0) (fun _ _ => by simpa using h1) h1,
    by simp, fun k => ?_⟩
  exact ⟨fun _ => HahnSeries.single (-(k : ℤ)) 1, by simp, fun _ => by simpa using laurent_lem_15 k 1⟩

private lemma AuxNs951.sum_lem_6 {ι κ : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} (s : Finset κ)
    {d : ℤ} (e : κ → ℤ) (c y : κ → L⸨X⸩) (hc : ∀ k ∈ s, AuxNs4372 (d - e k) (c k))
    (hy : ∀ k ∈ s, AuxNs951 m w (e k) (y k)) : AuxNs951 m w d (∑ k ∈ s, c k * y k) := by
  refine AuxNs951.aux_sym_39 s (fun k => c k * y k) fun k hk => ?_
  have := (hy k hk).of_laurent_lem_34 (hc k hk)
  rwa [sub_add_cancel] at this

private def laurentDef_5 {ι : Type} (m : ι → L⸨X⸩) (v : L⸨X⸩) (a : ℕ) (p : ι × Fin a) : L⸨X⸩ :=
  m p.1 * v ^ (p.2 : ℕ)

private def auxDef_5466 {ι : Type} (w : ι → ℕ) (a b : ℕ) (p : ι × Fin a) : ℕ := w p.1 + p.2 * b

section Adjoin

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} {a b : ℕ} {v : L⸨X⸩}

private lemma AuxNs951.of_laurent_lem_23 {d : ℤ} {z : L⸨X⸩} (hz : AuxNs951 m w d z) {k : ℕ}
    (hk : k < a) :
    AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) (d + k * b) (z * v ^ k) := by
  obtain ⟨c, rfl, hc⟩ := hz
  have hsum : (∑ i, c i * m i) * v ^ k = ∑ i, c i * laurentDef_5 m v a (i, ⟨k, hk⟩) := by
    rw [Finset.sum_mul]
    simp only [laurentDef_5, mul_assoc]
  rw [hsum]
  refine AuxNs951.sum_lem_6 _ (fun i => ((auxDef_5466 w a b (i, ⟨k, hk⟩) : ℕ) : ℤ)) c
    (fun i => laurentDef_5 m v a (i, ⟨k, hk⟩)) (fun i _ => (hc i).mono (le_of_eq ?_))
    (fun i _ => aux_lem_22686 _)
  simp only [auxDef_5466]
  push_cast
  ring

private lemma AuxNs951.aux_decl_366 (ha : 0 < a) {d : ℤ} {z : L⸨X⸩} (hz : AuxNs951 m w d z) :
    AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) d z := by
  simpa using hz.of_laurent_lem_23 (v := v) (b := b) ha

private lemma AuxNs951.of_laurent_lem_21 (hm : laurentDef_10 m w) {d d' : ℤ} {p z : L⸨X⸩}
    (hp : AuxNs951 m w d p) (hz : AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) d' z) :
    AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) (d + d') (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have h_step_12338 : ∀ q : ι × Fin a,
      p * (c q * laurentDef_5 m v a q) = c q * ((p * m q.1) * v ^ (q.2 : ℕ)) := by
    intro q
    simp only [laurentDef_5]
    ring
  simp only [h_step_12338]
  refine AuxNs951.sum_lem_6 _ (fun q => d + ((auxDef_5466 w a b q : ℕ) : ℤ)) c
    (fun q => (p * m q.1) * v ^ (q.2 : ℕ)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  have h1 := (AuxNs951.mul hm hp (aux_lem_22686 q.1)).of_laurent_lem_23 (v := v) (b := b) q.2.2
  refine h1.mono (le_of_eq ?_)
  simp only [auxDef_5466]
  push_cast
  ring

private lemma of_mvpoly_laurent_lem_4 (hm : laurentDef_10 m w) (h1 : AuxNs951 m w 0 1) (ha : 0 < a)
    {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : AuxNs951 m w a u)
    (hP : auxDef_10224 a b u v P) :
    AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) (a * b) (v ^ a) := by
  obtain ⟨hP0, hP1⟩ := hP
  set G := P - X 1 ^ a + X 0 ^ b with hG
  have aux_sym_6589 : v ^ a = u ^ b - aeval ![u, v] G := by
    have hPG : P = G + X 1 ^ a - X 0 ^ b := by rw [hG]; ring
    rw [hPG] at hP0
    simp only [map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hP0
    linear_combination hP0
  rw [aux_sym_6589]
  refine AuxNs951.aux_sym_60 ?_ ?_
  · have := (AuxNs951.pow hm h1 hu b).aux_decl_366 (v := v) (b := b) ha
    exact this.mono (le_of_eq (by ring))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine AuxNs951.aux_sym_39 _ _ fun n hn => ?_
    have hw := hP1 n hn
    have hn1 : n 1 < a := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_left _ _) hw)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [LaurentSeries.algebraMap_apply L, HahnSeries.C_mul_eq_smul]
    have := (AuxNs951.pow hm h1 hu (n 0)).of_laurent_lem_23 (v := v) (b := b) hn1
    refine AuxNs951.smul _ (this.mono ?_)
    exact_mod_cast hw.le

private lemma AuxNs951.of_mvpoly_laurent_lem_2 (hm : laurentDef_10 m w) (h1 : AuxNs951 m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : AuxNs951 m w a u)
    (hP : auxDef_10224 a b u v P) {d : ℤ} {z : L⸨X⸩}
    (hz : AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) d z) :
    AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) (d + b) (v * z) := by
  have hva := of_mvpoly_laurent_lem_4 hm h1 ha hu hP
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have h_step_12338 : ∀ q : ι × Fin a,
      v * (c q * laurentDef_5 m v a q) = c q * (m q.1 * v ^ ((q.2 : ℕ) + 1)) := by
    intro q
    simp only [laurentDef_5]
    ring
  simp only [h_step_12338]
  refine AuxNs951.sum_lem_6 _ (fun q => ((auxDef_5466 w a b q : ℕ) : ℤ) + b) c
    (fun q => m q.1 * v ^ ((q.2 : ℕ) + 1)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  obtain ⟨i, k, hk⟩ := q
  rcases Nat.lt_or_ge (k + 1) a with hk' | hk'
  · have := aux_lem_22686 (m := laurentDef_5 m v a) (w := auxDef_5466 w a b) (i, ⟨k + 1, hk'⟩)
    refine (this.mono (le_of_eq ?_) : _)
    simp only [auxDef_5466]
    push_cast
    ring
  · have hka : k + 1 = a := by omega
    have := AuxNs951.of_laurent_lem_21     hm (aux_lem_22686 i) hva
    show AuxNs951 _ _ _ (m       i * v ^ (k + 1))
    rw [hka]
    refine this.mono (le_of_eq ?_)
    simp only [auxDef_5466]
    rw [← hka]
    push_cast
    ring

private lemma AuxNs951.of_mvpoly_laurent_lem (hm : laurentDef_10 m w) (h1 : AuxNs951 m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : AuxNs951 m w a u)
    (hP : auxDef_10224 a b u v P) (n : ℕ) {d : ℤ} {z : L⸨X⸩}
    (hz : AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) d z) :
    AuxNs951 (laurentDef_5 m v a) (auxDef_5466 w a b) (d + n * b) (v ^ n * z) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have := AuxNs951.of_mvpoly_laurent_lem_2 hm h1 ha hu hP ih
    rw [pow_succ', mul_assoc]
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

end Adjoin

private lemma AuxNs6765.card_eq_of_mvpoly_laurent_lem (F : AuxNs6765 L) {a b : ℕ} (ha : 0 < a)
    {u v : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : F.auxDef_76 a u) (hP : auxDef_10224 a b u v P) :
    ∃ F' : AuxNs6765 L, Fintype.card F'.ι = Fintype.card F.ι * a ∧
      (∀ d z, F.auxDef_76 d z → F'.auxDef_76 d z) ∧ F'.auxDef_76 b v := by
  refine ⟨@AuxNs6765.mk L _ (F.ι × Fin a) inferInstance (laurentDef_5 F.m v a)
    (auxDef_5466 F.w a b) ?_ ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k, hk⟩ ⟨j, l, hl⟩
    have h := AuxNs951.of_mvpoly_laurent_lem F.fld_1979 F.one_mem ha hu hP l
      ((F.fld_1979 i j).of_laurent_lem_23 (v := v) (b := b) hk)
    have he : laurentDef_5 F.m v a (i, ⟨k, hk⟩) * laurentDef_5 F.m v a (j, ⟨l, hl⟩) =
        v ^ l * (F.m i * F.m j * v ^ k) := by
      simp only [laurentDef_5]
      ring
    rw [he]
    refine h.mono (le_of_eq ?_)
    simp only [auxDef_5466]
    push_cast
    ring
  · exact F.one_mem.aux_decl_366 ha
  · simp [Fintype.card_prod, Fintype.card_fin]
  · intro d z hz
    exact AuxNs951.aux_decl_366 ha hz
  · have := AuxNs951.of_mvpoly_laurent_lem_2 F.fld_1979 F.one_mem ha hu hP (F.one_mem.aux_decl_366 ha)
    show AuxNs951 _ _ _ _
    simpa using this

private lemma card_le_lem_184 {g : ℕ} (C : AuxStruct209 L g) (hg : 0 < g) (hC : C.aux_decl_562) :
    ∀ n ≤ 2 * g, ∃ F : AuxNs6765 L, Fintype.card F.ι ≤ (2 * g) ^ (n + 1) ∧
      F.auxDef_76 (2 * g : ℕ) (C.f (2 * g)) ∧ F.auxDef_76 (2 * g + 1 : ℕ) (C.f (2 * g + 1)) ∧
      ∀ h < n, F.auxDef_76 (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h) := by
  have ha : 0 < 2 * g := by omega
  have hb : 0 < 2 * g + 1 := by omega
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F₀, h_step_49716, h_step_13455⟩ := laurent_card_eq_lem (L := L)
    have hu : F₀.auxDef_76 (2 * g : ℕ) (C.f (2 * g)) := by
      rw [hC.base.2.2]
      exact h_step_13455 (2 * g)
    obtain ⟨P, hP⟩ := (hC.chain (2 * g) ⟨le_rfl, by omega⟩).2
    obtain ⟨F, hcard, hsub, aux_sym_6589⟩ := F₀.card_eq_of_mvpoly_laurent_lem ha hu hP
    refine ⟨F, ?_, hsub _ _ hu, aux_sym_6589, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
    rw [hcard, h_step_49716]
    simp
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hy, aux_sym_8976⟩ := ih (by omega)
    obtain ⟨P, hP⟩ := (hC.low n (by omega)).2
    obtain ⟨F', h_step_24792, hsub, aux_sym_6589⟩ := F.card_eq_of_mvpoly_laurent_lem ha hu hP
    refine ⟨F', ?_, hsub _ _ hu, hsub _ _ hy, fun h hh => ?_⟩
    · rw [h_step_24792, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · exact hsub _ _ (aux_sym_8976 h hh)
      · exact aux_sym_6589

private lemma card_le_lem_197 {g : ℕ} (C : AuxStruct209 L g) (hg : 0 < g) (hC : C.aux_decl_562) :
    ∀ n ≤ 2 * g, ∃ F : AuxNs6765 L, Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ n ∧
      F.auxDef_76 (2 * g : ℕ) (C.f (2 * g)) ∧ (∀ h < 2 * g, F.auxDef_76 (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h)) ∧
      ∀ j, 2 * g + 1 ≤ j → j ≤ 2 * g + 1 + n → F.auxDef_76 j (C.f j) := by
  have aux_sym_8976 := card_le_lem_184 C hg hC (2 * g) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F, hcard, hu, hy, hl⟩ := aux_sym_8976
    refine ⟨F, by simpa using hcard, hu, hl, fun j hj hj' => ?_⟩
    obtain rfl : j = 2 * g + 1 := by omega
    exact hy
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hl, hc⟩ := ih (by omega)
    have hj : 2 * g + 1 + n ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
    obtain ⟨P, hP⟩ := (hC.chain _ hj).2
    obtain ⟨F', h_step_24792, hsub, aux_sym_6589⟩ :=
      F.card_eq_of_mvpoly_laurent_lem (by omega) (hc (2 * g + 1 + n) (by omega) le_rfl) hP
    refine ⟨F', ?_, hsub _ _ hu, fun h hh => hsub _ _ (hl h hh), fun j hj1 hj2 => ?_⟩
    · rw [h_step_24792, pow_succ (4 * g) n, ← mul_assoc]
      exact Nat.mul_le_mul hcard (by omega)
    · rcases Nat.lt_or_ge j (2 * g + 1 + n + 1) with h | h
      · exact hsub _ _ (hc j hj1 (by omega))
      · obtain rfl : j = 2 * g + 1 + n + 1 := by omega
        exact aux_sym_6589

private lemma card_le_lem_318 {g : ℕ} (C : AuxStruct209 L g) (hg : 0 < g) (hC : C.aux_decl_562) :
    ∃ F : AuxNs6765 L, Fintype.card F.ι ≤ (4 * g) ^ (4 * g + 1) ∧
      ∀ l ≤ 8 * g + 2, F.auxDef_76 (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
  obtain ⟨F, hcard, hu, hl, hc⟩ := card_le_lem_197 C hg hC (2 * g) le_rfl
  have hle : ∀ d, d ≤ 4 * g + 1 → ∀ l, ((d : ℕ) : ℤ) ≤ ((4 * g + 1 + 2 * g * l : ℕ) : ℤ) :=
    fun d hd l => Nat.cast_le.2 (le_trans hd (Nat.le_add_right _ _))
  have key : ∀ l, F.auxDef_76 (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    by_cases h1 : l < 2 * g
    · have := AuxNs951.aux_sym_60 (hl l h1) (hc (2 * g + 1) le_rfl (by omega))
      rw [add_sub_cancel_left] at this
      exact AuxNs951.mono (hle _ (by omega) l) this
    by_cases h2 : l = 2 * g
    · subst h2
      exact AuxNs951.mono (hle _ (by omega) _) hu
    by_cases h3 : l ≤ 4 * g + 1
    · exact AuxNs951.mono (hle _ h3 l) (hc l (by omega) (by omega))
    rw [hC.high l (by omega)]
    have aux_sym_8200 : F.auxDef_76 (4 * g + 1 + 2 * g * l : ℕ) (C.f (2 * g) * C.f (l - 2 * g)) := by
      refine AuxNs951.mono ?_ (AuxNs951.mul F.fld_1979 hu (ih _ (by omega)))
      have h4 : 2 * g * (l - 2 * g) + 2 * g ≤ 2 * g * l := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 (by omega)
    refine AuxNs951.aux_sym_60 aux_sym_8200 (AuxNs951.aux_sym_39 _ _ fun k hk => AuxNs951.smul _ ?_)
    have hk' : k < l := Finset.mem_range.1 hk
    refine AuxNs951.mono (Nat.cast_le.2 ?_) (ih k hk')
    have : 2 * g * k ≤ 2 * g * l := Nat.mul_le_mul_left _ hk'.le
    omega
  refine ⟨F, ?_, fun l _ => key l⟩
  calc Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) := hcard
    _ ≤ (4 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4 * g) ^ (4 * g + 1) := by
      rw [← pow_add]
      congr 1
      omega

private lemma aux_le_lem_5961 {g N : ℕ} (hN : N ≤ (4 * g) ^ (4 * g + 1)) :
    N * (4 * g + 2) ^ 2 ≤ ex (ex (4 * g)) := by
  have hE : ∀ k, 1 ≤ k → k ≤ 4 * g + 2 → (4 * g + 2) ^ k ≤ ex (4 * g) := fun k hk hk' => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : N ≤ ex (4 * g) :=
    hN.trans ((Nat.pow_le_pow_left (by omega) _).trans (hE _ (by omega) (by omega)))
  have h2 : (4 * g + 2) ^ 2 ≤ ex (4 * g) := hE 2 (by omega) (by omega)
  calc N * (4 * g + 2) ^ 2 ≤ ex (4 * g) * ex (4 * g) := Nat.mul_le_mul h1 h2
    _ ≤ (ex (4 * g) + 2) ^ 2 := by nlinarith
    _ ≤ ex (ex (4 * g)) := by
      unfold ex
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_lem_30886 : AuxNs1088 := by
  intro aux_sym_6647 L _ g C hg hC i hi j hj
  obtain ⟨F, hcard, hf⟩ := card_le_lem_318 C hg hC
  have h_step_12352 : F.auxDef_76 ((4 * g + 2) ^ 2 : ℕ) (C.aux_sym_5108 i j) := by
    unfold AuxStruct209.aux_sym_5108
    refine AuxNs951.aux_sym_60 ?_ (AuxNs951.aux_sym_39 _ _ fun l hl => AuxNs951.smul _ ?_)
    · refine AuxNs951.mono ?_ (AuxNs951.mul F.fld_1979 (hf i (by omega)) (hf j (by omega)))
      push_cast
      nlinarith
    · have hl' : l ≤ 8 * g + 2 := by simp at hl; omega
      refine AuxNs951.mono ?_ (hf      l hl')
      push_cast
      nlinarith
  have hmul : ∀ k, AuxNs951 F.m F.w (F.w k + (4 * g + 2) ^ 2 : ℕ) (C.aux_sym_5108 i j * F.m k) := by
    intro k
    refine AuxNs951.mono ?_ (AuxNs951.mul F.fld_1979 h_step_12352 (aux_lem_22686 k))
    push_cast
    omega
  choose A hA h_step_29732 using hmul
  have aux_sym_8036 : ∃ k, F.m k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨c, hc, -⟩ := F.one_mem
    simp [hcon] at hc
  have key := aux_sym_6647 L F.ι F.m F.w (C.aux_sym_5108 i j) ((4 * g + 2) ^ 2) (Matrix.of A) aux_sym_8036
    (fun k => by simpa using hA k) (fun k l n hn => by
      have := h_step_29732 k l n (by simpa using hn)
      push_cast at this ⊢
      omega)
  calc (C.aux_sym_5108 i j).order ≤ (Fintype.card F.ι * (4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast key
    _ ≤ (ex (ex (4 * g)) : ℕ) := by exact_mod_cast aux_le_lem_5961 hcard

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
