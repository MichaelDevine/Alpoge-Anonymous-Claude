import Proofs.MvPolynomial.MvpolyRingHomAlgHom22

set_option linter.unusedSectionVars false

namespace aux_sym_9224

open aux_sym_9224.K MvPolynomial

variable [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] {R : Type} [CommRing R] [Algebra R aux_sym_4014] [aux_sym_8072 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

open Classical in
noncomputable def aux_sym_10669 (x : aux_sym_4014 × List ℤ) : aux_sym_924 :=
  if h : IsIntegral ℤ x.1 ∧ x.1 ^ x.2.length + AuxNs3469.ev (x.2.map fun n : ℤ => (n : aux_sym_4014)) x.1 = 0 then
    ⟨x.1, h.1⟩ else 0

theorem aux_lem_2378 : Function.Surjective aux_sym_10669 := by
  rintro ⟨z, g, hg, hz⟩
  have e : AuxNs3469.aux_sym_5331 ((List.range g.natDegree).map g.coeff) + Polynomial.X ^ g.natDegree = g := by
    ext i
    rw [Polynomial.coeff_add, AuxNs3469.coeff_lem_57, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with h | rfl | h
    · simp [h, h.ne]
    · simp [hg.coeff_natDegree]
    · simp [h.ne', h.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine ⟨(z, (List.range g.natDegree).map g.coeff), dif_pos ⟨⟨g, hg, hz⟩, ?_⟩⟩
  rw [← Polynomial.aeval_def, ← e, map_add, AuxNs3469.aeval_lem_42, map_pow, Polynomial.aeval_X] at hz
  simpa only [List.length_map, List.length_range, add_comm] using hz

theorem alg_hom_computable_lem : Computable fun x => algebraMap aux_sym_924 aux_sym_4014 (aux_sym_10669 x) := by
  have t : ComputablePred fun x : aux_sym_4014 × List ℤ =>
      x.1 ^ x.2.length + AuxNs3469.ev (x.2.map fun n : ℤ => (n : aux_sym_4014)) x.1 = 0 := by
    unfold AuxNs3469.ev
    exact aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)
  obtain ⟨D, t'⟩ := id t
  refine (aux_sym_7783.aux_lem_591 t Computable.fst (Computable.const 0)).of_eq fun x => ?_
  unfold aux_sym_10669
  split_ifs with h h' h'
  · rfl
  · refine absurd ⟨⟨Polynomial.X ^ x.2.length + AuxNs3469.aux_sym_5331 x.2, ?_, ?_⟩, h⟩ h'
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
      rw [AuxNs3469.coeff_lem_57, List.getD_eq_default _ _ hm]
    · rwa [← Polynomial.aeval_def, map_add, AuxNs3469.aeval_lem_42, map_pow, Polynomial.aeval_X]
  · exact absurd h'.2 h
  · rfl

noncomputable instance : aux_sym_8072 aux_sym_924 where
  aux_sym_7769 n := aux_sym_10669 ((Encodable.decode n).getD (0, []))
  surj x := let ⟨y, h⟩ := aux_lem_2378 x; ⟨Encodable.encode y, by simpa using h⟩
  comp := alg_hom_computable_lem.comp (Computable.option_getD Computable.decode (Computable.const _))
  inj := Subtype.val_injective

variable {F G : A → ∀ i, (ℕ → Ω i) → Ω i} {P Q : A → ∀ i, (ℕ → Ω i) → Prop}

theorem aux_sym_1065.aux_sym_353 {n : A → ℕ} (h : Computable n) : aux_sym_1065 e fun a _ v => v (n a) :=
  ⟨fun a => .var (2 * n a), aux_sym_7783.computable_lem_5 (Computable.const 0) (aux_sym_7783.mul (Computable.const 2) h),
    fun _ _ _ => by simp [aux_sym_170.eval, aux_decl_410]⟩

theorem aux_sym_1065.aux_lem_439 (h : aux_sym_1065 e F) (k : ∀ a i v, F a i v = G a i v) : aux_sym_1065 e G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem aux_sym_1065.comp (h : aux_sym_1065 e F) {g : B → A} (hg : Computable g) : aux_sym_1065 e fun b i v => F (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem aux_sym_1065.aux_sym_2745 {c : A → R} (h : Computable fun a => algebraMap R aux_sym_4014 (c a)) :
    aux_sym_1065 e fun a i (_ : ℕ → Ω i) => e i (c a) := by
  obtain ⟨k, k₁, k₂⟩ := AuxNs3469.computable_lem_572
    (r := fun x : A × ℕ => algebraMap R aux_sym_4014 (aux_sym_7769 x.2) = algebraMap R aux_sym_4014 (c x.1))
    (aux_sym_7783.aux_eq_lem_7371 (aux_sym_8072.comp.comp Computable.snd) (h.comp Computable.fst)).to_re
    fun a => (aux_sym_8072.surj (c a)).imp fun _ q => congrArg _ q
  refine ⟨fun a => .var (2 * k a + 1), aux_sym_7783.computable_lem_5 (Computable.const 0)
    (aux_sym_7783.add (aux_sym_7783.mul (Computable.const 2) k₁) (Computable.const 1)), fun a i v => ?_⟩
  rw [aux_sym_170.eval, aux_decl_410, if_neg (by omega), show (2 * k a + 1) / 2 = k a by omega, aux_sym_8072.inj (k₂ a)]

theorem aux_sym_1065.aux_sym_121 {n : A → ℕ} (h : Computable n) : aux_sym_1065 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ⟨fun a => .nat (n a), aux_sym_7783.computable_lem_5 (Computable.const 1) h, fun _ _ _ => rfl⟩

theorem aux_sym_1065.aux_sym_256 : aux_sym_1065 e fun (_ : A) i (_ : ℕ → Ω i) => (0 : Ω i) :=
  (aux_sym_1065.aux_sym_121 (Computable.const 0)).aux_lem_439 fun _ _ _ => Nat.cast_zero

theorem aux_sym_1065.aux_sym_62 : aux_sym_1065 e fun (_ : A) i (_ : ℕ → Ω i) => (1 : Ω i) :=
  (aux_sym_1065.aux_sym_121 (Computable.const 1)).aux_lem_439 fun _ _ _ => Nat.cast_one

theorem aux_sym_1065.aux_decl_223 (n : ℕ) [n.AtLeastTwo] :
    aux_sym_1065 e fun (_ : A) i (_ : ℕ → Ω i) => (OfNat.ofNat n : Ω i) :=
  (aux_sym_1065.aux_sym_121 (Computable.const n)).aux_lem_439 fun _ _ _ => Nat.cast_ofNat

theorem aux_sym_1065.add (h : aux_sym_1065 e F) (k : aux_sym_1065 e G) : aux_sym_1065 e fun a i v => F a i v + G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .add (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 2) (aux_sym_7783.computable_lem_5 ht hs),
    fun a i v => by simp only [h, k, aux_sym_170.eval]⟩

theorem aux_sym_1065.mul (h : aux_sym_1065 e F) (k : aux_sym_1065 e G) : aux_sym_1065 e fun a i v => F a i v * G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .mul (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 3) (aux_sym_7783.computable_lem_5 ht hs),
    fun a i v => by simp only [h, k, aux_sym_170.eval]⟩

theorem aux_sym_1065.aux_sym_191 (h : aux_sym_1065 e F) : aux_sym_1065 e fun a i v => -F a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), aux_sym_7783.computable_lem_5 (Computable.const 4) ht,
    fun a i v => by simp only [h, aux_sym_170.eval]⟩

theorem aux_sym_1065.aux_decl_130 (h : aux_sym_1065 e F) : aux_sym_1065 e fun a i v => (F a i v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), aux_sym_7783.computable_lem_5 (Computable.const 5) ht,
    fun a i v => by simp only [h, aux_sym_170.eval]⟩

theorem aux_sym_1065.aux_sym_60 (h : aux_sym_1065 e F) (k : aux_sym_1065 e G) : aux_sym_1065 e fun a i v => F a i v - G a i v :=
  (h.add k.aux_sym_191).aux_lem_439 fun _ _ _ => (sub_eq_add_neg _ _).symm

theorem aux_sym_1065.aux_decl_448 (h : aux_sym_1065 e F) (k : aux_sym_1065 e G) : aux_sym_1065 e fun a i v => F a i v / G a i v :=
  (h.mul k.aux_decl_130).aux_lem_439 fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem aux_sym_1065.int {n : A → ℤ} (h : Computable n) : aux_sym_1065 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ((aux_sym_1065.aux_sym_121 (aux_sym_7783.aux_decl_85 h)).aux_sym_60 (aux_sym_1065.aux_sym_121 (aux_sym_7783.aux_decl_85 (aux_sym_7783.computable_lem_314 h)))).aux_lem_439 fun a i _ => by
    have := congrArg (Int.cast : ℤ → Ω i) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem aux_sym_1065.aux_lem_591 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : aux_sym_1065 e F) (k : aux_sym_1065 e G) :
    aux_sym_1065 e fun a i v => if q a then F a i v else G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => if q a then t a else s a, (aux_sym_7783.aux_lem_591 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a i v => by beta_reduce; split_ifs <;> simp only [h, k]⟩

theorem aux_sym_1065.sum_of_computable_list_lem {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : aux_sym_1065 e F) {l : A → List B}
    (hl : Computable l) : aux_sym_1065 e fun a i v => ((l a).map fun b => F (a, b) i v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_170.nat 0).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 2) (aux_sym_7783.computable_lem_5
        (ht.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_170.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem aux_sym_1065.aux_sym_381 {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : aux_sym_1065 e F) {l : A → List B}
    (hl : Computable l) : aux_sym_1065 e fun a i v => ((l a).map fun b => F (a, b) i v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_170.nat 1).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 3) (aux_sym_7783.computable_lem_5
        (ht.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_170.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem aux_sym_1065.pow (h : aux_sym_1065 e F) {n : A → ℕ} (hn : Computable n) : aux_sym_1065 e fun a i v => F a i v ^ n a :=
  (aux_sym_1065.aux_sym_381 (h.comp (Computable.fst (β := ℕ))) (aux_sym_7783.aux_lem_230 hn)).aux_lem_439 fun _ _ _ => by simp

theorem aux_sym_1065.finset_sum_mem_of_computable_lem {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : aux_sym_1065 e F) {n : A → ℕ}
    (hn : Computable n) : aux_sym_1065 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  (aux_sym_1065.sum_of_computable_list_lem h (aux_sym_7783.aux_lem_230 hn)).aux_lem_439 fun _ _ _ => rfl

theorem aux_sym_1065.finset_prod_mem_of_computable_lem {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : aux_sym_1065 e F) {n : A → ℕ}
    (hn : Computable n) : aux_sym_1065 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  (aux_sym_1065.aux_sym_381 h (aux_sym_7783.aux_lem_230 hn)).aux_lem_439 fun _ _ _ => rfl

theorem aux_sym_1065.sum_aux_6 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, aux_sym_1065 e (F k)) :
    aux_sym_1065 e fun a i v => ∑ k, F k a i v := by
  suffices ∀ s : Finset κ, aux_sym_1065 e fun a i v => ∑ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_1065.aux_sym_256
  | cons k s hk ih => exact ((h k).add ih).aux_lem_439 fun _ _ _ => by rw [Finset.sum_cons]

theorem aux_sym_1065.prod_lem_30 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, aux_sym_1065 e (F k)) :
    aux_sym_1065 e fun a i v => ∏ k, F k a i v := by
  suffices ∀ s : Finset κ, aux_sym_1065 e fun a i v => ∏ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_1065.aux_sym_62
  | cons k s hk ih => exact ((h k).mul ih).aux_lem_439 fun _ _ _ => by rw [Finset.prod_cons]

theorem aux_sym_1065.eq (h : aux_sym_1065 e F) (k : aux_sym_1065 e G) : aux_sym_2504 e fun a i v => F a i v = G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .eq (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 0) (aux_sym_7783.computable_lem_5 ht hs),
    fun a i v => by simp only [h, k, aux_sym_7387.AuxNs1608]⟩

theorem aux_sym_2504.congr (h : aux_sym_2504 e P) (k : ∀ a i v, P a i v ↔ Q a i v) : aux_sym_2504 e Q := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem aux_sym_2504.comp (h : aux_sym_2504 e P) {g : B → A} (hg : Computable g) : aux_sym_2504 e fun b i v => P (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem aux_sym_2504.aux_lem_478 {q : A → Prop} (hq : ComputablePred q) : aux_sym_2504 e fun a i (_ : ℕ → Ω i) => q a := by
  obtain ⟨D, -⟩ := id hq
  exact ((aux_sym_1065.aux_lem_591 hq aux_sym_1065.aux_sym_256 aux_sym_1065.aux_sym_62).eq aux_sym_1065.aux_sym_256).congr fun a i v => by
    split_ifs with h <;> simp [h]

theorem aux_sym_2504.aux_decl_456 (q : Prop) [Decidable q] : aux_sym_2504 e fun (_ : A) i (_ : ℕ → Ω i) => q := by
  rename_i D
  cases D with
  | isTrue h => exact (aux_sym_1065.aux_sym_256.eq aux_sym_1065.aux_sym_256).congr fun _ _ _ => by simp [h]
  | isFalse h => exact (aux_sym_1065.aux_sym_62.eq aux_sym_1065.aux_sym_256).congr fun _ _ _ => by simp [h]

theorem aux_sym_2504.aux_decl_246 (h : aux_sym_2504 e P) : aux_sym_2504 e fun a i v => ¬ P a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .not (t a), aux_sym_7783.computable_lem_5 (Computable.const 3) ht,
    fun a i v => by simp only [h, aux_sym_7387.AuxNs1608]⟩

theorem aux_sym_2504.aux_decl_400 (h : aux_sym_2504 e P) (k : aux_sym_2504 e Q) : aux_sym_2504 e fun a i v => P a i v ∧ Q a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .and (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5 ht hs),
    fun a i v => by simp only [h, k, aux_sym_7387.AuxNs1608]⟩

theorem aux_sym_2504.aux_lem_284 (h : aux_sym_2504 e P) (k : aux_sym_2504 e Q) : aux_sym_2504 e fun a i v => P a i v ∨ Q a i v :=
  (h.aux_decl_246.aux_decl_400 k.aux_decl_246).aux_decl_246.congr fun _ _ _ => by tauto

theorem aux_sym_2504.aux_lem_508 (h : aux_sym_2504 e P) (k : aux_sym_2504 e Q) : aux_sym_2504 e fun a i v => P a i v → Q a i v :=
  (h.aux_decl_400 k.aux_decl_246).aux_decl_246.congr fun _ _ _ => by tauto

theorem aux_sym_2504.iff (h : aux_sym_2504 e P) (k : aux_sym_2504 e Q) : aux_sym_2504 e fun a i v => P a i v ↔ Q a i v :=
  ((h.aux_lem_508 k).aux_decl_400 (k.aux_lem_508 h)).congr fun _ _ _ => by tauto

theorem aux_sym_2504.mem_of_computable_list_lem_5 {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : aux_sym_2504 e P) {l : A → List B}
    (hl : Computable l) : aux_sym_2504 e fun a i v => ∀ b ∈ l a, P (a, b) i v := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (t (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (t (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_7387.eq (.nat 0) (.nat 0)).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5
        (ht.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_7387.AuxNs1608]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem aux_sym_2504.mem_of_computable_list_lem_2 {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : aux_sym_2504 e P) {l : A → List B}
    (hl : Computable l) : aux_sym_2504 e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  (h.aux_decl_246.mem_of_computable_list_lem_5 hl).aux_decl_246.congr fun _ _ _ => by simp

theorem aux_sym_2504.lt_of_computable_lem_3 {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : aux_sym_2504 e P) {n : A → ℕ}
    (hn : Computable n) : aux_sym_2504 e fun a i v => ∀ k < n a, P (a, k) i v :=
  (h.mem_of_computable_list_lem_5 (aux_sym_7783.aux_lem_230 hn)).congr fun _ _ _ => by simp

theorem aux_sym_2504.lt_of_computable_lem_6 {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : aux_sym_2504 e P) {n : A → ℕ}
    (hn : Computable n) : aux_sym_2504 e fun a i v => ∃ k < n a, P (a, k) i v :=
  (h.mem_of_computable_list_lem_2 (aux_sym_7783.aux_lem_230 hn)).congr fun _ _ _ => by simp

theorem aux_sym_2504.aux_lem_11152 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, aux_sym_2504 e (P k)) :
    aux_sym_2504 e fun a i v => ∀ k, P k a i v := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, aux_sym_2504 e fun a i v => ∀ k ∈ s, P k a i v from
    (this Finset.univ).congr fun _ _ _ => by simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (aux_sym_1065.aux_sym_256.eq aux_sym_1065.aux_sym_256).congr fun _ _ _ => by simp
  | cons k s _ ih => exact ((h k).aux_decl_400 ih).congr fun _ _ _ => by simp

theorem aux_sym_2504.aux_exists_lem_79 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, aux_sym_2504 e (P k)) :
    aux_sym_2504 e fun a i v => ∃ k, P k a i v :=
  (aux_sym_2504.aux_lem_11152 fun k => (h k).aux_decl_246).aux_decl_246.congr fun _ _ _ => by simp

omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] in
theorem computable_iff_lem_5 {φ : A → aux_sym_7387} (hφ : Computable fun a => (φ a).aux_sym_293) {g : A × ℕ → ℕ}
    (hg : Computable g) : ∃ ψ : A → aux_sym_7387, Computable (fun a => (ψ a).aux_sym_293) ∧
      ∀ a {K : Type} [Field K] (w : ℕ → K),
        (ψ a).AuxNs1608 ∅ ∅ w ↔ (φ a).AuxNs1608 ∅ ∅ fun j => w (g (a, j)) :=
  ⟨fun a => .aux_sym_9758 ((List.range ((φ a).aux_sym_293 + 1)).map fun j => g (a, j)) (φ a),
    aux_sym_7783.computable_lem_5 (Computable.const 6) (aux_sym_7783.computable_lem_5 (aux_sym_7783.aux_decl_126
      (aux_sym_7783.map (aux_sym_7783.aux_lem_230 (aux_sym_7783.aux_decl_289 hφ)) (h := fun a j => g (a, j)) hg)) hφ),
    fun a _ _ w => by
      simp only [aux_sym_7387.AuxNs1608]
      exact AuxNs3466.aux_iff_lem_1571 _ fun j hj => by simp [Nat.lt_succ_of_le hj]⟩

omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] in
theorem list_iff_lem_9 {K : Type} [Field K] (n : ℕ) (φ : aux_sym_7387) (v : ℕ → K) :
    (aux_sym_7387.ex^[n] φ).AuxNs1608 ∅ ∅ v ↔ ∃ w : List K, w.length = n ∧ φ.AuxNs1608 ∅ ∅ (aux_sym_387 w v) := by
  induction n generalizing φ with
  | zero => simp [aux_eq_lem_1380]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [eq_of_list_lem_134]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [eq_of_list_lem_134] at hx⟩

theorem aux_sym_2504.aux_sym_363 {e : ∀ i, aux_sym_4014 →+* Ω i} (h : aux_sym_2504 (fun i => (e i).comp (algebraMap R aux_sym_4014)) P) : aux_sym_2504 e P := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := computable_iff_lem_5 hφ (g := fun x => if x.2 % 2 = 0 then x.2 else
      2 * Encodable.encode (algebraMap R aux_sym_4014 (aux_sym_7769 (x.2 / 2))) + 1)
    (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) Computable.snd (aux_sym_7783.add (aux_sym_7783.mul (Computable.const 2)
      (aux_sym_7783.aux_decl_126 (aux_sym_8072.comp.comp (by fun_prop)))) (Computable.const 1)))
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0
  · simp only [aux_decl_410, c, if_true]
  · simp only [aux_decl_410, c, if_false]
    rw [if_neg (by omega), Nat.mul_add_div two_pos]
    simp [aux_sym_7769]

theorem aux_sym_2504.pull {J : Type 1} (h : aux_sym_2504 e P) (s : J → I) :
    aux_sym_2504 (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a j v => h a (s j) v⟩

theorem aux_sym_2504.aux_sym_9758 (h : aux_sym_2504 e P) {g : A × ℕ → ℕ} (hg : Computable g) :
    aux_sym_2504 e fun a i v => P a i fun k => v (g (a, k)) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := computable_iff_lem_5 hφ
    (g := fun x => if x.2 % 2 = 0 then 2 * g (x.1, x.2 / 2) else x.2)
    (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop))
      (aux_sym_7783.mul (Computable.const 2) (hg.comp (by fun_prop))) Computable.snd)
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  beta_reduce
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0 <;> simp [aux_decl_410, c]

theorem aux_sym_2504.list_eq_of_computable_lem_2 (h : aux_sym_2504 e P) {n : A → ℕ} (hn : Computable n) :
    aux_sym_2504 e fun a i v => ∃ w : List (Ω i), w.length = n a ∧ P a i (aux_sym_387 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := computable_iff_lem_5 hφ (g := fun x => if x.2 % 2 = 0 then
      if x.2 / 2 < n x.1 then x.2 / 2 else n x.1 + 2 * (x.2 / 2 - n x.1) else n x.1 + x.2)
    (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop))
      (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_lem_30804 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))
  refine ⟨fun a => aux_sym_7387.ex^[n a] (ψ a), (aux_sym_7783.iterate (h := fun _ c => Nat.pair 5 c)
    (aux_sym_7783.computable_lem_5 (Computable.const 5) Computable.snd) hn h₁).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction n a with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, aux_sym_7387.aux_sym_293]
  · beta_reduce
    rw [list_iff_lem_9]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [h, h₂]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    by_cases c : j % 2 = 0
    · by_cases d : j / 2 < n a
      · simp only [c, d, if_true]
        rw [aux_decl_410, if_pos c, eq_of_list_lem_100 _ (hw ▸ d), eq_of_list_lem_100 _ (hw ▸ d)]
      · simp only [c, d, if_true, if_false]
        rw [aux_eq_lem_5425 hw, aux_decl_410, if_pos c, aux_decl_410, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos,
          ← aux_eq_lem_5425 hw v, Nat.add_sub_cancel' (not_lt.1 d)]
    · simp only [c, if_false]
      rw [aux_eq_lem_5425 hw, aux_decl_410, if_neg c, aux_decl_410, if_neg c]

theorem aux_sym_2504.list_eq_of_computable_lem_3 (h : aux_sym_2504 e P) {n : A → ℕ} (hn : Computable n) :
    aux_sym_2504 e fun a i v => ∀ w : List (Ω i), w.length = n a → P a i (aux_sym_387 w v) :=
  (h.aux_decl_246.list_eq_of_computable_lem_2 hn).aux_decl_246.congr fun _ _ _ => by simp

end aux_sym_9224
