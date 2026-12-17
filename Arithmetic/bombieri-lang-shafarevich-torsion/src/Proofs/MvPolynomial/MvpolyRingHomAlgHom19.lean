import Proofs.MvPolynomial.MvpolyPolyRingHom34

set_option linter.unusedSectionVars false

namespace aux_sym_9224

open aux_sym_9224.K MvPolynomial

variable [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] {R : Type} [CommRing R] [Algebra R aux_sym_4014] [aux_sym_8072 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {F G : A → ∀ i, (ι → Ω i) → Ω i} {P Q : A → ∀ i, (ι → Ω i) → Prop}

theorem aux_sym_2464.aux_sym_353 (k : ι) : aux_sym_2464 e fun (_ : A) _ x => x k :=
  fun n => aux_sym_1065.aux_sym_353 (Computable.const (n k))

theorem aux_sym_2464.aux_lem_439 (h : aux_sym_2464 e F) (k : ∀ a i v, F a i v = G a i v) : aux_sym_2464 e G :=
  fun n => (h n).aux_lem_439 fun _ _ _ => k _ _ _

theorem aux_sym_2464.comp (h : aux_sym_2464 e F) {g : B → A} (hg : Computable g) : aux_sym_2464 e fun b i v => F (g b) i v :=
  fun n => (h n).comp hg

theorem aux_sym_2464.aux_sym_2745 {c : A → R} (h : Computable fun a => algebraMap R aux_sym_4014 (c a)) :
    aux_sym_2464 e fun a i (_ : ι → Ω i) => e i (c a) :=
  fun _ => aux_sym_1065.aux_sym_2745 h

theorem aux_sym_2464.aux_sym_121 {n : A → ℕ} (h : Computable n) : aux_sym_2464 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => aux_sym_1065.aux_sym_121 h

theorem aux_sym_2464.int {n : A → ℤ} (h : Computable n) : aux_sym_2464 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => aux_sym_1065.int h

theorem aux_sym_2464.aux_sym_256 : aux_sym_2464 e fun (_ : A) i (_ : ι → Ω i) => (0 : Ω i) :=
  fun _ => aux_sym_1065.aux_sym_256

theorem aux_sym_2464.aux_sym_62 : aux_sym_2464 e fun (_ : A) i (_ : ι → Ω i) => (1 : Ω i) :=
  fun _ => aux_sym_1065.aux_sym_62

theorem aux_sym_2464.aux_decl_223 (n : ℕ) [n.AtLeastTwo] :
    aux_sym_2464 e fun (_ : A) i (_ : ι → Ω i) => (OfNat.ofNat n : Ω i) :=
  fun _ => aux_sym_1065.aux_decl_223 _

theorem aux_sym_2464.add (h : aux_sym_2464 e F) (k : aux_sym_2464 e G) : aux_sym_2464 e fun a i v => F a i v + G a i v :=
  fun n => (h n).add (k n)

theorem aux_sym_2464.mul (h : aux_sym_2464 e F) (k : aux_sym_2464 e G) : aux_sym_2464 e fun a i v => F a i v * G a i v :=
  fun n => (h n).mul (k n)

theorem aux_sym_2464.aux_sym_60 (h : aux_sym_2464 e F) (k : aux_sym_2464 e G) : aux_sym_2464 e fun a i v => F a i v - G a i v :=
  fun n => (h n).aux_sym_60 (k n)

theorem aux_sym_2464.aux_decl_448 (h : aux_sym_2464 e F) (k : aux_sym_2464 e G) : aux_sym_2464 e fun a i v => F a i v / G a i v :=
  fun n => (h n).aux_decl_448 (k n)

theorem aux_sym_2464.aux_sym_191 (h : aux_sym_2464 e F) : aux_sym_2464 e fun a i v => -F a i v :=
  fun n => (h n).aux_sym_191

theorem aux_sym_2464.aux_decl_130 (h : aux_sym_2464 e F) : aux_sym_2464 e fun a i v => (F a i v)⁻¹ :=
  fun n => (h n).aux_decl_130

theorem aux_sym_2464.pow (h : aux_sym_2464 e F) {n : A → ℕ} (hn : Computable n) : aux_sym_2464 e fun a i v => F a i v ^ n a :=
  fun m => (h m).pow hn

theorem aux_sym_2464.aux_lem_591 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : aux_sym_2464 e F) (k : aux_sym_2464 e G) :
    aux_sym_2464 e fun a i v => if q a then F a i v else G a i v :=
  fun n => aux_sym_1065.aux_lem_591 hq (h n) (k n)

theorem aux_sym_2464.sum_of_computable_list_lem {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : aux_sym_2464 e F) {l : A → List B}
    (hl : Computable l) : aux_sym_2464 e fun a i v => ((l a).map fun b => F (a, b) i v).sum :=
  fun n => (h n).sum_of_computable_list_lem hl

theorem aux_sym_2464.aux_sym_381 {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : aux_sym_2464 e F) {l : A → List B}
    (hl : Computable l) : aux_sym_2464 e fun a i v => ((l a).map fun b => F (a, b) i v).prod :=
  fun n => (h n).aux_sym_381 hl

theorem aux_sym_2464.finset_sum_mem_of_computable_lem {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : aux_sym_2464 e F) {n : A → ℕ}
    (hn : Computable n) : aux_sym_2464 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).finset_sum_mem_of_computable_lem hn

theorem aux_sym_2464.finset_prod_mem_of_computable_lem {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : aux_sym_2464 e F) {n : A → ℕ}
    (hn : Computable n) : aux_sym_2464 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).finset_prod_mem_of_computable_lem hn

theorem aux_sym_2464.sum_aux_6 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, aux_sym_2464 e (F k)) :
    aux_sym_2464 e fun a i v => ∑ k, F k a i v :=
  fun n => aux_sym_1065.sum_aux_6 fun k => h k n

theorem aux_sym_2464.prod_lem_30 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, aux_sym_2464 e (F k)) :
    aux_sym_2464 e fun a i v => ∏ k, F k a i v :=
  fun n => aux_sym_1065.prod_lem_30 fun k => h k n

theorem aux_sym_2464.eq (h : aux_sym_2464 e F) (k : aux_sym_2464 e G) : aux_sym_9950 e fun a i v => F a i v = G a i v :=
  fun n => (h n).eq (k n)

theorem aux_sym_9950.congr (h : aux_sym_9950 e P) (k : ∀ a i v, P a i v ↔ Q a i v) : aux_sym_9950 e Q :=
  fun n => (h n).congr fun _ _ _ => k _ _ _

theorem aux_sym_9950.comp (h : aux_sym_9950 e P) {g : B → A} (hg : Computable g) : aux_sym_9950 e fun b i v => P (g b) i v :=
  fun n => (h n).comp hg

theorem aux_sym_9950.aux_lem_478 {q : A → Prop} (hq : ComputablePred q) : aux_sym_9950 e fun a i (_ : ι → Ω i) => q a :=
  fun _ => aux_sym_2504.aux_lem_478 hq

theorem aux_sym_9950.aux_decl_456 (q : Prop) [Decidable q] : aux_sym_9950 e fun (_ : A) i (_ : ι → Ω i) => q :=
  fun _ => aux_sym_2504.aux_decl_456 q

theorem aux_sym_9950.aux_decl_246 (h : aux_sym_9950 e P) : aux_sym_9950 e fun a i v => ¬ P a i v :=
  fun n => (h n).aux_decl_246

theorem aux_sym_9950.aux_decl_400 (h : aux_sym_9950 e P) (k : aux_sym_9950 e Q) : aux_sym_9950 e fun a i v => P a i v ∧ Q a i v :=
  fun n => (h n).aux_decl_400 (k n)

theorem aux_sym_9950.aux_lem_284 (h : aux_sym_9950 e P) (k : aux_sym_9950 e Q) : aux_sym_9950 e fun a i v => P a i v ∨ Q a i v :=
  fun n => (h n).aux_lem_284 (k n)

theorem aux_sym_9950.aux_lem_508 (h : aux_sym_9950 e P) (k : aux_sym_9950 e Q) : aux_sym_9950 e fun a i v => P a i v → Q a i v :=
  fun n => (h n).aux_lem_508 (k n)

theorem aux_sym_9950.iff (h : aux_sym_9950 e P) (k : aux_sym_9950 e Q) : aux_sym_9950 e fun a i v => P a i v ↔ Q a i v :=
  fun n => (h n).iff (k n)

theorem aux_sym_9950.mem_of_computable_list_lem_5 {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : aux_sym_9950 e P) {l : A → List B}
    (hl : Computable l) : aux_sym_9950 e fun a i v => ∀ b ∈ l a, P (a, b) i v :=
  fun n => (h n).mem_of_computable_list_lem_5 hl

theorem aux_sym_9950.mem_of_computable_list_lem_2 {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : aux_sym_9950 e P) {l : A → List B}
    (hl : Computable l) : aux_sym_9950 e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  fun n => (h n).mem_of_computable_list_lem_2 hl

theorem aux_sym_9950.lt_of_computable_lem_3 {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : aux_sym_9950 e P) {n : A → ℕ}
    (hn : Computable n) : aux_sym_9950 e fun a i v => ∀ k < n a, P (a, k) i v :=
  fun m => (h m).lt_of_computable_lem_3 hn

theorem aux_sym_9950.lt_of_computable_lem_6 {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : aux_sym_9950 e P) {n : A → ℕ}
    (hn : Computable n) : aux_sym_9950 e fun a i v => ∃ k < n a, P (a, k) i v :=
  fun m => (h m).lt_of_computable_lem_6 hn

theorem aux_sym_9950.aux_lem_11152 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, aux_sym_9950 e (P k)) :
    aux_sym_9950 e fun a i v => ∀ k, P k a i v :=
  fun n => aux_sym_2504.aux_lem_11152 fun k => h k n

theorem aux_sym_9950.aux_exists_lem_79 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, aux_sym_9950 e (P k)) :
    aux_sym_9950 e fun a i v => ∃ k, P k a i v :=
  fun n => aux_sym_2504.aux_exists_lem_79 fun k => h k n

theorem aux_sym_9950.aux_sym_363 {e : ∀ i, aux_sym_4014 →+* Ω i} (h : aux_sym_9950 (fun i => (e i).comp (algebraMap R aux_sym_4014)) P) : aux_sym_9950 e P :=
  fun n => (h n).aux_sym_363

theorem aux_sym_9950.pull {J : Type 1} (h : aux_sym_9950 e P) (s : J → I) :
    aux_sym_9950 (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v :=
  fun n => (h n).pull s

theorem aux_sym_2464.aux_sym_89 (h : aux_sym_2464 e F) (s : ι → κ) : aux_sym_2464 e fun a i x => F a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem aux_sym_9950.aux_sym_89 (h : aux_sym_9950 e P) (s : ι → κ) : aux_sym_9950 e fun a i x => P a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem aux_sym_9950.aux_sym_53 [Finite ι] (h : aux_sym_9950 e P) {n : A → ι → ℕ} (hn : ∀ k, Computable (n · k)) :
    aux_sym_2504 e fun a i v => P a i fun k => v (n a k) := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ((h fun k => ε k).aux_sym_9758 (g := fun x => (List.ofFn fun j => n x.1 (ε.symm j)).getD x.2 0)
    (aux_sym_7783.computable_lem_2 (Computable.list_ofFn fun j => (hn _).comp Computable.fst) Computable.snd
      (Computable.const 0))).congr fun a i v => ?_
  simp

theorem aux_exists_lem_352 {r : ℕ} (ε : κ ≃ Fin r) {Q : A → ∀ i, (ℕ → Ω i) → (κ → Ω i) → Prop}
    (h : aux_sym_2504 e fun a i V => Q a i (fun j => V (r + j)) fun k => V (ε k)) :
    aux_sym_2504 e fun a i v => ∃ y, Q a i v y := by
  refine (h.list_eq_of_computable_lem_2 (Computable.const r)).congr fun a i v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, q⟩
    simp only [aux_eq_lem_5425 hw] at q
    exact ⟨_, q⟩
  · rintro ⟨y, q⟩
    have hw : (List.ofFn fun j => y (ε.symm j)).length = r := List.length_ofFn
    refine ⟨_, hw, ?_⟩
    simp only [aux_eq_lem_5425 hw]
    convert q using 2 with k
    rw [eq_of_list_lem_100 _ (hw.symm ▸ (ε k).2)]
    simp

theorem aux_sym_9950.ex [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : aux_sym_9950 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    aux_sym_9950 e fun a i x => ∃ y, P a i x y := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  exact fun n => aux_exists_lem_352 ε (Q := fun a i v y => P a i (fun k => v (n k)) y)
    (h (Sum.elim (fun k => r + n k) fun k => ε k))

theorem aux_sym_9950.all [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : aux_sym_9950 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    aux_sym_9950 e fun a i x => ∀ y, P a i x y :=
  (aux_sym_9950.ex (P := fun a i x y => ¬ P a i x y) h.aux_decl_246).aux_decl_246.congr fun _ _ _ => by simp

theorem aux_sym_9950.aux_sym_6604 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : aux_sym_9950 e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    aux_sym_9950 e fun a i x => ∃ y, P a i x y :=
  (aux_sym_9950.ex (κ := Unit) (P := fun a i x y => P a i x (y ()))
    (h.aux_sym_89 fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit))).congr fun _ _ _ =>
      ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun _ => y, q⟩⟩

theorem aux_sym_9950.of_option_lem_25 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : aux_sym_9950 e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    aux_sym_9950 e fun a i x => ∀ y, P a i x y :=
  (aux_sym_9950.aux_sym_6604 (P := fun a i x y => ¬ P a i x y) h.aux_decl_246).aux_decl_246.congr fun _ _ _ => by simp

theorem aux_sym_9950.aux_sym_3545 {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : aux_sym_9950 e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    aux_sym_9950 e fun a i x => ∃ y, P a i x y :=
  (aux_sym_9950.ex (κ := κ × κ') (P := fun a i x y => P a i x fun k l => y (k, l)) h).congr fun _ _ _ =>
    ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun z => y z.1 z.2, q⟩⟩

theorem aux_sym_9950.aux_lem_7542 {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : aux_sym_9950 e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    aux_sym_9950 e fun a i x => ∀ y, P a i x y :=
  (aux_sym_9950.aux_sym_3545 (P := fun a i x y => ¬ P a i x y) h.aux_decl_246).aux_decl_246.congr fun _ _ _ => by simp

theorem aux_sym_9950.subst [Finite ι] (h : aux_sym_9950 e P) {t : ι → A → ∀ i, (κ → Ω i) → Ω i} (ht : ∀ k, aux_sym_2464 e (t k)) :
    aux_sym_9950 e fun a i x => P a i fun k => t k a i x :=
  (aux_sym_9950.ex (P := fun a i x y => (∀ k, y k = t k a i x) ∧ P a i y)
    ((aux_sym_9950.aux_lem_11152 fun k => (aux_sym_2464.aux_sym_353 (Sum.inr k : κ ⊕ ι)).eq ((ht k).aux_sym_89 Sum.inl)).aux_decl_400
      (h.aux_sym_89 Sum.inr))).congr fun _ _ _ =>
    ⟨fun ⟨_, q, p⟩ => (funext q : _ = _) ▸ p, fun p => ⟨_, fun _ => rfl, p⟩⟩

theorem aux_sym_9950.fun [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i} (hs : ∀ k, aux_sym_2464 e fun a i x => s a i x k)
    (ht : ∀ k, aux_sym_2464 e fun a i x => t a i x k) : aux_sym_9950 e fun a i x => s a i x = t a i x :=
  (aux_sym_9950.aux_lem_11152 fun k => (hs k).eq (ht k)).congr fun _ _ _ => funext_iff.symm

theorem aux_sym_9950.aux_sym_317 [Finite κ] (s t : κ → ι) :
    aux_sym_9950 e fun (_ : A) _ x => (fun k => x (s k)) = fun k => x (t k) :=
  aux_sym_9950.fun (fun k => aux_sym_2464.aux_sym_353 (s k)) fun k => aux_sym_2464.aux_sym_353 (t k)

theorem aux_sym_9950.aux_lem_211 [Finite κ] (s : κ → ι) : aux_sym_9950 e fun (_ : A) _ x => (fun k => x (s k)) = 0 :=
  aux_sym_9950.fun (t := fun _ _ _ => 0) (fun k => aux_sym_2464.aux_sym_353 (s k)) fun _ => aux_sym_2464.aux_sym_256

theorem aux_sym_9950.aux_lem_538 [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i}
    (hs : ∀ k, aux_sym_2464 e fun a i x => s a i x k) (ht : ∀ k, aux_sym_2464 e fun a i x => t a i x k) :
    aux_sym_9950 e fun a i x => ∃ c : Ω i, s a i x = c • t a i x :=
  aux_sym_9950.aux_sym_6604 (P := fun a i x c => s a i x = c • t a i x)
    (aux_sym_9950.fun (fun k => (hs k).aux_sym_89 some) fun k => (aux_sym_2464.aux_sym_353 none).mul ((ht k).aux_sym_89 some))

omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] in
theorem aux_iff_lem_1541 {T : Type} (d : T) (S : Set T) (n : ℕ) :
    S.encard ≤ n ↔ ∃ W : ℕ → T, ∀ y ∈ S, ∃ j < n, y = W j := by
  constructor
  · intro h
    have f := Set.finite_of_encard_le_coe h
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, ← Finset.length_toList] at h
    refine ⟨fun j => f.toFinset.toList.getD j d, fun y hy => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (f.mem_toFinset.2 hy))
    exact ⟨j, hj.trans_le h, e.symm.trans (List.getD_eq_getElem _ _ hj).symm⟩
  · rintro ⟨W, h⟩
    refine (Set.encard_le_encard (t := W '' (Finset.range n : Set ℕ)) fun y hy => ?_).trans
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]))
    obtain ⟨j, hj, e⟩ := h y hy
    exact ⟨j, by simpa using hj, e.symm⟩

theorem aux_sym_9950.card [Finite ι] [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : aux_sym_9950 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k))
    {n : A → ℕ} (hn : Computable n) : aux_sym_9950 e fun a i x => {y | P a i x y}.encard ≤ n a := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  intro N
  have h1 : aux_sym_2504 e fun a i V => P a i (fun k => V (r + (n a * r + N k))) fun k => V (ε k) :=
    h.aux_sym_53 (n := fun a => Sum.elim (fun k => r + (n a * r + N k)) fun k => ε k) (by
      rintro (k | k)
      · exact aux_sym_7783.add (Computable.const _) (aux_sym_7783.add (aux_sym_7783.mul hn (Computable.const _))
          (Computable.const _))
      · exact Computable.const _)
  have h2 : aux_sym_2504 e fun a i V => ∃ j < n a, ∀ k, V (ε k) = V (r + (j * r + ε k)) :=
    aux_sym_2504.lt_of_computable_lem_6 (P := fun x i V => ∀ k, V (ε k) = V (r + (x.2 * r + ε k)))
      (aux_sym_2504.aux_lem_11152 fun k => (aux_sym_1065.aux_sym_353 (Computable.const _)).eq (aux_sym_1065.aux_sym_353 (aux_sym_7783.add (Computable.const _)
        (aux_sym_7783.add (aux_sym_7783.mul Computable.snd (Computable.const _)) (Computable.const _))))) hn
  have h3 := (aux_exists_lem_352 ε (Q := fun a i V y => ¬ (P a i (fun k => V (n a * r + N k)) y →
    ∃ j < n a, ∀ k, y k = V (j * r + ε k))) (h1.aux_lem_508 h2).aux_decl_246).aux_decl_246
  refine (h3.list_eq_of_computable_lem_2 (aux_sym_7783.mul hn (Computable.const r))).congr fun a i v => ?_
  refine Iff.trans ?_ (aux_iff_lem_1541 0 _ _).symm
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨w, hw, q⟩
    simp only [aux_eq_lem_5425 hw] at q
    exact ⟨fun j k => aux_sym_387 w v (j * r + ε k), fun y hy => (q y hy).imp fun j p => ⟨p.1, funext p.2⟩⟩
  · rintro ⟨W, q⟩
    let w := (List.range (n a * r)).map fun m =>
      if c : m % r < r then W (m / r) (ε.symm ⟨_, c⟩) else 0
    have hw : w.length = n a * r := by simp [w]
    refine ⟨w, hw, fun y hy => ?_⟩
    simp only [aux_eq_lem_5425 hw] at hy
    refine (q y hy).imp fun j p => ⟨p.1, fun k => ?_⟩
    have l := (ε k).2
    have m1 : (j * r + ε k) % r = ε k := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]
    have aux_sym_1112 : (j * r + ε k) / r = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
    rw [p.2, eq_of_list_lem_100 _ (by rw [hw]; nlinarith [p.1])]
    simp [w, m1, aux_sym_1112]

macro "tmn" : tactic => `(tactic| repeat' first
  | assumption | exact aux_sym_2464.aux_sym_353 _ | exact aux_sym_2464.aux_sym_256 | exact aux_sym_2464.aux_sym_62 | exact aux_sym_2464.aux_decl_223 _
  | refine aux_sym_2464.add ?_ ?_ | refine aux_sym_2464.aux_sym_60 ?_ ?_ | refine aux_sym_2464.mul ?_ ?_ | refine aux_sym_2464.aux_decl_448 ?_ ?_
  | refine aux_sym_2464.aux_sym_191 ?_ | refine aux_sym_2464.aux_decl_130 ?_ | refine aux_sym_2464.pow ?_ (Computable.const _)
  | refine aux_sym_2464.sum_aux_6 fun _ => ?_ | refine aux_sym_2464.prod_lem_30 fun _ => ?_)

macro "w919837" : tactic => `(tactic| repeat' first
  | assumption | exact aux_sym_9950.aux_sym_317 _ _ | exact aux_sym_9950.aux_lem_211 _
  | refine aux_sym_9950.aux_decl_246 ?_ | refine aux_sym_9950.aux_decl_400 ?_ ?_ | refine aux_sym_9950.aux_lem_284 ?_ ?_ | refine aux_sym_9950.iff ?_ ?_
  | refine aux_sym_9950.aux_lem_508 ?_ ?_ | refine aux_sym_9950.of_option_lem_25 ?_ | refine aux_sym_9950.aux_sym_6604 ?_ | refine aux_sym_9950.aux_lem_7542 ?_
  | refine aux_sym_9950.aux_sym_3545 ?_ | refine aux_sym_9950.all ?_ | refine aux_sym_9950.ex ?_
  | refine aux_sym_9950.aux_lem_11152 fun _ => ?_ | refine aux_sym_9950.aux_exists_lem_79 fun _ => ?_ | exact aux_sym_9950.aux_decl_456 _)

example : aux_sym_9950 e fun (_ : A) i (x : Fin 2 → Ω i) => ∀ y : Fin 2 → Ω i, y ≠ 0 → ∃ z : Fin 2 → Ω i,
    ∀ k : Fin 3, z = y ∨ (fun j => x j) = z ∧ k = 0 := by
  h_step_51823

end aux_sym_9224
