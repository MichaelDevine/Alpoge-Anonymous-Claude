import Proofs.MvPolynomial.MvpolyComplexComputableEq
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1379
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable

theorem AuxNs680.mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : AuxNs680 b R) (hb : b ≤ b') : AuxNs680 b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

def auxDef_13636 (AuxStruct292 : ℕ → ℕ) : Prop := ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
  (∀ a ∈ l, encode a ≤ b) → encode l ≤ AuxStruct292 b

theorem complex_list_lem_2 (V : Type) (p : Prop) :
    AuxNs680 (encode ([[(false, [])]] : List AuxNs44)) fun _ : V → ℂ => p := by
  by_cases hp : p
  · exact ⟨[], fun _ => none, by simp, fun y => ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => hp⟩⟩
  · refine ⟨[[(false, [])]], fun _ => none, le_rfl, fun y => ⟨fun h => absurd h hp, fun ⟨z, hz⟩ => ?_⟩⟩
    have := hz _ List.mem_cons_self
    simp [AuxNs44.val] at this

theorem of_complex_list_lem_4 {N : List AuxNs44 → List AuxNs44} (hN : ∀ E x, ¬auxDef_258 E x ↔ auxDef_258 (N E) x) {aux_sym_7279 : ℕ → ℕ}
    (h_step_27925 : ∀ a b, encode a ≤ b → encode (N a) ≤ aux_sym_7279 b) (V : Type) (R : (V → ℂ) → Prop) (b : ℕ)
    (h : AuxNs680 b R) : AuxNs680 (aux_sym_7279 b) fun y => ¬R y := by
  obtain ⟨E, v, hE, hR⟩ := h
  exact ⟨N E, v, h_step_27925 E b hE, fun y => (not_congr (hR y)).trans (hN E _)⟩

theorem of_complex_card_lem_5 {A : List (List AuxNs44) → List AuxNs44} (hA : ∀ L x, complexListDef L x ↔ auxDef_258 (A L) x) {aux_sym_2902 : ℕ → ℕ}
    (h_step_5078 : ∀ a b, encode a ≤ b → encode (A a) ≤ aux_sym_2902 b) {AuxStruct292 : ℕ → ℕ} (h_step_46039 : auxDef_13636 AuxStruct292)
    (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) (aux_sym_5952 : Nat.card J ≤ b) (h : ∀ j, AuxNs680 b (R j)) :
    AuxNs680 (aux_sym_2902 (AuxStruct292 b)) fun y => ∀ j, R j y := by
  classical
  choose E v hE hR using h
  let e : J ≃ Fin (Nat.card J) := Finite.equivFin J
  obtain ⟨L, hL⟩ : ∃ L, L = List.ofFn fun k : Fin (Nat.card J) => E (e.symm k) := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun m =>
    if h : m.unpair.1 < Nat.card J then v (e.symm ⟨_, h⟩) m.unpair.2 else none
  refine ⟨A L, v', h_step_5078 L _ (h_step_46039 _ L b (by simpa [hL] using aux_sym_5952) fun a ha => ?_), fun y => ?_⟩
  · rw [hL] at ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hE _
  · have key : ∀ k (hk : k < Nat.card J),
        (auxDef_258 (L.getD k []) fun i => (v' (Nat.pair k i)).elim 0 y) ↔ R (e.symm ⟨k, hk⟩) y := by
      intro k hk
      rw [hL, list_eq_lem_24 _ _ hk, hR]
      have : (fun i => (v' (Nat.pair k i)).elim 0 y) = fun i => (v (e.symm ⟨k, hk⟩) i).elim 0 y :=
        funext fun i => by simp [v', hk]
      rw [this]
    rw [← hA]
    unfold complexListDef
    have hlen : L.length = Nat.card J := by rw [hL, List.length_ofFn]
    simp only [hlen, List.mem_range]
    constructor
    · exact fun hy k hk => (key k hk).2 (hy _)
    · intro hy j
      have := (key (e j) (e j).2).1 (hy _ (e j).2)
      simpa using this

theorem aeval_eq_zero_of_mvpoly_list_lem (T : AuxNs210) {AuxStruct292 : ℕ → ℕ} (h_step_46039 : auxDef_13636 AuxStruct292) {Z : AuxNs44 → List AuxNs44}
    (aux_sym_5944 : ∀ c x, aeval x (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ auxDef_258 (Z c) x) {aux_sym_5527 : ℕ → ℕ}
    (h_step_45590 : ∀ a b, encode a ≤ b → encode (Z a) ≤ aux_sym_5527 b) (V : Type) (p : MvPolynomial V ℤ) (b : ℕ)
    (hp : aux_sym_5460 p ≤ b) : AuxNs680 (aux_sym_5527 (AuxStruct292 (b + (AuxStruct292 (b * b + b) + 2) ^ 2))) fun y => aeval y p = 0 := by
  classical
  have aux_sym_2961 : aux_decl_269 p ≤ b := by unfold aux_sym_5460 at hp; unfold aux_decl_269; omega
  have aux_sym_8921 : p.totalDegree ≤ b := by unfold aux_sym_5460 at hp; omega
  let g : Fin p.vars.card → V := fun k => (p.vars.equivFin.symm k).1
  have gi : Function.Injective g := fun k k' h => p.vars.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p g gi
    (fun a ha => ⟨p.vars.equivFin ⟨a, ha⟩, by simp [g]⟩)
  let φ : V → ℕ := fun a => if h : a ∈ p.vars then (p.vars.equivFin ⟨a, h⟩ : ℕ) else 0
  have hφg : φ ∘ g = Fin.val := funext fun k => by simp [φ, g]
  have hf : rename Fin.val q = rename φ p := by
    calc rename Fin.val q = rename (φ ∘ g) q := by rw [hφg]
      _ = rename φ (rename g q) := (rename_rename g φ q).symm
      _ = rename φ p := by rw [hq]
  obtain ⟨r, hr, hlen, h_step_16576⟩ := (T.code [] []).2.2.2.2.2.2 (rename Fin.val q)
  let v : ℕ → Option V := fun k => if h : k < p.vars.card then some (g ⟨k, h⟩) else none
  refine ⟨Z r, v, h_step_45590 r _ ?_, fun y => ?_⟩
  · have hn : p.vars.card ≤ b * b :=
      (mvpoly_card_le_lem_7 p).trans (Nat.mul_le_mul aux_sym_2961 aux_sym_8921)
    have hfd : (rename Fin.val q).totalDegree ≤ b := by rw [hf]; exact (totalDegree_rename_le _ _).trans aux_sym_8921
    have h_step_32379 : r.length ≤ b := by
      rw [hlen]
      have := le_of_mvpoly_lem_60 φ p
      rw [← hf] at this
      exact this.trans aux_sym_2961
    refine h_step_46039 _ r _ (by omega) fun m hm => ?_
    have hd := h_step_16576 m hm
    have hml : m.2.length ≤ b := by
      have := le_totalDegree hd
      rw [show ((m.2 : Multiset ℕ).toFinsupp.sum fun _ e => e) = (m.2 : Multiset ℕ).toFinsupp.sum fun _ => id
        from rfl, Multiset.toFinsupp_sum_eq, Multiset.coe_card] at this
      omega
    have hmi : ∀ i ∈ m.2, encode i ≤ b * b + b := by
      intro i hi
      rw [encode_nat]
      have aux_sym_6589 : i ∈ (rename Fin.val q).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hd, by simpa [Multiset.toFinsupp_support] using hi⟩
      rw [hf] at aux_sym_6589
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (vars_rename φ p aux_sym_6589)
      have : φ a < p.vars.card := by simp only [φ, ha, dite_true]; exact Fin.isLt _
      omega
    have h2 := h_step_46039 ℕ m.2 (b * b + b) (by nlinarith) hmi
    have h3 := le_of_computable_lem_6 m.1 m.2
    have h4 := aux_le_lem_172 m.1
    have h5 : (encode m.1 + encode m.2 + 1) ^ 2 ≤ (AuxStruct292 (b * b + b) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode m = encode (m.1, m.2) := rfl
    omega
  · rw [← aux_sym_5944 r]
    change aeval y p = 0 ↔ aeval (fun i => (v i).elim 0 y) (AuxNs44.val X r) = 0
    have hy : aeval y p = aeval (y ∘ g) q := by rw [← aeval_rename, hq]
    rw [hr, aeval_rename, hy]
    have : (fun i => (v i).elim 0 y) ∘ Fin.val = y ∘ g := funext fun k => by simp [v, k.2]
    rw [this]

theorem le_of_list_option_lem {AuxStruct292 : ℕ → ℕ} (h_step_46039 : auxDef_13636 AuxStruct292) (E : List AuxNs44) (s : List (Option (Bool × ℕ))) (b : ℕ)
    (hE : encode E ≤ b) (hs : s.length ≤ b) (ht : ∀ q ∈ s, ∀ t ∈ q, t.2 ≤ b) :
    encode ((E, s) : listOptionDef_2) ≤ (b + AuxStruct292 ((b + 2) ^ 2 + 1) + 1) ^ 2 := by
  have h1 := h_step_46039 _ s ((b + 2) ^ 2 + 1) (by nlinarith) fun q hq => le_of_option_lem_9 q b (ht q hq)
  exact (le_of_computable_lem_6 E s).trans (Nat.pow_le_pow_left (by omega) 2)

theorem exists_of_complex_list_lem (S : aux_decl_493) {U : listOptionDef_2 → List AuxNs44} (hU : ∀ a x, aux_sym_7431 a x ↔ auxDef_258 (U a) x) {aux_sym_1121 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ aux_sym_1121 b) {AuxStruct292 : ℕ → ℕ} (h_step_46039 : auxDef_13636 AuxStruct292)
    (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) (h : AuxNs680 b R) :
    AuxNs680 (aux_sym_1121 ((b + AuxStruct292 ((b + 2) ^ 2 + 1) + 1) ^ 2)) fun y => ∃ a, R (Sum.elim y a) := by
  classical
  obtain ⟨E, v, hE, hR⟩ := h
  let kf : Option (V ⊕ W) → ℕ := fun o => if h : ∃ i, v i = o then Nat.find h else 0
  have aux_sym_9357 : ∀ i, kf (v i) ≤ i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_min' _ rfl
  have h_step_15276 : ∀ i, v (kf (v i)) = v i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_spec h
  let sf : ℕ → Option (Bool × ℕ) := fun i => match v i with
    | some (Sum.inl _) => some (false, i)
    | some (Sum.inr _) => some (true, kf (v i))
    | none => none
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => sf i := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun i => match v i with
    | some (Sum.inl a) => some a
    | _ => none
  refine ⟨U (E, s), v', hGU _ _ (le_of_list_option_lem h_step_46039 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun y => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    have hi : (i : ℕ) < b := lt_of_lt_of_le i.2 hE
    simp only [sf] at ht
    split at ht
    · simp at ht; rw [← ht]; exact hi.le
    · simp at ht; rw [← ht]; exact (aux_sym_9357 i).trans hi.le
    · simp at ht
  ·
    have pt : ∀ (z : ℕ → ℂ) (a : W → ℂ), (∀ i w, v i = some (Sum.inr w) → z (kf (v i)) = a w) →
        ∀ i < encode E, complexListOptionDef s (fun i => (v' i).elim 0 y) z i = (v i).elim 0 (Sum.elim y a) := by
      intro z a hza i hi
      have hsi : s.getD i none = sf i := by rw [hs, list_eq_lem_24 _ _ hi]
      unfold complexListOptionDef
      rw [hsi]
      rcases h_step_41242 : v i with _ | a' | w
      · simp [sf, h_step_41242]
      · simp [sf, v', h_step_41242]
      · simp only [sf, h_step_41242, Option.elim, Bool.cond_true, Sum.elim_inr]
        rw [← h_step_41242]
        exact hza i w h_step_41242
    rw [← hU]
    unfold aux_sym_7431
    simp only [hR]
    constructor
    · rintro ⟨a, ha⟩
      let z : ℕ → ℂ := fun k => match v k with
        | some (Sum.inr w) => a w
        | _ => 0
      refine ⟨z, (aux_iff_lem_1611 S (pt z a fun i w hw => ?_)).2 ha⟩
      have hk := h_step_15276 i
      rw [hw] at hk
      simp only [z, hw, hk]
    · rintro ⟨z, hz⟩
      exact ⟨fun w => z (kf (some (Sum.inr w))), (aux_iff_lem_1611 S (pt z _ fun i w hw => by rw [hw])).1 hz⟩

theorem complex_list_iff_lem (S : aux_decl_493) {U : listOptionDef_2 → List AuxNs44} (hU : ∀ a x, aux_sym_7431 a x ↔ auxDef_258 (U a) x) {aux_sym_1121 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ aux_sym_1121 b) {AuxStruct292 : ℕ → ℕ} (h_step_46039 : auxDef_13636 AuxStruct292)
    (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) (h : AuxNs680 b R) (he : ∀ v, e v ≤ b) :
    ∃ E : List AuxNs44, encode E ≤ aux_sym_1121 ((b + AuxStruct292 ((b + 2) ^ 2 + 1) + 1) ^ 2) ∧
      ∀ x : ℕ → ℂ, R (x ∘ e) ↔ auxDef_258 E x := by
  obtain ⟨E, v, hE, hR⟩ := h
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => (v i).map fun a => (false, e a) := ⟨_, rfl⟩
  refine ⟨U (E, s), hGU _ _ (le_of_list_option_lem h_step_46039 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun x => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨a, -, rfl⟩ := Option.mem_map.1 ht
    exact he a
  · have pt : ∀ z : ℕ → ℂ, ∀ i < encode E, complexListOptionDef s x z i = (v i).elim 0 (x ∘ e) := by
      intro z i hi
      unfold complexListOptionDef
      rw [hs, list_eq_lem_24 _ _ hi]
      cases v i <;> simp
    rw [← hU, hR]
    unfold aux_sym_7431
    exact ⟨fun h => ⟨fun _ => 0, (aux_iff_lem_1611 S (pt _)).2 h⟩, fun ⟨z, hz⟩ => (aux_iff_lem_1611 S (pt z)).1 hz⟩

end AuxNs1379
end aux_sym_5167.aux_sym_7037
