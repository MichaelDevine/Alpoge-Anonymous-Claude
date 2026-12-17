import Proofs.Complex.ComplexComputableList2

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs3396

open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable

@[reducible] def aux_sym_1065 (x : ℕ → ℂ) (t : ℂ) : Prop := Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

theorem aux_lem_585 (C : mvpolyCoeffMultisetDef) (p q : AuxNs44) (u : ℕ → ℂ) : (p.mul q).val u = p.val u * q.val u := by
  have h1 := (C (p.mul q) q).2.2.2.2.2.1 ℂ u
  have h2 := (C p q).2.2.1
  have h3 := (C p q).2.2.2.2.2.1 ℂ u
  have h4 := (C q p).2.2.2.2.2.1 ℂ u
  rw [h1, h2, map_mul, ← h3, ← h4]

def listDef_60 (l : List AuxNs44) : AuxNs44 := l.foldr AuxNs44.mul [(false, [])]

theorem aux_lem_14696 (C : mvpolyCoeffMultisetDef) (l : List AuxNs44) (u : ℕ → ℂ) :
    (listDef_60 l).val u = (l.map fun p => p.val u).prod := by
  induction l with
  | nil => simp [listDef_60, AuxNs44.val]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact aux_lem_585 C p _ u

theorem iff_of_complex_lem_78 (C : mvpolyCoeffMultisetDef) {u u' : ℕ → ℂ} (h : aux_sym_7859 u u') (p : AuxNs44) : p.val u = 0 ↔ p.val u' = 0 := by
  rw [(C p p).2.2.2.2.2.1 ℂ u, (C p p).2.2.2.2.2.1 ℂ u']
  exact h _

theorem ne_zero_of_complex_lem_70 (aux_sym_2321 : aux_decl_904) {p : AuxNs44} {x : ℕ → ℂ} {t : ℂ} (ht : aux_sym_1065 x t)
    (hp : ∃ t', p.val (aux_decl_83 t' x) ≠ 0) : p.val (aux_decl_83 t x) ≠ 0 :=
  fun h => ht ((aux_sym_2321.relation x t).2 ⟨p, h, hp⟩)

theorem transfer (aux_sym_2321 : aux_decl_904) (C : mvpolyCoeffMultisetDef) {x x' : ℕ → ℂ} (hs : aux_sym_7859 x x') {p : AuxNs44}
    (hp : ∃ t, p.val (aux_decl_83 t x) ≠ 0) : ∃ t, p.val (aux_decl_83 t x') ≠ 0 := by
  obtain ⟨t, -, ht⟩ := aux_sym_2321.avoid ℕ x ∅ Set.countable_empty
  obtain ⟨t', -, ht'⟩ := aux_sym_2321.avoid ℕ x' ∅ Set.countable_empty
  exact ⟨t', fun h => ne_zero_of_complex_lem_70 aux_sym_2321 ht hp ((iff_of_complex_lem_78 C (aux_sym_2321.free x x' t t' hs ht ht') p).2 h)⟩

theorem aux_sym_216 (T : AuxNs210) (aux_sym_2321 : aux_decl_904) (hK : listDef_5) (G : List AuxNs44) (x : ℕ → ℂ) (t₁ : ℂ)
    (ht₁ : aux_sym_1065 x t₁) (hG : ¬auxDef_258 G (aux_decl_83 t₁ x)) :
    ∃ p : AuxNs44, (∃ t, p.val (aux_decl_83 t x) ≠ 0) ∧ ∀ t, auxDef_258 G (aux_decl_83 t x) → p.val (aux_decl_83 t x) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have C := T.code
  obtain ⟨aux_sym_1100, -, aux_sym_5944⟩ := (aux_sym_256 T (complex_of_computable_lem_4 T (c := fun q : AuxNs44 => q) Computable.id)).1
  obtain ⟨h_step_55955, -, h_step_25364⟩ := (aux_sym_256 T (complex_of_computable_lem_4 T (c := fun q : AuxNs44 => q) Computable.id)).2
  obtain ⟨aux_sym_3900, -, h_step_208⟩ := (aux_sym_256 T (of_computable_lem_41 T (c := fun q : AuxNs44 => q) Computable.id)).2
  let nz : AuxNs44 → Prop := fun p => ∃ t, p.val (aux_decl_83 t x) ≠ 0
  let F : AuxNs44 ⊕ AuxNs44 ⊕ Unit → List AuxNs44 := Sum.elim (fun q => if q.val x = 0 then aux_sym_1100 q else h_step_55955 q)
    (Sum.elim (fun p => if nz p then aux_sym_3900 p else []) fun _ => G)
  let E' : ℕ → List AuxNs44 := fun i => (decode (α := AuxNs44 ⊕ AuxNs44 ⊕ Unit) i).elim [] F
  have h_step_42058 : ∀ s, E' (encode s) = F s := fun s => by
    show Option.elim (decode (α := AuxNs44 ⊕ AuxNs44 ⊕ Unit) (encode s)) [] F = F s
    rw [encodek]
    rfl
  have triv : ∀ u, auxDef_258 [] u := fun u => ⟨u, by simp⟩
  have aux_sym_6822 : ∀ N, ∃ u, ∀ i ≤ N, auxDef_258 (E' i) u := by
    intro N
    let Ps : List AuxNs44 := ((List.range (N + 1)).filterMap fun i =>
      (decode (α := AuxNs44 ⊕ AuxNs44 ⊕ Unit) i).bind fun s => s.elim (fun _ => none) (Sum.elim some fun _ => none)).filter
        fun p => decide (nz p)
    have hPs : ∀ p ∈ Ps, nz p := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    obtain ⟨t₀, -, ht₀⟩ := aux_sym_2321.avoid ℕ x ∅ Set.countable_empty
    have hnz : nz (listDef_60 Ps) := ⟨t₀, by
      rw [aux_lem_14696 C]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
      exact ne_zero_of_complex_lem_70 aux_sym_2321 ht₀ (hPs p hp) hp0⟩
    obtain ⟨t, h_step_6257, h_step_26073⟩ := hno _ hnz
    rw [aux_lem_14696 C] at h_step_26073
    refine ⟨aux_decl_83 t x, fun i hi => ?_⟩
    cases hd : decode (α := AuxNs44 ⊕ AuxNs44 ⊕ Unit) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := AuxNs44 ⊕ AuxNs44 ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      exact triv _
    | some s =>
      have e : E' i = F s := by
        show Option.elim (decode (α := AuxNs44 ⊕ AuxNs44 ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      rcases s with q | p | _
      · by_cases hq : q.val x = 0
        · show auxDef_258 (if q.val x = 0 then aux_sym_1100 q else h_step_55955 q) _
          rw [ite_eq_left hq]
          exact (aux_sym_5944 q _).1 hq
        · show auxDef_258 (if q.val x = 0 then aux_sym_1100 q else h_step_55955 q) _
          rw [ite_eq_right hq]
          exact (h_step_25364 q _).1 hq
      · by_cases hp : nz p
        · show auxDef_258 (if nz p then aux_sym_3900 p else []) _
          rw [ite_eq_left hp]
          refine (h_step_208 p _).1 fun h0 => h_step_26073 (List.prod_eq_zero (List.mem_map.2 ⟨p, ?_, h0⟩))
          exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
            by rw [hd]; rfl⟩, decide_eq_true hp⟩
        · show auxDef_258 (if nz p then aux_sym_3900 p else []) _
          rw [ite_eq_right hp]
          exact triv _
      · exact h_step_6257
  obtain ⟨u, hu⟩ := hK E' aux_sym_6822
  have h_step_44515 : aux_sym_7859 x fun i => u (i + 1) := by
    intro P
    obtain ⟨r, hr, -⟩ := (C [] []).2.2.2.2.2.2 P
    have e1 : aeval x P = r.val x := by rw [← hr, (C r r).2.2.2.2.2.1 ℂ x]
    have e2 : aeval (fun i => u (i + 1)) P = r.val fun i => u (i + 1) := by
      rw [← hr, (C r r).2.2.2.2.2.1 ℂ (fun i => u (i + 1))]
    rw [e1, e2]
    have hF := hu (encode (Sum.inl r : AuxNs44 ⊕ AuxNs44 ⊕ Unit))
    rw [h_step_42058] at hF
    change auxDef_258 (if r.val x = 0 then aux_sym_1100 r else h_step_55955 r) u at hF
    by_cases hr0 : r.val x = 0
    · rw [ite_eq_left hr0] at hF
      exact ⟨fun _ => (aux_sym_5944 r u).2 hF, fun _ => hr0⟩
    · rw [ite_eq_right hr0] at hF
      exact ⟨fun h => absurd h hr0, fun h => absurd h ((h_step_25364 r u).2 hF)⟩
  have ht' : aux_sym_1065 (fun i => u (i + 1)) (u 0) := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := (aux_sym_2321.relation _ _).1 halg
    have h_step_41986 : nz p := transfer aux_sym_2321 C (fun P => (h_step_44515 P).symm) hp
    have hF := hu (encode (Sum.inr (Sum.inl p) : AuxNs44 ⊕ AuxNs44 ⊕ Unit))
    rw [h_step_42058] at hF
    change auxDef_258 (if nz p then aux_sym_3900 p else []) u at hF
    rw [ite_eq_left h_step_41986] at hF
    rw [eq_of_complex_lem_185] at hp0
    exact (h_step_208 p u).2 hF hp0
  have h_step_45126 : auxDef_258 G (aux_decl_83 (u 0) fun i => u (i + 1)) := by
    rw [eq_of_complex_lem_185]
    have hF := hu (encode (Sum.inr (Sum.inr ()) : AuxNs44 ⊕ AuxNs44 ⊕ Unit))
    rwa [h_step_42058] at hF
  exact hG (aux_sym_2321.shadow G _ _ (aux_sym_2321.free _ x _ _ (fun P => (h_step_44515 P).symm) ht' ht₁) h_step_45126)

end aux_sym_5167.aux_sym_7037.AuxNs3396
