import Proofs.Matrix.MatrixDetLocalRing2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

variable (H A) in
def aux_sym_7815 (Q : Fin n → R → Prop) (N : ℕ) (g : aux_sym_5046 n R) : Prop := ∃ s : List (Fin n × R), s.length ≤ N ∧ (∀ p ∈ s, Q p.1 p.2) ∧
  ∃ t ∈ T H A, g = (s.map fun p => x H p.1 p.2).prod * t
variable {Q Q' : Fin n → R → Prop} {N N' : ℕ} {s : List (Fin n)}
theorem aux_sym_7815.mono (h : aux_sym_7815 H A Q N g) (e : N ≤ N') (k : ∀ i a, Q i a → Q' i a) : aux_sym_7815 H A Q' N' g :=
  let ⟨s, a, b, c⟩ := h; ⟨s, a.trans e, fun p q => k _ _ (b p q), c⟩
theorem aux_sym_7815.tor (h : g ∈ T H A) : aux_sym_7815 H A Q 0 g := ⟨[], le_rfl, by simp, g, h, by simp⟩
theorem aux_sym_7815.F {a : aux_sym_3583 n R} (h : ∀ i ∈ s, Q i (a i)) : aux_sym_7815 H A Q s.length (F H s a) :=
  ⟨s.map fun i => (i, a i), by simp, by simpa using h, 1, one_mem _, by rw [List.map_map, mul_one]; rfl⟩
theorem prod_of_list_lem_4 (u : Fin l → Rˣ) (s : List (Fin n × R)) : aux_sym_2003 H u * (s.map fun p => x H p.1 p.2).prod =
    ((s.map fun p => (p.1, (aux_sym_78 u (H.wt p.1)).1 * p.2)).map fun p => x H p.1 p.2).prod * aux_sym_2003 H u := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, aux_eq_lem_16210, mul_assoc, ih, mul_assoc]
theorem aux_sym_7815.mul (k : ∀ i a, ∀ r ∈ A, Q i a → Q i (r * a)) (h : aux_sym_7815 H A Q N g) (h' : aux_sym_7815 H A Q N' g') : aux_sym_7815 H A Q (N + N') (g * g') := by
  obtain ⟨s, a, b, t, c, rfl⟩ := h
  obtain ⟨s', a', b', t', c', rfl⟩ := h'
  obtain ⟨u, d, rfl⟩ := aux_sym_5469.1 c
  refine ⟨s ++ s'.map fun p => (p.1, (aux_sym_78 u (H.wt p.1)).1 * p.2), by simpa using add_le_add a a', fun p q => ?_, _, mul_mem c c', ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact b p q
    · obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
      exact k _ _ _ (aux_sym_4035 d _).1 (b' p r)
  · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (aux_sym_2003 H u), prod_of_list_lem_4, mul_assoc, mul_assoc]
variable (H A) in
def aux_sym_9284 (S : Set (Fin n)) (i : Fin n) (a : R) : Prop := H.wt i ≠ 0 ∧ i ∈ S ∧ a ∈ A
theorem aux_decl_244 {S} (i) (a : R) : ∀ r ∈ A, aux_sym_9284 H A S i a → aux_sym_9284 H A S i (r * a) := fun _ p q => ⟨q.1, q.2.1, mul_mem p q.2.2⟩
theorem aux_sym_7815.G (h : aux_sym_7815 H A (aux_sym_9284 H A {i | H.wt i ∈ Λ}) N g) : g ∈ G H Λ A := by
  obtain ⟨s, -, b, t, c, rfl⟩ := h
  refine mul_mem (list_prod_mem fun _ q => ?_) (aux_lem_7219 c)
  obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
  exact aux_mem_lem_2281 (b p r).1 (b p r).2.1 (b p r).2.2
theorem aux_sym_6499 (Ψ : Set (Fin l → ℤ)) : ∃ s : List (Fin n), s.Nodup ∧ s.length ≤ n ∧ ∀ i, i ∈ s ↔ H.wt i ∈ Ψ := by
  classical
  exact ⟨(Finset.univ.filter fun i => H.wt i ∈ Ψ).toList, Finset.nodup_toList _,
    (Finset.nodup_toList _).length_le_card.trans_eq (Fintype.card_fin n), by simp⟩
theorem aux_eq_zero_lem_1376 (γ' : AuxStruct77 H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ aux_sym_326 Λ ν 0) (h : g ∈ aux_sym_10408 H Λ A ν) :
    ∃ a : aux_sym_3583 n R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  obtain ⟨g, h0, rfl⟩ := (subring_eq_lem_3 A γ'.two _).ge h
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ'.aux_sym_110 (aux_mem_lem_19 Λ) nd hs ((aux_sym_4018 γ').1 h0)
  refine ⟨fun i => a i, fun i => (a i).2, fun i b => congrArg Subtype.val (a1 i b), ?_⟩
  show A.subtype.mapMatrix (F H s a) = _
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => aux_sym_1708 _ γ'.two i _)
theorem aux_sym_7815.aux_sym_10408 (γ' : AuxStruct77 H A) (h : g ∈ aux_sym_10408 H Λ A ν) (k : ∀ i, H.wt i ∈ aux_sym_326 Λ ν 0 → ∀ a ∈ A, Q i a) : aux_sym_7815 H A Q n g := by
  obtain ⟨s, nd, e, hs⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ ν 0)
  obtain ⟨a, a1, -, rfl⟩ := aux_eq_zero_lem_1376 γ' nd hs h
  exact (aux_sym_7815.F fun i b => k i ((hs i).1 b) _ (a1 i)).mono e fun _ _ => id
theorem subring_eq_lem_9 {ω : aux_decl_845 l} (h : ω ∈ aux_sym_1475 H Λ) : ∃ N, ∀ (R : Type) [CommRing R] (A : Subring R), AuxNs1249 H A →
    ∃ (g : aux_sym_5046 n R) (w : auxDef_3015 l), aux_sym_87 H w g ∧ (∀ v, w v = ω v) ∧ aux_sym_7815 H A (aux_sym_9284 H A {i | H.wt i ∈ Λ}) N g := by
  unfold aux_sym_1475 at h
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    refine ⟨3, fun R _ A γ => ?_⟩
    have hi : H.wt i ≠ 0 := aux_sym_3209 (by rw [c.two]; omega)
    obtain ⟨m', _, c', u⟩ := γ.aux_sym_3150 i j hi c.aux_sym_2786
    obtain ⟨b, p, q⟩ := γ.aux_mem_lem_1192 c (by rwa [c.aux_sym_5494, ← c'.aux_sym_5494])
    refine ⟨_, _, q, fun _ => rfl, [(i, 1), (j, b), (i, 1)], le_rfl, ?_, 1, one_mem _, by simp [mul_assoc]⟩
    have r : aux_sym_9284 H A {i | H.wt i ∈ Λ} i 1 := ⟨hi, h, one_mem _⟩
    have r' : aux_sym_9284 H A {i | H.wt i ∈ Λ} j b := ⟨aux_ne_zero_lem_1050 c.aux_sym_2786 hi, aux_mem_lem_1490 c.aux_sym_2786 h, p⟩
    simp [r, r']
  | one => exact ⟨0, fun R _ A _ => ⟨1, _, aux_lem_4425 (one_mem (T H A)), fun _ => rfl, .tor (one_mem _)⟩⟩
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a
    obtain ⟨N', b⟩ := b
    refine ⟨N + N', fun R _ A γ => ?_⟩
    obtain ⟨g, w, a1, a2, a3⟩ := a R A γ
    obtain ⟨g', w', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := b R A γ
    exact ⟨_, _, a1.mul aux_sym_8407, fun v => by rw [AddEquiv.trans_apply, a2, aux_sym_6691]; rfl, a3.mul aux_decl_244 aux_sym_5404⟩
variable (H) in
theorem aux_sym_4681 : ∃ N, ∀ (Λ : AuxStruct24 l) (R : Type) [CommRing R] [Nontrivial R] (A : Subring R), AuxNs1249 H A → ∀ g ∈ aux_sym_3053 H Λ A,
    aux_sym_7815 H A (aux_sym_9284 H A {i | H.wt i ∈ Λ}) N g := by
  let P : Set (Fin n) × (Fin n → Fin n) → ℕ → Prop := fun p N => ∀ (R : Type) [CommRing R] (A : Subring R), AuxNs1249 H A →
    ∃ (g : aux_sym_5046 n R) (w : auxDef_3015 l), aux_sym_87 H w g ∧ (∀ j, H.wt (p.2 j) = w (H.wt j)) ∧ aux_sym_7815 H A (aux_sym_9284 H A p.1) N g
  have : ∀ p, ∃ N, (∃ N, P p N) → P p N := fun p => (em (∃ N, P p N)).elim (fun ⟨N, h⟩ => ⟨N, fun _ => h⟩) fun h => ⟨0, fun z => (h z).elim⟩
  choose M hM using this
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine ⟨N, fun Λ R _ _ A γ' g ⟨a, w, b, ω, c, d⟩ => ?_⟩
  have γ := γ'.map A.subtype
  choose f hf using b.ex γ.toAuxStruct77 a
  obtain ⟨aux_sym_10678, h1⟩ := subring_eq_lem_9 c
  obtain ⟨aux_sym_6713, aux_sym_6643, p, q, r⟩ := hM ({i | H.wt i ∈ Λ}, f) ⟨aux_sym_10678, fun R _ A γ => let ⟨g, w, p, q, r⟩ := h1 R A γ
    ⟨g, w, p, fun j => by rw [q, ← d]; exact (hf j).1, r⟩⟩ R A γ'
  obtain ⟨t, t1, rfl⟩ := γ.aux_decl_310 γ'.two a r.G (fun s t z => b s t (by rwa [← (hf t).1, q])) p
  exact (r.mul aux_decl_244 (.tor t1)).mono (hN _) fun _ _ => id
theorem eq_of_list_lem_116 (ν) (ϖ : Rˣ) (s : List (Fin n)) (a : aux_sym_3583 n R) :
    H.aux_sym_9569 ν ϖ * F H s a = F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) * H.aux_sym_9569 ν ϖ := by
  induction s with
  | nil => simp [F]
  | cons i s ih => simp only [F, List.map_cons, List.prod_cons] at ih ⊢; rw [← mul_assoc, aux_eq_lem_6558, mul_assoc, ih, mul_assoc]
theorem aux_mem_lem_1529 (γ : AuxStruct77 H R) (γ' : AuxStruct77 H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ aux_sym_326 Λ ν 0) {a : aux_sym_3583 n R} (h : ∀ i, i ∉ s → a i = 0)
    (e : ∀ i j, F H s a i j ∈ A) (i) : a i ∈ A := by
  have p := (γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) (fun i => (hs i).1) a).1
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_eq_zero_lem_1376 γ' nd hs (aux_mem_lem_2619 γ γ' ((aux_sym_4018 γ).2 p) e)
  rw [(γ.aux_sym_110 (aux_mem_lem_19 Λ) nd hs p).unique ⟨h, rfl⟩ aux_sym_6691]
  exact aux_sym_8407 i

theorem aux_lem_15701 (aux_sym_7269 : auxDef_10264) : listProdDef_5 := fun n l H σ => by
  obtain ⟨c, hc⟩ := aux_le_lem_10185 aux_sym_7269 σ
  obtain ⟨N, hN⟩ := aux_sym_4681 H
  refine ⟨c + N + 5 * n + 1, by omega, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → aux_sym_7815 H O.toSubring (aux_sym_9284 H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, aux_sym_6438, v', aux_sym_6135, rfl⟩ := γ'.aux_eq_lem_307 (b Λ) (aux_sym_6287 σ) (aux_sym_6287 σ) hg
    have p : ∀ {ν g}, g ∈ aux_sym_10408 H Λ O.toSubring ν → aux_sym_7815 H O.toSubring (aux_sym_9284 H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .aux_sym_10408 γ'.toAuxStruct77 h fun i p a q => ⟨aux_ne_zero_lem_181 p, p.1, q⟩
    exact ((p a1).mul aux_decl_244 (hN Λ K _ γ' s a2)).mul aux_decl_244 (((p a3).mul aux_decl_244 (.tor aux_sym_6438)).mul aux_decl_244 (p aux_sym_6135))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show aux_sym_7815 H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have aux_sym_7848 : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.aux_sym_187 (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (aux_mem_lem_2079 γ'.two h s t) r1
    rw [AuxNs4060.aux_sym_9569, AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      aux_iff_lem_1909 hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := aux_eq_lem_1721 (H := H) ν ϖ
  have aux_sym_5578 : ∀ v ∈ aux_sym_1389 Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (aux_iff_lem_1787.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ aux_sym_326 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : aux_sym_491 H Λ O.toSubring (m * (u' * H.aux_sym_9569 ν ϖ)) (H.aux_sym_9569 ν ϖ) :=
    ((aux_decl_979 hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, aux_lem_12449 inf_le_left a2, aux_eq_lem_6796 a2 aux_sym_5578 ϖ⟩
  obtain ⟨aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := ((h1.symm γ).mul (H.aux_sym_9569 (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := aux_eq_zero_lem_1376 γ'.toAuxStruct77 nd hs a1
  rw [eq_of_list_lem_116, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at aux_sym_4183
  have aux_sym_838 := aux_mem_lem_1529 γ γ'.toAuxStruct77 nd hs (fun i q => by rw [p2 i q, mul_zero]) (aux_sym_4183 ▸ aux_mem_lem_2079 γ'.two aux_sym_9236)
  refine ((((aux_sym_7815.F fun i q => ⟨aux_ne_zero_lem_181 ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ aux_sym_838 i⟩).mono e fun _ _ => id).mul aux_sym_7848
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (aux_iff_lem_1787.1 q.2.1).1, q.2.2, mul_mem (aux_mem_lem_2558 hϖ (by rw [aux_sym_5578 _ q.2.1]; omega)) q.2.2⟩)).mul aux_sym_7848
    (.aux_sym_10408 γ'.toAuxStruct77 a3 fun i p a q => ⟨aux_ne_zero_lem_181 p, p.1, q, mul_mem (aux_mem_lem_2558 hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id

end aux_sym_6671.aux_sym_5566.aux_sym_10
