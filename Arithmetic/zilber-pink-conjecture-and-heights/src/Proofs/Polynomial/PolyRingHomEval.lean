import Proofs.MvPolynomial.MvpolyRingHomFinsetLe4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_4970
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev aux_sym_10280 (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev AuxNs119 (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (aux_sym_10280 b f, AuxNs119 b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (aux_decl_224 k S)) (l : j ≤ k := by omega) : Z (aux_decl_224 j S) := fun u a => z u (aux_sym_4970.up a l)
theorem Z.aux_sym_2804 {k : ℕ} (z : Z (aux_decl_224 k S)) {f} (p : f ∈ aux_sym_123 d (aux_decl_224 k S)) (o : f ≠ 0) : ∃ g ∈ aux_sym_123 d (aux_decl_224 (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, aux_sym_123.aux_decl_411 (aux_sym_123.up p) (aux_sym_4970.aux_decl_130 (p.2 f.natDegree)), z.aux_decl_332 p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.aux_decl_130 (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem aux_lem_386 {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem aux_sym_123.aux_sym_377 {f : (K × K')[X]} (p : f ∈ aux_sym_123 d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem aux_sym_196 (b : K) (e : ℕ) : ∀ k, ∀ h ∈ aux_sym_123 d (aux_decl_224 k S), h ≠ 0 → h.degree < e → aux_sym_10280 b h = 0 → Z (aux_decl_224 (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' aux_sym_123 d (aux_decl_224 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ aux_sym_123 d (aux_decl_224 (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ aux_sym_10280 b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.aux_sym_2804 p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ aux_sym_123 d (aux_decl_224 j S), f.degree < g.degree → aux_sym_10280 b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, aux_sym_123.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : AuxNs119 b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (aux_lem_386 m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have aux_sym_538 : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ aux_sym_123 d (aux_decl_224 j S), u.degree < n →
        u.degree < g.degree → AuxNs119 b' u = 0 → aux_sym_10280 b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j aux_sym_3336 aux_sym_7167 u p' l1 aux_sym_1247 s
        rw [mul_add_one] at aux_sym_7167
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.aux_sym_2804 p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, aux_sym_1323, x, x1, f, aux_sym_2187⟩ := aux_sym_123.aux_decl_448 m' _ _ g p' (aux_sym_123.up p) (aux_sym_123.aux_sym_377 p)
        have x0 := t _ (by omega) (by omega) x x1 ((aux_sym_2187.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((aux_sym_2187.trans_le l').trans aux_sym_1247) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q aux_sym_1323 ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, aux_sym_2187⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (aux_lem_386 m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((aux_sym_2187.trans_le l').trans aux_sym_1247).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, aux_sym_2187⟩ := aux_sym_123.aux_decl_448 m _ _ f p (aux_sym_123.up p') (aux_sym_123.aux_sym_377 p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c aux_sym_538
    exact ⟨fun s => by rw [c _ (by omega) x x1 aux_sym_2187 s, map_zero], aux_sym_538 d _ (by omega) (by omega) x x1
      (aux_sym_2187.trans_le (degree_le_of_natDegree_le p.1)) aux_sym_2187⟩
theorem eval_exists_lem_2 (f : S.Finite) (z : Z (aux_decl_224 (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' aux_sym_123 d (aux_decl_224 0 S)) := by
  by_cases c : ∃ h ∈ aux_sym_123 d (aux_decl_224 0 S), h ≠ 0 ∧ aux_sym_10280 b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact aux_sym_196 b _ 0 h p o (aux_sym_123.aux_sym_377 p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((aux_sym_123.fin (d := d) (aux_lem_7109 (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.aux_sym_2804 p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem aux_eq_lem_10982 : aux_sym_3505 fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem aux_eq_lem_5874 : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((aux_sym_838 _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((aux_lem_11896 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (aux_decl_362 (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (eval_exists_lem_2 (d := d) (aux_lem_7109 (k := 2) f) (fun u a => h u (up (aux_lem_26977 subset_rfl a) l) 0 aux_sym_65) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, aux_sym_123.mono (aux_sym_123.aux_sym_60 a a') (fun _ => aux_sym_363) le_rfl, rfl⟩
end aux_sym_4729.aux_sym_4970
