import Proofs.General.AuxLemmas1453
import Proofs.Matrix.MatrixDetFinrank23

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 3000
namespace aux_sym_4729.AuxNs301
open aux_sym_6671

theorem aux_lem_2450 {S : aux_sym_10109} {D : AuxStruct54} {n R : ℕ} (h : aux_sym_10315 S D n R) : auxDef_502 S D n R := by
  obtain ⟨c, l, r, z, hz, -⟩ := h
  refine ⟨c, l, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_step_53136 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_step_53136; ⟨s, 𝔇, h5⟩, h4⟩
theorem aux_sym_10581 {R : ℕ} (b : aux_sym_6058 R) : (ack 6)^[T.aux_sym_326 8] R ≤ ack 8 R := by
  have t : ∀ c, (ack 6)^[c] R ≤ ack 7 (R + c) := fun c => by
    induction c with
    | zero => exact (lt_ack_right 7 R).le
    | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 6 h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R) (by unfold aux_sym_6058 at b; omega)
  have p : T.aux_sym_326 8 ≤ 2 ^ r := le_trans (by norm_num [T.aux_sym_326]) (Nat.pow_le_pow_right two_pos (show 2700 ≤ r by unfold aux_sym_6058 at b; omega))
  have q := @Nat.lt_two_pow_self r
  rw [ack_succ_succ]
  refine (t _).trans (ack_mono_right 7 (le_trans ?_ (ack_mono_left r (show 3 ≤ 7 + 1 by decide))))
  generalize T.aux_sym_326 8 = x at p
  show _ ≤ ack 3 r
  rw [ack_three, pow_add]; omega
theorem aux_sym_216 (ty : aux_sym_2639.finrankSubmoduleLinearMapDef_2) (el : aux_sym_2639.auxDef_3471) (aux_sym_1539 : E.auxDef_6171) (aux_sym_5655 : F.AuxNs5713) (aut : aux_sym_9078.F.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (up : aux_sym_2639.auxDef_11254) (aux_sym_4243 : aux_sym_2639.auxDef_5943)
    (fr : auxDef_595) {F : ℕ → ℕ} (g : AuxStruct114 F) (aux_sym_7587 : ∀ R, ack 8 R ≤ F R) {S : aux_sym_10109} {D D' : AuxStruct54} {R : ℕ} (cr : aux_sym_10278.AuxNs363 D) (a : aux_sym_1382 D R) (b : aux_sym_1382 D' R)
    (aux_sym_5344 : ∀ n R', R ≤ R' → D.n ≤ n → n ≤ R' → auxDef_502 S D n (F R')) :
    ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → aux_sym_6835 (aux_sym_8270 F R') (auxDef_11554 D D' n j) := by
  let _ : T.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
  let _ : T.AuxNs302 AuxStruct54 := ⟨fun X => .aux_decl_157 (aux_sym_1382 X)⟩
  have : X.aux_sym_1382 := ⟨fun X R (h : ∃ r ≤ R, aux_sym_1382 X r) => h.elim fun _ h => ⟨h.2.sz.1.trans h.1, fun i j k =>
    (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 ((h.2.sz.2 i j k).trans h.1))⟩⟩
  have e : ∀ R', R ≤ R' → T.aux_sym_8743 (T.aux_sym_326 8) R' ≤ F R' := fun R' l => (aux_sym_10581 (le_trans a.aux_sym_7269 l)).trans (aux_sym_7587 R')
  have i : ∀ x, x ≤ F x := fun x => (lt_ack_right 8 x).le.trans (aux_sym_7587 x)
  obtain ⟨c₁, l, h⟩ := (aux_sym_6929.aux_sym_2882 ty (fun X => .aux_decl_157 (el X) fun R (h : ∃ r ≤ R, aux_sym_1382 X r) => h.elim fun _ h =>
      h.2.aux_sym_8719.imp fun _ x => ⟨x.1.trans (h.1.trans (T.aux_le_lem_2368 _ _)), x.2⟩)
    (aux_sym_6929.Ab.aux_lem_17176 cn up aux_sym_4243 fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), (fr n).2.2.2.2 s⟩) aux_sym_1539 aux_sym_5655 aut S
    D D' cr).aux_sym_249 (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  obtain ⟨c, k, r, z, w⟩ := aux_sym_5344 (max D.n c₁) (F R) (i R) (le_max_left _ _) (max_le (a.sz.1.trans (i R)) (le_trans l (e R le_rfl)))
  obtain ⟨n, l, h⟩ := (h c r z fun D ι Y M s k => w D ι Y M s (k.trans (le_max_right _ _))).aux_sym_249 (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  refine ⟨n, le_trans l (e R le_rfl), fun j R' p q => ?_⟩
  have u := (i R').trans (i _)
  exact ((h j).aux_sym_249 (R := F (F R')) ⟨⟨⟨⟨R, p.trans u, a⟩, R, p.trans u, b⟩, k.trans (g.mono (g.mono p))⟩, q.trans u⟩).imp fun c x =>
    ⟨le_trans x.1 ((e _ (p.trans u)).trans (Function.monotone_iterate_of_id_le i (by decide : 3 ≤ 99) R')), x.2⟩
end aux_sym_4729.AuxNs301
