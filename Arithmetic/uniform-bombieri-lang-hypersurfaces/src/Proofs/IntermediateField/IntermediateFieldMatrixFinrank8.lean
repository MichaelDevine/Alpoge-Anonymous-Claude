import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixNeZero
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.IntermediateFieldMatrixNs.W
open IntermediateField GT AuxNs5267.aux_sym_2504.J Set Module aux_sym_9017 aux_sym_9017.AuxNs1228
open AuxNs2186.AuxNs776 (derivation_ne_zero_lem aux_sym_2927 aux_sym_8571 low aux_sym_7269)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_10243 {j x c n : ℕ} (hc : AuxNs2186.W.aux_sym_5701 7 j x c) (hn : n ≤ x) : AuxNs2186.W.aux_sym_5701 7 (j + 8) x ((n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n) := by
  have t : AuxNs2186.W.aux_sym_5701 7 (j + 1 + 1 + 1) x (2 * (c + 1) * (n + 3)) := .mul (.mul .aux_sym_373 (.aux_decl_289 hc)) (.aux_decl_289 (.aux_decl_256 hn))
  exact AuxNs2186.W.aux_sym_5701.add (.add (.mul (.aux_decl_289 (.aux_decl_256 hn)) (.pow (.mul t (.aux_decl_289 (.aux_decl_256 hn))) (.aux_decl_256 hn))) (t.mono (by omega))) (.aux_decl_256 hn)
theorem aux_le_lem_9300 {C : ℕ → ℕ → ℕ} (aux_sym_6769 : ∀ n m, C n m ≤ AuxNs2186.W.E 100 (n + m)) {B : ℕ → ℕ} (aux_sym_519 : ∀ s, B s ≤ AuxNs2186.W.E (100 ^ 7) s) : ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ AuxNs2186.W.E (100 ^ 8) (n + m)) ∧
    ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧ (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  refine ⟨fun n m => (C n m + C n m + B ((n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n)).factorial, fun n m => AuxNs2186.W.aux_sym_5701.mono (AuxNs2186.W.aux_sym_5701.aux_sym_111 (AuxNs2186.W.aux_sym_5701.add ((AuxNs2186.W.aux_sym_5701.add (aux_sym_6769 n m) (aux_sym_6769 n m)).mono (by norm_num))
    (AuxNs2186.W.aux_sym_5701.aux_sym_387 (aux_sym_519 _) (aux_sym_10243 (aux_sym_6769 n m) (Nat.le_add_right n m))))) (by norm_num), fun n m => ⟨Nat.factorial_pos _, (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n, Nat.le_add_left _ _, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), fun l aux_sym_7933 h => Nat.dvd_factorial aux_sym_7933 (h.elim (fun a => (a.trans_eq (two_mul _)).trans (Nat.le_add_right _ _)) fun a => a.trans (Nat.le_add_left _ _))⟩⟩
theorem aux_sym_4865 (aux_sym_3231 : AuxNs2186.W.finrankCardDef_2) (aux_sym_3021 : AuxNs2186.W.auxDef_7942) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_5256 : aux_sym_9017.auxDef_2537) : AuxNs2186.W.aux_sym_9833 := by
  obtain ⟨C, aux_sym_6769, hC⟩ := aux_sym_3231
  obtain ⟨B, aux_sym_519, hB⟩ := aux_sym_3021
  obtain ⟨F, cF, hF⟩ := aux_le_lem_9300 aux_sym_6769 aux_sym_519
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, aux_sym_1793, aux_sym_7758, aux_sym_4711, aux_sym_3308⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ AuxNs34 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (aux_sym_7649 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (aux_sym_8551 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (aux_sym_8551 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨aux_sym_7933, lv⟩, aux_sym_6281⟩ : ∃ l, (0 < l ∧ AuxNs34 k K l) ∧ ∀ l', 0 < l' ∧ AuxNs34 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := derivation_ne_zero_lem lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : aux_sym_7980 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine aux_lem_19916 aux_sym_8551 lv (aux_sym_3308 l aux_sym_7933 ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := aux_sym_8571 aux_sym_5256 q aux_sym_7933 lv e
  obtain ⟨μ, aux_sym_3731, m1, aux_sym_1112⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at aux_sym_7758 aux_sym_4711 m1 t0
  by_cases v : ∀ b > 0, finrank k (aux_sym_4644 D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n aux_sym_1793 x D L c n0 f top ?_ ⟨aux_sym_7933.trans_le lL, c0, aux_sym_2927 hc hx, fun b aux_sym_3389 => ?_⟩ False.elim))
    · rcases aux_sym_4293 x _ _ (aux_sym_8551 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (aux_sym_10847 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (aux_sym_7269 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans aux_sym_4711, p⟩
    · rw [Fintype.card_fin]
      exact (v b aux_sym_3389).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b aux_sym_7758) n)
  · push Not at v
    obtain ⟨b, aux_sym_3389, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ aux_sym_3731 _ _ (Nat.mul_pos t0 aux_sym_3389) (m1 b) v
    exact .inl (aux_sym_1112 ((aux_sym_6281 l' ⟨p0, p2⟩).trans p1))
end AuxNs2186.IntermediateFieldMatrixNs.W
