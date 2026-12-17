import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix68
import Proofs.Scheme.SchemeSubmoduleFinset2
import Proofs.General.AuxLeLemmas208

set_option autoImplicit false
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 AuxNs893 aux_sym_3620
open aux_sym_3620.U (aux_le_lem_1387)

theorem aux_sym_6527 {m x k n a : ℕ} (aux_sym_3409 : aux_sym_6058 x) (hn : U.A m x k n) (h : U.A m x k a) : U.A m x (k + 3) (E n a) :=
  (U.aux_sym_5133 n a).trans (U.A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 h) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 hn)))).aux_lem_217
theorem card_lem_165 {m x k g r M : ℕ} (aux_sym_3409 : aux_sym_6058 x) (hg : U.A m x k g) (hr : U.A m x k r) (hM : U.A m x k M) :
    U.A m x (k + 2) (Fintype.card (aux_sym_3063 g r M)) := (AuxNs893.aux_sym_220.card_lem_145 g r M).trans (U.A.aux_sym_241 aux_sym_3409 (Le.mul
      (Le.add (Le.mul (Le.aux_decl_256 hr) (Le.aux_decl_256 hr)) Le.aux_sym_373) (Le.pow (Le.aux_decl_256 hM) (Le.add (Le.aux_decl_256 hg) (Le.aux_decl_256 hg)))))

theorem aux_lem_8055 (lm : ∀ g M, AuxNs34 7 g M → aux_sym_8736 g M ∧ aux_sym_5425 g M) (eq : mvpolyComplexFinsetDef_9) (z : auxDef_2178) (aux_sym_403 : aux_sym_9505) (key : aux_sym_4376) {g r M : ℕ} (lv : AuxNs34 9 g M)
    (e : ℕ) (V : Set (aux_sym_3628 (g + r))) (hV : aux_sym_8288 M V) (he : AuxNs6861 (co M) (aux_sym_3558 M V) e V) : AuxNs4005 M (ack 6 (e + (M + r) + 40)) V := by
  have aux_sym_3409 : aux_sym_6058 (e + (M + r)) := lv.aux_decl_868.mono (by omega)
  have aux_sym_3479 := lv.aux_sym_1786
  have aux_sym_4502 : ∀ {k}, U.A 0 (e + (M + r)) k e := U.A.aux_decl_256 (by omega)
  have xM : ∀ {k}, U.A 0 (e + (M + r)) k M := U.A.aux_decl_256 (by omega)
  have aux_sym_502 : ∀ {k}, U.A 0 (e + (M + r)) k g := U.A.aux_decl_256 (by omega)
  have aux_sym_9032 : ∀ {k}, U.A 0 (e + (M + r)) k r := U.A.aux_decl_256 (by omega)
  generalize e + (M + r) = x at aux_sym_3409 aux_sym_4502 xM aux_sym_502 aux_sym_9032 ⊢
  have nm : ∀ {k} a, a ≤ 65536 → U.A 0 x k a := fun a h => U.A.aux_decl_256 (h.trans aux_sym_3409)
  have aux_sym_1504 : U.A 0 x 2 (Fintype.card (aux_sym_3063 g r M)) := card_lem_165 aux_sym_3409 aux_sym_502 aux_sym_9032 xM
  obtain ⟨j, hj, xj⟩ : ∃ j, aux_sym_255 (Fintype.card (aux_sym_3063 g r M)) e + (g + r) ^ 2 < j ∧ U.A 0 x 4 j :=
    ⟨_, Nat.lt_succ_self _, U.A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.mul (Le.aux_decl_256 aux_sym_1504) (Le.pow (Le.add (Le.aux_decl_256 aux_sym_4502) Le.aux_sym_373)
      (Le.add (Le.aux_decl_256 aux_sym_1504) Le.aux_sym_373))) (Le.pow (Le.add (Le.aux_decl_256 aux_sym_502) (Le.aux_decl_256 aux_sym_9032)) Le.aux_sym_373)) (Le.aux_sym_373 (a := 1)))⟩
  have h_step_51608 : U.A 0 x 6 (g * j) := U.A.aux_sym_241 aux_sym_3409 (Le.mul (Le.aux_decl_256 aux_sym_502) (Le.aux_decl_256 xj))
  have xR : U.A 0 x 6 (r * j) := U.A.aux_sym_241 aux_sym_3409 (Le.mul (Le.aux_decl_256 aux_sym_9032) (Le.aux_decl_256 xj))
  have aux_sym_4665 : U.A 0 x 8 (g * j + r * j) := U.A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 h_step_51608) (Le.aux_decl_256 xR))
  obtain ⟨N, h_step_43117, d1, aux_sym_1247⟩ : ∃ N, U.A 0 x 13 N ∧ M ∣ N ∧ AuxNs34 9 (g * j) N :=
    ⟨M * (E 9 (g * j + 65536)).factorial, U.A.aux_sym_241 aux_sym_3409 (Le.mul (Le.aux_decl_256 xM) (Le.aux_lem_357 (Le.aux_decl_256 (aux_sym_6527 (k := 8) aux_sym_3409 (nm 9 (by norm_num))
      (U.A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 h_step_51608) Le.aux_sym_373)))))), dvd_mul_right _ _, Nat.mul_pos lv.1 (Nat.factorial_pos _), dvd_mul_left _ _⟩
  have l1 := lv.aux_sym_148 aux_sym_1247.1 d1
  have aux_sym_651 : U.A 0 x 16 (E 95 N) := aux_sym_6527 aux_sym_3409 (nm 95 (by norm_num)) h_step_43117
  have q := eq g N (l1.mono (by norm_num) le_rfl) r _
    ⟨aux_sym_651, (U.A.aux_sym_241 (k := 14) aux_sym_3409 (Le.add (Le.aux_decl_256 aux_sym_502) (Le.aux_decl_256 aux_sym_9032)) : U.A 0 x 16 _)⟩
  have up : ∀ {a}, U.A 0 x 16 a → a ≤ E 9 (ack (0 + 6) (x + 16)) := fun h => h.trans (aux_le_lem_6896 9 _)
  have x0 : U.A 0 x 19 (E 9 (ack (0 + 6) (x + 16))) := aux_sym_6527 aux_sym_3409 (nm 9 (by norm_num)) le_rfl
  generalize E 9 (ack (0 + 6) (x + 16)) = R at q up x0
  have h_step_35471 : U.A 0 x 25 (E (700 * ((g * j + r * j) ^ 2 + 3)) (E 3 R)) :=
    aux_sym_6527 (k := 22) aux_sym_3409 (U.A.aux_sym_241 (k := 20) aux_sym_3409 (Le.mul Le.aux_sym_373 (Le.add (Le.pow (Le.aux_decl_256 aux_sym_4665.mono) Le.aux_sym_373) Le.aux_sym_373)))
      (aux_sym_6527 aux_sym_3409 (nm 3 (by norm_num)) x0)
  obtain ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := key g r j M N e R _ V (lm g M (lv.mono (by norm_num) le_rfl)).1
    (lm g M (lv.mono (by norm_num) le_rfl)).2 (lm g N (l1.mono (by norm_num) le_rfl)).1
    (fun i hi => (lm _ N (aux_sym_1247.mono (by norm_num) (Nat.mul_le_mul_left g hi))).1) d1 (up (nm _ le_rfl)) hj (up xj.mono) (up aux_sym_4502)
    (up h_step_43117.mono) (up aux_sym_1504.mono) (up (card_lem_165 aux_sym_3409 aux_sym_502 aux_sym_9032 h_step_43117).mono) (up (card_lem_165 aux_sym_3409 h_step_51608.mono xR.mono h_step_43117).mono) q
    ((aux_le_lem_6896 3 R).trans (aux_le_lem_6896 _ _)) hV he fun w hw => aux_sym_403 z _ N aux_sym_1247 (lm _ N (aux_sym_1247.mono (by norm_num) le_rfl)).1 _ w _
      ⟨(up aux_sym_651).trans (aux_le_lem_6896 3 R), (up aux_sym_4665.mono).trans (aux_le_lem_6896 3 R)⟩ (hw.trans (aux_le_lem_9176 (by norm_num) R))
  exact ⟨Θ, ⟨⟨k, h1.trans (aux_sym_6527 aux_sym_3409 (nm 6 (by norm_num)) h_step_35471).mono, h2⟩, h3⟩, h4⟩

theorem aux_lem_19255 (l : aux_sym_3875) (fb : aux_sym_10213) (aux_sym_6591 : auxDef_12418) : auxDef_8154 := by
  intro lm eq dg z aux_sym_403 key aux_sym_8235 g M lv r δ V hV
  obtain ⟨bM, aux_sym_2344, s⟩ := aux_sym_6591 g M lv
  have aux_sym_3479 := lv.aux_sym_1786
  have aux_sym_3409 : aux_sym_6058 (M + r) := bM.mono (Nat.le_add_right _ _)
  obtain ⟨D, e, aux_sym_1480, d2⟩ := aux_eq_lem_8080 (r := r) l fb (lm g M aux_sym_2344).1 (aux_sym_3409.E 95)
    ⟨aux_le_lem_7464 95 (Nat.le_add_right _ _), aux_sym_8093 95 (Nat.add_le_add_right aux_sym_3479 r)⟩
  have aux_sym_4226 := (aux_sym_3409.E 95).E 1
  have d := of_complex_lem_849 e d2 ((dg g M aux_sym_2344 r ⊥ D _ aux_sym_1480 _).2 _ (s r ⊥ D).1.top ((s r ⊥ D).2 _ aux_sym_1480.1))
  rw [show D.aux_sym_4243 = F.aux_sym_4243 (co M) from aux_eq_lem_2414 e d2 _] at d
  have t := aux_sym_8235 g r M _ (fun e => ack 6 (e + (M + r) + 40)) (lm g M aux_sym_2344).1 (aux_sym_4226.E 31)
    (aux_sym_8093 31 ((Fintype.card_congr e).symm.trans_le ((Fintype.card_fin _).trans_le aux_sym_1480.2.1)))
    (A.AuxNs6861.mono d (aux_sym_302 aux_sym_4226 (Le.pow (Le.add (Le.aux_decl_256 (up le_rfl)) Le.aux_sym_373) (Le.aux_decl_256 le_rfl))))
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (aux_lem_8055 lm eq z aux_sym_403 key lv) δ V hV
  refine ⟨_, ?_, t⟩
  rw [aux_eq_lem_9873, aux_eq_lem_9873, add_assoc δ]
  clear t d aux_sym_4226 aux_sym_1480
  generalize M + r = x at aux_sym_3409 ⊢
  have it : ∀ y, aux_sym_6058 y → x ≤ y → ∀ n, U.A 1 y (7 * n) ((fun e => E 1 (ack 6 (E 1 e + x + 40)))^[n] y) := fun y h_step_41716 my n => by
    induction n with
    | zero => exact U.A.aux_decl_256 le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact U.A.aux_sym_10280 h_step_41716 (U.A.aux_sym_241 h_step_41716 (Le.add (Le.add (Le.aux_decl_256 (U.A.aux_sym_10280 h_step_41716 ih)) (Le.aux_decl_256 (U.A.aux_decl_256 my))) Le.aux_sym_373)).aux_lem_217
  have aux_sym_490 : aux_sym_6058 (δ + x) := aux_sym_3409.mono (Nat.le_add_left _ _)
  have aux_sym_7898 : U.A 0 (δ + x) 3 (E (31 + 1 + 95) x) :=
    aux_sym_6527 aux_sym_490 (U.A.aux_decl_256 (le_trans (by norm_num) aux_sym_490)) (U.A.aux_decl_256 (Nat.le_add_left _ _))
  have lb := aux_le_lem_6896 (31 + 1 + 95) x
  generalize E (31 + 1 + 95) x = b at aux_sym_7898 lb ⊢
  have my : x ≤ δ + E 1 b := (lb.trans (aux_le_lem_6896 1 b)).trans (Nat.le_add_left _ _)
  have h0 := it _ (aux_sym_3409.mono my) my (b + 2)
  refine (U.A.aux_sym_241 (aux_sym_3409.mono my) (Le.mul (Le.aux_decl_256 h0) (Le.aux_decl_256 h0))).trans ?_
  have h2 : U.A 0 (δ + x) 7 (δ + E 1 b + (7 * (b + 2) + 2)) :=
    U.A.aux_sym_241 aux_sym_490 (Le.add (Le.add (Le.aux_decl_256 (U.A.aux_decl_256 (Nat.le_add_right δ x))) (Le.aux_decl_256 (U.A.aux_sym_10280 aux_sym_490 aux_sym_7898)))
      (Le.add (Le.mul Le.aux_sym_373 (Le.add (Le.aux_decl_256 aux_sym_7898.mono) Le.aux_sym_373)) Le.aux_sym_373))
  generalize δ + E 1 b + (7 * (b + 2) + 2) = y at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, δ + x = w + 1 + 1 := ⟨δ + x - 2, by have : 65536 ≤ δ + x := aux_sym_490; omega⟩
  rw [hw] at h2 ⊢
  refine aux_le_lem_1387 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (aux_le_lem_1387 7 ?_)))
  exact le_trans (by omega) (Nat.succ_le_of_lt (add_lt_ack (7 + 1) w))

end aux_sym_2832.aux_sym_604
