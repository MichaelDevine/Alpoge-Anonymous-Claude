import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.MvPolynomial.MvpolySubmoduleLe2

set_option autoImplicit false
namespace aux_sym_3620.U
open aux_sym_9078

theorem aux_le_lem_1387 (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem aux_sym_5133 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := aux_le_lem_7764 (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem aux_decl_256 (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem aux_lem_217 {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (aux_le_lem_1387 (m + 5) h)
theorem aux_decl_150 (aux_sym_3409 : aux_sym_6058 x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (aux_lem_217 (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (aux_sym_5133 1 _)).trans (h1.aux_lem_217 (by omega))
theorem aux_sym_7269 (aux_sym_3409 : aux_sym_6058 x) : aux_sym_6058 (_root_.ack (m + 6) (x + k)) := aux_sym_3409.mono (aux_decl_256 le_rfl)
theorem aux_sym_241 (aux_sym_3409 : aux_sym_6058 x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := aux_decl_150 aux_sym_3409 (aux_sym_10407 (aux_sym_7269 aux_sym_3409) h)
theorem aux_sym_8248 {n : ℕ} (aux_sym_3409 : aux_sym_6058 x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (aux_sym_8248 n a) :=
  aux_decl_150 aux_sym_3409 ((aux_le_lem_2757 hn _).trans (aux_lem_19385 _ h))
theorem aux_sym_10280 (aux_sym_3409 : aux_sym_6058 x) (h : A m x k a) : A m x (k + 2) (E 1 a) := aux_decl_150 aux_sym_3409 (aux_le_lem_7464 1 h)
end A

theorem aux_lem_16249 {g g' : ℕ} (h : g ≤ g') : aux_sym_5807 g ∣ aux_sym_5807 g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem aux_le_lem_9838 {g M : ℕ} (hM : 0 < M) (hd : aux_sym_5807 g ∣ M) : aux_sym_6058 M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem AuxNs4005.mono {g M D D' : ℕ} {V : Set (aux_sym_3628 g)} (h : AuxNs4005 M D V) (hD : D ≤ D') : AuxNs4005 M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem aux_lem_8055 (key : aux_sym_4376) (lv : AuxNs4880) (par : AuxNs3165) (down : AuxNs5791) (aux_sym_8673 : auxDef_13030) {g M : ℕ} (hM : 0 < M) (hd : aux_sym_5807 g ∣ M) (e : ℕ)
    (V : Set (aux_sym_3628 g)) (hV : Sub M V) (he : mvpolyComplexDef_10 Set.univ M (aux_sym_3558 M V) (e : ℕ) V) : AuxNs4005 M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, aux_sym_3479⟩ := aux_le_lem_9838 hM hd
  have aux_sym_3409 : aux_sym_6058 (e + M) := bM.mono (Nat.le_add_left _ _)
  have aux_sym_4502 : ∀ {k}, A 0 (e + M) k e := A.aux_decl_256 (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.aux_decl_256 (Nat.le_add_left _ _)
  have aux_sym_502 : ∀ {k}, A 0 (e + M) k g := A.aux_decl_256 (aux_sym_3479.trans (Nat.le_add_left _ _))
  have h_step_44294 : A 0 (e + M) 2 (aux_sym_255 g M e) := A.aux_sym_241 aux_sym_3409 (Le.mul (Le.pow (Le.aux_decl_256 xM) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_502)))
    (Le.pow (Le.add (Le.aux_decl_256 aux_sym_4502) Le.aux_sym_373) (Le.add (Le.pow (Le.aux_decl_256 xM) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_502))) Le.aux_sym_373)))
  generalize hμ : aux_sym_255 g M e = μ at h_step_44294
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.aux_decl_256 h_step_44294) (Le.mul Le.aux_sym_373 (Le.pow (Le.aux_decl_256 aux_sym_502) Le.aux_sym_373))) Le.aux_sym_373)
  have h_step_51608 : A 0 (e + M) 6 (j * g) := A.aux_sym_241 aux_sym_3409 (Le.mul (Le.aux_decl_256 xj) (Le.aux_decl_256 aux_sym_502))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 h_step_51608) Le.aux_sym_373)).aux_lem_217
  have h_step_43117 : A 0 (e + M) 11 (M * aux_sym_5807 (j * g)) := A.aux_sym_241 aux_sym_3409 (Le.mul (Le.aux_decl_256 xM) (Le.aux_lem_357 (Le.aux_decl_256 x1)))
  have hN : 0 < M * aux_sym_5807 (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * aux_sym_5807 (j * g) := dvd_mul_right _ _
  have d2 : aux_sym_5807 (j * g) ∣ M * aux_sym_5807 (j * g) := dvd_mul_left _ _
  generalize M * aux_sym_5807 (j * g) = N at h_step_43117 hN d1 d2
  have aux_sym_9368 : A 0 (e + M) 13 (N ^ (2 * g)) := A.aux_sym_241 aux_sym_3409 (Le.pow (Le.aux_decl_256 h_step_43117) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_502)))
  have aux_sym_9616 : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.aux_sym_241 aux_sym_3409 (Le.pow (Le.aux_decl_256 h_step_43117) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 h_step_51608.mono)))
  have aux_sym_7933 := (aux_sym_8673.1 g M 0 hM hd).1
  have l1 := (aux_sym_8673.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, aux_sym_7098, aux_sym_9858⟩ := lv g M N V aux_sym_7933 l1 d1 hV
  obtain ⟨aux_sym_1247, -, aux_sym_3750⟩ := aux_sym_8673.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' aux_sym_7933 l1 aux_sym_1247 d1 (A.aux_sym_7269 aux_sym_3409) (xj.mono (k' := 13)) h_step_43117.mono aux_sym_9368 (hμ ▸ h_step_44294.mono) hV s1 s2 he
  have h_step_34628 : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.aux_decl_150 aux_sym_3409 le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at aux_sym_3750 p h_step_34628
  have h_step_36404 : A 0 (e + M) 14 (aux_sym_10288 N) := (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 h_step_43117) Le.aux_sym_373)).aux_lem_217
  have h_step_35471 : A 0 (e + M) 19 (aux_sym_1797 (j * g) N δ 1) :=
    A.aux_sym_8248 aux_sym_3409 (A.aux_sym_241 aux_sym_3409 (Le.add (Le.mul Le.aux_sym_373 (Le.pow (Le.aux_decl_256 h_step_51608.mono) Le.aux_sym_373)) Le.aux_sym_373))
      (A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.aux_decl_256 h_step_34628) Le.aux_sym_373) (Le.aux_decl_256 h_step_36404.mono)))
  rw [hμ, ← aux_sym_7098] at p
  have k := key g j N μ δ _ _ V' l1 aux_sym_1247 (A.aux_sym_7269 aux_sym_3409) (aux_sym_9616.mono (k' := 19)) h_step_35471 (by omega) s1 aux_sym_3750 p
  have aux_sym_9900 : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← aux_eq_lem_9873 1 1]; exact A.aux_sym_10280 aux_sym_3409 (A.aux_decl_150 aux_sym_3409 le_rfl)
  exact (down g M N e _ V V' aux_sym_7933 l1 d1 (A.aux_sym_7269 aux_sym_3409) (h_step_43117.mono (k' := 23)) aux_sym_9368.mono aux_sym_4502 hV s1 s2 aux_sym_9858 he (k.mono aux_sym_9900)).mono
    (A.aux_decl_150 aux_sym_3409 le_rfl).mono

theorem top : auxDef_6280 := by
  intro key lv par down aux_sym_8235 aux_sym_8673 g M hM hd
  obtain ⟨bM, aux_sym_3479⟩ := aux_le_lem_9838 hM hd
  obtain ⟨aux_sym_7933, eq, -⟩ := aux_sym_8673.1 g M 0 hM hd
  have aux_sym_8407 : E 1 M ≤ aux_sym_10288 M := (aux_sym_5133 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := aux_sym_8235 g M _ (fun e => ack 6 (e + M + 40)) aux_sym_7933 eq ((bM.E 1).mono aux_sym_8407)
    ((aux_sym_10407 bM (Le.pow (Le.aux_decl_256 le_rfl) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_3479)))).trans aux_sym_8407)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (aux_lem_8055 key lv par down aux_sym_8673 hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := aux_sym_8673.2 g M _ aux_sym_7933 t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[aux_sym_10288 M + 2] (δ + aux_sym_10288 M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ aux_sym_10288 M := (aux_le_lem_6896 1 M).trans aux_sym_8407
    have it : ∀ y, aux_sym_6058 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_step_41716 my n => by
      induction n with
      | zero => exact A.aux_decl_256 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.aux_sym_10280 h_step_41716 (A.aux_sym_241 h_step_41716 (Le.add (Le.add (Le.aux_decl_256 ih) (Le.aux_decl_256 (A.aux_decl_256 my))) Le.aux_sym_373)).aux_lem_217
    have my : M ≤ δ + aux_sym_10288 M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.aux_sym_241 (bM.mono my) (Le.pow (Le.aux_decl_256 (it _ (bM.mono my) my (aux_sym_10288 M + 2))) (Le.aux_sym_373 (a := 2)))
    refine h1.trans ?_
    have aux_sym_3409 : aux_sym_6058 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have h_step_36404 : A 0 (δ + M) 3 (aux_sym_10288 M) := (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 (A.aux_decl_256 (Nat.le_add_left M δ))) Le.aux_sym_373)).aux_lem_217
    have h2 : A 0 (δ + M) 5 (δ + aux_sym_10288 M + 1 + (5 * (aux_sym_10288 M + 2) + 2)) :=
      A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.add (Le.aux_decl_256 (A.aux_decl_256 (Nat.le_add_right δ M))) (Le.aux_decl_256 h_step_36404)) Le.aux_sym_373)
        (Le.add (Le.mul Le.aux_sym_373 (Le.add (Le.aux_decl_256 h_step_36404) Le.aux_sym_373)) Le.aux_sym_373))
    generalize δ + aux_sym_10288 M + 1 + (5 * (aux_sym_10288 M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := aux_sym_3409; omega⟩
    rw [hw] at h2 ⊢
    refine aux_le_lem_1387 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (aux_le_lem_1387 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end aux_sym_3620.U
