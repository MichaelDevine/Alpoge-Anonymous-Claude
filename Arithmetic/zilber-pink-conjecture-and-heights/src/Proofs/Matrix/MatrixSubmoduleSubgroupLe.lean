import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.Complex.ComplexLe4
import Proofs.General.AuxLeLemmas209

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs1125
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248
open aux_sym_4729 (AuxStruct114 aux_sym_1701 aux_sym_2788 aux_sym_6058 A)
open aux_sym_3620 (E)
section
variable {F : ℕ → ℕ} {x i j a b : ℕ}
def L (F : ℕ → ℕ) (x i a : ℕ) : Prop := a ≤ F^[i] x
theorem aux_sym_1197 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ack_succ_right_le_ack_succ_left m (n + k)).trans ((ih (m + 1)).trans_eq (by rw [Nat.add_right_comm]; rfl))
variable (g : AuxStruct114 F)
include g
theorem L.aux_sym_1403 (h : L F x i a) (l : i ≤ j := by norm_num) : L F x j a := le_trans h (aux_le_lem_8743 g l x)
theorem L.up (h : L F x i a) : L F x (i + 1) (F a) := aux_le_lem_9924 g h
theorem L.aux_decl_362 (h : L F x i a) : L F x (i + 1) (A 1 a) := ((aux_le_lem_6523 (by norm_num) a).trans (g.le a)).trans (h.up g)
theorem L.aux_sym_212 (h : L F x i a) (h' : L F x j b) {c : ℕ} (l : ∀ y, a ≤ y → b ≤ y → c ≤ (y + 3) ^ (y + 3)) : L F x (max i j + 1) c :=
  (l _ (h.aux_sym_1403 g (le_max_left i j)) (h'.aux_sym_1403 g (le_max_right i j))).trans
    (((aux_sym_4729.N.aux_sym_302 _).trans (aux_sym_4729.N.aux_sym_7269 _)).trans (L.aux_decl_362 g (le_refl (F^[max i j] x))))
theorem L.aux_sym_6979 (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a ^ b) := h.aux_sym_212 g h' fun y u v =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem L.aux_sym_255 (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a * b) := h.aux_sym_212 g h' fun y u v =>
  le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.ad (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a + b) := h.aux_sym_212 g h' fun y u v =>
  le_trans (by nlinarith) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.aux_decl_347 (h : L F x i a) : L F x (max i i + 1) a.factorial := le_trans (Nat.factorial_le_pow a) (h.aux_sym_6979 g h)
theorem fin (hF : ∀ R, aux_sym_6058 R → F R ≤ ack 23 R) (aux_sym_3409 : aux_sym_6058 x) (i : ℕ) : F^[i] x ≤ ack 24 (x + i) := by
  induction i with
  | zero => exact (lt_ack_right 24 x).le
  | succ i ih =>
    have e : ack 24 (x + (i + 1)) = ack 23 (ack 24 (x + i)) := ack_succ_succ 23 _
    rw [Function.iterate_succ_apply', e]
    exact (g.mono ih).trans (hF _ (le_trans aux_sym_3409 ((Nat.le_add_right x i).trans (lt_ack_right 24 _).le)))
theorem aux_sym_373 (hF : ∀ R, aux_sym_6058 R → F R ≤ ack 23 R) {s g₀ r R M R₂ δ : ℕ} (hR : R = F (s + 65536)) (l : g₀ + r ≤ R)
    (hM : M = (E 9 (g₀ + 65536) + F R).factorial) (bM : aux_sym_6058 M) (h₂ : R₂ = E 95 M + R) (hb : b ≤ (r * r + 1) * M ^ (g₀ + g₀) * F R₂) :
    A 1 (F (A 1 (F (F (A 1 (δ + F (R + M)) + R₂) + R₂) + (b + 65536)) + R₂) + F (R + M)) ≤ ack 26 (δ + s + 1) := by
  have t : δ + s + 65536 + 19 ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (aux_sym_1197 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  have e : ack 26 (δ + s + 1) = ack 25 (ack 26 (δ + s)) := ack_succ_succ 25 _
  rw [e]
  refine le_trans ?_ ((fin g hF (Nat.le_add_left _ (δ + s)) 19).trans (ack_le_ack (by norm_num) t))
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  rw [hx]
  have d : L F x 0 δ := show δ ≤ x by omega
  have n : L F x 0 65536 := show 65536 ≤ x by omega
  have n1 : L F x 0 1 := show 1 ≤ x by omega
  have aux_sym_6895 : L F x 1 R := hR ▸ L.up g (i := 0) (show s + 65536 ≤ x by omega)
  have aux_sym_4870 : L F x 1 g₀ := (Nat.le_of_add_right_le l).trans aux_sym_6895
  have ar : L F x 1 r := (Nat.le_of_add_left_le l).trans aux_sym_6895
  have a3 : L F x 3 (E 9 (g₀ + 65536)) := aux_le_lem_461 g (Nat.le_add_left _ _) ((aux_sym_4870.ad g n).aux_sym_1403 g (j := 2))
  have aux_sym_2996 : L F x 5 M := hM ▸ ((a3.ad g (aux_sym_6895.up g)).aux_decl_347 g).aux_sym_1403 g
  have aux_sym_1912 : L F x 6 (E 95 M) := aux_le_lem_461 g bM aux_sym_2996
  have a2 : L F x 7 R₂ := h₂ ▸ (aux_sym_1912.ad g aux_sym_6895).aux_sym_1403 g
  have aux_sym_1303 : L F x 9 b := le_trans hb ((((((ar.aux_sym_255 g ar).ad g n1).aux_sym_255 g (aux_sym_2996.aux_sym_6979 g (aux_sym_4870.ad g aux_sym_4870))).aux_sym_255 g (a2.up g))).aux_sym_1403 g (j := 9))
  have a7 : L F x 7 (F (R + M)) := ((aux_sym_6895.ad g aux_sym_2996).up g).aux_sym_1403 g
  have aux_sym_8407 : L F x 13 _ := (((((((d.ad g a7).aux_decl_362 g).ad g a2).up g).ad g a2).up g)).aux_sym_1403 g
  exact (((((((aux_sym_8407.ad g (aux_sym_1303.ad g n)).aux_decl_362 g).ad g a2).up g).ad g a7).aux_decl_362 g)).aux_sym_1403 g (j := 19)
end
open Matrix aux_sym_6671 AuxNs1671
variable {n R R' : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)}
theorem ht {x : Fin n → ℚ} (h : aux_sym_4554 R x) (l : R ≤ R') : aux_sym_4554 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem aux_sym_23 {V} (h : AuxNs200 D μ₀ Γ R V) (l : R ≤ R') : AuxNs200 D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem aux_sym_4440 {C C' : ℕ → ℕ} (h : AuxNs6479 D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : AuxNs6479 D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨aux_sym_23 z.1 (l δ), z.2⟩⟩⟩
theorem aux_sym_8430 (h : aux_sym_270 D R) (l : R ≤ R') : aux_sym_270 D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem aux_sym_204 (h : AuxNs73 D μ₀ Γ R) (l : R ≤ R') : AuxNs73 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem aux_decl_274 {K : Type} [CommRing K] {z : K} (h : aux_sym_1701 R z) (l : R ≤ R') : aux_sym_1701 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : AuxStruct54} (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => aux_decl_274 (h.2.2 j) l⟩
theorem aux_sym_6198 {g : ℕ} {B : AuxNs6218 g} (h : aux_sym_8460 B R) (l : R ≤ R') : aux_sym_8460 B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => aux_decl_274 (h.2.2.2 x y z) l⟩
theorem aux_sym_3644 {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {e : AuxNs79 D μ₀ r B 𝔲} (h : aux_sym_4141 e R) (l : R ≤ R') : aux_sym_4141 e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨aux_sym_8430 a l, b.trans l, aux_sym_6198 c l, fun x y => aux_decl_274 (d x y) l, fun x y z => aux_decl_274 (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem card_lem_145 (g r M : ℕ) : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem aux_lem_27367 : auxDef_6071 := fun lm aux_sym_9119 aux_sym_8351 sat aux_sym_9982 F S g1 hF nm emb grp aux_sym_3798 all n D μ₀ Γ s h₀ h₁ h₂ => by
  have aux_sym_8744 : AuxStruct114 F := g1.toAuxStruct114
  have lt := aux_lt_lem_777 aux_sym_8744
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (aux_sym_8430 h₁ (Nat.le_add_right _ _))
  have aux_sym_6612 := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 aux_sym_6612
  obtain ⟨M, hM⟩ : ∃ M, M = (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, AuxNs893.AuxNs34 k g M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((aux_sym_3620.aux_le_lem_9176 l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  have lR := (lt R).le
  have m0 := (lv 9 le_rfl).1
  have aux_sym_9946 : 3 ∣ M := (Nat.dvd_factorial (by norm_num) (by omega)).trans hM.symm.dvd
  have bM : aux_sym_6058 M := le_trans (show 65536 ≤ E 9 (g + 65536) + F R by omega) ((Nat.self_le_factorial _).trans_eq hM.symm)
  obtain ⟨Λ, gp, aux_sym_7635⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨R₂, h2⟩ : ∃ R₂, R₂ = E 95 M + R := ⟨_, rfl⟩
  have aux_sym_1247 : R ≤ R₂ := by omega
  have aux_sym_1112 : M ≤ R₂ := (aux_sym_3620.aux_le_lem_6896 95 M).trans (by omega)
  have s2 := aux_sym_3644 s1 aux_sym_1247
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 aux_sym_9946).1
  obtain ⟨aux_sym_4919, mp, du⟩ := aux_sym_8351 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨aux_sym_9054, up⟩ := du _ (aux_sym_3798 n D μ₀ h₀ g r B 𝔲 e R₂ M Λ s2 (lv 9 le_rfl) aux_sym_1112 gp)
  obtain ⟨𝒯, aux_sym_5355⟩ := L.mod
  have aux_sym_1403 : Monotone fun δ => F (δ + R₂) := fun _ _ l => aux_sym_8744.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := aux_sym_9119 n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ _ gp.1 aux_sym_5355 aux_sym_4919 mp (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) aux_sym_1403 (fun x => (Nat.le_add_right _ _).trans (lt _).le) aux_sym_9054 up
    (all g r M R₂ B (lv 9 le_rfl) ⟨by omega, s2.2.1⟩ s2.2.2.1)
  refine aux_sym_4440 (aux_sym_9982 n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (aux_sym_6612.trans r1)) (aux_sym_8430 s1.1 r1) aux_sym_7635 (aux_sym_204 h₂ (by omega))
    (fun _ _ l => aux_sym_1403 (ack_mono_right 6 (Nat.add_le_add_right (aux_sym_1403 (aux_sym_1403 l)) _)))
    (sat n D μ₀ h₀ Λ _ gp.1 k)) fun δ => aux_sym_373 aux_sym_8744 hF hR.symm s1.2.1 hM bM h2 ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (card_lem_145 _ _ _) (nm.nm _ M R₂ s2.2.2.1.1 ⟨m0, aux_sym_9946, aux_sym_1112⟩).r
end AuxNs5875.AuxNs1125
