import Proofs.Matrix.MatrixFinsetCardIff2
import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Matrix.MatrixFinrankSubmoduleEq10
import Proofs.General.AuxLeLemmas208
import Proofs.Matrix.MatrixDetSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248
open Matrix aux_sym_6671
open aux_sym_9078 (aux_sym_3628 aux_sym_472 AuxNs1940)
open aux_sym_3620 (aux_sym_6058 E Le complexDef_231 aux_sym_302 aux_sym_10407 up aux_sym_8093 aux_le_lem_6896)
open aux_sym_3620.U (A)

theorem AuxNs6479.mono {n : ℕ} {L : MatrixSumStruct n} {J Γ} {C C' : ℕ → ℕ} (h : AuxNs6479 L J Γ C) (l : ∀ δ, C δ ≤ C' δ) : AuxNs6479 L J Γ C' :=
  fun V v => ⟨(h V v).1, fun δ c => let ⟨a, b, d⟩ := (h V v).2 δ c
    ⟨a, b.trans (l δ), fun W w => let ⟨Z, ⟨T, t1, t2⟩, z⟩ := d W w
      ⟨Z, ⟨T, fun f m => (t1 f m).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t2⟩, z⟩⟩⟩
theorem aux_sym_7087.mono {D : AuxStruct54} {R R' : ℕ} (h : aux_sym_7087 D R) (l : R ≤ R') : aux_sym_7087 D R' :=
  ⟨h.1.mono l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩,
    h.2.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 l)⟩⟩
theorem aux_sym_2794 {n g m R R' : ℕ} {L : MatrixSumStruct n} {J} {c : aux_sym_2281.aux_sym_280 L J g m} (h : auxDef_11244 c R) (l : R ≤ R') : auxDef_11244 c R' :=
  ⟨h.1.trans l, h.2.1.trans l, fun i a b => aux_lem_31587 (h.2.2.1 i a b) l, fun i a b => aux_lem_31587 (h.2.2.2 i a b) l⟩
theorem aux_sym_204 {n R R' : ℕ} {L : MatrixSumStruct n} {J Γ} (h : AuxNs73 L J Γ R) (l : R ≤ R') : AuxNs73 L J Γ R' :=
  ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem aux_sym_4243 {κ : Type} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : aux_sym_3620.AuxNs781 Set.univ a P) (l : a ≤ b) : aux_sym_3620.AuxNs781 Set.univ b P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem aux_sym_8030 {m x k a : ℕ} (aux_sym_3409 : aux_sym_6058 x) (h : A m x k a) (j : ℕ) : A m x (k + 2 * j) (E j a) := by
  induction j with
  | zero => rwa [aux_sym_3620.aux_eq_lem_6207]
  | succ j ih => rw [add_comm j, ← aux_sym_3620.aux_eq_lem_9873, mul_add, add_comm (2 * 1), ← add_assoc]; exact ih.aux_sym_10280 aux_sym_3409
theorem aux_sym_6917 (M y : ℕ) (b : aux_sym_6058 y) (l : M ≤ y) (n : ℕ) : A 3 y (3 * n) ((fun δ => ack 8 (δ + M + 3))^[n] y) := by
  induction n with
  | zero => exact A.aux_decl_256 le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.aux_sym_241 b (Le.add (Le.add (Le.aux_decl_256 ih) (Le.aux_decl_256 (A.aux_decl_256 l))) Le.aux_sym_373)).aux_lem_217
theorem fin (x : ℕ) : ack 10 (x + 65536 + 400) ≤ ack 12 (x + 1) := by
  have a : x + 12 ≤ ack 12 x := (add_comm x 12).trans_le (add_lt_ack 12 x).le
  refine le_trans ?_ ((ack_le_ack (le_refl 11) a).trans_eq (ack_succ_succ 11 x).symm)
  refine aux_sym_3620.U.aux_le_lem_1387 10 (y := x + 11) (le_trans ?_ (aux_sym_3620.U.aux_le_lem_1387 10 (y := x + 10) (add_lt_ack _ _).le))
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 10 by norm_num) le_rfl)
  have := Nat.lt_two_pow_self (n := x)
  rw [ack_three, show 10 + 1 + (x + 10) + 3 = x + 24 by ring, pow_add]
  omega
theorem aux_sym_373 {s g R M N q b Δ R' δ : ℕ} (g1 : g ≤ E 8 (s + 65536)) (r : R = E 8 (s + 65536) + E 20 (aux_sym_3620.aux_sym_5807 g)) (m : M ≤ E 21 R) (n : N ≤ M)
    (aux_sym_1323 : q ≤ R) (aux_sym_8407 : b ≤ E 1 M) (d : Δ ≤ E 60 R) (r' : R' ≤ E 60 R) :
    E 1 (2 * q * b * ((fun δ => ack 8 (δ + M + 3))^[g ^ 2 + 2] (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) ^ (g ^ 2 + 2) + 4 ^ g) + R') ≤
      ack 12 (δ + s + 1) := by
  refine le_trans ?_ (fin (δ + s))
  have aux_sym_3409 : aux_sym_6058 (δ + s + 65536) := Nat.le_add_left _ _
  have a0 : A 4 (δ + s + 65536) 16 (E 8 (s + 65536)) := aux_sym_8030 aux_sym_3409 (A.aux_decl_256 (k := 0) (by omega)) 8
  have aux_sym_4870 : A 4 (δ + s + 65536) 16 g := g1.trans a0
  have a1 : A 4 (δ + s + 65536) 21 (aux_sym_3620.aux_sym_5807 g) := A.aux_sym_241 aux_sym_3409 (Le.aux_lem_357 (Le.aux_decl_256 (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 aux_sym_4870) Le.aux_sym_373)).aux_lem_217))
  have a2 : A 4 (δ + s + 65536) 63 R := r.trans_le (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 a0.mono) (Le.aux_decl_256 (aux_sym_8030 aux_sym_3409 a1 20))))
  have a3 : A 4 (δ + s + 65536) 183 (E 60 R) := aux_sym_8030 aux_sym_3409 a2 60
  have am : A 4 (δ + s + 65536) 183 M := (up m).trans a3
  have aux_sym_1303 : A 4 (δ + s + 65536) 185 b := aux_sym_8407.trans (am.aux_sym_10280 aux_sym_3409)
  have aux_sym_6438 : A 4 (δ + s + 65536) 186 (ack 8 (Δ + M + 3)) := (A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.aux_decl_256 (d.trans a3)) (Le.aux_decl_256 am)) Le.aux_sym_373)).aux_lem_217
  have aux_sym_6135 : A 4 (δ + s + 65536) 187 (E 1 (δ + R')) := (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 (A.aux_decl_256 (by omega))) (Le.aux_decl_256 (r'.trans a3)))).aux_sym_10280 aux_sym_3409
  have l : M + 65536 ≤ ack 8 (Δ + M + 3) := by
    refine le_trans ?_ (aux_sym_3620.U.aux_le_lem_1387 7 (y := Δ + M + 2) (aux_sym_3620.U.aux_le_lem_1387 7 (y := Δ + M + 1) (add_lt_ack _ _).le))
    refine le_trans ?_ (ack_le_ack (show 3 ≤ 7 by norm_num) (add_lt_ack _ _).le)
    have := Nat.lt_two_pow_self (n := Δ + M)
    rw [ack_three, show 7 + (7 + 1 + (Δ + M + 1)) + 3 = Δ + M + 19 by ring, pow_add _ _ 19]
    omega
  have aux_sym_1912 : A 4 (δ + s + 65536) 189 (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) := A.aux_sym_241 aux_sym_3409 (Le.add (Le.mul (Le.aux_decl_256
    (d.trans a3.mono)) (Le.mul (Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_1303.mono)) (Le.aux_decl_256 aux_sym_6135))) (Le.aux_decl_256 aux_sym_6438.mono))
  have i := aux_sym_6917 M (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) (le_trans (by omega) (l.trans (Nat.le_add_left _ _)))
    (le_trans (by omega) (l.trans (Nat.le_add_left _ _))) (g ^ 2 + 2)
  have gg : ∀ k j, Le (j + 3) (ack (4 + 6) (δ + s + 65536 + (16 + k))) (g ^ 2 + 2) := fun k j =>
    Le.add (Le.pow (Le.aux_decl_256 (aux_sym_4870.mono (Nat.le_add_right _ _))) Le.aux_sym_373) Le.aux_sym_373
  have a7 := i.trans (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 aux_sym_1912) (Le.mul Le.aux_sym_373 (gg 173 _)))).aux_lem_217
  exact ((A.aux_sym_241 aux_sym_3409 (Le.add (Le.mul (Le.mul (Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_sym_1323.trans a2.mono))) (Le.aux_decl_256 aux_sym_1303.mono)) (Le.add (Le.pow (Le.aux_decl_256 a7)
    (gg 176 _)) (Le.pow Le.aux_sym_373 (Le.aux_decl_256 aux_sym_4870.mono)))) (Le.aux_decl_256 (r'.trans a3.mono)))).aux_sym_10280 aux_sym_3409).mono

theorem top (pt : aux_sym_2281.auxDef_2992) (on : aux_sym_2281.auxDef_3747) : auxDef_6280 := fun aux_sym_5615 bal aux_sym_680 den sep aux_sym_407 aux_sym_7605 mul aux_sym_9767 aux_sym_3797 fib h_step_35342 aux_sym_3750 aux_sym_8235 aux_sym_7180 aux_sym_9982 good aux_sym_1650
    n L J₀ Γ s g₀ m₀ c₀ h₀ h₁ h₂ h₃ h₄ => by
  let D : AuxStruct54 := ⟨n, L, J₀, h₀⟩
  have n0 : aux_sym_7087 D (s + 65536) := ⟨Nat.le_add_left _ _, ⟨h₁.1.trans (Nat.le_add_right _ _), fun i j k => (h₁.2 i j k).trans
    (Nat.cast_le.2 (Nat.le_add_right _ _))⟩, h₄.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩⟩
  obtain ⟨g, m, c, q, q0, aux_sym_1323, cs, aux_sym_3452⟩ := bal D g₀ m₀ c₀ _ n0 (aux_sym_2794 h₃ (Nat.le_add_right _ _))
  obtain ⟨y, u, tr, -⟩ := aux_sym_5615 D _ n0
  choose! τ aux_sym_4565 using on g _ m _ _ c D.mem
  obtain ⟨R, hR⟩ : ∃ R, R = E 8 (s + 65536) + E 20 (aux_sym_3620.aux_sym_5807 g) := ⟨_, rfl⟩
  have r1 : E 8 (s + 65536) ≤ R := (Nat.le_add_right _ _).trans_eq hR.symm
  have r2 : E 20 (aux_sym_3620.aux_sym_5807 g) ≤ R := (Nat.le_add_left _ _).trans_eq hR.symm
  have n1 := n0.mono ((aux_le_lem_6896 8 _).trans r1)
  have b := n1.1
  have c1 := aux_sym_2794 cs r1
  have aux_sym_6713 := good g _ (Nat.factorial_pos _) dvd_rfl
  have aux_sym_5381 : (0 : ℝ) < 1 / aux_sym_9078.N.aux_sym_27 g := one_div_pos.2 (by exact_mod_cast aux_sym_9078.N.aux_lt_lem_743 g)
  have aux_sym_816 : (1 / aux_sym_9078.N.aux_sym_27 g : ℝ)⁻¹ ≤ R := by rw [one_div, inv_inv]; exact_mod_cast aux_sym_6713.red.2.2.trans r2
  have aux_sym_3555 : ∀ k, auxDef_6406 g (E k R) := fun k => ⟨_, aux_sym_5381, aux_sym_3620.aux_le_lem_179 k aux_sym_816, fun σ h => (aux_sym_6713.red.1 σ h).imp fun _ => aux_sym_6713.red.2.1 _⟩
  obtain ⟨B, aux_sym_8407, aux_sym_3836⟩ := aux_sym_680 D g m c R n1 c1 q τ q0 aux_sym_3452 aux_sym_4565
  obtain ⟨N₀, d1, d2⟩ := den D g m c R n1 c1
  obtain ⟨N, aux_sym_3759, aux_sym_10678, sp⟩ := sep D g m c R n1 c1 (aux_sym_3620.aux_eq_lem_6207 R ▸ aux_sym_3555 0) τ aux_sym_4565
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * aux_sym_3620.aux_sym_5807 g := ⟨_, rfl⟩
  have M0 : 0 < M := (Nat.mul_pos (Nat.mul_pos three_pos aux_sym_3759) (Nat.factorial_pos _)).trans_eq hM.symm
  have aux_sym_1090 : M ≤ E 21 R := hM.trans_le (aux_sym_302 b (.mul (.mul .aux_sym_373 (.aux_decl_256 aux_sym_10678)) (.aux_decl_256 (aux_sym_8093 _ ((aux_le_lem_6896 20 _).trans r2)))))
  have M2 : ∀ k, E k M ≤ E (k + 21) R := fun k => (aux_sym_3620.aux_le_lem_7464 k aux_sym_1090).trans_eq (aux_sym_3620.aux_eq_lem_9873 _ _ _)
  have aux_sym_5355 : aux_sym_3620.aux_sym_5807 g ∣ M := by rw [hM]; exact dvd_mul_left _ _
  obtain ⟨bM, aux_sym_3479⟩ := aux_sym_3620.U.aux_le_lem_9838 M0 aux_sym_5355
  obtain ⟨lv, aux_sym_6077, aux_sym_7538⟩ := aux_sym_3750 g M M0 aux_sym_5355
  obtain ⟨aux_sym_9404, cg⟩ := mul g M _ lv.1
  obtain ⟨𝒥, aux_sym_5344⟩ := aux_sym_7605 D g _ τ B q y u aux_sym_3836 tr
  have fx : ∀ v : aux_sym_3583 D.n ℝ, W.aux_sym_1372 1 *ᵥ v = v := fun v => by rw [show W.aux_sym_1372 1 = 1 from aux_sym_6671.L.aux_eq_lem_4667, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (aux_sym_5527 D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ aux_sym_472 g M, aux_decl_789 τ γ δ :=
    ⟨(aux_sym_10278.R.aux_sym_7730 aux_sym_3836 1 ⊓ (aux_sym_472 g M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have lm : aux_sym_2064 τ M Λ := ⟨hΛ, fun δ d x hx x' hx' e => by
    have aux_sym_3308 : (N : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact ((dvd_mul_left N 3).mul_right _).mul_left 2)
    obtain k | k := (good g M M0 aux_sym_5355).base.aux_sym_6874 δ d
    · exact sp δ (fun i j => aux_sym_3308.trans (k i j)) x hx x' hx' e
    have aux_sym_6568 := fun x hx => AuxNs383.Top.aux_eq_lem_9749 aux_sym_9078.aux_lem_15994 δ (aux_sym_4565 x hx).1.1
    obtain ⟨γ, t⟩ := sp ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => aux_sym_3308.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (aux_sym_6568 x hx).symm)
    exact ⟨γ, t.1, fun x hx => (t.2 x hx).trans (aux_sym_6568 x hx)⟩⟩
  have aux_sym_7635 := aux_sym_407 D g _ τ B q (2 * M ^ 2) (E 22 R) Λ (n1.mono (aux_le_lem_6896 _ _)) aux_sym_3836 (aux_sym_3555 22) (aux_sym_8093 _ c1.1) (up aux_sym_8407) (aux_sym_8093 _ (aux_sym_1323.trans r1))
    (by positivity) (aux_sym_302 b (.mul .aux_sym_373 (.pow (.aux_decl_256 aux_sym_1090) .aux_sym_373))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => aux_sym_10278.R.aux_decl_416 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩
  have ad := aux_sym_2281.B.aux_decl_282 aux_sym_9078.aux_lem_29848 (aux_sym_4565 _ aux_sym_10665.P.aux_sym_4150)
  obtain ⟨⟨Z, aux_sym_7014, aux_sym_619⟩, up'⟩ := h_step_35342 g M _ _ _ lv ad (fib g M _ _ (E 44 R) N₀ _ _ (good g M M0 aux_sym_5355) aux_sym_6077 (up (M2 20)) (M2 23)
    ((aux_sym_1650 g _ R b c1.1 aux_sym_5381 aux_sym_816).mono (aux_sym_3620.aux_le_lem_10282 le_rfl)) ad d2 (up d1))
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_7635 aux_sym_7014 up'
  have aux_sym_3389 : 0 < 8 * M ^ 2 * (Fintype.card (aux_sym_9078.aux_sym_6119 g M)).factorial := by positivity
  have aux_sym_6691 : 8 * M ^ 2 * (Fintype.card (aux_sym_9078.aux_sym_6119 g M)).factorial ≤ E 1 M := aux_sym_10407 bM (.mul (.mul .aux_sym_373 (.pow (.aux_decl_256 le_rfl) .aux_sym_373))
    (.aux_lem_357 (.aux_sym_224 (by simp) (.pow (.aux_decl_256 le_rfl) (.add (.aux_decl_256 aux_sym_3479) (.aux_decl_256 aux_sym_3479))))))
  have ev : Even (8 * M ^ 2 * (Fintype.card (aux_sym_9078.aux_sym_6119 g M)).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (aux_sym_9078.aux_sym_6119 g M)).factorial = β at aux_sym_9404 aux_sym_3389 aux_sym_6691 ev
  have cm : Monotone fun δ => ack 8 (δ + M + 3) := fun _ _ h => ack_le_ack le_rfl (by omega)
  have am : Monotone fun k => E (2 + 44) R * (2 * β * k) + ack 8 (E (2 + 44) R + M + 3) := fun _ _ h => by beta_reduce; gcongr
  have aux_sym_9222 : 3 ∣ M := by rw [hM]; exact (dvd_mul_right 3 N).mul_right _
  refine AuxNs6479.mono (aux_sym_9982 D Λ Γ _ _ (b.E _) aux_sym_7635 (aux_sym_204 h₂ (aux_sym_8093 _ ((Nat.le_add_right _ _).trans ((aux_le_lem_6896 8 _).trans r1)))) ?_
    (aux_sym_7180 D g m c τ M Λ _ (fun ω => 2 * q * β * (ω + 4 ^ g)) _ aux_sym_4565 lv lm am
      (fun x => (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (aux_sym_9767 D g m c τ M _ Λ _ β 𝒥 aux_sym_4565 lv.1 aux_sym_9222 lm (by omega) aux_sym_3389 ev aux_sym_9404 aux_sym_5344) (fun k f h => ?_) fun δ V v o =>
        aux_sym_8235 g M _ _ _ V lv cm (fun x => le_trans (by omega) (lt_ack_right 8 _).le) aux_sym_7538 aux_sym_619.1 (((aux_sym_7538 _ Z aux_sym_7014).2.2 _ aux_sym_619).imp fun _ k =>
          ⟨fun P p => aux_sym_4243 (k.1 P p) (Nat.le_add_left _ _), k.2⟩) v o))
    fun δ => aux_sym_373 cs.1 hR aux_sym_1090 le_rfl (aux_sym_1323.trans r1) aux_sym_6691 (up le_rfl) (up le_rfl)
  · exact fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (cm.iterate _ (am h)) _) _)
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_3797 D g m c τ M _ Λ _ β 𝒥 aux_sym_4565 lv.1 aux_sym_9222 lm (by omega) aux_sym_3389 ev aux_sym_9404 aux_sym_5344 k f h
  have e : τ '' aux_sym_3459 D f = {σ ∈ aux_sym_9078.aux_sym_108 c.aux_sym_260 | w σ = 0} := Set.ext fun σ => ⟨by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(aux_sym_4565 x hx.1).1, (aux_sym_2416 x hx.1).2 hx⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, o⟩ := pt g _ m _ _ c D.mem σ h1
      obtain rfl : τ x = σ := (aux_sym_9078.aux_lem_18853 g).2.1 (aux_sym_4565 x hx).1.1 h1.1 ((aux_sym_4565 x hx).2.trans o.2.symm)
      exact ⟨x, (aux_sym_2416 x hx).1 h2, rfl⟩⟩
  rw [e]
  exact ⟨(up' _ w aux_sym_3055).1, fun Y aux_sym_2778 y2 h_step_28263 => ((up' _ w aux_sym_3055).2 Y aux_sym_2778 y2 h_step_28263).imp fun _ k => ⟨aux_sym_4243 k.1 (Nat.le_add_right _ _), k.2⟩⟩

end aux_sym_4729.B
