import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix71
import Proofs.MvPolynomial.MvpolyMatrixDet203
import Proofs.MvPolynomial.MvpolyMatrixDetEq78
import Proofs.Matrix.MatrixDetRingHom34

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxNs1895
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_4729.K
open aux_sym_6671.H (aux_sym_192)
open aux_sym_6671.aux_sym_7103 (aux_sym_5344 aux_decl_38 aux_sym_4596)
open aux_sym_6671.aux_sym_7103.P (aux_eq_lem_482 aux_eq_lem_767 aux_eq_lem_11283 aux_decl_812 aux_sym_6258 of_complex_lem_817 aux_lem_8273)
open aux_sym_6671.Z.AuxNs34 (aux_sym_10380 aux_sym_4255 aux_lem_24660 aux_sym_8451 aux_lem_10051 aux_lem_28435 aux_lem_29732 det_lem_54 aux_mem_lem_2426)
open aux_sym_6671.aux_sym_2902.Ab (of_complex_lem_968)
open aux_sym_4729.aux_sym_6445 (aux_sym_1633 aux_sym_1951 aux_sym_9049 Val aux_sym_3715 aux_sym_10656 aux_lem_14776 aux_le_lem_6523 aux_sym_9924 aux_lem_7231 aux_lem_31347)
variable {D : AuxStruct54} {α : aux_sym_5046 D.n ℚ} {q k n r M Z : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {θ g : aux_sym_3583 D.n ℝ → Fin r → ℂ} {y : aux_sym_3583 D.n ℝ} {F : ℕ → ℕ} {S : aux_sym_10109}
  (lv : aux_sym_6671.F.aux_sym_3085) (it : AuxStruct23.AuxNs2474) (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL)

theorem aux_sym_4537 {κ : Type} [Fintype κ] (i₀ : κ) (x : κ → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ :=
  have : Nonempty κ := ⟨i₀⟩
  (Finite.exists_max fun i => ‖x i‖).imp fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem aux_sym_560 {z : ℚ} (h : aux_sym_1701 Z z) : aux_sym_1701 Z (z : ℝ) := h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z P).trans (by rw [u.2.2.2, map_zero])⟩
def aux_sym_5926 (θ g : aux_sym_3583 D.n ℝ → Fin r → ℂ) (n : ℕ) (x : aux_sym_3583 D.n ℝ) (p : Fin r × Fin r) : ℂ := θ x p.1 ^ n * g x p.2
theorem aux_lem_23524 (B : aux_sym_6058 Z) (l : n ≤ Z) (a : aux_sym_1633 Z (θ y)) (b : aux_sym_1633 Z (g y)) : aux_sym_1633 (A 2 Z) (aux_sym_5926 θ g n y) := by
  obtain ⟨a0, s, s0, a⟩ := a
  obtain ⟨aux_sym_3389, t, t0, b⟩ := b
  obtain ⟨i, u⟩ := Function.ne_iff.1 a0
  obtain ⟨j, v⟩ := Function.ne_iff.1 aux_sym_3389
  refine ⟨Function.ne_iff.2 ⟨(i, j), mul_ne_zero (pow_ne_zero n u) v⟩, s ^ n * t, mul_ne_zero (pow_ne_zero n s0) t0, fun p => ?_⟩
  rw [aux_sym_5926, mul_mul_mul_comm, ← mul_pow]
  exact aux_decl_43 B (AuxNs283 B (j := 0) (a p.1) l) (aux_sym_4729.aux_sym_7103.aux_decl_275 (b p.2))
theorem of_norm_lem_16 (W : AuxStruct23.aux_sym_7418 D 3 θ k) {c : ℝ} (h : ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖g y j‖) : aux_sym_9049 D ((n + 1) * k) (aux_sym_5926 θ g n) := by
  refine ⟨Nat.mul_pos n.succ_pos W.1, fun j f m => ?_⟩
  rw [mul_comm _ k, mul_assoc] at m
  obtain ⟨P, p, e⟩ := (W.2 _ f).1 m
  obtain ⟨C, b⟩ := aux_sym_6445.AuxNs2714.hb p
  refine ⟨|C| * |c| ^ j, fun y u => ?_⟩
  obtain ⟨l, v⟩ := h y u
  obtain ⟨i, w⟩ := aux_sym_4537 l (θ y)
  have t : ‖θ y‖ ^ (n + 1) ≤ |c| * ‖aux_sym_5926 θ g n y‖ := by
    have := norm_le_pi_norm (aux_sym_5926 θ g n y) (i, l)
    rw [aux_sym_5926, norm_mul, norm_pow] at this
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w n) v (norm_nonneg _) (by positivity)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg c)))
  rw [e y u, mul_assoc, ← mul_pow]
  refine (b _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) t j
theorem aux_lem_15474 (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (z : aux_sym_6058 Z) (n : D.n ≤ Z) (h : D.AuxNs199 D α) (s : AuxNs4330 Z α) (c : aux_sym_1951 D Z y) :
    aux_sym_1951 D (A 1 Z) (aux_sym_192 D α y) := by
  obtain ⟨-, -, a, b, -⟩ := aux_sym_6849 D D _ _ y h (L.aux_lem_4423 (aux_sym_10256 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.2.2.1)
  exact ⟨((aux_sym_1033 D).2.1 _ (aux_decl_812 h c.1.1)).2 ((congrArg (D.aux_sym_5355 · _) b).trans (a.trans (((aux_sym_1033 D).2.1 y c.1.1).1 c.1))),
    aux_sym_6445.AuxNs2714.aux_sym_192 z n (fun x => aux_sym_560 (s x.1 x.2.1)) c.2⟩
theorem co (G : AuxStruct114 F) (nm : AuxNs3439 F S) (sd : aux_sym_2788 D Z) (l : AuxNs34 M Z) (c : aux_sym_1951 D Z y) : aux_sym_7604 (F (F Z)) (aux_sym_8608 D ((S.C D).θ M)) := by
  have z : aux_sym_4062 (0 : aux_sym_5046 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.aux_sym_8744 D D 0 y M M Z sd sd l l (fun _ _ => AuxNs924.aux_sym_738 (l.1.trans_le l.2.2)) c.2
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], c.1.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact c.1.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M Z sd l).r
  have B : aux_sym_6058 (F Z) := sd.1.trans (aux_sym_10656 G Z)
  generalize (S.C D).θ M = θ at *
  have := AuxNs366.aux_lem_10622.aux_sym_10768 B
  have : aux_sym_2733 (aux_sym_10768 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) d).comp
  have e : aux_sym_7604 (A 9 (F Z)) fun x : Fin ((S.C D).r M) → ℂ => ∃ a, complexDef_366 D.X θ (fun _ => θ y) (x, a) := aux_sym_10488 (aux_sym_10768 B) 9
  have e' : (fun x : Fin ((S.C D).r M) → ℂ => ∃ a, complexDef_366 D.X θ (fun _ => θ y) (x, a)) = aux_sym_8608 D θ := _root_.funext fun x => propext
    ⟨fun ⟨_, u, m, s, _, a, _, b⟩ => ⟨u, m, s, a, congrArg Prod.fst b⟩,
      fun ⟨u, m, s, a, b⟩ => ⟨_, u, m, s, 1, a, one_ne_zero, Prod.ext b rfl⟩⟩
  rw [e'] at e
  exact aux_lem_31347 e (G.le _)

include lv it in
theorem aux_sym_2926 {𝒯} (B : D.Base 3 θ 𝒯) (W : AuxStruct23.aux_sym_7418 D 3 θ k) (p : 0 < M) (m : D.AuxStruct153 M k f) : ∃ c : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ c * ‖θ y‖ := by
  have L := aux_sym_10278.J.aux_sym_5190 (D := D) lv p
  obtain ⟨P, o, e⟩ := it D 3 _ θ 𝒯 (by decide) dvd_rfl B k 1 _ f m.1 W ⟨L.1, ⟨L.2.1.ne'⟩⟩ fun γ i y u => by
    rw [mul_one]; exact m.2 γ i.1 y u
  refine (aux_sym_6445.AuxNs2714.aux_sym_8370 o 1).imp fun c h y u => ?_
  have ρ := norm_pos_iff.2 (B.model.ne y u)
  have := h _ (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ρ.ne']) _ (e (‖θ y‖ : ℂ)⁻¹ y u)
  rwa [pow_one, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' ρ] at this
include cn sl
theorem aux_lem_13967 (h : D.AuxNs199 D α) (a : q • α ∈ aux_sym_10380 D.n) (a' : q • α⁻¹ ∈ aux_sym_10380 D.n) (m : D.AuxStruct153 3 k f) : D.AuxStruct153 (3 * q ^ 2) k (aux_sym_6671.aux_sym_7103.aux_sym_273 α k f) := by
  obtain ⟨M, -, s⟩ := (sl D α h).1 3 three_pos
  refine ⟨(s k f m).1, fun γ i y u => ?_⟩
  obtain ⟨S, s, e⟩ := aux_sym_4255 h a a' dvd_rfl (aux_sym_8451 i)
  obtain ⟨δ, d, e'⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_28435 h (aux_lem_10051 i)) (aux_lem_29732 h)) s e
  have e1 := aux_eq_lem_482 cn (α := α) (k := k) (f := f) (aux_lem_10051 i) u
  have e2 := aux_eq_lem_482 cn (α := aux_sym_5088 δ) (k := k) (f := f) h u
  rw [aux_eq_lem_767] at e1 e2
  rw [e', mul_assoc, nonsing_inv_mul _ (det_lem_54 h), mul_one, e1] at e2
  have aux_sym_7858 : aux_sym_6671.aux_sym_7103.aux_sym_273 α k (aux_sym_10665.aux_sym_120 D δ k f) y = aux_sym_6671.aux_sym_7103.aux_sym_273 α k f y := congrArg (· / _) (aux_eq_lem_11283 cn m d (aux_decl_812 h u))
  exact ((div_eq_iff (pow_ne_zero k (aux_sym_10665.P.aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 i) u).1)).1 (e2.trans aux_sym_7858)).trans (mul_comm _ _)
include lv it
theorem low {𝒯} (B : D.Base 3 θ 𝒯) (W : AuxStruct23.aux_sym_7418 D 3 θ k) (h : D.AuxNs199 D α) :
    ∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖aux_sym_6671.aux_sym_7103.aux_sym_273 α k (θ · j) y‖ := by
  obtain ⟨M, p, s⟩ := (sl D _ (aux_lem_29732 h)).1 3 three_pos
  choose c hc using fun i => aux_sym_2926 lv it (f := aux_sym_6671.aux_sym_7103.aux_sym_273 α⁻¹ k (θ · i)) B W p (s k _ (of_complex_lem_817 W i))
  obtain ⟨C, l⟩ := Finite.exists_le c
  refine ⟨C, fun y u => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (B.model.ne y u)
  obtain ⟨i, a⟩ := aux_sym_4537 i₀ (θ y)
  obtain ⟨j, b⟩ := aux_sym_4537 i₀ (θ (aux_sym_192 D α y))
  have e := aux_eq_lem_482 cn (α := α⁻¹) (k := k) (f := (θ · i)) h u
  rw [nonsing_inv_mul _ (det_lem_54 h), ← show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, aux_eq_lem_767,
    aux_eq_lem_11283 cn (of_complex_lem_817 W i) (one_mem _) u] at e
  refine ⟨j, a.trans ((congrArg norm e).trans_le ?_)⟩
  change ‖aux_sym_6671.aux_sym_7103.aux_sym_273 α⁻¹ k (θ · i) (aux_sym_192 D α y) / D.aux_sym_9256 (aux_decl_38 α) y ^ k‖ ≤ |C| * ‖θ (aux_sym_192 D α y) j / D.aux_sym_9256 (aux_decl_38 α) y ^ k‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc i _ (aux_decl_812 h u)).trans (mul_le_mul ((l i).trans (le_abs_self C)) b (norm_nonneg _) (abs_nonneg C)))
    (norm_nonneg _)

variable (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_1771 : aux_sym_298.auxDef_11976) (G : AuxStruct114 F) (nm : AuxNs3439 F S)
include ho aux_sym_10256 aux_sym_6849 aux_sym_1033 G nm
theorem aux_sym_10818 (aux_sym_7115 : AuxNs3530.auxDef_8850 F) (va : AuxNs3530.auxDef_663 F S) {B Y : ℕ} (sd : aux_sym_2788 D B) (W : AuxStruct23.aux_sym_7418 D 3 ((S.C D).θ 3) k) (aux_sym_5336 : k ≤ B) (r1 : (S.C D).r 3 ≤ B)
    (c : aux_sym_1951 D B y) (l : q ≤ B) (p : 0 < q) (d : aux_sym_4596 D q α) (s : AuxNs4330 B α) (aux_sym_4378 : F^[30] B ≤ Y) : aux_sym_2618 (S.C D) k Y y α := by
  have u := aux_sym_10656 G
  have up : ∀ j ≤ 30, F^[j] B ≤ Y := fun j e => (aux_lem_14776 G e B).trans aux_sym_4378
  have : aux_sym_2733 (aux_sym_4813 sd.1) q 0 := ⟨l⟩
  have aux_sym_2908 : AuxNs34 (3 * q ^ 2) (F B) := ⟨by positivity, dvd_mul_right _ _, aux_sym_6445.AuxNs2714.AuxNs76 G (aux_le_lem_3231 sd.1 _)⟩
  have aux_sym_2187 : AuxNs34 3 B := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have f1 := fun i => aux_lem_13967 cn sl d.1.1 (aux_mem_lem_2426 d.1.2) (aux_mem_lem_2426 d.2.1.2) (of_complex_lem_817 W i)
  generalize 3 * q ^ 2 = M at aux_sym_2908 f1
  have s1 := aux_sym_9924 sd (u B)
  have N := nm.nm D M _ s1 aux_sym_2908
  obtain ⟨k', aux_sym_5555, bs⟩ := N.bs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero bs.2.1.ne'
  have aux_sym_6691 := (u B).trans (u _)
  have aux_sym_5404 := aux_sym_6691.trans (u _)
  have aux_sym_7296 : aux_sym_6058 (F (F B)) := le_trans sd.1 aux_sym_6691
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7296) n 0 := ⟨n.le_succ.trans aux_sym_5555⟩
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7296) k 0 := ⟨aux_sym_5336.trans aux_sym_6691⟩
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7296) ((S.C D).r M) 0 := ⟨N.r⟩
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7296) ((S.C D).r 3) 0 := ⟨r1.trans aux_sym_6691⟩
  have sz : n + 1 + (S.C D).r M + k + (S.C D).r 3 * (S.C D).r 3 ≤ F (F (F B)) := aux_sym_6445.AuxNs2714.AuxNs76 G (aux_le_lem_3231 aux_sym_7296 _)
  have aux_sym_2616 : F ≤ F^[3] := fun x => aux_lem_14776 G (j := 1) (k := 3) (by decide) x
  have h_step_51333 : Val F D (F B) ((S.C D).θ M) := va D M _ s1 aux_sym_2908
  have v3 : Val F D B ((S.C D).θ 3) := va D 3 B sd aux_sym_2187
  have aux_sym_1305 := fun i => of_complex_lem_968 lv aux_sym_2908.2.1 (of_complex_lem_817 W i)
  have T : ∀ g : _ → Fin _ → ℂ, (∀ j, D.AuxStruct153 M k (g · j)) → (∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖(S.C D).θ 3 y‖ ≤ |c| * ‖g y j‖) →
      (∀ Z ≥ B, ∀ x, aux_sym_1951 D Z x → aux_sym_1633 (F (F Z)) (g x)) → ∀ i, aux_sym_3715 D (aux_sym_1701 Y) k ((S.C D).θ M) fun x j => aux_sym_5926 ((S.C D).θ 3) g n x (i, j) := by
    rintro g fg ⟨c, hc⟩ aux_sym_9042 i
    obtain ⟨t, P, t0, h⟩ := aux_sym_6445.AuxNs2714.aux_lem_24864 lv (fun D M a b => ⟨_, _, _, ((S.C D).base M a b).1⟩) it ho (aux_sym_6445.aux_lem_27188 G (j := 3) (by decide)) D B
      (aux_sym_6445.aux_sym_2117.mono aux_sym_2616 le_rfl (aux_sym_7115 D B sd).1) _ aux_sym_5404 M (n + 1) _ _ k _ (aux_sym_5926 ((S.C D).θ 3) g n) (aux_sym_6445.aux_lem_32283 aux_sym_2908 ((u _).trans (u _))) (by simpa using sz)
      (aux_sym_6445.aux_sym_10954 bs) (aux_sym_6445.Val.mono aux_sym_2616 ((u _).trans (u _)) h_step_51333)
      (fun p => by rw [add_one_mul]; exact aux_sym_6671.aux_sym_2902.Ab.aux_lem_6664 (aux_lem_8273 (aux_sym_1305 p.1) n) (fg p.2)) (of_norm_lem_16 W hc) fun Z z x m =>
        (aux_lem_23524 (le_trans sd.1 ((aux_sym_5404.trans z).trans ((u Z).trans (u _)))) ((n.le_succ.trans aux_sym_5555).trans (G.mono (G.mono (aux_sym_5404.trans z))))
          ((v3 Z (aux_sym_5404.trans z) x m).mono (u _)) (aux_sym_9042 Z (aux_sym_5404.trans z) x m)).mono ((aux_le_lem_6523 (by decide) _).trans (G.le _))
    exact ⟨t, fun j => P (i, j), t0, fun j => ⟨(h _).1, fun m => aux_lem_7231 ((h _).2.1 m) (up 30 le_rfl), (h (i, j)).2.2⟩⟩
  have b := ((S.C D).base 3 (by decide) dvd_rfl).1
  refine ⟨M, n + 1, aux_sym_2908.1, aux_sym_2908.2.1, (aux_sym_6445.aux_sym_10954 bs).2, (le_trans (by omega) sz).trans (up 3 (by decide)), f1,
    aux_lem_31347 (co G nm s1 aux_sym_2908 (c.mono (u B))) (up 3 (by decide)), (h_step_51333 _ le_rfl y (c.mono (u B))).mono (up 2 (by decide)),
    (v3 B le_rfl y c).mono (up 1 (by decide)), fun i => ⟨T _ aux_sym_1305 ⟨1, fun y m => ?_⟩ (fun Z z x m => (v3 Z z x m).mono (u _)) i,
      T (fun x j => aux_sym_6671.aux_sym_7103.aux_sym_273 α k (aux_sym_5344 (S.C D) j) x) f1 (low lv it cn sl b W d.1.1) (fun Z z x m => ?_) i⟩⟩
  · simpa only [abs_one, one_mul] using aux_sym_4537 i _
  · have z' := aux_sym_9924 sd z
    have := aux_sym_6445.AuxNs2714.aux_sym_4819 (v3 _ (z.trans (u Z)) _ ((aux_lem_15474 aux_sym_10256 aux_sym_6849 aux_sym_1033 z'.1 z'.2.1.1 d.1.1 (aux_sym_6445.aux_sym_4876 s z) m).mono (aux_sym_6445.AuxNs2714.AuxNs76 G le_rfl)))
      (inv_ne_zero (pow_ne_zero k (aux_sym_6258 cn d.1.1 m.1.1)))
    simp only [← div_eq_inv_mul] at this
    exact this
variable (cm : aux_sym_3388.aux_sym_3590 F) (aux_sym_7115 : AuxNs3530.auxDef_8850 F) (va : AuxNs3530.auxDef_663 F S) (wr : AuxNs3530.auxDef_1840 F S)
include aux_sym_1771 cm aux_sym_7115 va wr
theorem aux_lem_28453 {H : ℕ → ℕ} (hH : ∀ x, F^[30] x ≤ H x) {R R' : ℕ} (sd : aux_sym_2788 D R) (l : F (F (F R)) ≤ R') : auxDef_1764 H (S.C D) R' := by
  have u := aux_sym_10656 G
  have aux_sym_1247 := (u _).trans l
  have l1 := (u _).trans aux_sym_1247
  have aux_sym_7933 := (u _).trans l1
  have aux_sym_2187 : ∀ x, aux_sym_6058 x → AuxNs34 3 x := fun x b => ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
  have s1 := aux_sym_9924 sd (u R)
  have N := nm.nm D 3 R sd (aux_sym_2187 R sd.1)
  obtain ⟨k, aux_sym_5336, bs⟩ := N.bs
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨y, m, a, e⟩ := cm D R _ sd le_rfl
  have aux_sym_1371 : aux_sym_1951 D (F R) y := ⟨⟨m.1, e⟩, a⟩
  obtain ⟨t, Q, t0, h⟩ := wr D 3 _ s1 (aux_sym_2187 _ s1.1) c k aux_sym_5336 bs
  have cN : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have : aux_sym_2733 (aux_sym_4813 s1.1) c.N 0 := ⟨cN.trans s1.2.1.1⟩
  have : aux_sym_2733 (aux_sym_4813 s1.1) k 0 := ⟨aux_sym_5336⟩
  have : aux_sym_2733 (aux_sym_4813 s1.1) ((S.C D).r 3) 0 := ⟨N.r⟩
  refine ⟨aux_sym_9924 sd aux_sym_7933, aux_sym_6445.aux_lem_29947 ((aux_sym_7115 D R sd).1.gen R le_rfl 3 (aux_sym_2187 R sd.1)) l1, aux_lem_7231 N.ζ l1, aux_lem_31347 (co G nm s1 (aux_sym_2187 _ s1.1) aux_sym_1371) l, c, k, t⁻¹, y,
    (aux_sym_6445.aux_sym_10954 bs).2, (aux_sym_6445.AuxNs2714.AuxNs76 G (aux_le_lem_3231 s1.1 _)).trans aux_sym_1247, ⟨inv_ne_zero t0, fun I => ⟨Q I, by rw [mul_comm]; exact (h I).1,
      fun ν => aux_lem_7231 ((h I).2.1 ν) aux_sym_1247, fun x v => (congrArg (t⁻¹ * ·) ((h I).2.2 x v)).trans (inv_mul_cancel_left₀ t0 _)⟩⟩, aux_sym_1371.mono l1,
    fun B b q lq α p d s => aux_sym_10818 lv it cn sl ho aux_sym_10256 aux_sym_6849 aux_sym_1033 G nm aux_sym_7115 va (aux_sym_9924 sd (aux_sym_7933.trans b)) (aux_sym_6445.aux_sym_10954 bs).2 (aux_sym_5336.trans (l1.trans b))
      (N.r.trans (l1.trans b)) (aux_sym_1371.mono (l1.trans b)) lq p d s (hH B)⟩
theorem aux_sym_374 (D : AuxStruct54) (R : ℕ) (sd : aux_sym_2788 D R) : auxDef_1764 (aux_sym_8270^[3] F) (S.C D) (aux_sym_8270^[3] F R) := by
  rw [aux_sym_6445.aux_lem_14892]
  exact aux_lem_28453 lv it cn sl ho aux_sym_10256 aux_sym_6849 aux_sym_1033 aux_sym_1771 G nm cm aux_sym_7115 va wr (aux_lem_14776 G (by norm_num)) sd (aux_lem_14776 G (j := 3) (by norm_num) R)

end aux_sym_4729.aux_sym_7103.AuxNs1895
