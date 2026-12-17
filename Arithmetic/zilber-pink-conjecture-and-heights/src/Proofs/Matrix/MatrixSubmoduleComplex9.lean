import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Norm.ComplexNormExp6
import Proofs.Matrix.MatrixDetComplexDefs2
import Proofs.Matrix.MatrixComplexEventuallyLe
import Proofs.Matrix.MatrixDetRingHom34

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs755
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H Matrix K Filter Real
variable {F : ℕ → ℕ} {S : aux_sym_10109} {D : AuxStruct54} {α : aux_sym_5046 D.n ℚ} {R r b : ℕ} {y : aux_sym_3583 D.n ℝ}

theorem aux_sym_8177 (𝒯 : Finset (Finset (Fin r))) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (B : aux_sym_6058 R) (l : r ≤ R) (h : aux_sym_7604 R G) :
    (aux_sym_6662 (A 60 R) fun p : ℝ × ℝ => ∀ u, G u → aux_sym_7644 𝒯 p.1 u.2 → aux_sym_7644 𝒯 p.2 u.1) ∧ aux_sym_6662 (A 60 R) fun t : ℝ => ∀ u, G u → aux_sym_7644 𝒯 t u.2 := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 B
  have : aux_sym_2733 (aux_sym_10768 B) r 0 := ⟨l⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) h).aux_decl_24.comp
  exact ⟨aux_sym_10488 (aux_sym_10768 B) 60, aux_lem_13881 (aux_sym_10768 B) 60⟩
theorem aux_decl_78 (h : D.AuxNs199 D α) : aux_sym_3340 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (aux_sym_4062 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.aux_decl_364 0 ≤ ⊥) u), mulVec_zero]
theorem aux_decl_244 : aux_sym_4062 (0 : aux_sym_5046 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem aux_sym_862 (B : aux_sym_6058 R) : AuxNs34 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) B⟩
theorem aux_lem_2655 {K : ℝ} (o : 0 ≤ K) (h : ∀ i j, |(α i j : ℝ)| ≤ K) : ‖aux_sym_192 D α y‖ ≤ D.n * (K * ‖y‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 (aux_sym_4567.aux_le_lem_10202 (M := α.map Rat.cast) h y)
variable (C : D.AuxNs171)
theorem aux_sym_151 : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 (by decide) dvd_rfl).1
theorem aux_sym_233 (h : y ∈ D.X) : 0 < aux_sym_390 (C.𝒯 3) (C.θ 3 y) := by
  obtain ⟨T, m, n⟩ := (aux_sym_151 C).model.aux_sym_4076 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 ((aux_sym_151 C).model.ne y h))⟩
theorem low (aux_sym_2765 : H.aux_sym_9774) (sys : auxDef_11178) (aux_sym_10790 : complexNormExpDef_22) (h : D.AuxNs199 D α) (t : ℝ) :
    ∃ c : ℝ, ∀ y ∈ D.X, 0 ≤ t → exp (-t) ≤ aux_sym_7311 C (aux_sym_192 D α y) → exp (-c) ≤ aux_sym_7311 C y := by
  obtain ⟨c, aux_sym_2765⟩ := aux_sym_2765 D C
  obtain ⟨c', o, lw⟩ := aux_sym_4567.norm_exp_le_of_complex_lem sys aux_sym_10790 (aux_sym_151 C)
  obtain ⟨a, M, 𝒜, M0, -, lv, fa⟩ := AuxNs34.aux_sym_7976 D (∏ p : _ × _, (α⁻¹ p.1 p.2).den) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  obtain ⟨-, ⟨q, -, lv⟩, -⟩ := lv M M0 dvd_rfl
  obtain ⟨K, k⟩ := Finite.exists_le fun p : _ × _ × _ => |(𝒜 p.1 p.2.1 p.2.2 : ℝ)|
  refine ⟨c' * (1 + D.n * (|K| * (c * (1 + t)))), fun y m t0 e => ?_⟩
  obtain ⟨γ, g, n⟩ := aux_sym_2765 _ (AuxNs34.aux_sym_5080 h m) t t0 e
  obtain ⟨i, δ, d, e⟩ := fa _ (aux_sym_4567.aux_lem_28067 ⟨AuxNs34.aux_lem_29732 h, fun i j => Finset.dvd_prod_of_mem (fun p : _ × _ => (α⁻¹ p.1 p.2).den) (Finset.mem_univ (i, j))⟩ (aux_sym_298.aux_sym_9507.aux_lem_7335 (inv_mem g)))
  have m' := AuxNs34.aux_sym_5080 (lv i).1.1 (aux_sym_298.aux_sym_9507.aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 g) (AuxNs34.aux_sym_5080 h m))
  have e' : y = aux_sym_47 δ (aux_sym_192 D (𝒜 i) (aux_sym_47 γ (aux_sym_192 D α y))) := by
    rw [← AuxNs34.aux_eq_lem_7574 δ, ← AuxNs34.aux_lem_29333, ← e, ← aux_sym_4567.aux_eq_lem_7574, mul_assoc, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (L.aux_eq_lem_10532 (R := ℚ) γ).2, mul_one,
      ← AuxNs34.aux_lem_29333, nonsing_inv_mul _ (AuxNs34.det_lem_54 h), AuxNs34.aux_sym_1759]
  refine (exp_le_exp.2 (neg_le_neg ?_)).trans ((lw _ m').trans_eq ((aux_sym_4567.eq_of_complex_finset_lem (aux_sym_151 C) m' d).symm.trans (congrArg _ e'.symm)))
  have := (aux_lem_2655 (abs_nonneg K) fun a b => (k (i, a, b)).trans (le_abs_self K)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (abs_nonneg K)) D.n.cast_nonneg)
  gcongr
theorem ev (c : ℝ) : ∀ᶠ s in atTop, ∀ x, exp (-c) ≤ x → (r : ℝ) ≤ s * x := (eventually_ge_atTop (r * exp c)).mono fun s l x h =>
  le_trans (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]) (mul_le_mul l h (exp_pos _).le (le_trans (by positivity) l))
theorem aux_le_lem_6152 (g : AuxStruct114 F) (s : aux_sym_6058 R) (j : ℕ) {x : ℕ} (h : x ≤ AuxNs924.aux_sym_9569 (AuxNs924.aux_sym_9569 (F^[j] R))) : x ≤ F^[j + 1] R :=
  h.trans ((AuxNs924.aux_le_lem_5047 (k := 2) (s.trans (J.aux_lem_28344 g j.zero_le R))).trans (aux_le_lem_3118 g R))

theorem aux_lem_311 (aux_sym_2765 : H.aux_sym_9774) (sys : auxDef_11178) (aux_sym_10790 : complexNormExpDef_22) (g : AuxStruct114 F) (nm : AuxNs3439 F S) : auxDef_260 (aux_sym_8270 F) S := fun D R b s l α a y m => by
  have n := nm.nm D 3 R s (aux_sym_862 s.1)
  have B := (aux_lem_3922 g s 1).1
  have G := nm.aux_sym_8744 D D α 0 3 3 R s s (aux_sym_862 s.1) (aux_sym_862 s.1) a.2 (fun _ => AuxNs924.aux_sym_738 (le_trans (by decide) s.1)) (aux_decl_78 a.1)
  simp only [add_zero] at G
  set C := S.C D
  have o := aux_sym_233 C (AuxNs34.aux_sym_5080 a.1 m)
  have h_step_47472 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := Nat.cast_le.2 (n.r.trans (J.aux_lem_28344 g (a := 1) (by omega) R))
  have k := of_eventually_filter_lem_11 (AuxNs4961.aux_sym_7269 B) (aux_sym_8177 (C.𝒯 3) B n.r G).1 (fun t => ?_) (fun t t' u _ l h v e d => h v e (aux_lem_8934 l d))
    (b := F^[9] R) (AuxNs4961.aux_eq_lem_6854.le.trans (aux_le_lem_3118 g R)) (by positivity) (fin o ((le n.one o).trans h_step_47472) ((aux_le_lem_6152 g s.1 9 (AuxNs924.aux_sym_351
      (le_trans (by nlinarith) (AuxNs924.aux_le_lem_4 _)) (AuxNs924.aux_sym_351 le_rfl le_rfl))).trans (aux_le_lem_3286 g l))) _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩ ((iff_of_complex_lem_61 one_ne_zero).2 (aux_lem_28974 n.one o (h_step_47472.trans (div_mul_cancel₀ _ o.ne').ge)))
  · have k := aux_le_lem_4145 ((aux_sym_151 C).model.ne y m) ((iff_of_complex_lem_61 one_ne_zero).1 k)
    rw [← inv_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' k.1).2 k.2
  · obtain ⟨c, h⟩ := low C aux_sym_2765 sys aux_sym_10790 a.1 t
    filter_upwards [ev (r := C.r 3) c]
    rintro u e _ ⟨x, m, v, v', z, z', rfl⟩ d
    have k := aux_le_lem_4145 ((aux_sym_151 C).model.ne _ (AuxNs34.aux_sym_5080 a.1 m)) ((iff_of_complex_lem_61 z').1 d)
    exact (iff_of_complex_lem_61 z).2 (aux_lem_28974 n.one (aux_sym_233 C m) (e _ (h x m k.1.le (aux_lem_7908 k.1 k.2))))

theorem lo (g : AuxStruct114 F) (nm : AuxNs3439 F S) (nu : aux_sym_3030 F S) (he : auxDef_260 F S) (aux_sym_4091 : auxDef_2806 F) (iso : auxDef_388 F) (cm : aux_sym_3590 F) (aux_sym_1945 : AuxNs1785 F) (cn : aux_sym_2962 F) :
    aux_sym_2277 (aux_sym_8270 F) S := fun D R b s l y m => by
  have n := nm.nm D 3 R s (aux_sym_862 s.1)
  obtain ⟨k, aux_sym_5336, -, -, aux_sym_4243, -⟩ := n.bs
  obtain ⟨z, aux_sym_10669, aux_sym_3384, zc⟩ := cm.at g s 0 1
  obtain ⟨γ, hγ, a, cs, t, t0, x, aux_sym_9900, tr⟩ := aux_sym_1945.at g s 0 1 (by omega) y m
  have aux_sym_4960 := (cn.at g s 1 2 (by omega) a cs).sys y m γ (aux_sym_298.aux_sym_9507.aux_lem_7335 hγ) ⟨t, t0, x, aux_sym_9900, tr⟩
  replace nu := nu.at g s 0 1
  have s1 := aux_lem_3922 g s 1
  have B := fun j => (aux_lem_3922 g s j).1
  have G := nm.aux_sym_8744 D D 0 z 3 3 _ s1 s1 (aux_sym_862 s1.1) (aux_sym_862 s1.1) (fun _ _ => AuxNs924.aux_sym_738 (le_trans (by decide) s1.1)) aux_sym_3384
    ⟨fun _ => by simp, ⟨by rw [aux_decl_244, mul_zero], zc⟩, fun _ _ => by rw [aux_decl_244, zero_mulVec, zero_add]; exact aux_sym_10669.1⟩
  simp only [aux_decl_244, zero_mulVec, zero_add] at G
  set C := S.C D
  have u : ∀ i j, i ≤ j → F^[i] R ≤ F^[j] R := fun i j h => J.aux_lem_28344 g h R
  have u' : ∀ i j, i ≤ j → ((F^[i] R : ℕ) : ℝ) ≤ (F^[j] R : ℕ) := fun i j h => Nat.cast_le.2 (u i j h)
  have aux_sym_8407 : ∀ j, 1 ≤ F^[j] R := fun j => le_trans (by decide) (B j)
  have h_step_47472 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := (Nat.cast_le.2 n.r).trans (u' 1 9 (by omega))
  have aux_sym_7898 : x ∈ aux_sym_9652 D (F^[1] R) := by obtain ⟨ρ, l, e⟩ := cs.K; exact aux_lem_19794 l (e ▸ aux_sym_9900)
  have d := aux_lem_25851 (AuxNs4961.aux_sym_7269 (B 2)) (aux_sym_8177 (C.𝒯 3) (B 2) (n.r.trans (u 1 2 (by omega))) G).2 (((ev (r := C.r 3) (-log _)).mono fun v e => by
    rintro _ ⟨-, -, _, _, -, z', rfl⟩
    exact (iff_of_complex_lem_61 z').2 (aux_lem_28974 n.one (aux_sym_233 C aux_sym_10669.1) (e _ (by rw [neg_neg, exp_log (aux_sym_233 C aux_sym_10669.1)]))))) (b := F^[9] R) (AuxNs4961.aux_eq_lem_6854.le.trans (aux_le_lem_3118 g R)) le_rfl _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  replace d := aux_le_lem_4145 ((aux_sym_151 C).model.ne z aux_sym_10669.1) ((iff_of_complex_lem_61 one_ne_zero).1 d)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (F^[9] R : ℕ) * ((F^[9] R : ℕ) * ((F^[9] R : ℕ) + 2)) := ⟨_, rfl⟩
  have P : ∀ j ≤ 9, ∀ w : aux_sym_3583 D.n ℝ, ‖w‖ ≤ (F^[1] R : ℕ) + 1 → aux_sym_68 (F^[j] R) w ≤ exp p := fun j h w e =>
    hp ▸ aux_sym_9551 (by positivity) (u' j 9 h) (by linarith [u' 1 9 (by omega)])
  have Q : ∀ w ∈ aux_sym_9652 D (F^[1] R), 1 ≤ exp p * ‖C.θ 3 w‖ := fun w e =>
    (nu w e.1).2.trans (mul_le_mul_of_nonneg_right (P 1 (by omega) w (e.2.trans (lt_add_one _).le)) (norm_nonneg _))
  obtain ⟨i, aux_sym_3, hi⟩ := aux_sym_2187 n.one (aux_lem_7908 d.1 d.2) (Q z aux_sym_10669) h_step_47472
  obtain ⟨α, a1, a2, a3⟩ : ∃ α, aux_sym_7169 D (F^[2] R) α ∧ ‖aux_sym_192 D α x - x‖ ≤ 1 / (F^[1] R : ℕ) ∧
      exp (-((F^[9] R : ℕ) + (F^[9] R : ℕ) + p + p + 1)) ≤ ‖C.θ 3 (aux_sym_192 D α x) i‖ := by
    by_contra! c
    have := hi.trans ((aux_sym_4091.at g s 1 2 (by omega) k aux_sym_5336 _ _ (aux_sym_4243 i) x aux_sym_7898 (fun α a b => (c α a b).le) z aux_sym_10669.1).trans
      (mul_le_mul_of_nonneg_left (P 2 (by omega) z (aux_sym_10669.2.trans (lt_add_one _).le)) (exp_pos _).le))
    rw [← exp_add, exp_le_exp] at this
    linarith
  have aux_sym_6438 : ‖aux_sym_192 D α x‖ ≤ (F^[1] R : ℕ) + 1 := (norm_le_insert' _ x).trans
    (add_le_add aux_sym_7898.2 (a2.trans ((one_div _).trans_le (Nat.cast_inv_le_one _))))
  obtain ⟨j, aux_sym_4182, hj⟩ := aux_sym_2187 n.one (aux_decl_269 (aux_sym_1247 aux_sym_3 a3 ((nu _ (AuxNs34.aux_sym_5080 a1.1 aux_sym_7898.1)).1.trans (P 1 (by omega) _ aux_sym_6438)))
    (he.at g s 2 9 (by omega) α a1 x aux_sym_7898.1) (aux_sym_8407 9)) (Q x aux_sym_7898) h_step_47472
  have aux_sym_5752 := B 9
  obtain ⟨β, c1, c2⟩ := iso.at g s (9 + 1) 11 (by omega) k (aux_sym_5336.trans (u 1 _ (by omega))) _ 1 a (aux_lem_1425 cs (u 1 _ (by omega))) (aux_sym_4243 j)
    (fun w e => (norm_le_pi_norm _ j).trans ((nu w e).1.trans ((aux_le_lem_5750 (u 1 _ (by omega))).trans (one_mul _).ge))) x aux_sym_9900
    (aux_sym_2931 hj ((aux_decl_242 (Nat.ofNat_le_cast.2 aux_sym_5752) hp).trans (Nat.cast_pow _ 5).ge) (aux_le_lem_6152 g s.1 9 (AuxNs924.aux_sym_32
      (le_trans (le_trans (by decide) aux_sym_5752) ((AuxNs924.aux_le_lem_10351 _).trans le_self_add))
      ((AuxNs924.aux_sym_32 le_self_add (le_trans (le_trans (by decide) aux_sym_5752) le_self_add)).trans le_self_add)))) t t0 _ tr
  have e1 : ((F^[11] R : ℕ) : ℝ) + 1 ≤ (F^[11 + 1] R : ℕ) := by
    exact_mod_cast aux_le_lem_6152 g s.1 11 (le_trans (le_trans (by nlinarith) (AuxNs924.aux_le_lem_4 _)) (AuxNs924.aux_le_lem_10351 _))
  have e2 := (aux_lem_2655 (y := aux_sym_47 γ y) (Nat.cast_nonneg _) fun i j => le_trans (by simpa using (AuxNs366.aux_sym_1298 _ _ (K.P.aux_sym_2284 (Rat.castHom ℂ) (c1.2 i j))).1) e1).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.2.1.1).trans (u' 0 (11 + 1) (by omega))) (by positivity))
  rw [one_mul] at c2
  have aux_sym_7858 := aux_decl_269 (aux_sym_1247 aux_sym_4182 (le_trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (u' 11 (11 + 1) (by omega)) (by positivity)))) c2)
    ((nu _ (AuxNs34.aux_sym_5080 c1.1 tr.1)).1.trans (aux_sym_9551 (by positivity) (u' 1 (11 + 1) (by omega)) (add_le_add le_rfl e2)))) (he.at g s 11 (11 + 1) (by omega) β c1 _ tr.1) (aux_sym_8407 _)
  refine (exp_le_exp.2 (neg_le_neg ((aux_sym_6544 (Nat.ofNat_le_cast.2 (B _)) (norm_nonneg y) (aux_sym_4960.trans
    (mul_le_mul_of_nonneg_right (u' 2 _ (by omega)) (by positivity)))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))).trans
    (aux_sym_7858.trans_eq (aux_sym_4567.eq_of_complex_finset_lem (aux_sym_151 C) m hγ))
  exact_mod_cast (aux_le_lem_6152 g s.1 (11 + 1) ((AuxNs924.aux_sym_32 le_self_add (le_trans (le_trans (by decide) (B _)) le_self_add)).trans (AuxNs924.aux_le_lem_10351 _))).trans (aux_le_lem_3286 g l)

end aux_sym_4729.aux_sym_3388.AuxNs755
