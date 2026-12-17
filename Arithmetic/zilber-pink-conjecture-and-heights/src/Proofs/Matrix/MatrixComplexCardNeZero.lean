import Proofs.MvPolynomial.MvpolyPolyMatrix167

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7188.aux_sym_8736
open Matrix aux_sym_6671.aux_sym_7188.K
open W (aux_sym_1830 AuxNs173 AuxNs2084 aux_decl_190 aux_decl_357)

theorem aux_sym_3067 {κ : Type} {a b : κ → ℂ} {i : κ} (n : a i ≠ 0) (h : ∀ l, b l * a i = b i * a l) : a ≠ 0 ∧ ∃ s : ℂ, b = s • a :=
  ⟨fun z => n (congrFun z i), b i / a i, funext fun l => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, h]⟩

theorem lam : auxDef_12595 := fun aux_sym_1028 pr li n => by
  obtain ⟨c₁, li⟩ := li n
  obtain ⟨c, nu⟩ := aux_sym_373 n c₁
  refine ⟨c, fun D r M w z Δ aux_sym_9054 h_step_50378 E r' u β Q S B aux_sym_9577 hβ hQ aux_sym_3644 aux_sym_6253 sp hS => ?_⟩
  obtain ⟨cd, ch⟩ := ex aux_sym_1028 hβ
  obtain ⟨-, M0, aux_sym_7414, aux_sym_6643, wr'⟩ := E.pos
  have en : aux_decl_190 D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans aux_sym_9054
  have aux_sym_7538 := fun J => (pr D M w r z β J M0 aux_sym_7414 E.aux_sym_4243 hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ aux_decl_190 D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left aux_sym_9054 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have aux_sym_5944 : (aux_decl_190 D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (aux_decl_190 D + 1) ^ aux_decl_190 D * 1) ≤ aux_sym_5578 n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : aux_decl_190 D + 1 ≤ aux_sym_5578 n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans aux_sym_5944
  have aux_sym_5989 : Δ + 1 ≤ aux_sym_5578 n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans aux_sym_5944
  obtain ⟨V, aux_sym_1421, h_step_31345, hV⟩ := nu Δ B aux_sym_9577
  obtain ⟨V₀, h_step_45153, h_step_31759, h_step_47763⟩ := nu Δ 0 le_rfl
  generalize aux_sym_5578 n Δ = Z at aux_sym_5944 eZ aux_sym_5989 aux_sym_1421 h_step_45153
  have aux_sym_6227 : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have aux_sym_3389 : ∀ V : ℝ, 0 ≤ V → 0 ≤ aux_sym_5404 n V := fun V h => by unfold aux_sym_5404 aux_sym_8407; positivity
  have h_step_43129 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := aux_sym_3389 V₀ h_step_31759
    rw [add_zero] at h_step_47763
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans h_step_47763))) hQ
  have mZ : w * (aux_decl_190 D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (aux_decl_190 D + 1) + 1 := Nat.succ_pos _
  have h_step_4370 := Nat.mul_le_mul aux_sym_6227 mZ
  have aux_sym_1291 : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul aux_sym_6227 ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.aux_sym_8220 β hβ _ (aux_sym_10665.P.aux_sym_4150 (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, aux_sym_8244⟩ := aux_sym_187 ch E aux_sym_3644 (fun y m => ⟨t0 y m, fun i => W.aux_sym_3091.mono (ht y m i) h_step_31345⟩) hΔ aux_sym_5944 (by omega) aux_sym_1421 en hI
    rZ eZ fun J => (aux_sym_7538 J).1.1
  have aux_sym_5284 := Nat.mul_le_mul aux_sym_6227 (Nat.mul_le_mul aux_sym_6227 d1)
  have aux_sym_4002 : ∀ i, D.AuxStruct153 M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have aux_sym_3558 := E.dim M _ _ _ M0 aux_sym_4002 aux_sym_6253
  have aux_sym_1489 := aux_sym_9577.trans h_step_31345
  have aux_sym_3836 : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans aux_sym_1421
  have aux_sym_9435 : 1 ≤ V := Nat.cast_one.symm.trans_le (aux_sym_3836 (by omega))
  have aux_sym_6617 : ((w * (aux_decl_190 D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have aux_sym_9048 : ((w * (w * (aux_decl_190 D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 h_step_4370).trans (by push_cast; gcongr)
  have h_step_51795 : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 aux_sym_3558).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (aux_sym_3836 (by omega)) ((pow_le_pow_left₀ (by positivity) (aux_sym_3836 (by omega)) _).trans (pow_le_pow_right₀ aux_sym_9435
      (Nat.pow_le_pow_left aux_sym_9054 2))) (by positivity) aux_sym_1489) ((pow_le_pow_left₀ (by positivity) (add_le_add aux_sym_9048 le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * aux_sym_8407 (n + 2) V + V)) := by unfold aux_sym_8407; positivity
  have p2 : B ≤ (V * V + 1) * V := h_step_31345.trans (le_mul_of_one_le_left aux_sym_1489 (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : aux_sym_3583 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (aux_decl_190 D + 1) + 1) + w * k' ≤ Q → (∀ j, AuxNs367 M w k' S t (g · j) (aux_sym_5404 n V) ∧ D.AuxStruct153 M (w * (w * (aux_decl_190 D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, aux_sym_1830 B (s * u y i)) → ∀ j, aux_sym_1830 ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 aux_sym_6438 ⟨y, hy, i, aux_sym_6135⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, aux_sym_7933, l1, aux_sym_1247⟩ := li D r M w z Δ aux_sym_9054 h_step_50378 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (aux_sym_3389 V aux_sym_1489)
      ⟨aux_sym_3644.1, fun k l => aux_sym_3644.2 k (l.trans a2)⟩ aux_sym_4002 aux_sym_6253 (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, aux_sym_8407, aux_sym_6691⟩ := aux_sym_6438 y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact aux_sym_3067 (i := i) aux_sym_8407 fun l => aux_sym_6691 _) ⟨y, hy, fun o => aux_sym_6135 ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.aux_sym_3091.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, aux_sym_7933, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [aux_sym_1247 y (aux_sym_3644.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := aux_sym_3389 V aux_sym_1489
    have := aux_sym_3836 (a := Δ) (by omega)
    exact W.aux_sym_3091.mono (aux_decl_262 (l1 j) (u := s • u y) hs) (le_trans (add_le_add h_step_51795 (add_le_add (by gcongr) h_step_31345))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have aux_sym_5690 : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, aux_sym_5952⟩ := E.aux_sym_8220 β hβ y hy
    aux_sym_5952 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have aux_sym_403 : ∀ i, D.AuxStruct153 M (w * (w * (aux_decl_190 D + 1) + 1)) fun y => z y i ^ (w * (aux_decl_190 D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact aux_sym_7250 (E.aux_sym_4243 i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (aux_decl_190 D + 1) + 1)) (fun y i => z y i ^ (w * (aux_decl_190 D + 1) + 1)) (w * (aux_decl_190 D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (aux_sym_3836 rZ).trans (le_self_pow₀ aux_sym_9435 n.succ_ne_zero)) (by omega) (fun i => ⟨⟨aux_sym_403 i, fun y m => by
      rw [← mul_pow]
      exact W.aux_sym_3091.mono (W.aux_sym_3091.pow (ht y m i) _) ((mul_le_mul aux_sym_6617 h_step_31345 aux_sym_9577 (by positivity)).trans (le_add_of_nonneg_left p1))⟩, aux_sym_403 i⟩)
    (fun y hy => (aux_sym_5690 y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (aux_sym_5690 x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (aux_decl_190 D + 1) → Fin r) (fun y J => aux_decl_357 D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (aux_sym_3836 rZ) _).trans (pow_le_pow_right₀ aux_sym_9435 (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (aux_sym_3836 aux_sym_6227) (by unfold aux_sym_8407; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), aux_sym_7250 (aux_sym_7538 J) w⟩)
    (fun y hy => (E.aux_sym_8220 β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, aux_sym_8244 J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, aux_sym_3644, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => aux_sym_196 m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J

end aux_sym_6671.aux_sym_7188.aux_sym_8736
