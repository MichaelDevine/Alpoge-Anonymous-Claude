import Proofs.General.AuxLeLemmas211
import Proofs.Matrix.MatrixComplexCardNeZero
import Proofs.MvPolynomial.MvpolyMatrixFinrank30

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.aux_sym_8736
open Matrix aux_sym_6671.W.aux_sym_3091
open W (aux_sym_1830)
theorem aux_lem_21780 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {n : ℕ} (_ : n ≤ aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 30 aux_sym_6930) fun x => (n + 1) * (x ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) + x := by
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
theorem aux_lem_32889 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {n c₁ : ℕ} (_ : n ≤ aux_sym_6930) (_ : c₁ ≤ aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 30 aux_sym_6930) fun V => V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n +
    ((V + V * (V * V + 1) + V ^ (n + 1) + aux_sym_5404 n V + 2) ^ c₁ + V) + (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) := by
  simp only [aux_sym_5404, aux_sym_8407]
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
end aux_sym_6671.aux_sym_7188.aux_sym_8736
namespace aux_sym_6671.aux_sym_7188.aux_sym_8736
open Matrix aux_sym_6671.W.aux_sym_3091
open W (aux_sym_1830)
theorem aux_lem_25059 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {n c₁ : ℕ} (h0 : n ≤ aux_sym_6930) (h1 : c₁ ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 32 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun _ : True => aux_sym_373 n c₁) c := by
  obtain ⟨a, s₁, ha⟩ := aux_sym_4729.aux_sym_5247.aux_sym_4631 aux_sym_8675 (aux_lem_21780 aux_sym_8675 h0)
  obtain ⟨b, s₂, hb⟩ := aux_sym_4729.aux_sym_5247.aux_sym_4631 aux_sym_8675 (aux_lem_32889 aux_sym_8675 h0 h1)
  beta_reduce at ha hb
  refine ⟨a * b, aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 s₁ s₂, fun Δ B aux_sym_9577 => ?_⟩
  clear s₁ s₂
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (aux_sym_5578 n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [aux_sym_5578]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ aux_sym_5578 n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩
end aux_sym_6671.aux_sym_7188.aux_sym_8736
namespace aux_sym_6671.aux_sym_7188.aux_sym_8736
open Matrix aux_sym_6671.aux_sym_7188.K
open W (aux_sym_1830 AuxNs173 AuxNs2084 aux_decl_190 aux_decl_357)
set_option maxSynthPendingDepth 3 in
theorem aux_le_lem_9619 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1028 : complexDef_243) (pr : aux_sym_10278.compactDef_4) {n : ℕ} (h0 : n ≤ aux_sym_6930) (li : ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.auxDef_3078 => h n) c) :
    ∃ c ≤ aux_sym_4729.A 32 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.auxDef_1899 => h n) c := by
  obtain ⟨c₁, h1, li⟩ := li
  obtain ⟨c, h2, nu⟩ := aux_lem_25059 aux_sym_8675 h0 h1
  replace li := fun D => li D
  replace nu := fun D => nu D
  refine ⟨c, h2, fun D r M w z Δ aux_sym_9054 h_step_50378 E r' u β Q S B aux_sym_9577 hβ hQ aux_sym_3644 aux_sym_6253 sp hS => ?_⟩
  clear h2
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
namespace aux_sym_6671.aux_sym_7188
open Matrix MvPolynomial
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672 auxDef_11963 AuxNs789 derivationSubfieldComplexDef complexDef_494 complexExpDef_21
theorem aux_lem_30883 (h_step_1052 : complexDef_243) (n₀ : ℕ) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.auxDef_3078 => h n₀) (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  intro D r M w z Δ h_step_30864 h_step_53663 hE k r' n u h g k' S B hB0 hS hu hli hg h_step_51965 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : aux_decl_190 D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_step_1052 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ aux_decl_190 D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have aux_sym_3576 : ∀ j, D.AuxStruct153 M k' (g · j) := fun j => (hg j).1
  choose aux_sym_1895 aux_sym_9233 using fun j => (hg j).2
  let H : aux_sym_3583 D.n ℝ → Fin n → ℂ := fun y j => aux_sym_1895 j ⬝ᵥ u y
  have h_step_20790 : ∀ j, D.AuxStruct153 M k (H · j) := fun j => of_complex_lem_827 hu (aux_sym_1895 j)
  have aux_sym_4586 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => aux_sym_9233 j y hy
  have h_step_34586 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => aux_sym_4586 y hy ▸ (h_step_51965 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_step_51965 y hy).2
    exact ⟨t, fun i => by rw [ht, aux_sym_4586 y hy]; rfl⟩
  have aux_sym_10045 : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, aux_sym_1830 B (t * u y l) := fun y => (hH y y.2).1.2
  have aux_sym_1552 : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, aux_sym_1830 B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (aux_sym_3091.aux_sym_256 : aux_sym_1830 B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose aux_sym_6786 h_step_20926 aux_sym_10045 using aux_sym_10045
  choose tg h_step_27522 aux_sym_1552 using aux_sym_1552
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (aux_sym_6786 p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (aux_sym_6786 p.1 * u p.1 q.2)
  have h_step_10338 : ∀ p q, aux_sym_1830 (B + B) (R p q) := by
    intro p q
    show aux_sym_1830 (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (aux_sym_6786 p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (aux_sym_6786 p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact aux_sym_3091.aux_sym_256
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact aux_sym_3091.mul (aux_sym_1552 _ _) (aux_sym_10045 _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using aux_sym_3091.aux_sym_6061 (aux_sym_3091.mul (aux_sym_1552 p.1 p.2.2) (aux_sym_10045 p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact aux_sym_3091.aux_sym_256
  let V : ((Fin n × Fin r') → ℂ) → aux_sym_3583 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_step_13066 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * aux_sym_6786 p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => aux_sym_1895 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_step_13066]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * aux_sym_6786 p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have h_step_26873 := aux_sym_3091.aux_sym_6646 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_step_10338 hrank x₀ hx₀
  obtain ⟨v, ⟨h_step_51284, h_step_27208⟩, y₂, hy₂, j₂, h_step_49562⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, aux_sym_1830 (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v aux_sym_6589 => show v ∈ Z from hc v aux_sym_6589) h_step_26873
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_step_34586 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_step_26927 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := h_step_51284 (⟨y, hy⟩, i, j)
      rw [h_step_13066] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_step_27522 ⟨y, hy⟩ hg0) (h_step_20926 ⟨y, hy⟩))
      · exact h4
  have h_step_9898 : ∀ j, D.AuxStruct153 M k (V v · j) := fun j => of_complex_lem_827 hu (fun l => v (j, l))
  have h_step_29448 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.AuxStruct153 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      of_complex_lem_954 (of_complex_lem_656 (aux_sym_3576 i) (h_step_9898 j)) (of_complex_lem_656 (aux_sym_3576 j) (h_step_9898 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_step_26927 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : aux_sym_3583 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_step_51707 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have aux_sym_9449 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_step_29448 y hy i j
      rw [ht i, ht j] at h5
      have aux_sym_10106 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 aux_sym_10106).resolve_left aux_sym_9449
    have aux_sym_6613 : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_step_51707 y hy hgy]; ring
    have h_step_39551 : D.aux_sym_8435 (fun y => 1 + m y) := of_complex_lem_102 D (of_complex_lem_811 D 1)
      (of_complex_lem_156 D (of_complex_lem_756 D (h_step_20790 i).1.1 (h_step_9898 j).1.1) (of_complex_lem_756 D (h_step_20790 j).1.1 (h_step_9898 i).1.1))
    rcases hE.aux_sym_10814 k' (g · l₁) (g · l₁) (fun y => 1 + m y) (aux_sym_3576 l₁) (aux_sym_3576 l₁) h_step_39551 aux_sym_6613 with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have aux_sym_7858 : m y₁ = 0 := h_step_51707 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + aux_sym_7858
  obtain ⟨ψ, hψ, h_step_17533⟩ := complex_eq_lem_747 D H (V v) (fun j => (h_step_20790 j).1.1) (fun j => (h_step_9898 j).1.1) h_step_34586
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_step_49562 (by rw [h_step_17533 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.aux_sym_10814 k (V v · j₂) (H · j₂) ψ (h_step_9898 j₂) (h_step_20790 j₂) hψ (fun y hy => h_step_17533 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_step_49562
      rw [h_step_17533 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact aux_sym_3091.mono (h_step_27208 (j, l)) (aux_le_lem_4947 n₀ D.n (aux_decl_190 D) Δ M k n r' B hB0 h_step_30864 (hde.trans h_step_30864) h_step_53663 hr')
    · intro y hy j
      rw [aux_sym_9233 j y hy, ← hc y hy]
      exact (h_step_17533 y hy j).symm
theorem aux_le_lem_4669 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (b : complexDef_243) {n : ℕ} (_ : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 5 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.auxDef_3078 => h n) c := ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, aux_lem_30883 b n⟩
theorem aux_le_lem_8347 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (b : complexDef_243) (p : aux_sym_10278.compactDef_4) {n : ℕ} (h : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 37 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.auxDef_1899 => h n) c :=
  aux_sym_4729.aux_sym_5247.aux_decl_311 (j := 32) (k := 5) (aux_sym_6671.aux_sym_7188.aux_sym_8736.aux_le_lem_9619 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) b p (aux_sym_4729.AuxNs4961.aux_sym_151 h) (aux_le_lem_4669 aux_sym_8675 b h))
end aux_sym_6671.aux_sym_7188
