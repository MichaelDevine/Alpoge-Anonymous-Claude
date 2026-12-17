import Proofs.NumberField.NumberFieldPadicMvpolyLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
variable {S : aux_sym_10109}
theorem aux_lem_30466 {D : AuxStruct54} {U₀} (h : Top.AuxNs3660 D U₀) : Top.auxDef_13952 D := let ⟨E, p, a, _⟩ := h.2; ⟨E, p, a⟩
theorem aux_lt_lem_149 {p c r : ℕ} (v : AuxNs5604 p) (h : ¬ p ∣ r) (d : c.factorial ∣ r) : c < p :=
  not_le.1 fun a => h ((v.hp.1.dvd_factorial.2 a).trans d)
theorem of_log_lem_25 (aux_sym_1457 : aux_sym_8136 → auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_3308 : mvpolyMatrixRingHomDef_6) (ne : mvpolyMatrixAevalDef) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (aux_sym_7536 : primeDef_80) (x : Ext S) : primeDef_152 S := by
  intro D U₀ s y hy k η R i σ hi hh top l _ v ε τ e hτ
  obtain ⟨r₀, _, r2, aux_sym_7269⟩ := x.aux_sym_3262.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, aux_sym_3262⟩ := x.aux_sym_3262.2.1 D (aux_lem_30466 s) r₀ r2
  obtain ⟨_, aux_sym_1573⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, aux_sym_6612, -, aux_sym_1573⟩ := aux_sym_1573 y k η hi hh
  obtain ⟨_, st⟩ := aux_sym_302 aux_sym_3308 ne aux_sym_4826 log h_step_52353 D l
  obtain ⟨_, pl⟩ := aux_sym_195 (aux_sym_1457 x.ar.2.1) h_step_21356
  have := hi.2.1
  have aux_sym_7933 := (Fact.out : l.Prime).pos
  have o : AuxNs231 (K R (l ^ 2 * (9 * r₀)) ⊓ (aux_sym_2949 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (aux_sym_2949 k)) := (aux_lem_21872 R (by positivity)).aux_decl_208
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, aux_sym_6438, aux_sym_6135⟩ := st R v.κ _ _ 1 (one_mem _) (inf_le_left.trans (aux_sym_8480 (dvd_mul_right _ _))) le_rfl
    (fun g a b c => mul_mem (mul_mem a c) (inv_mem a)) (o.aux_sym_204 h_step_21356)
  obtain ⟨k', _, o'⟩ := (o.aux_decl_208 (aux_lem_21872 R (pow_pos aux_sym_7933 j))).mono aux_sym_6438
  obtain ⟨r', r1, u⟩ := aux_lt_lem_148 h_step_21356 (k ⊔ k')
  replace u := of_subgroup_lem_13 u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := pl k N g₁ _ (a3 g₁ a1) (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => aux_le_lem_4969 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (aux_le_lem_4969 le_sup_right (u q O σ a b c d))
  have aux_sym_838 := aux_lt_lem_149 w aux_sym_5404 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, aux_sym_1112⟩ := mul_mem a1 (a2 aux_sym_8407)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, aux_sym_3262, -⟩ := aux_sym_3262 p w y γ aux_sym_6691 (aux_sym_7269 y hi.1 hy) ((aux_iff_lem_1104 (by omega) mk).1 (aux_sym_8480 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (aux_sym_9087 ▸ aux_iff_lem_440.1 aux_sym_1112 _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (aux_sym_1573 p w (mt (fun d => (d.mul_right _).mul_left _) aux_sym_5404) (aux_sym_9087 ▸ aux_iff_lem_440.1 (g₁ * g).2)) (aux_sym_9087 ▸ mk)
  have t := aux_sym_7536 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk aux_sym_3262
  obtain ⟨W, -, aux_sym_3055, aux_sym_2416, aux_sym_9490, -⟩ := t l (by omega)
  obtain ⟨W', -, aux_sym_4648, h_step_39768, aux_sym_2875, -⟩ := t 3 (by omega)
  refine (aux_sym_6135 g aux_sym_8407 ε e τ hτ).trans ?_
  rw [one_mul, ← eq_of_log_lem_2 v.κ aux_sym_4826 log (aux_sym_8480 (dvd_mul_right _ _) m1) e (mul_pos (mul_pos c0 aux_sym_3262.frob.1) one_pos), aux_eq_lem_14260 _ h_step_52353 aux_sym_3055 aux_sym_2416 aux_sym_9490 e,
    ← aux_eq_lem_14260 i h_step_52353 aux_sym_4648 h_step_39768 aux_sym_2875 e]
  exact top.2 ε e _ (pow_mem (aux_sym_8480 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
theorem aux_sym_5212 (x : auxDef_3853 S) {D : AuxStruct54} (s : Top.auxDef_13952 D) : ∃ c : ℕ, ∀ {y k η} (R : AuxNs6127 (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).AuxStruct101 k y →
    (S.C D).AuxNs211 k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, aux_sym_8272 r (K R (N ^ j)) := by
  obtain ⟨c, n, h⟩ := x D s
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, fun {y k η} R N X a b aux_sym_3759 p q => ?_⟩
  obtain ⟨r, aux_sym_6612, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (zmod_card_eq_lem_4 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos aux_sym_6612 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (aux_iff_lem_1104 (pow_pos aux_sym_3759 j) m).2 (h _ q O σ γ (pow_pos aux_sym_3759 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, aux_sym_3759.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (aux_iff_lem_440.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine aux_sym_4811 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (aux_le_lem_5854 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd aux_sym_3759 N.prod_primeFactors_dvd) _)
theorem aux_sym_373 (a a' n n' b b' c : ℕ) : ∃ e : ℕ, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => aux_le_lem_5854 (aux_sym_4811 x (aux_sym_4811 x (aux_le_lem_4120 x (I.trans (aux_le_lem_4120 x (aux_sym_7853 x a') (aux_le_lem_4120 x (aux_sym_7853 x a)
    (aux_le_lem_4120 x (aux_le_lem_5854 N n) (aux_le_lem_5854 N n'))))) d) (aux_sym_4811 x s (aux_sym_4811 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem aux_sym_1194 (aux_sym_1457 : aux_sym_8136 → auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_3308 : mvpolyMatrixRingHomDef_6) (ne : mvpolyMatrixAevalDef) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) : auxDef_997 S := fun x D D' s s' => by
  obtain ⟨a, st⟩ := aux_sym_302 aux_sym_3308 ne aux_sym_4826 log h_step_52353 D 3
  obtain ⟨a', st'⟩ := aux_sym_302 aux_sym_3308 ne aux_sym_4826 log h_step_52353 D' 3
  obtain ⟨b, aux_sym_5985⟩ := aux_sym_5212 x.aux_sym_3262.2.2.2.2.2 s
  obtain ⟨b', h_step_15555⟩ := aux_sym_5212 x.aux_sym_3262.2.2.2.2.2 s'
  obtain ⟨c, pl⟩ := aux_sym_195 (aux_sym_1457 x.ar.2.1) h_step_21356
  refine (aux_sym_373 a a' (D.n ^ 2) (D'.n ^ 2) b b' c).imp fun e h y y' k η R R' i N r g₀ h1 h2 h3 h4 aux_sym_3759 aux_sym_6612 u m m' => ?_
  have := h1.2.1
  have aux_sym_5940 := h2.1
  have aux_sym_7933 := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast aux_sym_3759
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have aux_sym_9616 : 3 ≤ X := by linarith
  have aux_sym_9071 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact aux_le_lem_4120 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := aux_sym_5985 R _ X h1 h2 M0 (by linarith) aux_sym_9071
  obtain ⟨t', aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := h_step_15555 R' _ X h3 h4 M0 (by linarith) aux_sym_9071
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (aux_sym_8480 (dvd_mul_right _ _)) (aux_sym_8480 (dvd_mul_right _ _))
  have op := fun j => (aux_lem_21872 R (pow_pos M0 j)).aux_decl_208 (aux_lem_21872 R' (pow_pos M0 j))
  have aux_sym_4684 : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (aux_ne_zero_lem_1136 R M0).1 (aux_ne_zero_lem_1136 R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (aux_sym_8480 (dvd_pow_self _ (by omega))) (aux_sym_8480 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (aux_sym_8480 (aux_sym_4684 _ _ (by omega))))) aux_sym_6135
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, aux_sym_8407, B, aux_sym_6691, j', aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).aux_sym_204 h_step_21356)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (aux_sym_8480 (aux_sym_4684 j' _ (by omega))))).trans aux_sym_7089
  obtain ⟨p, v, g, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (aux_sym_5404 _ (mul_mem m1 (le (a2 aux_sym_8407)))) (by positivity)
    ((op _).mono s2) (of_subgroup_lem_13 u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      aux_sym_9739 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have aux_sym_1112 := mul_mem aux_sym_8407 (aux_sym_6691 c1)
  have aux_sym_9946 := mul_mem m1 (le (a2 aux_sym_1112))
  have aux_sym_3185 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 aux_sym_1112)
  rw [← mul_assoc] at aux_sym_9946
  refine ⟨p, v, _, c2, aux_sym_10046, mt (·.mul_right _) aux_sym_10146, ⟨aux_sym_9946.1, mul_assoc _ g₂ g ▸ aux_sym_1912 _ aux_sym_1112⟩, ⟨aux_sym_9946.2, aux_sym_4226 g c1⟩,
    aux_iff_lem_1851.2 (aux_sym_8480 (dvd_mul_left _ _) aux_sym_3185.1), aux_iff_lem_1851.2 (aux_sym_8480 (dvd_mul_left _ _) aux_sym_3185.2), aux_sym_4544.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) aux_sym_9071 (by linarith) t1 aux_sym_8421 ?_
  exact_mod_cast aux_sym_9087.trans (Nat.mul_le_mul_left _ (aux_sym_6438.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (aux_ne_zero_lem_1136 R M0).2 (aux_ne_zero_lem_1136 R' M0).2)))))
end aux_sym_6671.aux_sym_3065.B
