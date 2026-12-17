import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_6115
open Matrix NumberField Module L aux_sym_6929.AuxNs1318 B Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 numberFieldFinrankLogDef_52 auxDef_5558)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_2639.R (aux_lem_15314 aux_sym_7599 aux_lem_13978 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406)
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_6671.LT (aux_sym_5937 aux_sym_10566 complex_eq_lem_688)
open aux_sym_10278 (aux_sym_9701)
open scoped IntermediateField
section
section
variable {k k' : AuxStruct297} {r r' : ℕ}
theorem aux_lem_25874 (a : AuxNs4222 r (aux_sym_2949 k)) (b : AuxNs4222 r' (aux_sym_2949 k')) : AuxNs4222 (r * r') (aux_sym_2949 (k ⊔ k')) := fun q O σ p n v i =>
  aux_iff_lem_440.2 (sup_le (a := k) (b := k') (c := (RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField (map_ratCast σ))
    (aux_iff_lem_440.1 (of_subgroup_lem_13 a (dvd_mul_right _ _) q O σ p n v i)) (aux_iff_lem_440.1 (of_subgroup_lem_13 b (dvd_mul_left _ _) q O σ p n v i)))
theorem aux_lem_2991 {D : AuxStruct54} {C : D.AuxNs171} {y} {R : AuxNs6127 C k y} {σ τ} (h : R.aux_sym_10149 r σ τ) (d : r' ∣ r) : R.aux_sym_10149 r' σ τ := aux_iff_lem_1851.2 (aux_sym_8480 d (aux_iff_lem_1851.1 h))
theorem aux_sym_9368 (k : AuxStruct297) {η : ℝ} (h : 0 ≤ η) : 2 ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by positivity)
end
variable {S : aux_sym_10109} (aux_sym_2417 : numberFieldFinrankLogDef_52 S) (h_step_21356 : numberFieldFinrankDef_77)
include aux_sym_2417 h_step_21356
theorem aux_sym_363 (D : AuxStruct54) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ c : ℕ, ∀ {y k η}, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
    ∃ (k₀ : AuxStruct297) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).AuxStruct101 k₀ y ∧ (S.C D).AuxNs211 k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ AuxNs4222 r (aux_sym_2949 k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, h⟩ := aux_sym_2417 D
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  obtain ⟨r, aux_sym_6612, u⟩ := aux_lt_lem_148 h_step_21356 ℚ⟮ζ⟯
  refine ⟨c + r + 1, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    aux_lem_15314 i' le_sup_left inferInstance, aux_sym_7599 o' le_sup_left le_rfl, mul_pos d0 aux_sym_6612, aux_lem_25874 (h_step_21356 k₀).2 u,
    aux_sym_1149 (aux_sym_9368 k o.1) d0 aux_sym_6612 (by rwa [Nat.cast_natAbs, Int.cast_abs]) (log_le_lem_88 (aux_sym_9368 k o.1) r)⟩
variable (mk : auxDef_1862) (aux_sym_3843 : aux_sym_6929.auxDef_3310)
include mk aux_sym_3843
theorem aux_lem_3 (aux_sym_1194 : auxDef_3310 S) (aux_sym_8208 : finrankComplexLogDef S) {D U₀ D' h_step_45381} (s : Top.AuxNs3660 D U₀) (s' : Top.AuxNs3660 D' h_step_45381) (a : ℕ) {n₀ : ℕ} (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c : ℕ, ∀ y ∈ aux_sym_4713 U₀, ∀ y' ∈ aux_sym_4713 h_step_45381, ∀ k η (k₁ : AuxStruct297) (r₁ : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
    (S.C D').AuxStruct101 k y' → (S.C D').AuxNs211 k y' η → FiniteDimensional ℚ k₁ → AuxNs4222 r₁ (aux_sym_2949 k₁) →
    ∃ (k' : AuxStruct297) (R : AuxNs6127 (S.C D) k' y) (R' : AuxNs6127 (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).AuxStruct101 k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : AuxNs5604 p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, AuxNs2424.aux_sym_7783 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.aux_sym_10149 N σ τ ∧
        R.aux_sym_8530 σ p d ∧ R'.aux_sym_8530 σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨c₁, N₁, ζ, n1, az, h₁⟩ := aux_sym_8208 D U₀ s
  obtain ⟨c₂, N₂, ζ', aux_sym_6544, h_step_4365, h₂⟩ := aux_sym_8208 D' h_step_45381 s'
  obtain ⟨b₁, g₁⟩ := aux_sym_363 aux_sym_2417 h_step_21356 D az
  obtain ⟨b₂, g₂⟩ := aux_sym_363 aux_sym_2417 h_step_21356 D' h_step_4365
  obtain ⟨c, h⟩ := aux_sym_1194 D D' (aux_lem_30466 s) (aux_lem_30466 s')
  obtain ⟨w⟩ := (aux_sym_3843 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional h_step_4365.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  constructor
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, aux_sym_10534, aux_sym_3823⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', h_step_32677, h_step_54038, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := aux_lem_15314 j m inferInstance
  replace j' := aux_lem_15314 j' m' inferInstance
  replace q := aux_sym_7599 q m le_rfl
  replace q' := aux_sym_7599 q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, aux_sym_6612, aux_sym_1028, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', aux_sym_2837, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g aux_sym_3759 r1 aux_sym_3308 x aux_sym_3939 bN aux_sym_8942 => ?_⟩
  obtain ⟨p, v, σ, cp, e, aux_sym_10535, aux_sym_5862, tp', cn, h_step_23346, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (of_subgroup_lem_13 (aux_lem_25874 (aux_lem_25874 aux_sym_10534 h_step_54038) u) ((mul_dvd_mul_left _ aux_sym_3308).mul_right _))
    (aux_sym_8480 ((dvd_mul_right _ _).mul_right _) g.1) (aux_sym_8480 ((dvd_mul_right _ _).mul_right _) g.2)
  have G := aux_lem_2650 (aux_lem_2991 cn (dvd_mul_left _ _)) g.1
  have G' := aux_lem_2650 (aux_lem_2991 h_step_23346 (dvd_mul_left _ _)) g.2
  obtain ⟨d, aux_sym_2926, aux_sym_7974⟩ := n p v σ _ cp e (fun a => aux_sym_10535 ((a.mul_right _).mul_left _)) (aux_lem_2991 G ((dvd_mul_right _ _).mul_left _)) aux_sym_5862
  obtain ⟨d', aux_sym_6964, h_step_4980⟩ := n' p v σ _ cp e (fun a => aux_sym_10535 ((a.mul_left _).mul_left _)) (aux_lem_2991 G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => aux_sym_10535 ((a.mul_left _).mul_right _), aux_lem_2991 cn (dvd_mul_right _ _), aux_sym_7974, h_step_4980, ?_⟩
  have aux_sym_5940 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_10151 := (aux_sym_9368 k aux_sym_5940).trans x
  have e1 := aux_sym_4811 aux_sym_10151 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (aux_le_lem_4120 aux_sym_10151 aux_sym_3939 (aux_sym_7853 aux_sym_10151 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (aux_le_lem_4120 aux_sym_10151 (aux_decl_233 (a := finrank ℚ k) (by linarith)) (aux_decl_233 (a := η) (by linarith)))
  have e2 := aux_sym_4811 aux_sym_10151 e1 (aux_decl_233 aux_sym_10151)
  have aux_sym_7858 := bp.trans (aux_le_lem_5854 (aux_sym_4811 aux_sym_10151 (aux_sym_4811 aux_sym_10151 (aux_sym_4811 aux_sym_10151 e1 ((Nat.cast_mul _ _).trans_le (aux_le_lem_4120 aux_sym_10151 (aux_decl_233 bN) (aux_sym_7853 aux_sym_10151 _)))) (aux_sym_1149 aux_sym_10151 (by positivity)
    (by positivity) (aux_sym_1149 aux_sym_10151 (by positivity) r1 (aux_sym_1149 aux_sym_10151 t0 h_step_32677 (aux_sym_3823.trans (aux_le_lem_5854 (aux_decl_233 x) _)) (bt'.trans (aux_le_lem_5854 (aux_decl_233 x) _))) aux_sym_8942)
      (aux_sym_1149 aux_sym_10151 aux_sym_6612 aux_sym_2837 (aux_sym_1028.trans (aux_le_lem_5854 e2 _)) (br'.trans (aux_le_lem_5854 e2 _))))) (aux_decl_233 aux_sym_10151)) c)
  exact aux_sym_4811 aux_sym_10151 aux_sym_7858 (aux_sym_4811 aux_sym_10151 (le_trans (by exact_mod_cast aux_sym_2926) (aux_le_lem_5854 aux_sym_7858 c₁)) (le_trans (by exact_mod_cast aux_sym_6964) (aux_le_lem_5854 aux_sym_7858 c₂)))
theorem aux_decl_167 (aux_sym_3763 : auxDef_3040) (aux_sym_5615 : auxDef_11148) (log : auxDef_13449) (aux_sym_10256 : F.aux_sym_3740) : auxDef_5272 S := fun ty aux_sym_1194 aux_sym_8208 D U₀ s => by
  obtain ⟨N₀, -, -, c, h⟩ := aux_lem_3 aux_sym_2417 h_step_21356 mk aux_sym_3843 aux_sym_1194 aux_sym_8208 s s 1 one_pos
  obtain ⟨b, aux_sym_3389, pj⟩ := aux_sym_3763 D
  constructor
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => aux_iff_lem_440.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have aux_sym_5940 := o.1
  have x := aux_sym_9368 k aux_sym_5940
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, aux_sym_7974, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (aux_decl_233 (by linarith))
    (by push_cast; linarith) (log_le_lem_88 x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, aux_sym_10535, -, h_step_4980, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (aux_decl_233 (by linarith)) (by push_cast; linarith) (aux_decl_233 ((Real.log_le_self p0).trans (by linarith)))
  have t := (aux_sym_5615 D U y e.1).1
  obtain ⟨⟨N, aux_sym_9054⟩, dp, -⟩ := aux_sym_10256 D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 aux_sym_9054
  have aux_sym_3759 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_9054.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.aux_sym_8530 σ p d → l ≠ p → aux_sym_8736 (aux_sym_10744 l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • aux_sym_3395 P).map (Rat.castHom _)) := fun {p d} d' σ l _ aux_sym_7974 a i j => by
    obtain ⟨w⟩ := (aux_sym_3843 l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((aux_sym_7974.2 l w A a hA).2 U e) (aux_sym_7974.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (aux_iff_lem_1783 (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • aux_sym_3395 P) N aux_sym_3759 fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l h_step_4980 fun a' => aux_sym_10535 (a' ▸ a ▸ dvd_rfl)
    · exact key d' l aux_sym_7974 a
  have := aux_sym_7974.1
  have := h_step_4980.1
  refine ⟨b * d ^ 2 * d' ^ 2, aux_lem_23574 (by positivity) (_ / N) (div_mul_cancel₀ _ aux_sym_3759) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ aux_sym_3759, aux_sym_122.aux_eq_lem_11509, aux_sym_122.aux_eq_lem_11509, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact aux_le_lem_4120 x (aux_le_lem_4120 x (aux_sym_7853 x b) (aux_le_lem_5854 ((u ..).2.trans bp) 2)) (aux_le_lem_5854 (((u ..).2.trans bp').trans (aux_le_lem_5854 (aux_sym_4811 x (aux_decl_233 le_rfl) ((u ..).1.trans bp)) c)) 2)
end
open aux_sym_6929.AuxNs6770 (aux_sym_998 of_matrix_lem_211 submodule_le_lem_33) in
theorem eq_of_prime_lem_37 {n n' l : ℕ} [Fact l.Prime] {g : aux_sym_5046 n ℚ_[l]} {g' : aux_sym_5046 n' ℚ_[l]} {u u' U β} (h : aux_sym_998 g u) (h' : aux_sym_998 g' u')
    (k : aux_sym_2902.matrixDef_261 u u' U β β) : ∀ a ∈ U, g' *ᵥ aux_sym_9275 (β *ᵥ a) = aux_sym_7848 β *ᵥ g *ᵥ aux_sym_9275 a := fun a m => by
  obtain ⟨d, A, B, d0, a1, a2, e⟩ := k
  have q : ∀ {A : Matrix _ _ ℤ}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → aux_sym_6929.aux_sym_7081 ℚ_[l] A = (d : ℚ_[l]) • aux_sym_7848 β := fun e =>
    Matrix.ext fun i j => by simpa [aux_sym_6929.aux_sym_7081, aux_sym_7848] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun₂ e i j)
  have : (g' * aux_sym_6929.aux_sym_7081 ℚ_[l] A) *ᵥ aux_sym_9275 a = (aux_sym_6929.aux_sym_7081 ℚ_[l] B * g) *ᵥ aux_sym_9275 a := submodule_le_lem_33 (P := (mulVecLin _).eqLocus (mulVecLin _)) (fun a m => funext fun i =>
    ((h'.mul (of_matrix_lem_211 A)).aux_sym_317 a i).eq (((of_matrix_lem_211 B).mul h).aux_sym_317 a i) fun N p => by simpa [sub_mulVec] using e N p a m i)
      (Submodule.subset_span ⟨a, m, rfl⟩)
  rw [q a1, q a2, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact (congrArg (g' *ᵥ ·) (aux_sym_6929.AuxNs1318.aux_eq_lem_91 (Rat.castHom ℚ_[l]) β a)).trans
    (smul_right_injective _ (Nat.cast_ne_zero (R := ℚ_[l]).2 d0.ne') this)
theorem aux_sym_7065 {S : aux_sym_10109} (aux_sym_2417 : numberFieldFinrankLogDef_52 S) (h_step_21356 : numberFieldFinrankDef_77) (mk : auxDef_1862) (aux_sym_3843 : aux_sym_6929.auxDef_3310) (aux_sym_4711 : auxDef_5558) : auxDef_6256 S := by
  intro aux_sym_1194 aux_sym_8208 aux_sym_8784 aux_sym_10406 aux_sym_6495 out f D U₀ D' h_step_45381 s cr s'
  obtain ⟨a, n₀, n0, aux_sym_3262⟩ := aux_sym_8784 D U₀ s cr
  obtain ⟨N₀, aux_sym_3759, aux_sym_3308, c, h⟩ := aux_lem_3 aux_sym_2417 h_step_21356 mk aux_sym_3843 aux_sym_1194 aux_sym_8208 s s' (1 * a + (1 + 1 + 1) + 1) n0
  obtain ⟨_, st⟩ := aux_sym_10406 D
  obtain ⟨b, aux_sym_7769⟩ := aux_sym_6495 f D
  obtain ⟨o, aux_sym_2141⟩ := out D' D
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  obtain ⟨e₀, de⟩ := aux_sym_4711 ((1 + (g + 1) + 1) * b)
  constructor
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ aux_sym_8248 lo F _ r aux_sym_5389 aux_sym_6612
  obtain ⟨r₁, k₁, r1, aux_sym_1028, f1, aux_sym_3939, u, pl⟩ := aux_sym_3262 y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, aux_sym_7974⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have aux_sym_5940 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have aux_sym_1247 : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have aux_sym_10151 : 2 ≤ Y := by linarith
  have aux_sym_4865 : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, AuxNs2220 R U t e F N τ → ∃ (p : ℕ) (v : AuxNs5604 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ auxDef_5209 (S.C D) y U t v E x w 𝔱 δ₀ ∧ aux_decl_960 D.L e (aux_sym_4369 e 𝔱) F ∧ R'.aux_sym_8530 σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := aux_decl_233 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, aux_sym_10535, cn, n1, aux_sym_6544, bp⟩ := aux_sym_7974 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos aux_sym_6612 cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast aux_sym_3939) (aux_le_lem_4120 Z (aux_sym_7853 Z a) (aux_decl_233 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (aux_sym_1149 Z r1 (mul_pos aux_sym_6612 cl.1) (aux_sym_1028.trans (aux_le_lem_5854 X a))
          (aux_sym_1149 Z aux_sym_6612 cl.1 (aux_decl_233 (by linarith)) (aux_decl_233 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, aux_sym_8905, aux_sym_2622⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) aux_sym_10535) (aux_sym_8480 aux_sym_3308 G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => aux_sym_10535 ((a.mul_right _).mul_left _), aux_sym_8905,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => aux_sym_10535 ((a.mul_left _).mul_left _)) cn aux_sym_8905, aux_sym_6544, le_trans (by linarith)
        (hg ▸ aux_sym_4811 Z bp (aux_sym_2622.trans (aux_le_lem_5854 (aux_sym_4811 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, AuxNs2220 R U t e F N τ) Y aux_sym_10151 (st k' y R U t B j gp e F _ aux_sym_8248.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (aux_ne_zero_lem_1136 R aux_sym_3759).1 (aux_ne_zero_lem_1136 R' aux_sym_3759).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, aux_sym_8905, aux_sym_4002, -, bp⟩ := aux_sym_4865 N τ m cl
    obtain ⟨N', h_step_55972, bN⟩ := aux_sym_7769 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ aux_sym_8248.fac.1 aux_sym_5389 ev aux_sym_8905 aux_sym_4002
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have aux_sym_2187 := Real.log_natCast_nonneg N
    have aux_sym_3490 := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have aux_sym_10256 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have aux_sym_6523 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_step_55972⟩, bN.trans (aux_le_lem_5854 (le_trans (by linarith) (aux_sym_4811 Z (aux_decl_233 le_rfl)
      (aux_sym_6523.trans (aux_le_lem_4120 Z (aux_sym_7853 Z g) (aux_decl_233 aux_sym_10256) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, aux_sym_10535, aux_sym_8905, aux_sym_4002, aux_sym_6544, bp⟩ := aux_sym_4865 N τ m cl
  have := i.2.1
  have := aux_sym_1319 k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((h_step_21356 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (aux_le_lem_5854 (aux_sym_4811 aux_sym_10151 (aux_decl_233 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, aux_sym_10535, ?_, aux_sym_2141 k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex aux_sym_8248 ev aux_sym_8905 aux_sym_4002 aux_sym_6544 m0
    fun l _ z => ?_⟩
  · push_cast
    exact aux_sym_4811 aux_sym_10151 ((le_add_of_nonneg_right (by positivity)).trans bp) (aux_le_lem_5854 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact eq_of_prime_lem_37 (aux_decl_43 R a) (aux_decl_43 R' a') (lo _ γ γ' (aux_iff_lem_440.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
end aux_sym_6671.aux_sym_3065.aux_sym_6115
