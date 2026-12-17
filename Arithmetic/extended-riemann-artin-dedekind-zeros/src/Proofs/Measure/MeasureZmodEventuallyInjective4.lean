module

public import Proofs.Measure.MeasureEventuallyFilterLe46
import Proofs.Measure.MeasureZmodPrimeEq27
import Proofs.Measure.MeasureMatrixDet14
import Proofs.Measure.MeasureIntegralFilterLe5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs4126

private theorem aux_injective_lem_380 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := by
  intro a b h
  simp only [Int.cast_natCast] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast A p).1 h)
    (a.2.trans_le hk) (b.2.trans_le hk))

theorem zmod_eventually_le_lem_10 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J)
    (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36) (L : AuxNs2646 W.M W.mass) (j : ℕ),
    j < n → ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) →
    ∃ χ : aux_sym_6440 L.S, aux_sym_740 χ (s.lam ^ 2) ∧ L.integralEnnrealNnrealDef χ ≠ ∞ ∧ (L.integralEnnrealNnrealDef χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.aux_sym_7362 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (aux_decl_292 E₁ E₂ i) ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [eventually_dist_le_lem_17 n C₀, aux_lem_28924 2 2, eventually_lem_13, eventually_le_lem_11] with s h_step_23054 hl hpos h_step_3053
  intro p W _ T L j hj E₁ E₂ hE
  obtain ⟨ht, aux_sym_3877, h_step_17263⟩ := hpos
  have l1 : 1 ≤ s.lam := by linarith
  set k := ⌈s.lam⌉₊
  set R := ⌈s.lam * s.t⌉₊
  have aux_sym_4428 : k ≤ (p.1 : ℕ) :=
    Nat.ceil_le.2 (h_step_17263.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  have aux_sym_3657 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ s.lam by nlinarith).trans (Nat.le_ceil _)
  have aux_sym_3233 : (k : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have h_step_41504 : (R : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by nlinarith),
      show 1 ≤ s.lam * s.t by nlinarith]
  have aux_sym_7689 : (R : ℝ) ≤ s.lam ^ 2 := by nlinarith
  have hw : √(aux_sym_197 s.aux_sym_36) ≤ 1 / 10 := (Real.sqrt_le_sqrt h_step_3053.1).trans_eq (by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  obtain ⟨χ, h_step_11848, h_step_21211, h_step_8458, h_step_20731⟩ := aux_lem_12647 L (p.1 : ℕ) (k := k) (by omega) (aux_injective_lem_380 _ _ aux_sym_4428)
    (fun i : ℤ => T.q j (aux_decl_292 E₁ E₂ i) ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E₂) R (τ := s.aux_sym_1530 17) (β := 7 / 10)
    (fun i => h_step_23054 p W T j hj R (by simpa using Nat.le_ceil _)
      (by simpa using aux_sym_7689.trans (pow_le_pow_right₀ l1 (by norm_num))) E₁ E₂ i hE)
    (fun i => (T.aux_sym_10245 j hj k _ i E₁ E₂ aux_sym_3657 (aux_injective_lem_380 _ _ aux_sym_4428) hE).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s.lam by linarith), Nat.le_ceil s.lam]))
  have ti1 : s.aux_sym_1530 17 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ l1)
  refine ⟨χ, h_step_11848.mono aux_sym_7689, h_step_21211, h_step_8458.trans ?_, fun i => (h_step_20731 i).trans (by linarith)⟩
  have := mul_le_mul aux_sym_3233 (pow_le_pow_left₀ (Nat.cast_nonneg R) h_step_41504 2) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg (show 0 ≤ s.lam by linarith) 3)]

private theorem zmod_dist_lem (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in aux_decl_282,
    ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36)
    (L : AuxNs2646 W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) (Y : aux_sym_1797 → ZMod q')
    (E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : aux_sym_6440 L.S), AuxStruct242 T j δ yo → AuxNs2909 X → AuxNs2909 E → Indep X (aux_sym_352 Y E) → aux_sym_34 E y →
    dist y (aux_sym_11024 s.aux_sym_36 s.lam • T.G j E) ≤ s.aux_sym_1530 17 →
    (∀ v ≤ s.aux_sym_3125 C₀ + 1, aux_sym_297 (fun ω => aux_sym_81 p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      aux_sym_81 p.1 n (aux_sym_76 X (fun ω => v * aux_sym_1850 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.aux_sym_3125 C₀ + 1) => yo (aux_sym_76 X fun ω => ((i : ℕ) + 1 : ℕ) * aux_sym_1850 Y ω) ⊞₂ y
    (∀ i, aux_sym_740 (z i) (s.lam ^ 5) ∧ aux_sym_2804 (z i) ≤ 2 * s.t ^ 2 * s.lam) →
    L.AuxNs83 (auxDef_10778 _) (s.aux_sym_1530 16) z ξ →
    aux_sym_740 ξ (s.lam ^ 5) → AuxStruct242 T j (δ + s.aux_sym_5656 a * s.lam) (auxDef_13770 X (aux_decl_921 X (L.aux_sym_7362 0 ξ))) := by
  filter_upwards [eventually_le_lem_33, zmod_eventually_lem_3 h₀, zmod_eventually_le_lem_10 n h₀, eventually_dist_le_lem_17 n C₀, eventually_dist_le_lem_14 n C₀,
      eventually_dist_le_lem_21, eventually_log_le_lem_4 n h₀ (ex n 0 + 1), eventually_le_lem_11, eventually_le_lem_8, eventually_le_lem_53 a, eventually_le_lem_12, eventually_lem_13,
      aux_lem_28924 2 2]
    with s aux_sym_2720 h_step_27417 h_step_30410 aux_sym_446 aux_sym_3024 hhi aux_sym_5417 h_step_3053 h_step_6298 h_step_39347 h_step_13229 hpos aux_sym_7560
  intro p W _ T L j hj q' X Y E yo δ y ξ h_step_45126 hX hE h_step_33693 hfy hy hwr z hz aux_sym_2099 h_step_47391
  obtain ⟨-, h_step_44547⟩ := h_step_3053
  obtain ⟨-, aux_sym_8921, -, h_step_16774, -⟩ := h_step_6298
  obtain ⟨h_step_17156, -, -⟩ := h_step_13229
  have l1 : 1 ≤ s.lam := by linarith [hpos.1, hpos.2.1]
  have h_step_36606 : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := fun h => pow_le_pow_right₀ l1 h
  let f : Fin (s.aux_sym_3125 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ :=
    fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_step_11792 : aux_sym_34 (aux_sym_352 Y E) y := hfy.mono aux_sym_2975
  have aux_sym_403 : ∀ i, aux_sym_34 (aux_sym_352 X (aux_sym_352 Y E)) (z i) := fun i =>
    aux_sym_459 ((h_step_45126.eqv.aux_sym_35 (aux_lem_30143 hX h_step_33693 (f i)).1).mono (aux_lem_1050 (f i))) (h_step_11792.mono aux_sym_2975)
  have hsplit : AuxNs55 L _ _ _ _ _ _ z _ :=
    aux_sym_2720 W L _ _ _ z ξ (h_step_27417 p) (fun i => ⟨aux_sym_403 i, hz i⟩) aux_sym_2099 h_step_47391
  have hu : aux_sym_34 (aux_sym_352 X (aux_sym_352 Y E)) (L.aux_sym_7362 0 ξ) := aux_lem_9481 L h_step_17156.le aux_sym_403 aux_sym_2099 0
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith [hpos.2.1]
  have aux_sym_10311 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t :=
    Real.coe_toNNReal _ (by nlinarith [hpos.1])
  have aux_sym_519 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(aux_eq_lem_10563 hX (aux_lem_12094 X _)).1, fun X' hX' F hF h_step_43354 => ?_, fun F F' hF => ?_⟩
  · have bound := of_zmod_dist_lem_3 (ε := Prod.snd) hj h_step_45126 hX h_step_33693 hE
      (fun i : Fin (s.aux_sym_3125 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hsplit hy (a := (s.lam * s.t).toNNReal)
      (aux_sym_10311.trans_le (lt.trans (h_step_36606 (by norm_num))))
      (fun E₁ E₂ c => aux_sym_446 p W T j hj _ aux_sym_10311.ge (aux_sym_10311.trans_le (lt.trans (h_step_36606 (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ h_step_42058 => by
        obtain ⟨χ, hχ, hfin, aux_sym_4448, h_step_42453⟩ := h_step_30410 p W T L j hj E₁ E₂ h_step_42058
        exact ⟨χ, hχ.mono (h_step_36606 (by norm_num)), hfin,
          (mul_le_mul_of_nonneg_left aux_sym_4448 h_step_17156.le).trans aux_sym_8921, h_step_42453⟩)
      (fun i => hwr _ i.2) (aux_sym_3024 p W T j hj) X' hX' F hF h_step_43354
    linarith
  · have aux_sym_8046 : (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) * ((s.t ^ 2).toNNReal : ℝ) ≤ s.lam ^ 5 := by
      rw [aux_sym_519]
      nlinarith [mul_le_mul_of_nonneg_right h_step_44547 (sq_nonneg s.t), h_step_36606 (show 2 ≤ 5 by norm_num)]
    have bound := aux_lem_19579 h_step_45126 hX h_step_33693 f h_step_11792 hu hsplit aux_sym_8046 (by linarith) (fun X' hX' => by
      refine hhi _ _ (aux_lem_14879 hX'.1) (by rw [aux_sym_519]; nlinarith [hpos.2.1, hpos.1]) ?_
      have hq := aux_sym_5417 (ex n j + 1) (by unfold ex; omega)
      rw [aux_eq_lem_12804 hX'.1, hX'.H, ZMod.card, aux_sym_519]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s.t by linarith [hpos.1])]) F F' hF
    linarith

theorem zmod_eventually_le_lem_5 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in aux_decl_282,
    ∀ (p : aux_sym_4191 C₀ s.J) (aux_sym_1473 : zmodPrimeDef_17 p.1) (S : AuxNs2966 aux_sym_1473 n s.lam s.aux_sym_36) (j : ℕ), j < n →
    ∀ (B : Box (s.aux_decl_53 n C₀ (ex n j + 1)) (s.aux_decl_53 n C₀ (ex n j)))
    (yo : (aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (aux_sym_10669 : aux_sym_1473.M.F),
    AuxStruct242 S.T j δ yo → aux_sym_740 (yo B.X) R → aux_sym_2804 (yo B.X) ≤ s.t ^ 2 * s.lam →
    R + 3 * s.lam * s.t ≤ r * s.aux_sym_5344 16 →
    (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 → auxDef_4865 aux_sym_10669 (s.aux_sym_5344 16) (r * s.aux_sym_5344 16) →
    (∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist aux_sym_10669 (S.aux_decl_62 (yo B.X ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2 ∧ aux_sym_740 u (R + 2 * s.lam * s.t) ∧
      AuxStruct242 S.T j (δ + s.aux_sym_5656 a * s.lam) (auxDef_13770 B.X (aux_decl_921 B.X u)) ∧
      ∀ σ, Function.Injective (auxDef_10778 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (nnrealDef_183 aux_sym_1473.mass (auxDef_10778 _) (s.aux_sym_5344 16) r (fun i => B.g (i + 1) • aux_sym_10669) σ 0) (S.aux_decl_62 u) ≤
          √(err σ) + e + 1 := by
  filter_upwards [zmod_dist_lem n h₀ a, zmod_eventually_lem n h₀, zmod_eventually_lem_3 h₀, eventually_dist_le_lem_21, eventually_le_lem_11, eventually_le_lem_8,
      eventually_le_lem_12, eventually_lem_13, aux_lem_1510 n]
    with s h_step_3620 h_step_24901 h_step_27417 hhi h_step_3053 h_step_6298 h_step_13229 hpos aux_sym_1982
  intro p aux_sym_1473 S j hj B yo δ R e r aux_sym_10669 h_step_45126 hR h_step_14260 h_step_33797 h_step_45546 hzb h_step_42453
  have := S.dense
  obtain ⟨hw, h_step_44547⟩ := h_step_3053
  obtain ⟨h_step_7003, -, h_step_7090, h_step_16774, h_step_37784⟩ := h_step_6298
  obtain ⟨h_step_17156, -, hπ⟩ := h_step_13229
  obtain ⟨aux_sym_4050, aux_sym_3877, htJ⟩ := hpos
  rw [h_step_7003] at h_step_33797 h_step_45546
  obtain ⟨h_step_4676, h_step_9749⟩ := h_step_37784 r h_step_45546
  obtain ⟨E, hE, hXE, h_step_5022, hwr⟩ := h_step_24901 p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := aux_nonempty_lem_65 S.W.M S.W.mass
  have hX := (aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _))).1
  have aux_sym_7579 : 0 ≤ R := (aux_sym_6881 _).trans (hR.aux_sym_9458 S.W.mass).1
  have aux_sym_9905 : 1 ≤ s.lam * s.t := by nlinarith
  have aux_sym_1771 : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := aux_sym_11024 s.aux_sym_36 s.lam • (S.T.G j E).aux_decl_133 s.t.toNNReal
  have aux_sym_10730 : aux_sym_34 E y :=
    of_nnreal_lem_478 (fun g hg => by rw [eq_of_nnreal_lem_492, (S.T.aux_sym_10068 j hj.le).eqv.aux_sym_35 hE.1 g hg]) _
  have ry : aux_sym_740 y (2 * s.lam * s.t) := by
    refine ((of_nnreal_lem_88 _ _).smul _).mono ?_
    rw [aux_sym_1771]
    exact mul_le_mul_of_nonneg_right h_step_44547 (by linarith)
  have aux_sym_8322 : dist y (aux_sym_11024 s.aux_sym_36 s.lam • S.T.G j E) ≤ s.aux_sym_1530 17 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    have hG := S.T.fld_2418 j hj.le E hE.1
    refine hhi _ _ hG.2 (by rw [aux_sym_1771]; nlinarith) ?_
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.2 hj.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j))
      (show (0 : ℝ) ≤ 100 * s.t by linarith)
    rw [hG.1, aux_sym_1771]
    nlinarith
  set w := yo B.X ⊞₂ y with h_step_1823
  have h_step_15613 : aux_sym_740 w (R + 2 * s.lam * s.t) := hR.box ry
  have aux_sym_1726 : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    have := pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)
    nlinarith
  have aux_sym_8374 : ∀ i : Fin (s.aux_sym_3125 C₀ + 1), aux_sym_740 (B.g (i + 1) • w) (R + 2 * s.lam * s.t) :=
    fun i => (aux_lem_28232 (δ := 0) _).1 h_step_15613
  have aux_sym_4519 : (fun i : Fin (s.aux_sym_3125 C₀ + 1) => B.g (i + 1) • w) =
      fun i : Fin (s.aux_sym_3125 C₀ + 1) => yo (aux_sym_76 B.X fun ω => ((i : ℕ) + 1 : ℕ) * aux_sym_1850 B.Y ω) ⊞₂ y := by
    funext i
    rw [h_step_1823, aux_sym_5795, h_step_45126.eqv _ _ hX, B.aux_sym_3776, aux_sym_10730 _ (h_step_5022 _)]
  obtain ⟨ξ, hξ, h_step_25288⟩ := L.aux_lem_249 (h_step_27417 p) h_step_17156 (by linarith)
    (by
      have : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith [pow_nonneg (show 0 ≤ s.lam by linarith) 5]) _ aux_sym_8374
  obtain ⟨err, e0, e1, e2⟩ := aux_decl_49 S L (ϑ := s.aux_sym_5344 16) (r := r)
    (by rw [← NNReal.coe_pos, h_step_7003]; exact h_step_17156)
    (h_step_27417 p) (inv_nonneg.2 (by linarith)) h_step_4676 (by linarith)
    (by rw [h_step_7003]; linarith) (fun i => B.g (i + 1)) h_step_15613 hzb (h_step_7003 ▸ hξ)
  refine ⟨L.aux_sym_7362 0 ξ, err, e0, e1, (L.aux_iff_lem_856 0).2 h_step_25288, ?_, fun σ hσ => (e2 σ hσ).trans ?_⟩
  · rw [aux_sym_4519] at hξ
    refine h_step_3620 p S.W S.T L j hj B.X B.Y E yo δ y ξ h_step_45126 hX hE.1 hXE aux_sym_10730 aux_sym_8322 hwr (fun i => ?_) hξ
      (h_step_25288.mono aux_sym_1726)
    dsimp only
    rw [← congrFun aux_sym_4519 i, aux_sym_2804, ← aux_sym_9332 (B.g (i + 1)), _root_.dist_smul, ← aux_sym_2804]
    exact ⟨(aux_sym_8374 i).mono aux_sym_1726, by nlinarith [aux_le_lem_3726 (yo B.X) y, (ry.aux_sym_9458 S.W.mass).1]⟩
  · have d1 := dist_lem_19 (yo B.X) (aux_sym_11024 s.aux_sym_36 s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist_eq_lem_118] at d1
    rw [h_step_7003]
    linarith [dist_triangle aux_sym_10669 (S.aux_decl_62 (yo B.X ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • S.T.G j E)) (S.aux_decl_62 w),
      h_step_42453 E hE]

end aux_sym_4249.aux_sym_1256
