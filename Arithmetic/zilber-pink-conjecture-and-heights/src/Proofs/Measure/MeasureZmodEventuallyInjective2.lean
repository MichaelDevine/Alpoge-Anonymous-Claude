module
public import Proofs.Measure.MeasureEventuallyFilterLe46
import Proofs.Measure.MeasureZmodPrimeEq27
import Proofs.Measure.MeasureMatrixDet14
import Proofs.Measure.MeasureIntegralFilterLe5
import Proofs.Measure.MeasureIntegralFilterLe5
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodEventuallyNeZero2
public import Proofs.Measure.MeasureZmodEventuallyInjective4

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs4126
private theorem aux_injective_lem_380 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_10 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) (L : AuxNs2646 W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) →
    ∃ χ : aux_sym_6440 L.S, aux_sym_740 χ (s.lam ^ 2) ∧ L.integralEnnrealNnrealDef χ ≠ ∞ ∧ (L.integralEnnrealNnrealDef χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.aux_sym_7362 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (aux_decl_292 E₁ E₂ i) ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_17 n C₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_11,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_8,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.aux_lem_28924 2 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, aux_sym_5952⟩ hl₂ h_step_894 p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast h_step_894.trans k₁
  have aux_sym_4428 : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (aux_le_lem_9914 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌉₊ : ℝ) ≤ 2 * (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) by positivity), show 1 ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) by nlinarith]
  have R₃ : (⌈s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, aux_sym_3679⟩ := aux_lem_12647 L p.1 (by omega) (aux_injective_lem_380 _ p.1 aux_sym_4428) (AuxNs3026 T j E₁ E₂) ⌈s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.aux_sym_10245 j hj _ _ c E₁ E₂ k₃ (aux_injective_lem_380 _ p.1 aux_sym_4428) hE).trans <|
      calc 7 * s.lam * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (aux_sym_3679 i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.aux_sym_5167.aux_sym_2357.zmod_dist_lem (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : 2 * a + 3 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1)
    [W.IsDense] (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) (L : AuxNs2646 W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) (Y : aux_sym_1797 → ZMod q') (E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : aux_sym_6440 L.S), AuxStruct242 T j δ yo → AuxNs2909 X → AuxNs2909 E → Indep X (aux_sym_352 Y E) → aux_sym_34 E y →
    dist y (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E) ≤ s.aux_sym_1530 17 →
    (∀ v ≤ s.aux_sym_3125 C₀ + 1, aux_sym_297 (fun ω => aux_sym_81 p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      aux_sym_81 p.1 n (aux_sym_76 X (fun ω => v * aux_sym_1850 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.aux_sym_3125 C₀ + 1) => yo (aux_sym_76 X fun ω => ((i : ℕ) + 1 : ℕ) * aux_sym_1850 Y ω) ⊞₂ y
    (∀ i, aux_sym_740 (z i) (s.lam ^ 5) ∧ aux_sym_2804 (z i) ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 * s.lam) → L.AuxNs83 (auxDef_10778 _) (s.aux_sym_1530 16) z ξ →
    aux_sym_740 ξ (s.lam ^ 5) → AuxStruct242 T j (δ + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam) (auxDef_13770 X (aux_decl_921 X (L.aux_sym_7362 0 ξ))) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_33,
    aux_sym_5167.aux_sym_2357.zmod_eventually_lem_3 h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_10 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_17 n C₀,
    aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_14 n C₀,
    aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_21,
    aux_sym_5167.aux_sym_2357.eventually_log_le_lem_4 n h₀ (ex n 0 + 1) (by unfold ex; omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_11,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_8,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_53 a (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_12,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.aux_lem_28924 2 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s splits aux_sym_10485 aux_sym_5632
    h_step_30891 mod h_step_12370 log ⟨_, hi⟩ ⟨_, aux_sym_4448, _, hτ, _⟩ aux_sym_5571 ⟨aux_sym_4395, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX aux_sym_10730 hy wrap z hz hξ range
  clear h_step_10728
  let f : Fin (s.aux_sym_3125 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_step_11047 : aux_sym_34 (aux_sym_352 Y E) y := aux_sym_10730.mono aux_sym_2975
  have aux_sym_403 : ∀ i, aux_sym_34 (aux_sym_352 X (aux_sym_352 Y E)) (z i) := fun i =>
    aux_sym_459 ((h.eqv.aux_sym_35 (aux_lem_30143 hX iX (f i)).1).mono (aux_lem_1050 (f i))) (h_step_11047.mono aux_sym_2975)
  have hs : AuxNs55 L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (aux_sym_10485 p) (fun i => ⟨aux_sym_403 i, hz i⟩) hξ range
  have hu := aux_lem_9481 L aux_sym_4395.le aux_sym_403 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ s.lam ^ 2 := by nlinarith
  have h_step_33353 : ((s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)).toNNReal : ℝ) = s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.coe_toNNReal _ (by nlinarith)
  have h_step_18174 : (((aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2).toNNReal : ℝ) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(aux_eq_lem_10563 hX (aux_lem_12094 X _)).1, fun X' hX' F hF h_step_43354 => ?_, fun F F' hF => ?_⟩
  · refine (of_zmod_dist_lem_3 (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.aux_sym_3125 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)).toNNReal)
      (h_step_33353.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => h_step_30891 p W T j hj _ h_step_33353.ge (h_step_33353.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF h_step_43354).trans (by linarith)
    obtain ⟨χ, h_step_36644, fin, dg, aux_sym_3679⟩ := aux_sym_5632 p W T L j hj E₁ E₂ hE
    exact ⟨χ, h_step_36644.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg aux_sym_4395.le).trans aux_sym_4448, aux_sym_3679⟩
  · refine (aux_lem_19579 h hX iX f h_step_11047 hu hs (a := ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [h_step_18174]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (aux_sym_5167.aux_sym_2357.aux_decl_268 s)), pow (show 2 ≤ 5 by norm_num)]
    · refine h_step_12370 _ _ (aux_lem_14879 hX'.1) (by rw [h_step_18174]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [aux_eq_lem_12804 hX'.1, hX'.H, ZMod.card, h_step_18174]
      nlinarith
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_5 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : 2 * a + 3 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (aux_sym_1473 : zmodPrimeDef_17 p.1)
    (S : AuxNs2966 aux_sym_1473 n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) (j : ℕ), j < n → ∀ (B : Box (s.aux_decl_53 n C₀ (ex n j + 1)) (s.aux_decl_53 n C₀ (ex n j)))
    (yo : (aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (aux_sym_10669 : aux_sym_1473.M.F),
    AuxStruct242 S.T j δ yo → aux_sym_740 (yo B.X) R → aux_sym_2804 (yo B.X) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 * s.lam → R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ r * s.aux_sym_5344 16 →
    (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 → auxDef_4865 aux_sym_10669 (s.aux_sym_5344 16) (r * s.aux_sym_5344 16) →
    (∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist aux_sym_10669 (S.aux_decl_62 (yo B.X ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2 ∧ aux_sym_740 u (R + 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) ∧
      AuxStruct242 S.T j (δ + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam) (auxDef_13770 B.X (aux_decl_921 B.X u)) ∧
      ∀ σ, Function.Injective (auxDef_10778 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (nnrealDef_183 aux_sym_1473.mass (auxDef_10778 _) (s.aux_sym_5344 16) r (fun i => B.g (i + 1) • aux_sym_10669) σ 0) (S.aux_decl_62 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_dist_lem n h₀ a (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.zmod_eventually_ne_zero_lem n h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_lem_3 h₀,
    aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_21,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_11,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_8,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_12,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 n (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ))]
    with s shadow hat aux_sym_10485 clip ⟨hw, hi⟩ ⟨aux_sym_5344, _, h_step_8504, hτ, aux_sym_5647⟩ ⟨aux_sym_4395, _, hπ⟩ ⟨ht, hl, aux_sym_5952⟩ hn p aux_sym_1473 S j hj B yo δ R e r
    aux_sym_10669 h hR hm hr hr' hz he
  clear h_step_10728
  obtain ⟨E, hE, h_step_38355, aux_sym_3303, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := aux_nonempty_lem_65 S.W.M S.W.mass
  have hX := (aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _))).1
  have hR₀ : 0 ≤ R := (aux_sym_6881 _).trans (hR.aux_sym_9458 S.W.mass).1
  have lt : 1 ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by nlinarith
  rw [aux_sym_5344] at hr hr'
  have coe : ((aux_sym_5167.aux_sym_2357.aux_decl_268 s).toNNReal : ℝ) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.coe_toNNReal _ (by linarith)
  set y := aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • (S.T.G j E).aux_decl_133 (aux_sym_5167.aux_sym_2357.aux_decl_268 s).toNNReal
  have aux_sym_10730 : aux_sym_34 E y := of_nnreal_lem_478 (fun g hg => by rw [eq_of_nnreal_lem_492, (S.T.aux_sym_10068 j hj.le).eqv.aux_sym_35 hE.1 g hg]) _
  have ry : aux_sym_740 y (2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := ((of_nnreal_lem_88 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • S.T.G j E) ≤ s.aux_sym_1530 17 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    refine clip _ _ (S.T.fld_2418 j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.fld_2418 j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have h_step_15613 : aux_sym_740 (yo B.X ⊞₂ y) (R + 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := hR.box ry
  have small : R + 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have aux_sym_8374 : ∀ i : Fin (s.aux_sym_3125 C₀ + 1), aux_sym_740 (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := fun i =>
    (aux_lem_28232 (δ := 0) _).1 h_step_15613
  have aux_sym_4169 : (fun i : Fin (s.aux_sym_3125 C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.aux_sym_3125 C₀ + 1) => yo (aux_sym_76 B.X fun ω => ((i : ℕ) + 1 : ℕ) * aux_sym_1850 B.Y ω) ⊞₂ y :=
    funext fun i => by rw [aux_sym_5795, h.eqv _ _ hX, B.aux_sym_3776, aux_sym_10730 _ (aux_sym_3303 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.aux_lem_249 (aux_sym_10485 p) aux_sym_4395 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ aux_sym_8374
  obtain ⟨err, e₀, e₁, e₂⟩ := aux_decl_49 S L (ϑ := s.aux_sym_5344 16) (r := r) (by rw [← NNReal.coe_pos, aux_sym_5344]; exact aux_sym_4395) (aux_sym_10485 p) hJ₀
    (aux_sym_5647 r hr').1 (by positivity) (by rw [aux_sym_5344]; linarith) (fun i => B.g (i + 1)) h_step_15613 hz (aux_sym_5344 ▸ hξ)
  refine ⟨L.aux_sym_7362 0 ξ, err, e₀, e₁, (L.aux_iff_lem_856 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 h_step_38355 aux_sym_10730 hy wrap (fun i => ?_) (aux_sym_4169 ▸ hξ)
      (range.mono small)
    rw [← aux_sym_4169]
    refine ⟨(aux_sym_8374 i).mono small, ?_⟩
    rw [aux_sym_2804, ← aux_sym_9332 (B.g (i + 1)), _root_.dist_smul, ← aux_sym_2804]
    nlinarith [aux_le_lem_3726 (yo B.X) y, (ry.aux_sym_9458 S.W.mass).1]
  · have h_step_25637 := dist_lem_19 (yo B.X) (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist_eq_lem_118] at h_step_25637
    rw [aux_sym_5344]
    linarith [dist_triangle aux_sym_10669 (S.aux_decl_62 (yo B.X ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • S.T.G j E)) (S.aux_decl_62 (yo B.X ⊞₂ y)), he E hE,
      (aux_sym_5647 r hr').2]
end aux_sym_4249.aux_sym_1256
