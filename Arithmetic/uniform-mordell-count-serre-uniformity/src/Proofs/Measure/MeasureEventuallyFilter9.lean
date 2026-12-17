module
public import Proofs.Measure.MeasureZmodPrimeEq17
import Proofs.Measure.MeasureMatrixEventuallyMem
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodPrimeEq15
public import Proofs.Measure.MeasureEventuallyFilter5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_14273 (a : ℕ) : aux_sym_5167.aux_sym_2357.AuxNs4656 d n C₀ 0 a 0 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aux_sym_256 hA).mono (by linarith [hs.t]) (by simp), AuxNs6603.aux_lem_362 (hs.aux_lt_lem_457 a).le fun p E hE => ?_⟩
  have red : A.auxDef_6224 p.1 0 = 0 := aux_iff_lem_479.1 ((aux_eq_lem_3563 p.1 0).2.trans aux_eq_zero_lem_2150)
  beta_reduce
  rw [red, (𝒮 p).T.aux_sym_478 E hE.1, AuxNs2966.aux_eq_zero_lem_633, dist_self]
  exact (hs.aux_lt_lem_457 a).le
include h₀
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_5549 {j a c : ℕ} (h : aux_sym_5167.aux_sym_2357.AuxNs4656 d n C₀ j a c)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ 𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s,
    ∃ (B : auxDef_12253 s n C₀ j) (G : A.M.F), aux_sym_5167.aux_sym_2357.AuxNs10 d 𝒮 B G ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) (s.lam ^ c) := by
  filter_upwards [h,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_2 n h₀] with s h h_step_34073 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (h_step_34073 (ex n j) 0 (aux_le_lem_5493 n j)) (le_of_zmod_lem_42 _)
  obtain ⟨I, hI⟩ := aux_exists_lem_83 hG.fin
  obtain ⟨l, hl⟩ := exists_of_finset_lem_3 (s.aux_decl_53 n C₀ (ex n j + 1)) (insert (aux_sym_225 (s.aux_decl_53 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := aux_lem_2581 (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_44
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ k) l)) → aux_sym_2804 G ≤ 2 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_4 n h₀,
    aux_sym_5167.aux_sym_2357.prime_eventually_le_lem n,
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_8 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := AuxNs6603.aux_sym_3478 lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := dist_le_lem_234 (A.auxDef_6224 p.1 G) ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))
  rw [(aux_eq_lem_3563 p.1 G).2, (AuxNs2966.aux_eq_lem_14053 _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_25 (k c : ℕ) (hk : 2 ≤ k)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 36 * k + 183 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) (h_step_9002 : c + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (aux_sym_2814 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → aux_sym_5167.aux_sym_2357.aux_sym_270 s q → aux_sym_5167.aux_sym_2357.aux_sym_270 s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, aux_sym_34 (aux_sym_352 B.X B.Y) (aux_sym_2814 p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (aux_decl_921 B.X w) ≤ s.aux_sym_1530 2 ∧
      aux_sym_2804 w ≤ 3 * aux_sym_2804 z + s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 5 + 20 ∧ AuxNs6603 (s.aux_sym_1530 1) fun p =>
        let e := 3 * dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) + 20
        let u := aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B (aux_sym_2814 p)
        dist (B.g 6 • A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 B.aux_sym_9640 u)) ≤ e ∧ aux_sym_2804 (aux_sym_10645 u) ≤ e ∧ aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 u)) ≤ e) := by
  obtain ⟨C₁, h_step_21568, hQ⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_12 (n := n) hA h₀ k (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    hQ,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hs hQ aux_sym_5952 𝒮 q q' B z R aux_sym_2814 hq hq' sq sq' hz hR fix
  clear h_step_16647 h_step_9002 h_step_21568
  unfold aux_sym_5167.aux_sym_2357.aux_sym_270 at sq sq'
  have ht := hs.aux_sym_2130
  obtain ⟨w, hw, aux_sym_3679, h_step_14260, red⟩ := hQ 𝒮 B z R _ aux_sym_2814 hq hq' (by linarith [sq_nonneg (aux_sym_5167.aux_sym_2357.aux_decl_268 s)]) hz
    (by linarith [hs.aux_le_lem_73 k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, aux_sym_3679.trans (hs.aux_le_lem_7423 hk), h_step_14260.trans ?_, red.mono (hs.aux_le_lem_7423 (by omega)) fun _ h => h⟩
  · linarith [hs.aux_le_lem_10110, hs.aux_sym_32 hk, hs.aux_le_lem_73 k]
  · linarith [hs.aux_lem_5955 (show c < c + C₁ + 1 by omega), hs.aux_lem_5955 (show C₁ < c + C₁ + 1 by omega),
      hs.aux_le_lem_73 (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.aux_sym_9855]
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_62 (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : 3 * a' + 9 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G : A.M.F), aux_sym_5167.aux_sym_2357.AuxNs10 d 𝒮 B G ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) (s.lam ^ c) →
    ∃ y, aux_sym_5167.aux_sym_2357.AuxNs343 d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a') ∧ aux_sym_2804 y ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * s.lam)) := by
  obtain ⟨a₁, h_step_21568, hloc⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_23 n h₀ (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨C₁, h_step_5753, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem hA h₀ 2 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_2944, hQ⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_25 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    hloc,
    aux_sym_903,
    hQ,
    aux_sym_5167.aux_sym_2357.eventually_lem_6 n h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_4 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_44 (A := A) (n := n) h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (c + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (a₁ + a' + 2) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 1 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))]
    with s hs hloc aux_sym_903 hQ small hat h_step_14260 aux_sym_5952 one aux_sym_1530 𝒮 j hj B G hG
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753 h_step_2944
  set ε := (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a₁ + a' + 2)
  have hl := hs.aux_sym_9855
  have ht := hs.t
  have hlt : 100 * (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by nlinarith [hs.aux_le_lem_8375]
  have aux_sym_2961 : 100 * s.lam ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by nlinarith
  have hq := s.aux_le_lem_3922 n C₀ (ex n j + 1)
  have h_step_40934 := hG.rat.smul hA s.aux_sym_9989
  rw [hs.aux_sym_9989, ← pow_succ'] at h_step_40934
  obtain ⟨z, hz, h_step_16694, h_step_1267⟩ := aux_sym_903 B.X _ _ _ (aux_lem_9040 hq _) (small _ (aux_lem_7908 n j)) h_step_40934
    (by linarith [hs.aux_le_lem_10110]) (by linarith)
  have h_step_8242 := h_step_14260 𝒮 j hj.le _ _ _ G (aux_le_lem_5493 n j) (by linarith [hs.aux_le_lem_10239 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [aux_eq_lem_14871, hs.aux_sym_9989] at h_step_16694
  choose aux_sym_2814 fix aux_sym_3679 sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, aux_sym_2478, h_step_29681, h_step_30339⟩ := hQ 𝒮 B z _ aux_sym_2814 hq (s.aux_le_lem_3922 n C₀ _) (small _ (aux_lem_7908 n j))
    (small _ ((Nat.le_succ _).trans (aux_lem_7908 n j)))
    (hz.mono le_rfl (hs.aux_le_lem_7807 (by omega) (by omega)))
    (by linarith [hs.aux_le_lem_10110, hs.aux_sym_7269]) fix
  refine ⟨y, ⟨hy, aux_sym_2478, ((h_step_1267.aux_decl_400 hG.lift).aux_decl_400 h_step_30339).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.aux_sym_7269]⟩
  · linarith [hs.aux_le_lem_1042 a', hs.aux_le_lem_9100 (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.aux_lt_lem_457 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.aux_sym_4378 (aux_le_lem_5493 n j) p
  have hz₀ : dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := aux_sym_3679 p E hE
    rw [← (𝒮 p).dist_eq_lem_118, aux_sym_7494, AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.eq_of_nnreal_lem_250,
      AuxNs2966.aux_eq_lem_12468 _ (aux_lem_9040 hq _).1, dist_comm] at h₁
    have h₂ := dist_lem_19 (A.auxDef_6224 p.1 (s.aux_sym_9989 • G)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X) (s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))
      (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X)
    rw [dist_self, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, hs.aux_sym_9989, ← aux_sym_279.eq_of_nnreal_lem_449] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.auxDef_6224 p.1 z) (A.auxDef_6224 p.1 (s.aux_sym_9989 • G) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X)
      (s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X) ((𝒮 p).aux_decl_62 (aux_sym_2814 p))]
  have h_step_52266 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_step_5053 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_step_54166 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 a') hl.le
  have range : aux_sym_740 y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, h_step_45126, hrange, h_step_42453⟩ := dist_le_of_nnreal_lem_36 (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, h_step_45126.mono (by linarith), hrange, by linarith⟩
end aux_sym_4249.aux_sym_1256.AuxNs423
