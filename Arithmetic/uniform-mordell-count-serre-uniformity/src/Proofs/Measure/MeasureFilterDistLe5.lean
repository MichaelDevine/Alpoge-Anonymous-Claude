module
public import Proofs.Measure.MeasureEventuallyFilter5
public import Proofs.Measure.MeasureZmodEventuallyEq2
import Proofs.Measure.MeasureMatrixEventuallyMem
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilter9
public import Proofs.Measure.MeasureZmodEventuallyEq3
public import Proofs.Measure.MeasureFilterDistExists

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_162 {j : ℕ} (hj : j < n) (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : 7 * a' + 17 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be → ∃ C' : ℕ, C' = c + 192 ∧ (aux_sym_5167.aux_sym_2357.AuxNs21 d n C₀ j a c → aux_sym_5167.aux_sym_2357.AuxNs258 d n C₀ j a' C')) := by
  obtain ⟨r, a₁, h_step_21568, h_step_5753, hloc⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_lem_2 n h₀ (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨C', h_step_2944, h_step_31735⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_12 (n := n) hA h₀ r 3 c (by omega) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    h,
    hloc,
    h_step_31735,
    aux_sym_5167.aux_sym_2357.aux_sym_1175 (n := n) hA h₀ 4 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.zmod_eventually_lt_lem n h₀,
    aux_sym_5167.aux_sym_2357.eventually_lem_6 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 C' (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (a₁ + a' + 2) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 3 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hs h hloc h_step_31735 hcop hper small aux_sym_5952 one aux_sym_1530 𝒮
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753 h_step_2944
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := aux_exists_lem_466 shadow
  have hl := hs.aux_sym_9855
  obtain ⟨l', ne⟩ := aux_ne_lem_200 (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) (aux_sym_225 (s.aux_decl_53 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := aux_lem_2581 (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ _) ne
  have hXY := B.aux_sym_4795 (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ _)
  obtain ⟨hX, hY, ind⟩ := aux_sym_3104.1 hXY
  have hW : AuxNs2909 (aux_sym_76 B.X (aux_sym_1850 B.Y)) :=
    of_zmod_lem_130 hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, h_step_14016⟩ := h_step_31735 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (aux_lem_7908 n j)) hy
  have aux_sym_1175 := hcop 𝒮 w _ _ (fun p => aux_decl_921 B.Y ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • yo p B.X ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 B.X (aux_sym_1850 B.Y)))) hw le_rfl
    (by linarith [hs.aux_le_lem_6993])
  refine ⟨B.aux_sym_4378, w, hw, ((shadow.aux_decl_400 h_step_14016).aux_decl_400 aux_sym_1175).mono ?_ ?_⟩
  · linarith [hs.aux_le_lem_1042 a', hs.aux_le_lem_9100 (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.aux_lt_lem_457 (a' + 1),
      hs.aux_le_lem_7423 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, aux_sym_5201, aux_sym_3679⟩, hp₁⟩, hp₂⟩
  have weight : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo p B.X)) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a₁ + a' + 2) * s.lam := by
    rw [← hs.aux_eq_lem_5516 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left aux_sym_3679 (pow_pos hs.aux_sym_2130 r).le
  have h_step_33252 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_9100 (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have h_step_52266 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_step_5053 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_step_54166 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh aux_sym_5201).mono (by linarith)) hXY (by linarith [hs.aux_le_lem_8966 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [AuxNs2966.dist_eq_lem_118]
  exact hyh E hE
theorem _root_.aux_sym_5167.aux_sym_2357.aux_decl_324 {j : ℕ} (hj : j < n) (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : 5 * a' + 17 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be → ∃ C' : ℕ, C' = c + 380 ∧ (aux_sym_5167.aux_sym_2357.AuxNs258 d n C₀ j a c → aux_sym_5167.aux_sym_2357.AuxNs4656 d n C₀ j a c → aux_sym_5167.aux_sym_2357.AuxNs391 d n C₀ j a' C')) := by
  obtain ⟨a₁, h_step_21568, hloc⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_18 n h₀ (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨C₁, h_step_5753, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 hA h₀ 4 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_2944, hQ⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_25 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    h,
    h',
    hloc,
    aux_sym_903,
    hQ,
    aux_sym_5167.aux_sym_2357.eventually_lem_6 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_2 n h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_4 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_3 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (c + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (a₁ + a' + 2) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 1 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))]
    with s hs h h' hloc aux_sym_903 hQ small aux_sym_1480 hat base aux_sym_5952 one aux_sym_1530 𝒮
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753 h_step_2944
  set δ := (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := aux_exists_lem_466 shadow
  have hl := hs.aux_sym_9855
  have hq := s.aux_le_lem_3922 n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := aux_ne_lem_200 (s.aux_decl_53 n C₀ 1) (aux_sym_225 (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := aux_lem_2581 hq (s.aux_le_lem_3922 n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (aux_sym_1850 B.Y) (aux_sym_1480 1 B.aux_sym_4378 le_rfl)
    fun ω => (le_of_zmod_lem_42 _ ω).trans (by exact_mod_cast aux_lem_21235 base (aux_le_lem_5493 n j))
  have h_step_40934 := hG.smul hA s.aux_sym_9989
  rw [hs.aux_sym_9989, ← pow_succ'] at h_step_40934
  have range : 4 * (s.lam * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by gcongr; linarith [hs.aux_le_lem_8375, hs.t]
    linarith [hs.aux_le_lem_10110, hs.aux_sym_32 (show 2 ≤ 4 by omega), hs.aux_le_lem_73 2]
  have hc := hs.aux_sym_32 (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, h_step_1267⟩ := aux_sym_903 y _ _ _ _ _ hy h_step_40934 le_rfl (by linarith [hs.aux_le_lem_73 4])
    (by linarith [hs.aux_le_lem_6575]) (by linarith [hs.aux_le_lem_6575])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.aux_lem_5955 (show c + 1 < c + C₁ + 2 by omega), hs.aux_lem_5955 (show C₁ < c + C₁ + 2 by omega),
      hs.aux_le_lem_73 (c + C₁ + 2)]
  have h_step_38033 : ∀ p, ∃ aux_sym_2814 : (𝒮 p).W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) aux_sym_2814 ∧ (aux_sym_7899 (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, aux_sym_7357 s E₁ (aux_sym_1850 B.X) → aux_sym_7357 s E₂ (aux_sym_1850 B.Y) →
        dist aux_sym_2814 (yh p E₁ ⊞₂ s.aux_sym_9989 • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a₁ * s.lam → aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B aux_sym_2814)) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a₁ * s.lam →
        aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B aux_sym_2814))) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a₁ * s.lam → ∀ E, aux_sym_7357 s E (aux_sym_1850 B.aux_sym_9640) →
        dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B aux_sym_2814)) ((𝒮 p).T.q j E) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1) * s.lam)) := fun p => by
    by_cases mid : aux_sym_7899 (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, aux_sym_10174 _, fun h => absurd h mid⟩
  choose aux_sym_2814 fix h_step_49849 using h_step_38033
  obtain ⟨w, hw, -, -, h_step_14016⟩ := hQ 𝒮 B z _ aux_sym_2814 hq (s.aux_le_lem_3922 n C₀ _) (small _ (aux_lem_7908 n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.aux_lem_5955 (show 4 < 5 by omega), hs.aux_le_lem_73 4]) fix
  refine ⟨B.aux_sym_7812, w, hw, AuxNs6603.mono (((shadow.aux_decl_400 lift).aux_decl_400 h_step_1267).aux_decl_400 h_step_14016) ?_ ?_⟩
  · linarith [hs.aux_le_lem_1042 a', hs.aux_le_lem_9100 (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.aux_lt_lem_457 (a' + 1),
      hs.aux_le_lem_7423 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, aux_sym_3679⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := h_step_49849 p mid
  obtain ⟨E₁, h_step_20940⟩ := hat _ B.aux_sym_7812 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, h_step_26162⟩ := hat 1 B.aux_sym_4378 le_rfl p
  have hz₀ : dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ h_step_20940 h_step_26162
    rw [← (𝒮 p).dist_eq_lem_118, AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, dist_comm] at h₁
    have h₂ := dist_lem_19 (A.auxDef_6224 p.1 y) (A.auxDef_6224 p.1 (s.aux_sym_9989 • G)) ((𝒮 p).aux_decl_62 (yh p E₁))
      (s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E₂))
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, hs.aux_sym_9989, ← aux_sym_279.eq_of_nnreal_lem_449] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ h_step_26162) hl.le
    linarith [aux_sym_3679 E₁ h_step_20940, hs.aux_le_lem_8966 4, dist_triangle4 (A.auxDef_6224 p.1 z) (A.auxDef_6224 p.1 y ⊞₂ A.auxDef_6224 p.1 (s.aux_sym_9989 • G))
      ((𝒮 p).aux_decl_62 (yh p E₁) ⊞₂ s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E₂)) ((𝒮 p).aux_decl_62 (aux_sym_2814 p))]
  have h_step_52266 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_step_5053 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_step_54166 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.aux_decl_574 (of_zmod_lem_42 (aux_lem_9040 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.fld_474 j hj).eqv _ _ hE.1, ← (𝒮 p).dist_eq_lem_118, AuxNs2966.aux_eq_lem_13208] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_9019 {j : ℕ} (hj : j < n) (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : 2 * a' + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be → ∃ C' : ℕ, C' = c + 258 ∧ (aux_sym_5167.aux_sym_2357.AuxNs391 d n C₀ j a c → aux_sym_5167.aux_sym_2357.AuxNs4656 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, h_step_21568, hloc⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_6 n h₀ (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨C', h_step_5753, h_step_31735⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_12 (n := n) hA h₀ r 5 c (by omega) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    h,
    hloc,
    h_step_31735,
    aux_sym_5167.aux_sym_2357.eventually_eq_zero_lem_3 (n := n) hA h₀ 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_6 n h₀,
    aux_sym_5167.aux_sym_2357.prime_eventually_le_lem n,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 2 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hs h hloc h_step_31735 h_step_23054 small hG one aux_sym_1530 𝒮 V aux_sym_1480 hV
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.aux_sym_9855
  have hq := s.aux_le_lem_3922 n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := aux_sym_1480.1
  obtain ⟨g, l', aux_sym_2695, move⟩ := eq_of_finset_lem_15 (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.fld_474 j hj).eqv) (of_zmod_lem_42 (aux_lem_9040 hq l).1) g
  rw [show aux_decl_574 g (aux_sym_1850 (aux_sym_271 _ l)) = aux_sym_1850 (aux_sym_271 _ l') from congrArg aux_sym_1850 move] at lift'
  have hX := aux_lem_9040 hq l'
  have ind := of_finset_lem_76 (finset_lem_55 _ l') hI (Finset.disjoint_singleton_left.2 aux_sym_2695)
  choose E₀ h_step_35869 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind aux_sym_1480 hV
  obtain ⟨w, hw, h_step_14016⟩ := h_step_31735 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) aux_sym_1480.1 (of_zmod_lem_130 hX ind) (small _ (aux_lem_7908 n _))
    (hy.g hA g)
  have h_step_8977 : s.aux_sym_9989 ≠ 0 := fun e => hl.ne' (by rw [← hs.aux_sym_9989, e, NNReal.coe_zero])
  have aux_sym_1834 : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (2 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1)) (5 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1)) (s.aux_sym_9989⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine AuxNs6603.mono (AuxNs6603.aux_decl_400 lift' h_step_14016) (by linarith [hs.aux_le_lem_9100 (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * dist (A.auxDef_6224 p.1 (g • y)) ((𝒮 p).aux_decl_62 ((𝒮 p).T.q j (E₀ p))) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1) * s.lam := by
      rw [← hs.aux_eq_lem_5516 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (h_step_35869 p)) (pow_pos hs.aux_sym_2130 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist_eq_lem_118, AuxNs2966.eq_of_nnreal_lem_250] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := aux_sym_10020.dist_eq_of_nnreal_lem s.aux_sym_9989 (A.auxDef_6224 p.1 (s.aux_sym_9989⁻¹ • w)) ((𝒮 p).aux_decl_62 ((𝒮 p).T.G (j + 1) E))
    rw [aux_sym_279.eq_of_nnreal_lem_449, smul_smul, mul_inv_cancel₀ h_step_8977, one_smul, hs.aux_sym_9989, ← aux_sym_279.eq_of_nnreal_lem_449] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have aux_sym_4140 := hs.aux_le_lem_10239 a'.succ_pos
  obtain ⟨G, h_step_41873, aux_sym_1173⟩ := h_step_23054 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.fld_2418 _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.aux_sym_10068 _ hj).aux_sym_3123 E hE).aux_sym_181⟩) aux_sym_1480 (by linarith) (by linarith)
    (hw.smul hA s.aux_sym_9989⁻¹) aux_sym_1834
  refine ⟨G, h_step_41873.mono le_rfl ?_, aux_sym_1173.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.aux_sym_9989]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.aux_sym_95)
  all_goals linarith [hs.aux_le_lem_1042 a', hs.aux_lt_lem_457 (a' + 1), hs.aux_lt_lem_822 1]
end aux_sym_4249.aux_sym_1256.AuxNs423
