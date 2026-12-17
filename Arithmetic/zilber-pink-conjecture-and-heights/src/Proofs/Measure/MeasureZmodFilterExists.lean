module
public import Proofs.Measure.MeasureZmodEventually9
public import Proofs.Measure.MeasureZmodEventuallyEq7
import Proofs.Measure.MeasureMatrixEventuallyMem2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aux_sym_162 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, AuxNs21 d n C₀ j a c → AuxNs258 d n C₀ j a' C' := by
  obtain ⟨r, b, hloc⟩ := zmod_eventually_lem_2 n h₀ (a' + 1)
  refine ⟨b + a' + 3 + r, fun c => ?_⟩
  obtain ⟨C₁, h_step_31735⟩ := zmod_eventually_le_lem_12 (n := n) hA h₀ r 3 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_lem_20, h, h_step_31735, aux_sym_1175 (n := n) hA h₀ 4, hloc, zmod_eventually_lt_lem n h₀, eventually_lem_6 n h₀,
    eventually_le_lem_59 (b + a' + 3), eventually_le_lem_59 (b + 1), eventually_le_lem_48 3 (a' + 1), eventually_le_lem_51 1 C₁]
    with s hs h h_step_31735 hcop hloc hper small one one' aux_sym_1530 aux_sym_5952 𝒮
  set q := s.aux_decl_53 n C₀ (ex n j + 1)
  set q' := s.aux_decl_53 n C₀ (ex n (j + 1) + 1)
  set e := s.aux_sym_5656 (b + a' + 3)
  have hl := hs.aux_sym_9855
  obtain ⟨l, y, hy, aux_sym_1167⟩ := h 𝒮
  obtain ⟨yo, hyo⟩ := aux_exists_lem_466 aux_sym_1167
  obtain ⟨l', hl'⟩ := aux_ne_lem_200 q' (aux_sym_225 q l)
  obtain ⟨B, hBX, aux_sym_2192⟩ := aux_lem_2581 (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ _) hl'
  have hu : AuxNs2909 (aux_sym_352 (aux_sym_271 q l) (aux_sym_271 q' l')) :=
    hBX ▸ aux_sym_2192 ▸ B.aux_sym_4795 (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ _)
  obtain ⟨hX, hX', hi⟩ := aux_sym_3104.1 hu
  have hW : AuxNs2909 (aux_sym_76 (aux_sym_271 q l) (aux_sym_1850 (aux_sym_271 q' l'))) :=
    of_zmod_lem_130 hX (hi.mono (fun _ _ e => e) fun _ _ e => by simp only [aux_sym_1850, e])
  obtain ⟨w, hw, aux_sym_3679⟩ := h_step_31735 𝒮 (aux_sym_271 q' l') (aux_sym_76 (aux_sym_271 q l) (aux_sym_1850 (aux_sym_271 q' l'))) y
    (fun p => yo p (aux_sym_271 q l)) hX'.1 hW (small _ (aux_lem_7908 n j)) hy
  have hcop := hcop 𝒮 w _ _ (fun p => aux_decl_921 (aux_sym_271 q' l') (s.aux_sym_7793 r • yo p (aux_sym_271 q l) ⊞₂
    s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 (aux_sym_271 q l) (aux_sym_1850 (aux_sym_271 q' l')))))
    hw le_rfl (by linarith [hs.aux_le_lem_6993])
  refine ⟨l', w, hw, ((hyo.aux_decl_400 aux_sym_3679).aux_decl_400 hcop).mono ?_ fun p hp => ?_⟩
  · linarith [hs.aux_le_lem_9100 (show a' + 1 ≤ b + a' + 3 + r by omega), hs.aux_le_lem_1042 a', hs.aux_lt_lem_457 (a' + 1),
      hs.aux_le_lem_7423 (show 1 ≤ 4 by omega)]
  obtain ⟨⟨⟨h_step_45126, h_step_12871, aux_sym_8322⟩, aux_sym_1254⟩, hpr⟩ := hp
  have tr : s.t ^ r * dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo p (aux_sym_271 q l))) ≤ e * s.lam := by
    refine (mul_le_mul_of_nonneg_left aux_sym_8322 (pow_nonneg hs.aux_sym_2130.le r)).trans_eq ?_
    rw [← mul_assoc, hs.aux_eq_lem_5516]
  have aux_sym_10896 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_9100 (show b ≤ b + a' + 3 + r by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.aux_le_lem_9100 (show b + 1 ≤ b + a' + 3 + r by omega)) hl.le
  have aux_sym_8738 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 b) hl.le
  have eb' := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show b < b + a' + 3 by omega)) hl.le
  have aux_sym_4538 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a' + 1 < b + a' + 3 by omega)) hl.le
  have aux_sym_7311 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 a') hl.le
  have aux_sym_8421 := hs.aux_le_lem_8966 4
  obtain ⟨yh, mid, hd⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) (aux_sym_271 q l) (aux_sym_271 q' l')
    (h_step_45126.mono aux_sym_10896)
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ h_step_45126 h_step_12871).mono (by linarith)) hu (by linarith)
  refine ⟨yh, mid.mono (by linarith), fun E hE => ?_⟩
  have := dist_triangle (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 (aux_sym_271 q' l') (s.aux_sym_7793 r • yo p (aux_sym_271 q l) ⊞₂
    s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 (aux_sym_271 q l) (aux_sym_1850 (aux_sym_271 q' l')))))) ((𝒮 p).aux_decl_62 (yh E))
  rw [(𝒮 p).dist_eq_lem_118] at this
  linarith [hd E hE]

theorem aux_decl_324 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, AuxNs258 d n C₀ j a c → AuxNs4656 d n C₀ j a c → AuxNs391 d n C₀ j a' C' := by
  obtain ⟨b, h4⟩ := eventually_dist_le_lem_18 n h₀ (a' + 1)
  refine ⟨b + a' + 3, fun c => ?_⟩
  obtain ⟨C₁, aux_sym_903⟩ := eventually_dist_le_lem_9 hA h₀ 5
  obtain ⟨C₂, h_step_33896⟩ := eventually_dist_le_lem_25 (n := n) hA h₀ 5 (c + C₁ + 2) (by norm_num)
  refine ⟨C₂, fun h3 aux_sym_8119 => ?_⟩
  filter_upwards [eventually_lem_20, h3, aux_sym_8119, aux_sym_903, h_step_33896, h4, eventually_lem_6 n h₀,
    zmod_eventually_le_lem_4 n h₀, eventually_le_lem_2 n h₀,
    eventually_le_lem_16 n (C₀ := C₀) (by omega), eventually_le_lem_59 (b + a' + 3), eventually_le_lem_48 2 (a' + 1), eventually_le_lem_51 1 (c + 1)]
    with s hs h3 aux_sym_8119 aux_sym_903 h_step_33896 h4 small hat h_step_34073 hb one aux_sym_1530 aux_sym_5952 𝒮
  set q' := s.aux_decl_53 n C₀ (ex n (j + 1) + 1)
  set a := b + a' + 3
  have hl := hs.aux_sym_9855
  obtain ⟨l, y, hy, aux_sym_1167⟩ := h3 𝒮
  obtain ⟨l₂, hl₂⟩ := aux_ne_lem_200 (s.aux_decl_53 n C₀ 1) (aux_sym_225 q' l)
  obtain ⟨B, rfl, rfl⟩ := aux_lem_2581 (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ 1) hl₂
  obtain ⟨G, hG, h_step_46039⟩ := aux_sym_8119 𝒮 (aux_sym_1850 B.Y) (h_step_34073 1 B.aux_sym_4378 le_rfl) fun ω =>
    (le_of_zmod_lem_42 B.Y ω).trans (by exact_mod_cast aux_lem_21235 hb (aux_le_lem_5493 n j))
  have h_step_40934 := hG.smul hA s.aux_sym_9989
  rw [hs.aux_sym_9989] at h_step_40934
  have h₁ : s.lam * (100 * s.t) ≤ s.lam * s.t ^ 2 := mul_le_mul_of_nonneg_left hs.aux_le_lem_8375 hl.le
  have h₂ : 100 * s.lam ≤ s.lam * s.lam := mul_le_mul_of_nonneg_right hs.aux_sym_7269 hl.le
  have hc : s.lam ^ c ≤ s.lam ^ (c + 1) := hs.aux_sym_32 c.le_succ
  obtain ⟨aux_sym_9820, hzt, -, h_step_1267⟩ := aux_sym_903 y (s.aux_sym_9989 • G) _ _ _ _ hy h_step_40934 (hs.aux_sym_32 (by norm_num))
    (by linarith [hs.aux_le_lem_10110, hs.aux_sym_32 (show 2 ≤ 5 by norm_num)]) (by linarith [hs.aux_le_lem_6575])
    (by rw [← pow_succ']; linarith [hs.aux_le_lem_6575])
  have hQ : AuxNs6603 (s.aux_sym_5656 a) fun p => ∃ z : {z : (𝒮 p).W.M.F // aux_sym_34 (aux_sym_352 B.X B.Y) z},
      (∃ yh : (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F,
        (∀ E, aux_sym_7357 s E (aux_sym_1850 B.X) → dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yh E)) ≤ s.aux_sym_5656 a * s.lam) ∧
        ∀ E₁ E₂, aux_sym_7357 s E₁ (aux_sym_1850 B.X) → aux_sym_7357 s E₂ (aux_sym_1850 B.Y) →
          dist z.1 (yh E₁ ⊞₂ s.aux_sym_9989 • (𝒮 p).T.G j E₂) ≤ 4 * (s.aux_sym_5656 a * s.lam) + 1) ∧
      (s.aux_sym_5656 a * s.lam ≤ s.aux_sym_5656 b * s.lam → aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z.1)) ≤ s.aux_sym_5656 b * s.lam →
        aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z.1))) ≤ s.aux_sym_5656 b * s.lam →
        ∀ E, aux_sym_7357 s E (aux_sym_1850 B.aux_sym_9640) → dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z.1)) ((𝒮 p).T.q j E) ≤
          s.aux_sym_5656 (a' + 1) * s.lam) :=
    aux_sym_1167.mono le_rfl fun p ⟨yh, mid, aux_sym_3679⟩ => by
      obtain ⟨z, aux_sym_403, nz, fin⟩ := h4 p (𝒮 p).W (𝒮 p).T j hj B _ yh mid
      exact ⟨⟨z, aux_sym_403⟩, ⟨yh, aux_sym_3679, nz⟩, fin⟩
  have : ∀ p : aux_sym_4191 C₀ s.J, Nonempty {z : (𝒮 p).W.M.F // aux_sym_34 (aux_sym_352 B.X B.Y) z} :=
    fun _ => ⟨⟨0, aux_sym_10174 _⟩⟩
  obtain ⟨aux_sym_2814, h_step_49849⟩ := aux_exists_lem_466 hQ
  have ht : s.lam ^ c + s.lam * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    rw [← pow_succ']
    linarith [hs.aux_lem_5955 (show c < c + C₁ + 2 by omega),
      hs.aux_lem_5955 (show c + 1 < c + C₁ + 2 by omega),
      hs.aux_lem_5955 (show C₁ < c + C₁ + 2 by omega), hs.aux_le_lem_73 (c + C₁ + 2)]
  have hR : 4 * (s.lam ^ 4 + s.lam * (s.t + 1) + 1) ≤ s.lam ^ 5 := by
    linarith [hs.aux_lem_5955 (show 4 < 5 by omega), hs.aux_sym_32 (show 2 ≤ 4 by omega), hs.aux_le_lem_73 4,
      hs.aux_le_lem_10110, h₁, h₂]
  obtain ⟨w, hw, -, -, h_step_14016⟩ := h_step_33896 𝒮 B aux_sym_9820 _ (fun p => (aux_sym_2814 p).1)
    (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ 1)
    (small _ (aux_lem_7908 n (j + 1))) (small 1 (by omega)) (hzt.mono le_rfl ht) hR fun p => (aux_sym_2814 p).2
  refine ⟨B.aux_sym_7812, w, hw, (((h_step_49849.aux_decl_400 h_step_46039).aux_decl_400 h_step_1267).aux_decl_400 h_step_14016).mono ?_ fun p hp E hE => ?_⟩
  · linarith [hs.aux_le_lem_7001 (show a' + 1 < a by omega), hs.aux_le_lem_1042 a',
      hs.aux_lt_lem_457 a, hs.aux_le_lem_7423 (show 1 ≤ 5 by omega)]
  obtain ⟨⟨⟨⟨⟨yh, h_step_40754, nz⟩, fin⟩, h_step_15045⟩, h_step_2415⟩, w₁, w₂, w₃⟩ := hp
  obtain ⟨E₁, h_step_20940⟩ := hat (ex n (j + 1) + 1) B.aux_sym_7812 (by omega) p
  obtain ⟨E₂, h_step_26162⟩ := hat 1 B.aux_sym_4378 le_rfl p
  rw [aux_sym_279.eq_of_nnreal_lem_449] at h_step_2415
  have d₁ := dist_lem_19 (A.auxDef_6224 p.1 y) (s.aux_sym_9989 • A.auxDef_6224 p.1 G) ((𝒮 p).aux_decl_62 (yh E₁))
    (s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E₂))
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, hs.aux_sym_9989] at d₁
  have d₂ := nz E₁ E₂ h_step_20940 h_step_26162
  rw [← (𝒮 p).dist_eq_lem_118, AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, dist_comm] at d₂
  have d₃ := dist_triangle4 (A.auxDef_6224 p.1 aux_sym_9820) (A.auxDef_6224 p.1 y ⊞₂ s.aux_sym_9989 • A.auxDef_6224 p.1 G)
    ((𝒮 p).aux_decl_62 (yh E₁) ⊞₂ s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E₂)) ((𝒮 p).aux_decl_62 (aux_sym_2814 p).1)
  have hD := mul_le_mul_of_nonneg_left (h_step_15045 E₂ h_step_26162) hl.le
  have aux_sym_10896 := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show b < a by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a' + 1 < a by omega)) hl.le
  have e₀ : 3 * dist (A.auxDef_6224 p.1 aux_sym_9820) ((𝒮 p).aux_decl_62 (aux_sym_2814 p).1) + 20 ≤ 44 * (s.aux_sym_5656 a * s.lam) := by
    linarith [h_step_40754 E₁ h_step_20940, hs.aux_le_lem_8966 5]
  have aux_sym_8277 := fin (mul_le_mul_of_nonneg_right (hs.aux_le_lem_9100 (show b ≤ a by omega)) hl.le)
    (w₂.trans (by linarith))
    (w₃.trans (by linarith)) _ (hE.aux_decl_574 (of_zmod_lem_42 (aux_lem_9040 (s.aux_le_lem_3922 n C₀ _) B.aux_sym_7812).1) (B.g 6))
  rw [← ((𝒮 p).T.fld_474 j hj).eqv (B.g 6) E hE.1, ← (𝒮 p).dist_eq_lem_118, AuxNs2966.aux_eq_lem_13208] at aux_sym_8277
  rw [← _root_.dist_smul (B.g 6)]
  linarith [dist_triangle (B.g 6 • A.auxDef_6224 p.1 w)
    ((𝒮 p).aux_decl_62 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_sym_2814 p).1)))
    (B.g 6 • (𝒮 p).aux_decl_62 ((𝒮 p).T.q j E)), mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 a') hl.le]

theorem aux_sym_9019 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, AuxNs391 d n C₀ j a c → AuxNs4656 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := zmod_eventually_le_lem_6 n h₀ (a' + 1)
  refine ⟨a' + 2 + r, fun c => ?_⟩
  obtain ⟨C₁, h_step_31735⟩ := zmod_eventually_le_lem_12 (n := n) hA h₀ r 5 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_lem_20, h, h_step_31735, hloc, eventually_eq_zero_lem_3 (n := n) hA h₀ 1, prime_eventually_le_lem n, eventually_lem_6 n h₀,
    eventually_le_lem_48 6 (a' + 1)] with s hs h h_step_31735 hloc h_step_23054 hG small aux_sym_1530 𝒮 V h_step_34073 hV
  set q' := s.aux_decl_53 n C₀ (ex n (j + 1) + 1)
  have hl := hs.aux_sym_9855
  have hj' : j + 1 ≤ n := hj
  obtain ⟨l, y, hy, hlift⟩ := h 𝒮
  obtain ⟨I, hI⟩ := h_step_34073.1
  obtain ⟨g, l', hl', hg⟩ := eq_of_finset_lem_15 q' l I
  have hX := aux_lem_9040 (s.aux_le_lem_3922 n C₀ (ex n (j + 1) + 1)) l'
  have hi : Indep (aux_sym_271 q' l') V :=
    of_finset_lem_76 (finset_lem_55 q' l') hI (Finset.disjoint_singleton_left.2 hl')
  have hlift' := hlift.g (fun p => ((𝒮 p).T.fld_474 j hj).eqv)
    (of_zmod_lem_42 (aux_lem_9040 (s.aux_le_lem_3922 n C₀ _) l).1) g
  have hV' : aux_decl_574 g (aux_sym_1850 (aux_sym_271 q' l)) = aux_sym_1850 (aux_sym_271 q' l') := by rw [← hg]; rfl
  rw [hV'] at hlift'
  choose E₀ h_step_35869 hd using fun p : aux_sym_4191 C₀ s.J =>
    hloc p (𝒮 p).W (𝒮 p).T j hj (aux_sym_271 q' l') V hX hi h_step_34073 hV
  obtain ⟨w, hw, aux_sym_3679⟩ := h_step_31735 𝒮 V (aux_sym_76 (aux_sym_271 q' l') V) (g • y)
    (fun p => (𝒮 p).T.q j (E₀ p)) h_step_34073.1
    (of_zmod_lem_130 hX hi) (small _ (aux_lem_7908 n (j + 1))) (hy.g hA g)
  set k := (s.lam⁻¹).toNNReal
  have hk : (k : ℝ) = s.lam⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hl.le)
  have aux_sym_8910 : k * s.aux_sym_9989 = 1 := NNReal.eq
    (by rw [NNReal.coe_mul, hk, hs.aux_sym_9989, NNReal.coe_one, inv_mul_cancel₀ hl.ne'])
  have lift : AuxNs1031 𝒮 (s.aux_sym_5656 (a' + 2 + r) + 2 * s.aux_sym_1530 1)
      (s.aux_sym_5656 (a' + 2) + 3 * s.aux_sym_1530 1 + s.aux_sym_5656 (a' + 1)) (k • w)
      (fun p => (𝒮 p).T.G (j + 1)) V := (hlift'.aux_decl_400 aux_sym_3679).mono le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have e₁ : (𝒮 p).aux_decl_62 ((𝒮 p).T.G (j + 1) E) = k • (𝒮 p).aux_decl_62 (s.aux_sym_9989 • (𝒮 p).T.G (j + 1) E) := by
      rw [AuxNs2966.eq_of_nnreal_lem_250, smul_smul, aux_sym_8910, one_smul]
    rw [aux_sym_279.eq_of_nnreal_lem_449, e₁, aux_sym_10020.dist_eq_of_nnreal_lem, hk, inv_mul_le_iff₀ hl]
    have tr : s.t ^ r * dist (A.auxDef_6224 p.1 (g • y)) ((𝒮 p).aux_decl_62 ((𝒮 p).T.q j (E₀ p))) ≤
        s.aux_sym_5656 (a' + 2) * s.lam := by
      refine (mul_le_mul_of_nonneg_left (h₁ _ (h_step_35869 p)) (pow_nonneg hs.aux_sym_2130.le r)).trans_eq ?_
      rw [← mul_assoc, hs.aux_eq_lem_5516]
    have h₃ := hd p E hE
    rw [← (𝒮 p).dist_eq_lem_118] at h₃
    linarith [dist_triangle (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 V (s.aux_sym_7793 r • (𝒮 p).T.q j (E₀ p) ⊞₂
      s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 (aux_sym_271 q' l') V))))
      ((𝒮 p).aux_decl_62 (s.aux_sym_9989 • (𝒮 p).T.G (j + 1) E)), hs.aux_eq_lem_7246]
  have e₂ := hs.aux_le_lem_9100 (show a' + 1 ≤ a' + 2 by omega)
  have e₃ := hs.aux_le_lem_9100 (show a' + 1 ≤ a' + 2 + r by omega)
  have e₄ := hs.aux_le_lem_10239 (show 0 < a' + 1 by omega)
  have e₅ := hs.aux_le_lem_1042 a'
  have t₁ := hs.aux_lt_lem_822 1
  obtain ⟨y', hy', hl'⟩ := h_step_23054 𝒮 _ _ _ _ (k • w) _ V
    (fun p E hE => ⟨((𝒮 p).T.fld_2418 (j + 1) hj' E hE).2,
    hG (𝒮 p).T (j + 1) hj' E hE, (((𝒮 p).T.aux_sym_10068 (j + 1) hj').aux_sym_3123 E hE).aux_sym_181⟩) h_step_34073 (by linarith)
    (by linarith) (hw.smul hA k) lift
  refine ⟨y', hy'.mono le_rfl ?_, hl'.mono (by linarith) (by linarith)⟩
  rw [hk]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs.aux_sym_95)

end aux_sym_4249.aux_sym_1256.AuxNs423
