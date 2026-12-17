module
public import Proofs.Measure.MeasureZmodEventually9
public import Proofs.Measure.MeasureEventuallyFilterLe51

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)

theorem aux_lem_30396 {s : Sc} {𝒮 : AuxStruct302 A n C₀ s} {j : ℕ} {B : auxDef_12253 s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : AuxNs10 d 𝒮 B G ε D) (hε : ε ≤ ε') : AuxNs10 d 𝒮 B G ε' D :=
  ⟨h.rat, h.lift.mono hε hε, h.off⟩

theorem aux_lem_26553 {s : Sc} (hs : AuxNs6177 s) {𝒮 : AuxStruct302 A n C₀ s} {j : ℕ} {B : auxDef_12253 s n C₀ j}
    {y : A.M.F} {R R' D D' ε ε' : ℝ} (h : AuxNs343 d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D')
    (hε : ε ≤ ε') :
    AuxNs343 d 𝒮 B y R' D' ε' := by
  have hl : ε * s.lam ≤ ε' * s.lam := mul_le_mul_of_nonneg_right hε hs.aux_sym_9855.le
  exact ⟨h.rat.mono hR hD, h.aux_sym_2478, h.shadow.mono hε fun _ ⟨yo, sh, range, aux_sym_3679⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, aux_sym_3679.trans hl⟩⟩

theorem of_zmod_dist_lem_8 {s : Sc} {p : Nat.Primes} (S : AuxNs2966 (p := p) (A.res p) n s.lam s.aux_sym_36) {q q' : ℕ}
    [NeZero q] [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n)
    {y G : (A.res p).M.F}
    {yo : (aux_sym_1797 → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (aux_sym_3679 : dist y (S.aux_decl_62 (yo B.X)) ≤ δ)
    (lift : ∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist G (S.aux_decl_62 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • G)) (y ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • G) ≤ e) :
    AuxStruct325 S.T s j (e + 2 * δ + 2 * (aux_sym_11024 s.aux_sym_36 s.lam * ε)) q' yo := by
  intro X Y E hXY hE
  have h_step_51756 := B.aux_sym_4795 hq hq'
  obtain ⟨k, hk⟩ := conj' h_step_51756.1 hXY.1 fun c => (h_step_51756.2 c).trans (hXY.2 c).symm
  obtain rfl : aux_decl_574 k B.X = X := funext fun ω => congrArg Prod.fst (congrFun hk ω)
  obtain rfl : aux_decl_574 k B.Y = Y := funext fun ω => congrArg Prod.snd (congrFun hk ω)
  obtain ⟨E₁, rfl⟩ : ∃ E₁, aux_decl_574 k E₁ = E := ⟨_, aux_eq_lem_2021 k E⟩
  obtain ⟨E₂, rfl⟩ : ∃ E₂, aux_decl_574 (B.g p) E₂ = E₁ := ⟨_, aux_eq_lem_2021 _ E₁⟩
  have uXY := aux_sym_3104.1 h_step_51756
  have h_step_4021 : aux_sym_7357 s (aux_decl_574 (B.g p) E₂) (aux_sym_1850 B.Y) := by
    have h := hE.aux_decl_574 (of_zmod_lem_42 (uXY.2.1.aux_decl_574 k).1) k⁻¹
    rwa [show aux_decl_574 k⁻¹ (aux_sym_1850 (aux_decl_574 k B.Y)) = aux_sym_1850 (aux_decl_574 k⁻¹ (aux_decl_574 k B.Y)) from rfl, aux_eq_lem_7773,
      aux_eq_lem_7773] at h
  have h_step_4948 : aux_sym_7357 s E₂ (aux_sym_1850 B.Y) := by
    have h := h_step_4021.aux_decl_574 (of_zmod_lem_42 uXY.2.1.1) (B.g p)⁻¹
    have hY : aux_decl_574 (B.g p)⁻¹ B.Y = B.Y :=
      (congrArg (aux_decl_574 (B.g p)⁻¹) (B.aux_sym_2423 p)).symm.trans (aux_eq_lem_7773 _ _)
    rwa [show aux_decl_574 (B.g p)⁻¹ (aux_sym_1850 B.Y) = aux_sym_1850 (aux_decl_574 (B.g p)⁻¹ B.Y) from rfl, hY, aux_eq_lem_7773] at h
  have h_step_5410 := (S.T.aux_sym_10068 j hj).eqv
  set c := aux_sym_11024 s.aux_sym_36 s.lam
  set g := B.g p
  set a := S.aux_decl_62 (yo B.X)
  set b := S.aux_decl_62 (S.T.G j E₂)
  have hb : S.aux_decl_62 (S.T.G j (aux_decl_574 g E₂)) = g • b := by rw [← h_step_5410 g E₂ h_step_4948.1, S.aux_eq_lem_13208]
  have hshift : aux_sym_76 (aux_decl_574 k B.X) (fun ω => (p : ℤ) * aux_sym_1850 (aux_decl_574 k B.Y) ω) = aux_decl_574 k (aux_decl_574 g B.X) := by
    rw [B.aux_sym_3776]; rfl
  calc _ = dist (g • (a ⊞₂ c • b)) (a ⊞₂ c • (g • b)) := by
        rw [hshift, ← eqv k _ (uXY.1.aux_decl_574 g), ← eqv g _ uXY.1, ← eqv k _ uXY.1, ← h_step_5410 k _ h_step_4021.1,
          ← smul_comm k c, ← aux_sym_5795, ← aux_sym_5795, _root_.dist_smul, ← S.dist_eq_lem_118, S.aux_eq_lem_1073, S.aux_eq_lem_1073,
          S.eq_of_nnreal_lem_250, S.aux_eq_lem_13208, hb, ← smul_comm g c, ← aux_sym_5795]
    _ ≤ _ := by
      set z := y ⊞₂ c • G
      have side : ∀ w, dist G w ≤ ε → dist z (a ⊞₂ c • w) ≤ δ + c * ε := fun w hw => by
        refine (dist_lem_19 y (c • G) a (c • w)).trans ?_
        rw [aux_sym_10020.dist_eq_of_nnreal_lem]
        exact add_le_add aux_sym_3679 (mul_le_mul_of_nonneg_left hw c.2)
      have one := side b (lift E₂ h_step_4948)
      have two := side (g • b) (hb ▸ lift _ h_step_4021)
      rw [dist_comm, ← _root_.dist_smul g] at one
      linarith [dist_triangle4 (g • (a ⊞₂ c • b)) (g • z) z (a ⊞₂ c • (g • b))]

include h₀
theorem aux_sym_5201 : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G y : A.M.F) (R D D' ε ε' ς e : ℝ), AuxNs10 d 𝒮 B G ε' D' →
    AuxNs343 d 𝒮 B y R D ε → AuxNs3684 B y G ς e →
    AuxNs6603 (ε + ε' + ς) fun p => ∃ yo, AuxStruct242 (𝒮 p).T j (ε * s.lam) yo ∧
      AuxStruct325 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.aux_decl_53 n C₀ (ex n j)) yo ∧
      dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [eventually_lem_20, zmod_eventually_le_lem_4 n h₀] with s hs aux_sym_1041 𝒮 j hj B G y R D D' ε ε' ς e aux_sym_5549 st mv
  refine (st.shadow.aux_decl_400 aux_sym_5549.lift).aux_decl_400 mv |>.mono le_rfl
    fun p ⟨⟨⟨yo, sh, _, aux_sym_3679⟩, lift⟩, move⟩ => ?_
  obtain ⟨E₀, h_step_35869⟩ := aux_sym_1041 (ex n j) B.aux_sym_4378 (aux_le_lem_5493 n j) p
  have := (lift E₀ h_step_35869).trans' dist_nonneg
  refine ⟨yo, sh, (of_zmod_dist_lem_8 (𝒮 p) (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _) B hj.le sh.eqv aux_sym_3679 lift
    move).mono (by nlinarith [hs.aux_le_lem_5672]), aux_sym_3679⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ), j < n → ∀ (B : auxDef_12253 s n C₀ j) (G : A.M.F),
    AuxNs10 d 𝒮 B G (s.aux_sym_5656 a) (s.lam ^ c) → ∃ y, AuxNs343 d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.aux_sym_5656 b) ∧
      AuxNs3684 B y G (s.aux_sym_5656 b) (3 * (s.aux_sym_5656 b * s.lam) + 1) := by
  obtain ⟨a₁, aux_sym_5024⟩ := eventually_le_lem_56 hA h₀ (3 * b + 4)
  obtain ⟨a₂, aux_sym_3753⟩ := aux_sym_62 hA h₀ (3 * b + 4)
  refine ⟨max a₁ a₂, fun c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := aux_sym_5024 c
  obtain ⟨C₂, hC₂⟩ := aux_sym_3753 c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_lem_20, aux_lem_28924 12 (2 * b + 3), eventually_le_lem_51 1 (C₁ + C₂ + 2)]
    with s hst hon hs hl aux_sym_5952 𝒮 j hj B G hG
  have h_step_17229 := hs.aux_sym_9855
  have ht := hs.aux_sym_2130
  have e₁ := hs.aux_lt_lem_457 (3 * b + 4)
  have e₂ := hs.aux_lt_lem_457 (2 * b)
  obtain ⟨P, hP, hPl, h_step_26073, hPe⟩ : ∃ P : ℝ, 1 ≤ P ∧ 12 * P * s.t ≤ s.lam ∧
      s.t ^ 2 = P * s.aux_sym_5656 (2 * b) ∧ 4 * P * s.aux_sym_5656 (3 * b + 4) ≤ s.aux_sym_5656 b := by
    have h := hs.aux_eq_lem_5516 (2 * b + 2) (b + 2)
    rw [show b + 2 + (2 * b + 2) = 3 * b + 4 by ring] at h
    have h' : s.t ^ (2 * b) * s.aux_sym_5656 (2 * b) = 1 := by simpa [Sc.aux_sym_5656] using hs.aux_eq_lem_5516 (2 * b) 0
    have h₃ : s.t ^ (2 * b + 3) = s.t ^ (2 * b + 2) * s.t := by ring
    refine ⟨s.t ^ (2 * b + 2), one_le_pow₀ (by linarith [hs.t]), by linarith,
      by linear_combination (-s.t ^ 2) * h', by
        nlinarith [hs.aux_le_lem_7001 (show b < b + 2 by omega), hs.aux_lt_lem_457 (b + 2)]⟩
  obtain ⟨M, h_step_6444, h_step_29218⟩ : ∃ M : ℕ, 2 * P < M ∧ (M : ℝ) ≤ 3 * P := ⟨⌊2 * P⌋₊ + 1, by
    push_cast; exact Nat.lt_floor_add_one _, by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P); push_cast; linarith⟩
  have aux_sym_5639 : ∀ i ≤ M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₂ + i * s.lam ^ C₁ ≤ s.lam ^ (C₁ + C₂ + 2) ∧
      ((i : ℝ) + 1) * s.aux_sym_5656 (3 * b + 4) ≤ s.aux_sym_5656 b := by
    intro i hi
    have hi : (i : ℝ) ≤ 3 * P := (Nat.cast_le.2 hi).trans h_step_29218
    have aux_sym_5033 : (i : ℝ) ≤ s.lam := by nlinarith [hs.t]
    have hD : (i : ℝ) * s.lam ^ C₁ ≤ s.lam ^ (C₁ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right aux_sym_5033 (by positivity)
    have := hs.aux_le_lem_7807 (a := C₂) (b := C₁ + 1) (m := C₁ + C₂ + 2) (by omega) (by omega)
    refine ⟨?_, by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 4 * s.lam * s.t),
      mul_le_mul_of_nonneg_right (show 2 ≤ s.lam by linarith [hs.aux_sym_7269]) (sq_nonneg s.lam)]
  obtain ⟨i, hi, y, hy, good⟩ := aux_lt_lem_1032 (M := M) (N₀ := (s.t * s.lam) ^ 2)
    (St := fun i y => AuxNs343 d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t))
      (s.lam ^ C₂ + i * s.lam ^ C₁) ((i + 1) * s.aux_sym_5656 (3 * b + 4))) (N := fun y : A.M.F => aux_sym_2804 y ^ 2)
    (aux_sym_8606 := fun y => AuxNs3684 B y G (s.aux_sym_5656 b) (3 * (s.aux_sym_5656 b * s.lam) + 1))
    (κ := s.aux_sym_5656 (2 * b) * s.lam ^ 2 / 2)
    (by positivity) (fun y => sq_nonneg _) (by nlinarith [mul_pos e₂ (pow_pos h_step_17229 2)])
    (by
      obtain ⟨y, hy, hn⟩ := hon 𝒮 j hj B G (aux_lem_30396 hG (hs.aux_le_lem_9100 (le_max_right a₁ a₂)))
      exact ⟨y, aux_lem_26553 hs hy (by simp) (by simp) (by simp),
        pow_le_pow_left₀ (aux_sym_6881 _) hn 2⟩)
    (by
      intro i hi y hy hN
      obtain ⟨hR, hD, hE⟩ := aux_sym_5639 i hi.le
      obtain ⟨y', Ψ, -, hy', hn', h_step_27897⟩ := hst 𝒮 j hj B G y _ _ _
        (aux_lem_30396 hG (hs.aux_le_lem_9100 (le_max_left _ _))) hy hR (by linarith)
        (by linarith [hs.aux_le_lem_10239 hb]) (by nlinarith [aux_sym_6881 y, mul_pos ht h_step_17229])
      by_cases small : Ψ ≤ (s.aux_sym_5656 b * s.lam) ^ 2
      · refine .inl (h_step_27897.mono (hs.aux_le_lem_9100 (by omega)) fun p hp => hp.trans ?_)
        linarith [(Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq (mul_pos (hs.aux_lt_lem_457 b) h_step_17229).le)]
      refine .inr ⟨y', aux_lem_26553 hs hy' (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith), ?_⟩
      have := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show 2 * b < 3 * b + 4 by omega))
        (sq_nonneg s.lam)
      have aux_sym_8738 : (s.aux_sym_5656 b * s.lam) ^ 2 = s.aux_sym_5656 (2 * b) * s.lam ^ 2 := by unfold Sc.aux_sym_5656; ring
      nlinarith)
  obtain ⟨hR, hD, hE⟩ := aux_sym_5639 i hi.le
  exact ⟨y, aux_lem_26553 hs hy hR hD hE, good⟩

theorem aux_sym_105 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, AuxNs4656 d n C₀ j a c → AuxNs21 d n C₀ j a' C' := by
  obtain ⟨a₀, aux_sym_6565⟩ := iterate hA h₀ (a' + 1) (Nat.succ_pos a')
  refine ⟨max a₀ (a' + 1), fun c => ?_⟩
  refine (aux_sym_6565 c).imp fun C' hC' hS => ?_
  filter_upwards [aux_sym_5549 h₀ hS, hC', aux_sym_5201 (d := d) h₀, eventually_lem_20, aux_lem_28924 10 a']
    with s h_step_32568 aux_sym_6565 hper hs hl 𝒮
  obtain ⟨B, G, hG⟩ := h_step_32568 𝒮
  obtain ⟨y, hy, h_step_27897⟩ := aux_sym_6565 𝒮 j hj B G (aux_lem_30396 hG (hs.aux_le_lem_9100 (le_max_left _ _)))
  have h_step_17229 := hs.aux_sym_9855
  have h_step_40367 : 100 * (s.aux_sym_5656 (a' + 1) * s.lam) ≤ s.aux_sym_5656 a' * s.lam := by
    have := mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 a') h_step_17229.le
    linarith
  have h_step_42554 : 10 ≤ s.aux_sym_5656 a' * s.lam := by
    have h1 : s.aux_sym_5656 a' * s.t ^ a' = 1 := by simpa [mul_comm, Sc.aux_sym_5656] using hs.aux_eq_lem_5516 a' 0
    nlinarith [hs.aux_lt_lem_457 a']
  have hxl : s.aux_sym_5656 (a' + 1) * s.lam ≤ s.aux_sym_5656 a' * s.lam := by nlinarith [hs.aux_lt_lem_457 (a' + 1)]
  refine ⟨B.aux_sym_7812, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ hG hy h_step_27897).mono ?_
    fun p ⟨yo, sh, aux_sym_5201, aux_sym_3679⟩ => ⟨yo, sh.mono hxl, aux_sym_5201.mono ?_, aux_sym_3679.trans hxl⟩⟩
  · linarith [hs.aux_le_lem_1042 a', hs.aux_le_lem_9100 (le_max_right a₀ (a' + 1)), hs.aux_lt_lem_457 (a' + 1)]
  · nlinarith [mul_le_mul_of_nonneg_right (hs.aux_le_lem_9100 (le_max_right a₀ (a' + 1))) h_step_17229.le]

end aux_sym_4249.aux_sym_1256.AuxNs423
