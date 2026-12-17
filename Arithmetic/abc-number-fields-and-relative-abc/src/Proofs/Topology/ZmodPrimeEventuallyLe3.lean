import Proofs.Topology.ZmodFilterDist3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.AuxNs5947

namespace AuxNs6729

section Word
variable [aux_sym_5167.aux_sym_2357.AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_sym_133 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)]
    (h_step_16647 : 36 * c + 183 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧
        (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282,
    ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ)
        (aux_sym_2814 : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, aux_sym_34 (aux_sym_352 B.X B.Y) (aux_sym_2814 p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) (3 * D + s.lam ^ C') ∧
        AuxNs6603 (s.aux_sym_1530 c) fun p =>
      dist (B.g 6 • A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 θ B (aux_sym_2814 p)))) ≤
          3 * dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) + 20 ∧
        aux_sym_2804 (aux_sym_10645 (aux_sym_5078 θ B (aux_sym_2814 p))) ≤ 3 * dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) + 20) := by
  obtain ⟨C₁, h_step_21568, pre⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_2 hA h₀ (c + 3)
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_5753, proj⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) hA h₀ (c + 3)
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    aux_sym_5167.aux_sym_2357.aux_sym_1175 (n := n) hA h₀ (c + 3) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_58 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 18 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 1 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 3 m (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 5 0 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s pre proj aux_sym_1175 aux_sym_650 hl aux_sym_4070 ht hm aux_sym_5952 small
        ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D aux_sym_2814 θ hq hq' aux_sym_6188 hz hR hD fix hθ
  clear h_step_16647 h_step_21568 h_step_5753
  have h1 : 1 ≤ s.lam := by linarith
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_step_31902 : s.aux_sym_1530 (c + 3) ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le (c + 3))
  have h_step_28 : 5 * s.aux_sym_1530 (c + 3) ≤ s.aux_sym_1530 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨aux_sym_9569 (by omega), aux_sym_9569 (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 :=
      hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), aux_sym_9569 (show c + 1 ≤ c + 2 by omega), aux_sym_9569 (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left aux_sym_4070 (show 0 ≤ s.lam by linarith),
          pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.log_eq_lem_13 B hq hq'] at aux_sym_6188
  obtain ⟨v, h_step_40236, -, h_step_28242⟩ := pre (fun i => B.g (aux_sym_1186 i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (aux_sym_9569 (by omega))) hD aux_sym_6188 hθ
  obtain ⟨u, h_step_18533, -, h_step_52320⟩ := proj 𝒮 (aux_sym_9859 B.I) v _ _ (fun p => aux_sym_5944 p.1 (fun i => (aux_sym_1186 i : ℤ))
    (fun i => B.g (aux_sym_1186 i) • aux_sym_2814 p) 6 ⊞₂ θ • finsetDef_215 (𝒮 p).W B.I) (of_finset_lem_335 _).1 h_step_40236 (by linarith)
        (by linarith)
  have h_step_18210 : Loc B.aux_sym_9640 := Loc.aux_decl_574 ⟨_, finset_lem_55 q B.aux_sym_7812⟩ _
  obtain ⟨w, h_step_50519, -, h_step_45367⟩ := proj 𝒮 B.aux_sym_9640 u _ _ (fun p => aux_sym_5078 θ B (aux_sym_2814 p)) h_step_18210 h_step_18533 (by linarith)
      (by linarith)
  have h_step_43108 := aux_sym_1175 𝒮 u _ _ (fun p => aux_sym_5078 θ B (aux_sym_2814 p)) h_step_18533 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (h_step_50519.g hA _).mono (by linarith) (by linarith [step m]),
    (((h_step_28242.aux_decl_400 h_step_52320).aux_decl_400 h_step_45367).aux_decl_400 h_step_43108).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).aux_decl_62 (B.g (aux_sym_1186 i) • aux_sym_2814 p)
  rw [← Lift.of_nnreal_lem_339 B hq hq' (aux_sym_650 p) _ (fix p), AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.eq_of_finset_lem_386,
    AuxNs2966.eq_of_zmod_lem_85 _ (zmod_injective_lem (aux_sym_650 p))] at h₂
  have aux_sym_5829 : ∀ g : auxDef_4947, dist (A.auxDef_6224 p.1 (g • z)) ((𝒮 p).aux_decl_62 (g • aux_sym_2814 p)) =
      dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) :=
    fun g => by rw [aux_eq_lem_8263, AuxNs2966.aux_eq_lem_13208, _root_.dist_smul]
  simp only [aux_sym_5829, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [aux_eq_lem_8263, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem eq_of_zmod_lem_51 {m : ℕ} (h : m ≤ n) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (c : ℤ) :
    aux_sym_27 p m ∘ aux_decl_292 E₁ E₂ c = aux_decl_292 (aux_sym_27 p m ∘ E₁) (aux_sym_27 p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), aux_sym_27 p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x :=
      fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, aux_sym_27]
  funext ω
  simp only [Function.comp, aux_decl_292, hr, map_add, map_mul, map_intCast]

theorem ne_of_zmod_lem_9 {m : ℕ} [NeZero m] {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (hE : Loc E) (hV : Loc V)
    (g : auxDef_4947) :
    aux_sym_297 (fun ω => aux_decl_574 g E ω ≠ aux_sym_4713 m (aux_decl_574 g V) ω) = aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m V ω) :=
  aux_eq_lem_7317 g (AuxNs325.aux_sym_9630 hE hV fun e v => e ≠ (v : ZMod m))

theorem dist_le_of_zmod_lem_12 (h_step_5568 : AuxNs4889) {aux_sym_1473 : zmodPrimeDef_17 p} {lam η : ℝ}
    (S : AuxNs2966 aux_sym_1473 n lam η) {m : ℕ}
    [NeZero m] {X : aux_sym_1797 → ZMod m} (hX : AuxNs2909 X) {i : ℕ} (hi : i ≤ n) {x : aux_sym_6687 S.W i} (hx : Eqv x)
    {E₀ : aux_sym_1797 → ZMod (p ^ n)} (h₀ : aux_sym_7357 s E₀ (aux_sym_1850 X)) (r : aux_sym_1473.M.F) (e : ℝ) : ∃ a : S.W.M.F, aux_sym_34 X a ∧
      ((∀ E, aux_sym_7357 s E (aux_sym_1850 X) → dist r (S.aux_decl_62 (x.up n E)) ≤ e) → dist r (S.aux_decl_62 a) ≤ e) := by
  have ex : Eqv fun F : aux_sym_1797 → ZMod (p ^ n) => x (aux_sym_27 p i ∘ F) := hx.comp (zmod_lem_146 hi)
  refine ⟨aux_decl_921 X (x.up n E₀), aux_lem_12094 _ _, fun H => h_step_5568 S hX.1 h₀.1.1 (ex.aux_sym_35 h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (of_zmod_lem_5 h₀ hX.1 (of_zmod_lem_214 X) hg)

variable {W : zmodPrimeDef_17 p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem of_zmod_lem_74 {j : ℕ} {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E E₂)) (v : Fin 3) :
    aux_sym_34 (aux_sym_352 E E₂) (y (aux_decl_292 E E₂ ((aux_sym_1186 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  aux_sym_459 ((hy.aux_sym_35 (aux_lem_31063 hE _).aux_decl_90).mono fun ω ω' h => by
      simp only [aux_decl_292, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (zmod_lem_146 (Nat.le_succ j))).aux_sym_35 hE.snd).mono (AuxNs1721.aux_sym_2975 _ _))

theorem eq_of_zmod_nnreal_lem_41 (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E E₂)) (g : auxDef_4947) :
    g • zmodNnrealDef_17 θ y y' E E₂ = zmodNnrealDef_17 θ y y' (aux_decl_574 g E) (aux_decl_574 g E₂) := by
  rw [zmodNnrealDef_17, zmodNnrealDef_17, eq_of_nnreal_lem_342 hp hE.1 (of_zmod_lem_74 hy hy' hE) θ g]
  congr 1
  funext v
  rw [aux_sym_5795, hy g _ (aux_lem_31063 hE _).aux_decl_90, (hy'.comp (zmod_lem_146 (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem aux_lem_14106 (h_step_1208 : auxDef_7960) (B : Box q q') (hs : AuxNs6858 s (p ^ n) q q')
    (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j} (hy : Eqv y) (hy' : Eqv y')
    {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, aux_sym_7357 s E (aux_sym_1850 B.X) → dist a (y.up n E) ≤ 2 * e)
    (ha' : ∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (aux_sym_8343 : aux_sym_34 B.X a) (hfa' : aux_sym_34 B.Y a') {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
    (h_step_37732 : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 B.aux_sym_9640) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : auxDef_4947) (E₂ : aux_sym_1797 → ZMod (p ^ n)), aux_decl_574 g B.aux_sym_9640 = B.aux_sym_9640 ∧ AuxNs2909 (aux_sym_352 (aux_decl_574 g E) E₂) ∧
      Indep B.Y (aux_sym_352 (aux_decl_574 g E) B.aux_sym_9640) ∧ Indep E₂ (aux_sym_352 (aux_decl_574 g E) B.aux_sym_9640) ∧
      dist (aux_sym_5078 θ B (a ⊞₂ a')) (zmodNnrealDef_17 θ y y' (aux_sym_27 p (j + 1) ∘ aux_decl_574 g E) (aux_sym_27 p (j + 1) ∘ E₂)) ≤
          12 * e := by
  have h_step_16111 := hs.aux_lem_10075 B 6
  obtain ⟨g, hg, hi₁⟩ := h_step_1208 (T := aux_sym_3073 B 6) (Z := B.Y) (E := E) h_step_16111.aux_lem_150 hE.1
  obtain ⟨H, hH, h_step_6141⟩ := hs.aux_sym_531 B.Y h_step_16111.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := h_step_1208 (T := B.Y) (Z := aux_sym_352 (aux_decl_574 g E) (aux_sym_3073 B 6)) (E := H) hi₁.symm hH.1
  set E₁ := aux_decl_574 g E
  set E₂ := aux_decl_574 g₂ H
  have h_step_27429 : Indep E₂ (aux_sym_352 E₁ (aux_sym_3073 B 6)) := AuxNs1721.aux_lem_28188 hi₂ (AuxNs1721.aux_sym_10186 _ _)
  have h_step_39361 : AuxNs2909 (aux_sym_352 E₁ E₂) :=
    aux_sym_3104.2 ⟨hE.aux_decl_574 g, hH.aux_decl_574 g₂,
        (AuxNs1721.aux_lem_22720 h_step_27429 (AuxNs1721.aux_sym_10186 _ _)).symm⟩
  have aux_sym_5191 := hs.aux_lem_30928 B
  have h_step_18210 : Loc (aux_sym_1850 (aux_sym_3073 B 6)) := h_step_16111.aux_decl_90.1.aux_decl_1006 (of_zmod_lem_214 _)
  have h₁ : aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ (aux_sym_1850 (aux_sym_3073 B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := ne_of_zmod_lem_9 hE.1 h_step_18210 g
    rw [show aux_decl_574 g (aux_sym_1850 (aux_sym_3073 B 6)) = aux_sym_1850 (aux_decl_574 g (aux_sym_3073 B 6)) from rfl, show aux_decl_574 g (aux_sym_3073 B 6) =
        aux_sym_3073 B 6 from hg] at this
    exact this.trans_le h_step_37732
  have h₂ : aux_sym_297 (fun ω => E₂ ω ≠ aux_sym_4713 _ (aux_sym_1850 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := ne_of_zmod_lem_9 hH.1 aux_sym_5191 g₂
    rw [show aux_decl_574 g₂ (aux_sym_1850 B.Y) = aux_sym_1850 (aux_decl_574 g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le h_step_6141
  have share := hs.share
  have aux_sym_3336 : 0 ≤ s.J⁻¹ ^ 5 := hs.aux_le_lem_1687
  have h_step_4948 : aux_sym_7357 s E₂ (aux_sym_1850 B.Y) := ⟨hH.aux_decl_574 g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have aux_sym_5223 : Eqv fun F : aux_sym_1797 → ZMod (p ^ n) => y (aux_sym_27 p (j + 1) ∘ F) := hy.comp (zmod_lem_146 hjn)
  have label : ∀ v : Fin 3, dist (B.g (aux_sym_1186 v) • (a ⊞₂ a'))
      (y (aux_decl_292 (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂) ((aux_sym_1186 v : ℤ) - 6)) ⊞₂ y'.up (j + 1)
          (aux_sym_27 p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := aux_decl_292 E₁ E₂ ((aux_sym_1186 v : ℤ) - 6)
    have hF : aux_sym_7357 s F (aux_sym_1850 (aux_sym_3073 B (aux_sym_1186 v))) := by
      refine ⟨(aux_lem_31063 h_step_39361 _).aux_decl_90, ?_⟩
      refine (AuxNs1721.aux_le_lem_2945 (AuxNs1721.aux_le_lem_3054 (AuxNs1721.aux_le_lem_3054 h₁ h₂)
          (hs.aux_le_lem_4354 B le_rfl))
        (hs.aux_le_lem_4354 B (aux_le_lem_6910 v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, aux_sym_4713] at e₁ e₂ ⊢
      simp only [F, aux_decl_292, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.of_zmod_lem_56 B hF)
    have hu : AuxNs2909 (aux_decl_574 (B.g (aux_sym_1186 v))⁻¹ F) := hF.1.aux_decl_574 _
    rw [← _root_.dist_smul (B.g (aux_sym_1186 v)), aux_sym_5223 _ _ hu, aux_eq_lem_14362] at back
    rw [aux_sym_5795, hfa' _ (B.aux_sym_2423 _), ← eq_of_zmod_lem_51 hjn]
    have up' : y'.up (j + 1) (aux_sym_27 p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [aux_sym_6687.up]
      congr 1
      funext ω
      exact aux_sym_7056 (Nat.le_succ j) hjn _
    rw [up']
    exact (dist_lem_19 _ _ _ _).trans (by linarith [ha' E₂ h_step_4948])
  have h_step_23240 : AuxNs2909 (aux_sym_352 (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂)) :=
      AuxNs4037.aux_lem_10117 hjn hjn h_step_39361
  have aux_sym_5768 : ∀ v : Fin 3, aux_sym_34 (aux_sym_352 B.X B.Y) (B.g (aux_sym_1186 v) • (a ⊞₂ a')) := fun v =>
    aux_lem_5130 B (aux_sym_459 (aux_sym_8343.mono (AuxNs1721.aux_sym_10186 _ _))
        (hfa'.mono (AuxNs1721.aux_sym_2975 _ _))) _
  refine ⟨g, E₂, hg, h_step_39361, hi₁.symm, h_step_27429, ?_⟩
  have aux_sym_10973 := dist_sum_le_of_nnreal_lem_6 hp (B.aux_sym_4795 hs.two hs.aux_sym_4175).1 h_step_23240.1 aux_sym_5768 (of_zmod_lem_74 hy hy' h_step_23240) θ
  simp only [Fin.sum_univ_three] at aux_sym_10973
  exact aux_sym_10973.trans (by linarith [label 0, label 1, label 2])

end Prime
end AuxNs6729
open AuxNs6729

theorem aux_lem_8936 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124)
    (h_step_22599 : auxDef_7960)
    (h_step_13499 : AuxNs4889) : AuxNs6729 := by
  intro K A d C n acc s hn h_step_42554 hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ aux_sym_6589 hv' hR hD he
      heqv h_step_26491
    hX hY
  obtain ⟨C₁, rfl, box⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 (C₀ := 10) hA le_rfl 2
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, rfl, aux_sym_10541⟩ := aux_sym_133 (n := n) (C₀ := 10) hA le_rfl 2
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨box, aux_sym_10541, sizes, aux_sym_650, hl, ht, aux_sym_5952, small, -, -, pos, anti⟩ :=
      aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1
    (box.and <| aux_sym_10541.and <| (aux_sym_5167.aux_sym_2357.eventually_le_lem_18 n le_rfl).and <|
        (aux_sym_5167.aux_sym_2357.eventually_le_lem_58 le_rfl).and <|
      (aux_sym_5167.aux_sym_2357.eventually_le_lem_19 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))).and <|
      (aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))).and <|
      (aux_sym_5167.aux_sym_2357.eventually_le_lem_51 3 8 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))
          (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))).and <|
      (aux_sym_5167.aux_sym_2357.eventually_le_lem_50 2 0 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))).and aux_sym_5167.aux_sym_2357.eventually_lt_lem_7)
          s adm.ok
  obtain ⟨-, -, -, -, -, -, aux_sym_3198, aux_sym_5417⟩ := h_step_31005 adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : aux_sym_4191 10 s.J, AuxNs6858 s (((p.1 : ℕ)) ^ n) (s.aux_decl_53 n 10 k) (s.aux_decl_53 n 10 1) :=
      fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.aux_le_lem_3922 s n 10 k
  have aux_sym_4175 := Sc.aux_le_lem_3922 s n 10 1
  have uXY := B.aux_sym_4795 two aux_sym_4175
  have hat : ∀ p : aux_sym_4191 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).aux_le_lem_1687]
  have mono : Monotone fun i => (s.aux_decl_53 n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := aux_sym_3198 i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.aux_decl_53 n 10 i).cast_nonneg (α := ℝ)]
  have h_step_46413 : 0 ≤ Real.log (size n s 0) :=
      Real.log_nonneg (by exact_mod_cast (Sc.aux_le_lem_3922 s n 10 _).trans' one_le_two)
  have aux_sym_6188 : Real.log (s.aux_decl_53 n 10 k) + Real.log (s.aux_decl_53 n 10 1) ≤ aux_sym_5167.aux_sym_2357.aux_decl_268 s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.aux_decl_53 n 10 k; exact_mod_cast (show 0 < s.aux_decl_53 n 10
                                     k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.aux_decl_53 n 10 1; exact_mod_cast (show 0 < s.aux_decl_53 n 10
                                     1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have aux_sym_5619 : ∀ p : aux_sym_4191 10 s.J, ∃ a : (𝒮 p).W.M.F, aux_sym_34 B.X a ∧ ((∀ E, aux_sym_7357 s E (aux_sym_1850 B.X) →
      dist (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 ((y p).up n E)) ≤ e) → dist (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 a) ≤
          e) := fun p => by
    obtain ⟨E₀, h_step_35869, hpr⟩ := (sz p).aux_sym_1480 B.X uXY.aux_decl_90
    exact dist_le_of_zmod_lem_12 h_step_13499 (𝒮 p) uXY.aux_decl_90 hjn (heqv p).1
        ⟨h_step_35869, hpr.trans (by linarith [(sz p).share, (sz p).aux_le_lem_1687])⟩ _ e
  have aux_sym_5107 : ∀ p : aux_sym_4191 10 s.J, ∃ a : (𝒮 p).W.M.F, aux_sym_34 B.Y a ∧ ((∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) →
      dist (A.auxDef_6224 p.1 v') ((𝒮 p).aux_decl_62 ((y' p).up n E)) ≤ e) → dist (A.auxDef_6224 p.1 v') ((𝒮 p).aux_decl_62 a) ≤
          e) := fun p => by
    obtain ⟨E₀, h_step_35869, hpr⟩ := (sz p).aux_sym_531 B.Y uXY.snd
    exact dist_le_of_zmod_lem_12 h_step_13499 (𝒮 p) uXY.snd hj.le (heqv p).2
        ⟨h_step_35869, hpr.trans (by linarith [(sz p).share, (sz p).aux_le_lem_1687])⟩ _ e
  choose a fa aux_sym_2268 using aux_sym_5619
  choose a' fa' na' using aux_sym_5107
  have aux_sym_403 : ∀ p, aux_sym_34 (aux_sym_352 B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    aux_sym_459 ((fa p).mono (AuxNs1721.aux_sym_10186 _ _)) ((fa' p).mono (AuxNs1721.aux_sym_2975 _ _))
  have aux_sym_1247 : 9 ≤ s.lam ^ 2 := by nlinarith
  have aux_sym_8014 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, h_step_45887, -, h_step_12141⟩ := box v v' R R D D aux_sym_6589 hv' (by linarith) (by linarith) (by linarith)
      (by linarith)
  obtain ⟨w, h_step_50519, h_step_44992⟩ := aux_sym_10541 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two aux_sym_4175 aux_sym_6188 h_step_45887 (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) aux_sym_403 hθ
  have lt := one_le_pow₀ (n := 2) ht
  have aux_sym_5791 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => aux_decl_921 B.aux_sym_9640 (aux_sym_5078 θ B (a p ⊞₂ a' p)),
      (h_step_50519.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith
          [pow_succ s.lam 8,
              mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]),
                  fun p => aux_lem_12094 _ _, (((h_step_12141.aux_decl_400 h_step_44992).aux_decl_400 hX).aux_decl_400 hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have h_step_21510 : s.aux_sym_1530 2 ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le 2)
  have aux_sym_9322 : dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [AuxNs2966.aux_eq_lem_1073]
    linarith [dist_triangle (A.auxDef_6224 p.1 z) (A.auxDef_6224 p.1 v ⊞₂ A.auxDef_6224 p.1 v')
        ((𝒮 p).aux_decl_62 (a p) ⊞₂ (𝒮 p).aux_decl_62 (a' p)),
      dist_lem_19 (A.auxDef_6224 p.1 v) (A.auxDef_6224 p.1 v') ((𝒮 p).aux_decl_62 (a p)) ((𝒮 p).aux_decl_62 (a' p)), aux_sym_2268 p hx,
          na' p hy]
  have h_step_8918 := (h_step_26491 p)
  have aux_sym_10261 : ∀ E, aux_sym_7357 s E (aux_sym_1850 B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← AuxNs2966.dist_eq_lem_118 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).aux_decl_62 (a p)) ((𝒮 p).aux_decl_62 ((y p).up n E)) (A.auxDef_6224 p.1 v),
        hx E hE, aux_sym_2268 p hx,
      dist_comm (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (a p))]
  have aux_sym_1006 : ∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← AuxNs2966.dist_eq_lem_118 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).aux_decl_62 (a' p)) ((𝒮 p).aux_decl_62 ((y' p).up n E)) (A.auxDef_6224 p.1 v'),
        hy E hE, na' p hy,
      dist_comm (A.auxDef_6224 p.1 v') ((𝒮 p).aux_decl_62 (a' p))]
  have aux_sym_3679 := fun E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n) => aux_lem_14106 (E := E) h_step_22599 B (sz p)
      (aux_sym_650 p) hj (θ := θ) (heqv p).1 (heqv p).2 aux_sym_10261 aux_sym_1006 (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' h_step_42058 => ?_, fun E hE hpr => ?_⟩
  · rw [aux_eq_lem_8263]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, h_step_35869, hpr⟩ := (sz p).aux_sym_1480 (aux_sym_3073 B 6) ((sz p).aux_lem_10075 B 6).aux_decl_90
    obtain ⟨g, E₂, -, h_step_23240, -, -, hn⟩ := aux_sym_3679 E₀ h_step_35869 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := AuxNs2909.aux_lem_2523 (AuxNs4037.aux_lem_10117 hjn hjn h_step_23240) h_step_42058
    rw [← eq_of_zmod_nnreal_lem_41 (aux_sym_650 p) θ (heqv p).1 (heqv p).2 (AuxNs4037.aux_lem_10117 hjn hjn h_step_23240),
        (aux_eq_lem_6955 _ _).1]
    linarith [aux_le_lem_2125 (zmodNnrealDef_17 θ (y p) (y' p) (aux_sym_27 (p.1 : ℕ) (j + 1) ∘ aux_decl_574 g E₀)
        (aux_sym_27 (p.1 : ℕ) (j + 1) ∘ E₂))
      (aux_sym_5078 θ B (a p ⊞₂ a' p)), dist_comm (zmodNnrealDef_17 θ (y p) (y' p) (aux_sym_27 (p.1 : ℕ) (j + 1) ∘ aux_decl_574 g E₀)
               (aux_sym_27 (p.1 : ℕ) (j + 1) ∘ E₂))
      (aux_sym_5078 θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, h_step_23240, iY, h_step_27429, hn⟩ := aux_sym_3679 E hE hpr
    have aux_sym_7431 := AuxNs4037.aux_lem_10117 hjn hjn h_step_23240
    have hu : aux_sym_34 (aux_sym_352 B.Y (aux_sym_3073 B 6)) (aux_sym_5078 θ B (a p ⊞₂ a' p)) := by
      have : aux_sym_34 (aux_sym_9859 B.I) (aux_sym_5078 θ B (a p ⊞₂ a' p)) := by
        rw [Lift.of_nnreal_lem_339 B two aux_sym_4175 (aux_sym_650 p) θ (aux_sym_403 p)]
        exact aux_lem_12094 _ _
      exact this.mono (AuxNs1721.aux_lem_5839 (B.aux_lem_31701 two aux_sym_4175).2 (aux_lem_15124 B 6))
    have hc := (of_nnreal_lem_312 (aux_sym_650 p) aux_sym_7431.1 (of_zmod_lem_74 (heqv p).1 (heqv p).2 aux_sym_7431) θ).mono
      (AuxNs1721.aux_lem_27302 (AuxNs1721.aux_sym_2975 _ _) (AuxNs1721.aux_sym_10186 _ _))
    have h_step_22605 := aux_eq_lem_8637 iY (AuxNs1721.aux_sym_2975 _ _) hu
    have h_step_10203 := aux_eq_lem_8637 (E := aux_sym_27 (p.1 : ℕ) (j + 1) ∘ aux_decl_574 g E) (V := aux_sym_27 (p.1 : ℕ) (j + 1) ∘ E₂)
        (AuxNs1721.aux_lem_28188 h_step_27429 fun ω ω' h => congrArg (aux_sym_27 (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (aux_sym_27 (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have aux_sym_755 : Eqv fun F : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n) => y₄ p (aux_sym_27 (p.1 : ℕ) (j + 1) ∘ F) :=
        (h_step_26491 p).1.comp (zmod_lem_146 hjn)
    have key : dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 θ B (a p ⊞₂ a' p))) (y₄ p (aux_sym_27 (p.1 : ℕ) (j + 1) ∘ aux_decl_574 g E)) ≤
        12 * e := by
      rw [(h_step_26491 p).2 _ _ aux_sym_7431, ← h_step_22605, zmodNnrealDef_17, ← h_step_10203]
      exact (dist_le_lem_83 _ _ _).trans hn
    rw [← _root_.dist_smul g, aux_lem_12094 _ _ g hg]
    exact (aux_sym_755 g E hE).symm ▸ key
end aux_sym_5167.E.AuxNs6906
