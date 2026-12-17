module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.Derivation.DerivationMatrixDet35
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.AuxNs105.AuxNs2938
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195 AuxNs1230)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs1001 (matrixDef_69 aux_decl_343 aux_eq_lem_2689 det_eq_of_derivation_lem_5 le_of_derivation_lem_91 aux_eq_lem_12051)

variable {G : ℕ → ℕ}

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨H, hH, ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩, h3⟩

private theorem aux_le_lem_3525 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem aux_sym_7553 {X : AuxStruct121} {g n : ℕ} (hgn : g ≤ n) (hX : X.AuxNs32 g) : X.AuxNs32 n :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans hgn,
    ⟨fun j => aux_sym_10705 hgn (hX.size.1 j), fun l => aux_sym_10705 hgn (hX.size.2.1 l),
      fun i => aux_sym_10705 hgn (hX.size.2.2 i)⟩⟩

private theorem aux_sym_6036 {X : AuxStruct121} {g n r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hgn : g ≤ n)
    (aux_sym_6589 : X.AuxNs670 g v) : X.AuxNs670 n v :=
  ⟨aux_sym_6589.1, aux_sym_6589.2.1, fun a i => aux_sym_10705 hgn (aux_sym_6589.2.2 a i)⟩

private theorem aux_lem_20275 {X : AuxStruct121} {g n e e' : ℕ} {J : ℝ} (hgn : g ≤ n) (he : e' ≤ e)
    (hX : X.AuxNs1374 g e J) : X.AuxNs1374 n e' J := by
  obtain ⟨hS, hT, h_step_16026, h_step_17875⟩ := hX
  have aux_sym_5952 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_step_16026.1
  have h_step_22169 : (g : ℝ) ≤ n := Nat.cast_le.2 hgn
  have aux_sym_7719 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  refine ⟨aux_sym_7553 hgn hS, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_step_22169 aux_sym_5952),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_step_22169 aux_sym_5952)⟩,
    ⟨aux_sym_7719.trans h_step_16026.1, fun k => le_trans (mul_le_mul_of_nonneg_right aux_sym_7719 (aux_le_lem_3525 _)) (h_step_16026.2 k)⟩,
    fun f hf => h_step_17875 f (aux_sym_10705 he hf)⟩

private def auxDef_4941 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) : AuxNs1828 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.indep }

private theorem of_derivation_lem_206 (hS : AuxNs32.AuxNs263 G) (hD : derivationDef_119 G) {X : AuxStruct121} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.AuxNs32 g) (aux_sym_6589 : X.AuxNs670 g v) (hgn : g ≤ n) {h : X.K}
    (hh : aux_sym_9536 n X.y h) (a : Fin r) : aux_sym_9536 (G^[2] n) X.y (v a h / h) := by
  have h_step_49382 := aux_sym_7553 hgn hX
  have h1 : aux_sym_9536 (G n) X.y (v a h) := (hD X n (Fin r) v h_step_49382 (aux_sym_6036 hgn aux_sym_6589)).2.1 a h hh
  have h2 : aux_sym_9536 (G n) X.y h⁻¹ := (hS.1 (auxDef_4941 X h_step_49382) n h h hh hh).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 (auxDef_4941 X h_step_49382) (G n) _ _ h1 h2).2.1

private theorem of_derivation_lem_264 (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hD : derivationDef_119 G) {X : AuxStruct121} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.AuxNs32 g) (aux_sym_6589 : X.AuxNs670 g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, aux_sym_9536 n X.y (f k)) : aux_sym_9536 (G^[3] n) X.y (aux_sym_7846 v f) := by
  have h_step_49382 := aux_sym_7553 hgn hX
  have hr : r ≤ X.s := by simpa using (hD X g (Fin r) v hX aux_sym_6589).1
  have hs : X.s ≤ g := by have := hX.card_le; omega
  have aux_sym_4352 : Fintype.card (Fin r) ≤ G^[2] n := by
    rw [Fintype.card_fin]; exact (hr.trans hs).trans (hgn.trans (hG.aux_sym_582 2 n))
  exact (hS.2.1 (auxDef_4941 X h_step_49382) (G^[2] n) (Fin r)).2 _ aux_sym_4352 fun a k => of_derivation_lem_206 hS hD hX aux_sym_6589 hgn (hf k) a

private theorem eq_zero_of_derivation_lem_3 {X : AuxStruct121} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (aux_sym_6589 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (f : Fin r → X.K) (b : Fin r) : ∀ x ∈ X.κ, aux_decl_343 v f b x = 0 := by
  intro x hx
  rw [aux_eq_lem_2689]
  simp [aux_sym_6589 _ x hx]

private theorem of_derivation_lem_46 (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hD : derivationDef_119 G) {X : AuxStruct121} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.AuxNs32 g) (aux_sym_6589 : X.AuxNs670 g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, aux_sym_9536 n X.y (f k)) (aux_sym_706 : aux_sym_7846 v f ≠ 0) (b : Fin r) {h : X.K} (aux_sym_8602 : h ≠ 0)
    (hh : aux_sym_9536 n X.y h) : aux_sym_9536 (G^[5] n) X.y (aux_decl_343 v f b h) := by
  have h_step_49382 := aux_sym_7553 hgn hX
  have aux_sym_8526 : aux_decl_343 v f b h * aux_sym_7846 v f = h * aux_sym_7846 v (Function.update f b h) := det_eq_of_derivation_lem_5 v f aux_sym_706 b aux_sym_8602
  have heq : aux_decl_343 v f b h = h * aux_sym_7846 v (Function.update f b h) * (aux_sym_7846 v f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ aux_sym_706]; exact aux_sym_8526
  have h1 := of_derivation_lem_264 hG hS hD hX aux_sym_6589 hgn (f := Function.update f b h) (fun k => by
    by_cases hk : k = b
    · subst hk; simpa using hh
    · simpa [Function.update_apply, hk] using hf k)
  have h2 := of_derivation_lem_264 hG hS hD hX aux_sym_6589 hgn hf
  have h3 : aux_sym_9536 (G^[3] n) X.y h := aux_sym_10705 (hG.aux_sym_582 3 n) hh
  have h4 : aux_sym_9536 (G^[4] n) X.y (h * aux_sym_7846 v (Function.update f b h)) :=
    (hS.1 (auxDef_4941 X h_step_49382) _ _ _ h3 h1).2.1
  have h5 : aux_sym_9536 (G^[4] n) X.y (aux_sym_7846 v f)⁻¹ := (hS.1 (auxDef_4941 X h_step_49382) _ _ _ h2 h2).2.2.2.1
  rw [heq]
  exact (hS.1 (auxDef_4941 X h_step_49382) _ _ _ h4 h5).2.1

private theorem aux_lem_13701 (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hD : derivationDef_119 G) (hW : derivationDef_59 G)
    {X : AuxStruct121} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.AuxNs32 g) (aux_sym_6589 : X.AuxNs670 g v)
    (hT : ∀ i, X.T i ≠ 0) {f : Fin r → X.K} (hf : ∀ k, aux_sym_9536 g X.y (f k)) (aux_sym_706 : aux_sym_7846 v f ≠ 0) {j : ℕ}
    (hj : j ≤ g) (a : Fin j → Fin r) {x : X.K} (hx : aux_sym_9536 g X.y x) :
    aux_sym_9536 (G^[6] g) X.y (aux_sym_133 (aux_decl_343 v f ∘ a) x) := by
  have h5 : g ≤ G^[5] g := hG.aux_sym_582 5 g
  exact hW X (G^[5] g) j (aux_decl_343 v f ∘ a) x (aux_sym_7553 h5 hX) (hj.trans h5)
    (fun l => ⟨eq_zero_of_derivation_lem_3 aux_sym_6589.1 f (a l),
      fun i => of_derivation_lem_46 hG hS hD hX aux_sym_6589 le_rfl hf aux_sym_706 (a l) (hT i) (hX.size.2.2 i)⟩)
    (aux_sym_10705 h5 hx)

private theorem eq_of_option_lem_23 (aux_sym_7738 : AuxNs1230) (w : Option Nat.Primes) (x y : ℚ) :
    aux_sym_5179 w (x * y) = aux_sym_5179 w x * aux_sym_5179 w y := by
  rw [← aux_sym_7738.1, map_mul, aux_sym_7738.1, aux_sym_7738.1]

private theorem aux_sym_4397 (aux_sym_7738 : AuxNs1230) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ aux_sym_5179 w x := by
  rw [← aux_sym_7738.1]; exact (aux_sym_195 w).nonneg x

private theorem le_of_derivation_finset_lem_2 (X : AuxStruct121) (aux_sym_7738 : AuxNs1230) (E : Finset Nat.Primes) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (h_step_2030 : ∀ h ∈ Φ', X.aux_sym_9047 E w h → aux_sym_5179 w (X.z.val (D h)) * V ≤ aux_sym_5179 w (X.z.val h) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (hyA : y ∈ X.z.A) (hDA : y ≠ 0 → D (1 + y⁻¹) ∈ X.z.A) :
    aux_sym_5179 w (X.z.val (D y)) * V ≤ max 1 (aux_sym_5179 w (X.z.val y)) ^ 2 * V' := by
  have hab : ∀ x, aux_sym_5179 w x = aux_sym_195 w x := fun x => (aux_sym_7738.1 w x).symm
  simp only [hab] at h_step_2030 ⊢
  obtain ⟨t, htv⟩ : ∃ t, X.z.val y = t := ⟨_, rfl⟩
  rw [htv]
  have hM : 1 ≤ max 1 (aux_sym_195 w t) := le_max_left _ _
  have h_step_13727 : aux_sym_195 w t ≤ max 1 (aux_sym_195 w t) := le_max_right _ _
  have hM2 : max 1 (aux_sym_195 w t) ≤ max 1 (aux_sym_195 w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, map_zero, AuxNs2937.aux_sym_290, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_step_31445, h2Φ⟩ := hmem hy
  have h_step_32359 : X.z.val (1 + y) = 1 + t := by
    rw [AuxNs2937.aux_lem_530 X.z X.z.A.one_mem hyA, AuxNs2937.aux_lem_319, htv]
  have h_step_20201 : y = -1 → t = -1 := fun h => by
    rw [← htv, h, AuxNs2937.aux_eq_lem_77 X.z X.z.A.one_mem, AuxNs2937.aux_lem_319]
  by_cases hw : ∃ q, w = some q ∧ q ∉ E
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := aux_sym_7738.2.1 q
    have h_step_51242 : ∀ h, aux_sym_195 (some q) (X.z.val h) = 1 → X.aux_sym_9047 E (some q) h := by
      intro h h1 q' hq' _
      cases hq'
      rw [← aux_sym_7738.1]; exact h1
    rcases lt_trichotomy (aux_sym_195 (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_step_20201 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : aux_sym_195 (some q) (X.z.val (1 + y)) = 1 := by
        rw [h_step_32359]; exact aux_eq_lem_12051 hna hlt
      have hk := h_step_2030 (1 + y) (h_step_31445 hne1) (h_step_51242 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := h_step_2030 y hyΦ (h_step_51242 _ (by rw [htv]; exact heq))
      rw [htv, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have aux_sym_9449 : X.z.val y ≠ 0 := by
        intro h; rw [htv] at h; rw [h, map_zero] at hgt; linarith
      obtain ⟨h_step_2835, hiv⟩ := AuxNs2937.aux_sym_63 X.z X.isLocal hyA aux_sym_9449
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_step_20201 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : aux_sym_195 (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have h_step_20081 : X.z.val (1 + y⁻¹) = 1 + t⁻¹ := by
        rw [AuxNs2937.aux_lem_530 X.z X.z.A.one_mem h_step_2835, AuxNs2937.aux_lem_319, hiv, htv]
      have hg : aux_sym_195 (some q) (X.z.val (1 + y⁻¹)) = 1 := by
        rw [h_step_20081]; exact aux_eq_lem_12051 hna hinv
      have hk := h_step_2030 (1 + y⁻¹) (h2Φ hne1) (h_step_51242 _ hg)
      rw [hg, one_mul] at hk
      have hK : D y = -y ^ 2 * D (1 + y⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      have hy2 : y ^ 2 ∈ X.z.A := X.z.A.pow_mem hyA 2
      have h_step_6579 : X.z.val (D y) = -t ^ 2 * X.z.val (D (1 + y⁻¹)) := by
        rw [hK, AuxNs2937.aux_lem_585 X.z (X.z.A.neg_mem hy2) (hDA hy), AuxNs2937.aux_eq_lem_77 X.z hy2,
          AuxNs2937.aux_lem_531 X.z hyA, htv]
      rw [h_step_6579, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := h_step_2030 y hyΦ (fun q hq h_step_49614 => absurd ⟨q, hq, h_step_49614⟩ hw)
    rw [htv] at hk
    calc _ ≤ aux_sym_195 w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (h_step_13727.trans hM2) hV'

theorem aux_lem_33414 : auxDef_12645 := by
  intro aux_sym_7738 _ G G' hL hS _ hD h_step_48409 hW X E Φ S r m g v J hR hΦ aux_sym_6589 h_step_24276 hm
  classical
  have hG := hL.1
  have hX := hR.1
  have aux_sym_4786 : ∀ i, X.T i ≠ 0 := fun i => hΦ.2.1 _ (hΦ.2.2 i).1
  have hΦs : ∀ h ∈ Φ, aux_sym_9536 g X.y h := hΦ.1.2
  have aux_sym_6565 : ∀ i j, G^[i] (G^[j] g) = G^[i + j] g := fun i j => (Function.iterate_add_apply G i j g).symm
  have hAn : ∀ (k : ℕ) (x : X.K), aux_sym_9536 (G^[k] g) X.y x → k ≤ 99 → x ∈ X.z.A :=
    fun k x hx hk => hR.2.2.2 x (aux_sym_10705 (hL.le le_rfl hk) hx)
  have hr : r ≤ g := by
    have h1 : r ≤ X.s := by simpa using (hD X g (Fin r) v hX aux_sym_6589).1
    have := hX.card_le; omega
  let P : Finset (Fin r → X.K) := (Fintype.piFinset fun _ => Φ).filter fun f => aux_sym_7846 v f ≠ 0
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => aux_sym_133 (aux_decl_343 v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hP : ∀ f ∈ P, (∀ k, f k ∈ Φ) ∧ aux_sym_7846 v f ≠ 0 := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf; exact hf
  have h_step_14697 : ∀ h ∈ Φ', h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact hΦ.2.1 h h1
    · exact (Finset.mem_filter.1 h1).2
  have h_step_13063 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_step_14636 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, aux_sym_133 (aux_decl_343 v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  have h_step_47499 : ∀ y ∈ Y, aux_sym_9536 (G^[6] g) X.y y := by
    intro y hy
    simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hy
    obtain ⟨f, hf, j, hj, a, x, hx, rfl⟩ := hy
    exact aux_lem_13701 hG hS hD hW hX aux_sym_6589 aux_sym_4786 (fun k => hΦs _ ((hP f hf).1 k)) (hP f hf).2 (by omega) a
      (h_step_24276.2 x hx)
  have h_step_51501 : ∀ h ∈ Φ', aux_sym_9536 (G^[8] g) X.y h := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact aux_sym_10705 (hG.aux_sym_582 8 g) (hΦs h h1)
    · obtain ⟨h2, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      have aux_sym_2697 := h_step_47499 y hy
      have aux_sym_10416 := hS.1 (auxDef_4941 X hX) (G^[6] g) y y aux_sym_2697 aux_sym_2697
      have s1 : aux_sym_9536 (G^[7] g) X.y 1 := by
        have h1 : ((1 : ℤ) : X.K) = 1 := Int.cast_one
        rw [← h1]
        exact aux_sym_10416.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
      have h_step_50176 : aux_sym_9536 (G^[7] g) X.y y⁻¹ := aux_sym_10416.2.2.2.1
      have aux_sym_6329 : aux_sym_9536 (G^[7] g) X.y y := aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) aux_sym_2697
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · exact aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) aux_sym_2697
      · exact (hS.1 (auxDef_4941 X hX) _ _ _ s1 aux_sym_6329).1
      · exact aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) h_step_50176
      · exact (hS.1 (auxDef_4941 X hX) _ _ _ s1 h_step_50176).1
  have hinner : ∀ f : Fin r → X.K, ((Finset.range m).biUnion fun j =>
      (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => aux_sym_133 (aux_decl_343 v f ∘ a) x).card ≤
      m * ((r + 1) ^ m * S.card) := by
    intro f
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range m, (r + 1) ^ m * S.card := Finset.sum_le_sum fun j hj => by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ a : Fin j → Fin r, S.card := Finset.sum_le_sum fun a _ => Finset.card_image_le
            _ = r ^ j * S.card := by simp
            _ ≤ (r + 1) ^ m * S.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans
                (Nat.pow_le_pow_right (Nat.succ_pos r) (Finset.mem_range.1 hj).le))
      _ = m * ((r + 1) ^ m * S.card) := by simp
  have h_step_28116 : P.card ≤ Φ.card ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  have h_step_27310 : Y.card ≤ Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun f _ => hinner f).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h_step_28116
  have hcard : Φ'.card ≤ G^[8] g := by
    have h1 : Φ'.card ≤ Φ.card + 4 * Y.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      calc _ ≤ ∑ y ∈ Y, 4 := Finset.sum_le_sum fun y _ => Finset.card_le_four
        _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hN : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    have h_step_7858 : Φ.card ≤ g := hΦ.1.1
    have hSc : S.card ≤ g := h_step_24276.1
    have a1 : Φ.card ^ r ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a2 : (r + 1) ^ m ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) m)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a3 : S.card ≤ G^[1] g := hSc.trans (hG.aux_sym_582 1 g)
    have aux_sym_6438 : (r + 1) ^ m * S.card ≤ G^[2] g := hG.aux_sym_351 a2 a3
    have aux_sym_6135 : m * ((r + 1) ^ m * S.card) ≤ G^[3] g := hG.aux_sym_351 (hm.trans (hG.aux_sym_582 2 g)) aux_sym_6438
    have aux_sym_1912 : Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) ≤ G^[4] g := hG.aux_sym_351 (hG.up a1 (by norm_num)) aux_sym_6135
    have a7 : 4 * Y.card ≤ G^[5] g :=
      hG.aux_sym_351 ((Nat.le_add_left 4 g).trans (hG.aux_le_lem_9459 4 g)) (h_step_27310.trans aux_sym_1912)
    have aux_sym_10581 : Φ.card + 4 * Y.card ≤ G^[6] g := hG.aux_sym_266 (h_step_7858.trans (hG.aux_sym_582 5 g)) a7
    exact h1.trans (hG.up aux_sym_10581 (by norm_num))
  have h_step_21305 : ∀ n, G^[8] g ≤ n → X.AuxNs2493 n Φ' := fun n hn =>
    ⟨⟨hcard.trans hn, fun h hh => aux_sym_10705 hn (h_step_51501 h hh)⟩, h_step_14697,
      fun i => ⟨hsub (hΦ.2.2 i).1, hsub (hΦ.2.2 i).2.1, hsub (hΦ.2.2 i).2.2⟩⟩
  have h_step_4125 : X.AuxNs1374 g (G g) J := aux_lem_20275 le_rfl (hL.le (i := 1) le_rfl (by norm_num)) hR
  have h_step_56185 : X.AuxNs1374 (G^[8] g) (G (G^[8] g)) J := by
    refine aux_lem_20275 (hG.aux_sym_582 8 g) ?_ hR
    have : G (G^[8] g) = G^[9] g := by rw [← Function.iterate_succ_apply' G 8 g]
    rw [this]; exact hL.le le_rfl (by norm_num)
  have aux_sym_1416 := (h_step_48409 X E Φ g (Fin r) v J h_step_4125 hΦ aux_sym_6589).1
  have h_step_18891 := (h_step_48409 X E Φ' (G^[8] g) (Fin r) v J h_step_56185 (h_step_21305 _ le_rfl) (aux_sym_6036 (hG.aux_sym_582 8 g) aux_sym_6589)).1
  refine ⟨Φ', h_step_21305 _ (hL.le le_rfl (by norm_num)), hsub, ?_⟩
  intro w
  obtain ⟨h_step_37292, ⟨aux_sym_1305, aux_sym_706, h_step_5008, hV0⟩, -⟩ := aux_sym_1416 w
  obtain ⟨-, -, hle'⟩ := h_step_18891 w
  have h_step_45239 : aux_sym_1305 ∈ P := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (aux_sym_706 k).1, h_step_5008⟩
  have h_step_14149 : ∀ k, aux_sym_9536 (G^[8] g) X.y (aux_sym_1305 k) :=
    fun k => aux_sym_10705 (hG.aux_sym_582 8 g) (hΦs _ (aux_sym_706 k).1)
  have h_step_32960 : (matrixDef_69 v aux_sym_1305).det ≠ 0 := h_step_5008
  refine ⟨aux_sym_1305, (matrixDef_69 v aux_sym_1305)⁻¹, aux_sym_706, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_step_32960), ?_⟩
  intro x hx hx1 a
  change aux_sym_5179 w (X.z.val (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x)) * X.finsetOptionDef_6 E Φ v w ^ 2 ^ m ≤
    X.finsetOptionDef_6 E Φ' v w ^ 2 ^ m
  obtain ⟨V, h_step_9243⟩ : ∃ V, X.finsetOptionDef_6 E Φ v w = V := ⟨_, rfl⟩
  obtain ⟨V', h_step_15937⟩ : ∃ V', X.finsetOptionDef_6 E Φ' v w = V' := ⟨_, rfl⟩
  rw [h_step_9243] at h_step_37292 hV0
  rw [h_step_9243, h_step_15937]
  simp only [h_step_15937] at hle'
  have h_step_29830 : V ≤ V' := by
    rw [hV0]; exact hle' aux_sym_1305 fun k => ⟨hsub (aux_sym_706 k).1, (aux_sym_706 k).2⟩
  have h_step_54662 : ∀ b, ∀ h ∈ Φ', aux_decl_343 v aux_sym_1305 b h ∈ X.z.A := by
    intro b h hh
    have hs := of_derivation_lem_46 hG hS hD hX aux_sym_6589 (hG.aux_sym_582 8 g) h_step_14149 h_step_5008 b (h_step_14697 h hh) (h_step_51501 h hh)
    rw [aux_sym_6565] at hs
    exact hAn (5 + 8) _ hs (by norm_num)
  have h_step_2030 : ∀ b : Fin r, ∀ h ∈ Φ', X.aux_sym_9047 E w h →
      aux_sym_5179 w (X.z.val (aux_decl_343 v aux_sym_1305 b h)) * V ≤ aux_sym_5179 w (X.z.val h) * V' := by
    intro b h hh h_step_46259
    have aux_sym_8602 := h_step_14697 h hh
    have h_step_28212 : ∀ k, aux_sym_9536 (G^[8] g) X.y (Function.update aux_sym_1305 b h k) := fun k => by
      by_cases hk : k = b
      · subst hk; simpa using h_step_51501 h hh
      · simpa [Function.update_apply, hk] using h_step_14149 k
    have aux_sym_1112 : aux_sym_7846 v aux_sym_1305 ∈ X.z.A :=
      hAn 3 _ (of_derivation_lem_264 hG hS hD hX aux_sym_6589 le_rfl fun k => hΦs _ (aux_sym_706 k).1) (by norm_num)
    have aux_sym_9946 : h ∈ X.z.A := hAn 8 _ (h_step_51501 h hh) (by norm_num)
    have aux_sym_3185 : aux_sym_7846 v (Function.update aux_sym_1305 b h) ∈ X.z.A := by
      have hs := of_derivation_lem_264 hG hS hD hX aux_sym_6589 (hG.aux_sym_582 8 g) h_step_28212
      rw [aux_sym_6565] at hs
      exact hAn (3 + 8) _ hs (by norm_num)
    have aux_sym_8526 : aux_decl_343 v aux_sym_1305 b h * aux_sym_7846 v aux_sym_1305 = h * aux_sym_7846 v (Function.update aux_sym_1305 b h) :=
      det_eq_of_derivation_lem_5 v aux_sym_1305 h_step_5008 b aux_sym_8602
    have hv' := congrArg (fun z => aux_sym_5179 w (X.z.val z)) aux_sym_8526
    simp only [AuxNs2937.aux_lem_585 X.z (h_step_54662 b h hh) aux_sym_1112, AuxNs2937.aux_lem_585 X.z aux_sym_9946 aux_sym_3185, eq_of_option_lem_23 aux_sym_7738] at hv'
    have aux_sym_10764 : aux_sym_5179 w (X.z.val (aux_sym_7846 v (Function.update aux_sym_1305 b h))) ≤ V' := by
      refine hle' _ fun k => ?_
      by_cases hk : k = b
      · subst hk; simpa using ⟨hh, h_step_46259⟩
      · simpa [Function.update_apply, hk] using (⟨hsub (aux_sym_706 k).1, (aux_sym_706 k).2⟩ : aux_sym_1305 k ∈ Φ' ∧ X.aux_sym_9047 E w (aux_sym_1305 k))
    rw [hV0, hv']
    exact mul_le_mul_of_nonneg_left aux_sym_10764 (aux_sym_4397 aux_sym_7738 _ _)
  have aux_sym_5024 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      aux_sym_5179 w (X.z.val (aux_decl_343 v aux_sym_1305 b (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x))) ≤
        V' / V * max 1 (aux_sym_5179 w (X.z.val (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x))) ^ 2 := by
    intro j hj a b
    have h_step_17675 := h_step_14636 aux_sym_1305 h_step_45239 j hj a x hx
    have hyA : aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x ∈ X.z.A := hAn 6 _ (h_step_47499 _ h_step_17675) (by norm_num)
    have hDA : aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x ≠ 0 → aux_decl_343 v aux_sym_1305 b (1 + (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x)⁻¹) ∈ X.z.A := by
      intro hy0
      by_cases h1 : 1 + (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x)⁻¹ = 0
      · rw [h1, map_zero]; exact X.z.A.zero_mem
      · exact h_step_54662 b _ ((h_step_13063 _ h_step_17675 hy0).2.2 h1)
    have h := le_of_derivation_finset_lem_2 X aux_sym_7738 E w Φ' (aux_decl_343 v aux_sym_1305 b) V V' (h_step_37292.le.trans h_step_29830) (h_step_2030 b) _ (h_step_13063 _ h_step_17675) hyA hDA
    rw [div_mul_eq_mul_div, le_div_iff₀ h_step_37292]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ h_step_37292, one_mul]; exact h_step_29830
  have hch := le_of_derivation_lem_91 (aux_decl_343 v aux_sym_1305) (fun z => aux_sym_5179 w (X.z.val z)) (fun z => aux_sym_4397 aux_sym_7738 _ _) he
    hx1 aux_sym_5024 m le_rfl a
  have h_step_37854 := aux_sym_4397 aux_sym_7738 w (X.z.val (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x))
  have h1 : aux_sym_5179 w (X.z.val (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x)) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right h_step_37854 he) hch
  calc aux_sym_5179 w (X.z.val (aux_sym_133 (aux_decl_343 v aux_sym_1305 ∘ a) x)) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (pow_pos h_step_37292 _).le
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (pow_pos h_step_37292 _).ne']

end aux_sym_5167.V.AuxNs1934.AuxNs5464
