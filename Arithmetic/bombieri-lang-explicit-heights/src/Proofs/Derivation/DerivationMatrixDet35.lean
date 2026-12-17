module
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs1001
open Module aux_sym_4157 Filter Matrix aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.aux_sym_6479.aux_sym_66

section Algebra
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def matrixDef_69 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

def aux_decl_343 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) : Derivation ℚ K K :=
  ∑ b, (matrixDef_69 v f)⁻¹ a b • v b

theorem eq_of_derivation_lem_551 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    matrixDef_69 v (Function.update f a g) = (matrixDef_69 v f).updateCol a fun b => v b g / g := by
  ext b k
  by_cases h : k = a
  · subst h; simp [matrixDef_69, Matrix.updateCol_apply]
  · simp [matrixDef_69, Matrix.updateCol_apply, Function.update_apply, h]

theorem aux_eq_lem_2689 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    aux_decl_343 v f a g = ∑ b, (matrixDef_69 v f)⁻¹ a b * v b g := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K))
    (fun b => (matrixDef_69 v f)⁻¹ a b • v b) Finset.univ) g
  simpa [aux_decl_343, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem det_eq_of_derivation_lem_5 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (hf : (matrixDef_69 v f).det ≠ 0) (a : Fin r)
    {g : K} (hg : g ≠ 0) :
    aux_decl_343 v f a g * (matrixDef_69 v f).det = g * (matrixDef_69 v (Function.update f a g)).det := by
  have hc : ((matrixDef_69 v f)⁻¹ *ᵥ fun b => v b g / g) a =
      ((matrixDef_69 v f).det)⁻¹ * (matrixDef_69 v (Function.update f a g)).det := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, eq_of_derivation_lem_551]
    simp [Matrix.cramer_apply, Ring.inverse_eq_inv']
  have hs : ∑ b, (matrixDef_69 v f)⁻¹ a b * v b g = g * ((matrixDef_69 v f)⁻¹ *ᵥ fun b => v b g / g) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [aux_eq_lem_2689, hs, hc]
  field_simp


theorem eq_of_derivation_lem_135 (D : Fin r → Derivation ℚ K K) {m : ℕ} (a : Fin (m + 1) → Fin r) (y : K) :
    aux_sym_133 (D ∘ a) y = D (a 0) (aux_sym_133 (D ∘ Fin.tail a) y) := by
  simp [aux_sym_133, List.ofFn_succ, Function.comp_def, Fin.tail]

theorem eq_of_derivation_lem_111 (D : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : aux_sym_133 (D ∘ a) y = y := by
  simp [aux_sym_133]

theorem le_of_derivation_lem_91 (D : Fin r → Derivation ℚ K K) (φ : K → ℝ) (hφ : ∀ z, 0 ≤ φ z) {e : ℝ} (he : 1 ≤ e)
    {x : K} (hx : φ x ≤ 1) {m : ℕ}
    (aux_sym_5024 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      φ (D b (aux_sym_133 (D ∘ a) x)) ≤ e * max 1 (φ (aux_sym_133 (D ∘ a) x)) ^ 2) :
    ∀ j ≤ m, ∀ a : Fin j → Fin r, φ (aux_sym_133 (D ∘ a) x) * e ≤ e ^ 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [eq_of_derivation_lem_111, pow_zero, pow_one]
    exact mul_le_of_le_one_left (by linarith) hx
  | succ j ih =>
    intro hj a
    rw [eq_of_derivation_lem_135]
    have h1 := aux_sym_5024 j (by omega) (Fin.tail a) (a 0)
    have h2 := ih (by omega) (Fin.tail a)
    have ht := hφ (aux_sym_133 (D ∘ Fin.tail a) x)
    have h3 : e * max 1 (φ (aux_sym_133 (D ∘ Fin.tail a) x)) ≤ e ^ 2 ^ j := by
      rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
      exact max_le (le_self_pow₀ he (by positivity)) (by linarith [mul_comm (φ (aux_sym_133 (D ∘ Fin.tail a) x)) e])
    calc φ (D (a 0) (aux_sym_133 (D ∘ Fin.tail a) x)) * e
        ≤ e * max 1 (φ (aux_sym_133 (D ∘ Fin.tail a) x)) ^ 2 * e := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (e * max 1 (φ (aux_sym_133 (D ∘ Fin.tail a) x))) ^ 2 := by ring
      _ ≤ (e ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)) h3 2
      _ = e ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]

end Algebra

theorem aux_eq_lem_12051 {q : Nat.Primes} (hna : IsNonarchimedean (aux_sym_195 (some q))) {s : ℚ}
    (hs : aux_sym_195 (some q) s < 1) : aux_sym_195 (some q) (1 + s) = 1 := by
  have h := IsNonarchimedean.add_eq_max_of_ne (f := aux_sym_195 (some q)) (hna := hna)
    (f_neg := fun z => AbsoluteValue.map_neg _ z) (a := 1) (b := s) (by rw [map_one]; exact hs.ne')
  rw [h, map_one]
  exact max_eq_left hs.le

theorem le_of_derivation_finset_lem_2 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) (aux_sym_7738 : AuxNs1230) (i : ℕ) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (h_step_2030 : ∀ g ∈ Φ', X.aux_sym_9047 i w g →
      aux_sym_195 w (𝒮.𝔸.val i (X.ι (D g))) * V ≤ aux_sym_195 w (𝒮.𝔸.val i (X.ι g)) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (h0 : 𝒮.𝔸.val i 0 = 0) (hm1 : 𝒮.𝔸.val i (-1) = -1)
    (hy1 : 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y))
    (hy2 : 𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹)
    (h_step_40754 : y ≠ 0 → 𝒮.𝔸.val i (X.ι (D y)) = -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (D (1 + y⁻¹)))) :
    aux_sym_195 w (𝒮.𝔸.val i (X.ι (D y))) * V ≤ max 1 (aux_sym_195 w (𝒮.𝔸.val i (X.ι y))) ^ 2 * V' := by
  obtain ⟨t, ht⟩ : ∃ t, 𝒮.𝔸.val i (X.ι y) = t := ⟨_, rfl⟩
  rw [ht] at hy1 hy2 h_step_40754 ⊢
  have hM : 1 ≤ max 1 (aux_sym_195 w t) := le_max_left _ _
  have h_step_13727 : aux_sym_195 w t ≤ max 1 (aux_sym_195 w t) := le_max_right _ _
  have hM2 : max 1 (aux_sym_195 w t) ≤ max 1 (aux_sym_195 w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · have hD : D y = 0 := by rw [hy, map_zero]
    rw [hD, map_zero, h0, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_step_31445, h2Φ⟩ := hmem hy
  have h_step_20201 : y = -1 → t = -1 := fun h => by rw [← ht, h, map_neg, map_one, hm1]
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := aux_sym_7738.2.1 q
    have h_step_51242 : ∀ g, aux_sym_195 (some q) (𝒮.𝔸.val i (X.ι g)) = 1 → X.aux_sym_9047 i (some q) g := by
      intro g h q' hq' _
      cases hq'
      rw [← aux_sym_7738.1]
      exact h
    rcases lt_trichotomy (aux_sym_195 (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_step_20201 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : aux_sym_195 (some q) (𝒮.𝔸.val i (X.ι (1 + y))) = 1 := by
        rw [hy1]; exact aux_eq_lem_12051 hna hlt
      have hk := h_step_2030 (1 + y) (h_step_31445 hne1) (h_step_51242 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := h_step_2030 y hyΦ (h_step_51242 _ (by rw [ht]; exact heq))
      rw [ht, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have aux_sym_9449 : t ≠ 0 := by
        intro h; rw [h, map_zero] at hgt; linarith
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_step_20201 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : aux_sym_195 (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hg : aux_sym_195 (some q) (𝒮.𝔸.val i (X.ι (1 + y⁻¹))) = 1 := by
        rw [hy2]; exact aux_eq_lem_12051 hna hinv
      have hk := h_step_2030 (1 + y⁻¹) (h2Φ hne1) (h_step_51242 _ hg)
      rw [hg, one_mul] at hk
      rw [h_step_40754 hy, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := h_step_2030 y hyΦ (fun q hq h_step_49614 => absurd ⟨q, hq, h_step_49614⟩ hw)
    rw [ht] at hk
    calc _ ≤ aux_sym_195 w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (h_step_13727.trans hM2) hV'


theorem _root_.aux_sym_5167.V.aux_sym_6479.AuxNs5464.aux_lem_30027 : auxDef_12645 := by
  intro values aux_sym_7738 aux_sym_4871 𝒮 X Φ S r m v hΦ aux_sym_6589
  classical
  obtain ⟨hq, hneg, hinv, -, -, -, -, aux_sym_6395⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => aux_sym_133 (aux_decl_343 v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  let P' : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ'
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have h_step_14697 : ∀ g ∈ Φ', g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hΦ.1 g h
    · exact (Finset.mem_filter.1 h).2
  have h_step_13063 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_step_14636 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, aux_sym_133 (aux_decl_343 v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  refine ⟨Φ', fun f => (matrixDef_69 v f)⁻¹,
    ⟨h_step_14697, fun k => ⟨hsub (hΦ.2 k).1, hsub (hΦ.2 k).2.1, hsub (hΦ.2 k).2.2⟩⟩, hsub, ?_⟩
  have hvol := (aux_sym_4871 𝒮 X Φ (Fin r) v r v hΦ aux_sym_6589 aux_sym_6589 rfl).1
  have e0 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i h
    simpa using h
  have h_step_26474 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (-1) = -1 := by
    filter_upwards [hq (-1)] with i h
    simpa using h
  have h_step_31148 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P', 𝒮.𝔸.val i (X.ι (matrixDef_69 v f).det) =
      ((Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i)).det := by
    rw [Filter.eventually_all_finset]
    intro f _
    have hι : X.ι (matrixDef_69 v f).det = (Matrix.of fun b a => X.ι (v a (f b) / f b)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
    rw [hι]
    exact aux_sym_6395 (Fin r) _
  have h_step_45213 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ g ∈ Φ',
      𝒮.𝔸.val i (X.ι (aux_decl_343 v f a g) * X.ι (matrixDef_69 v f).det) =
        𝒮.𝔸.val i (X.ι (aux_decl_343 v f a g)) * 𝒮.𝔸.val i (X.ι (matrixDef_69 v f).det) ∧
      𝒮.𝔸.val i (X.ι g * X.ι (matrixDef_69 v (Function.update f a g)).det) =
        𝒮.𝔸.val i (X.ι g) * 𝒮.𝔸.val i (X.ι (matrixDef_69 v (Function.update f a g)).det) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro g _
    exact (𝒮.𝔸.val_mul _ _).and (𝒮.𝔸.val_mul _ _)
  have aux_sym_5223 : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y) ∧
      𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_add 1 (X.ι y), 𝒮.𝔸.val_add 1 (X.ι y)⁻¹, hinv (X.ι y), 𝒮.𝔸.val_one]
      with i h1 h2 h3 h4
    simp only [map_add, map_one, map_inv₀]
    exact ⟨by rw [h1, h4], by rw [h2, h3, h4]⟩
  have aux_sym_1682 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ y ∈ Y,
      𝒮.𝔸.val i (-(X.ι y) ^ 2 * X.ι (aux_decl_343 v f a (1 + y⁻¹))) =
        -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (aux_decl_343 v f a (1 + y⁻¹))) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_mul (-(X.ι y) ^ 2) (X.ι (aux_decl_343 v f a (1 + y⁻¹))), hneg ((X.ι y) ^ 2),
      𝒮.𝔸.val_mul (X.ι y) (X.ι y)] with i h1 h2 h3
    rw [h1, h2, sq (X.ι y), h3]
    ring
  filter_upwards [hvol, e0, h_step_26474, h_step_31148, h_step_45213, aux_sym_5223, aux_sym_1682] with i hvol e0 h_step_26474 h_step_31148 h_step_45213 aux_sym_5223 aux_sym_1682
  intro w
  obtain ⟨V, h_step_9243⟩ : ∃ V, aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X v) i w) = V := ⟨_, rfl⟩
  obtain ⟨V', h_step_15937⟩ : ∃ V', aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ' (derivationDef_54 X v) i w) = V' := ⟨_, rfl⟩
  have hV : 0 < V := h_step_9243 ▸ hvol.1 w
  have aux_sym_10077 : ∀ (Ψ : Finset X.K) (f : Fin r → Ψ), (∀ k, X.aux_sym_9047 i w (f k)) →
      (Matrix.of fun b a => aux_sym_6674 X Ψ (derivationDef_54 X v) i w (f b) a) =
        (Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i) := by
    intro Ψ f hf
    ext b a
    simp [aux_sym_6674, hf b, derivationDef_54]
  have aux_sym_8036 : Nonempty (Fin r → Φ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X v) i w) = 0 := Real.iSup_of_isEmpty _
    rw [h_step_9243] at h0
    linarith
  obtain ⟨aux_sym_1305, aux_sym_706⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin r → Φ => aux_sym_195 w (Matrix.of fun b a => aux_sym_6674 X Φ (derivationDef_54 X v) i w (f b) a).det)
  have h_step_14599 : aux_sym_195 w (Matrix.of fun b a => aux_sym_6674 X Φ (derivationDef_54 X v) i w (aux_sym_1305 b) a).det = V := by
    rw [← h_step_9243]; exact aux_sym_706
  have h_step_15729 : ∀ k, X.aux_sym_9047 i w (aux_sym_1305 k) := by
    intro k
    by_contra hk
    have h0 : (Matrix.of fun b a => aux_sym_6674 X Φ (derivationDef_54 X v) i w (aux_sym_1305 b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [aux_sym_6674, hk]
    rw [h0, map_zero] at h_step_14599
    linarith
  let aux_sym_849 : Fin r → X.K := fun k => aux_sym_1305 k
  have h_step_45239 : aux_sym_849 ∈ P := Fintype.mem_piFinset.2 fun k => (aux_sym_1305 k).2
  have h_step_43478 : aux_sym_849 ∈ P' := Fintype.mem_piFinset.2 fun k => hsub (aux_sym_1305 k).2
  have h_step_5008 : aux_sym_195 w (𝒮.𝔸.val i (X.ι (matrixDef_69 v aux_sym_849).det)) = V := by
    rw [h_step_31148 aux_sym_849 h_step_43478, ← h_step_14599, aux_sym_10077 Φ aux_sym_1305 h_step_15729]
  have h_step_13528 : (matrixDef_69 v aux_sym_849).det ≠ 0 := by
    intro h
    rw [h, map_zero, e0, map_zero] at h_step_5008
    linarith
  have hle : ∀ f ∈ P', (∀ k, X.aux_sym_9047 i w (f k)) → aux_sym_195 w (𝒮.𝔸.val i (X.ι (matrixDef_69 v f).det)) ≤ V' := by
    intro f hf aux_sym_8343
    have h_step_40333 : ∀ k, f k ∈ Φ' := Fintype.mem_piFinset.1 hf
    let f' : Fin r → Φ' := fun k => ⟨f k, h_step_40333 k⟩
    rw [h_step_31148 f hf, ← aux_sym_10077 Φ' f' aux_sym_8343, ← h_step_15937]
    exact le_ciSup (f := fun f : Fin r → Φ' => aux_sym_195 w (Matrix.of fun b a => aux_sym_6674 X Φ' (derivationDef_54 X v) i w (f b) a).det)
      (Set.finite_range _).bddAbove f'
  have h_step_29830 : V ≤ V' := by
    rw [← h_step_5008]; exact hle aux_sym_849 h_step_43478 h_step_15729
  refine ⟨aux_sym_849, fun k => ⟨(aux_sym_1305 k).2, h_step_15729 k⟩, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_step_13528), ?_⟩
  intro x hx hx1 a
  have h_step_2030 : ∀ b : Fin r, ∀ g ∈ Φ', X.aux_sym_9047 i w g →
      aux_sym_195 w (𝒮.𝔸.val i (X.ι (aux_decl_343 v aux_sym_849 b g))) * V ≤ aux_sym_195 w (𝒮.𝔸.val i (X.ι g)) * V' := by
    intro b g hg hga
    have aux_sym_8526 := congrArg (fun z => aux_sym_195 w (𝒮.𝔸.val i (X.ι z))) (det_eq_of_derivation_lem_5 v aux_sym_849 h_step_13528 b (h_step_14697 g hg))
    simp only [map_mul] at aux_sym_8526
    rw [(h_step_45213 aux_sym_849 h_step_45239 b g hg).1, (h_step_45213 aux_sym_849 h_step_45239 b g hg).2, map_mul, map_mul, h_step_5008] at aux_sym_8526
    have aux_sym_10764 : Function.update aux_sym_849 b g ∈ P' := Fintype.mem_piFinset.2 fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hg
      · simpa [Function.update_apply, hk] using hsub (aux_sym_1305 k).2
    have h_step_26809 : ∀ k, X.aux_sym_9047 i w (Function.update aux_sym_849 b g k) := by
      intro k
      by_cases hk : k = b
      · subst hk; simpa using hga
      · simpa [Function.update_apply, hk] using h_step_15729 k
    rw [aux_sym_8526]
    exact mul_le_mul_of_nonneg_left (hle _ aux_sym_10764 h_step_26809) ((aux_sym_195 w).nonneg _)
  have aux_sym_5024 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      aux_sym_195 w (𝒮.𝔸.val i (X.ι (aux_decl_343 v aux_sym_849 b (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x)))) ≤
        V' / V * max 1 (aux_sym_195 w (𝒮.𝔸.val i (X.ι (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x)))) ^ 2 := by
    intro j hj a b
    have h_step_17675 := h_step_14636 aux_sym_849 h_step_45239 j hj a x hx
    have h_step_40754 : aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x ≠ 0 → 𝒮.𝔸.val i (X.ι (aux_decl_343 v aux_sym_849 b (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x))) =
        -(𝒮.𝔸.val i (X.ι (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x))) ^ 2 *
          𝒮.𝔸.val i (X.ι (aux_decl_343 v aux_sym_849 b (1 + (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x)⁻¹))) := by
      intro hy0
      have hK : aux_decl_343 v aux_sym_849 b (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x) = -(aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x) ^ 2 *
          aux_decl_343 v aux_sym_849 b (1 + (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x)⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      rw [hK, map_mul, map_neg, map_pow, aux_sym_1682 aux_sym_849 h_step_45239 b _ h_step_17675]
    have h := le_of_derivation_finset_lem_2 X aux_sym_7738 i w Φ' (aux_decl_343 v aux_sym_849 b) V V' (hV.le.trans h_step_29830) (h_step_2030 b) _ (h_step_13063 _ h_step_17675) e0 h_step_26474
      (aux_sym_5223 _ h_step_17675).1 (aux_sym_5223 _ h_step_17675).2 h_step_40754
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hV, one_mul]; exact h_step_29830
  have h_step_7377 : aux_sym_195 w (𝒮.𝔸.val i (X.ι x)) ≤ 1 := by rw [aux_sym_7738.1]; exact hx1
  have hch := le_of_derivation_lem_91 (aux_decl_343 v aux_sym_849) (fun z => aux_sym_195 w (𝒮.𝔸.val i (X.ι z))) (fun z => (aux_sym_195 w).nonneg _) he
    h_step_7377 aux_sym_5024 m le_rfl a
  rw [h_step_9243, h_step_15937, ← aux_sym_7738.1]
  change aux_sym_195 w (𝒮.𝔸.val i (X.ι (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x))) * V ^ 2 ^ m ≤ V' ^ 2 ^ m
  have hA := (aux_sym_195 w).nonneg (𝒮.𝔸.val i (X.ι (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x)))
  have h1 : aux_sym_195 w (𝒮.𝔸.val i (X.ι (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x))) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA he) hch
  calc aux_sym_195 w (𝒮.𝔸.val i (X.ι (aux_sym_133 (aux_decl_343 v aux_sym_849 ∘ a) x))) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

end aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs1001
