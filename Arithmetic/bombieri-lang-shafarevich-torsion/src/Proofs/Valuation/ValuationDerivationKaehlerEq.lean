module
public import Proofs.Valuation.ValuationKaehlerMatrixIff

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs5030
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem eq_of_valuation_nnreal_lem_10 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : x = y) :
    aux_decl_974 v x hx = aux_decl_974 v y hy := by
  subst h
  rfl

theorem aux_eq_lem_10977 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x + y) ≤ 1) :
    aux_decl_974 v (x + y) h = aux_decl_974 v x hx + aux_decl_974 v y hy := by
  rw [aux_decl_974, aux_decl_974, aux_decl_974, ← map_add]
  rfl

theorem eq_of_valuation_nnreal_lem_12 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x - y) ≤ 1) :
    aux_decl_974 v (x - y) h = aux_decl_974 v x hx - aux_decl_974 v y hy := by
  rw [aux_decl_974, aux_decl_974, aux_decl_974, ← map_sub]
  rfl

theorem aux_eq_lem_9174 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x * y) ≤ 1) :
    aux_decl_974 v (x * y) h = aux_decl_974 v x hx * aux_decl_974 v y hy := by
  rw [aux_decl_974, aux_decl_974, aux_decl_974, ← map_mul]
  rfl

theorem aux_eq_lem_9408 (v : Valuation F ℝ≥0) (h : v 1 ≤ 1) : aux_decl_974 v 1 h = 1 :=
  map_one (IsLocalRing.residue v.valuationSubring)

theorem aux_eq_zero_lem_597 (v : Valuation F ℝ≥0) (h : v 0 ≤ 1) : aux_decl_974 v 0 h = 0 :=
  map_zero (IsLocalRing.residue v.valuationSubring)

theorem le_of_valuation_nnreal_lem_5 (v : Valuation F ℝ≥0) (y : aux_sym_5890 v) : ∃ x, ∃ hx : v x ≤ 1, aux_decl_974 v x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, hx, rfl⟩

theorem aux_lem_4996 (v : Valuation F ℝ≥0) {R : Type} [CommRing R] [Algebra R F] (δ : Derivation R F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) (hM : ∀ x, v x < 1 → v (δ x) < 1) :
    ∃ δ' : Derivation ℤ (aux_sym_5890 v) (aux_sym_5890 v),
      ∀ x (hx : v x ≤ 1), δ' (aux_decl_974 v x hx) = aux_decl_974 v (δ x) (hO x hx) := by
  classical
  let lift : aux_sym_5890 v → F := fun y => (le_of_valuation_nnreal_lem_5 v y).choose
  have hlift : ∀ y, v (lift y) ≤ 1 := fun y => (le_of_valuation_nnreal_lem_5 v y).choose_spec.choose
  have hres : ∀ y, aux_decl_974 v (lift y) (hlift y) = y := fun y => (le_of_valuation_nnreal_lem_5 v y).choose_spec.choose_spec
  let f : aux_sym_5890 v → aux_sym_5890 v := fun y => aux_decl_974 v (δ (lift y)) (hO _ (hlift y))
  have key : ∀ x (hx : v x ≤ 1), f (aux_decl_974 v x hx) = aux_decl_974 v (δ x) (hO x hx) := by
    intro x hx
    have hd : v (lift (aux_decl_974 v x hx) - x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hlift _) hx)
    have h0 : v (lift (aux_decl_974 v x hx) - x) < 1 := by
      rw [← aux_iff_lem_1495 v _ hd, eq_of_valuation_nnreal_lem_12 v (hlift _) hx, hres, sub_self]
    have hδ : v (δ (lift (aux_decl_974 v x hx)) - δ x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hO _ (hlift _)) (hO _ hx))
    have h1 : v (δ (lift (aux_decl_974 v x hx)) - δ x) < 1 := by
      rw [← map_sub]
      exact hM _ h0
    rw [← sub_eq_zero, ← eq_of_valuation_nnreal_lem_12 v _ _ hδ, aux_iff_lem_1495]
    exact h1
  have aux_sym_1264 : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, hx, rfl⟩ := le_of_valuation_nnreal_lem_5 v a
    obtain ⟨y, hy, rfl⟩ := le_of_valuation_nnreal_lem_5 v b
    have hxy : v (x + y) ≤ 1 := (Valuation.map_add v _ _).trans (max_le hx hy)
    rw [← aux_eq_lem_10977 v hx hy hxy, key, key, key, ← aux_eq_lem_10977 v (hO x hx) (hO y hy)
      ((Valuation.map_add v _ _).trans (max_le (hO x hx) (hO y hy)))]
    exact eq_of_valuation_nnreal_lem_10 v _ _ (map_add δ x y)
  refine ⟨Derivation.mk' (AddMonoidHom.mk' f aux_sym_1264).toIntLinearMap fun a b => ?_, fun x hx => key x hx⟩
  obtain ⟨x, hx, rfl⟩ := le_of_valuation_nnreal_lem_5 v a
  obtain ⟨y, hy, rfl⟩ := le_of_valuation_nnreal_lem_5 v b
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  have h1 : v (x * δ y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx (hO y hy)
  have h2 : v (y * δ x) ≤ 1 := by rw [map_mul]; exact mul_le_one' hy (hO x hx)
  have h3 : v (x * δ y + y * δ x) ≤ 1 := (Valuation.map_add v _ _).trans (max_le h1 h2)
  change f (aux_decl_974 v x hx * aux_decl_974 v y hy) =
    aux_decl_974 v x hx * f (aux_decl_974 v y hy) + aux_decl_974 v y hy * f (aux_decl_974 v x hx)
  rw [← aux_eq_lem_9174 v hx hy hxy, key, key, key, ← aux_eq_lem_9174 v hx (hO y hy) h1,
    ← aux_eq_lem_9174 v hy (hO x hx) h2, ← aux_eq_lem_10977 v h1 h2 h3]
  refine eq_of_valuation_nnreal_lem_10 v _ _ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra aux_sym_7787 F] {g : ℕ}

theorem aux_lt_lem_228 {s : aux_sym_3292} {v : Valuation F ℝ≥0} (hP : AuxNs3083 s v) (δ : Derivation aux_sym_7787 F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) {x : F} (hx : v x < 1) : v (δ x) < 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨K, π, hS, -, aux_sym_5293, h_step_13317, aux_sym_1515⟩ := hP.level {x}
  obtain ⟨n, hn⟩ := aux_sym_1515 x (hS (by simp)) hx0
  have h_step_7470 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 aux_sym_5293)
  have hn1 : 1 ≤ n := by
    by_contra h
    have h' : 1 ≤ s.v π ^ n := one_le_zpow_of_nonpos₀ h_step_7470 h_step_13317.le (by omega)
    rw [← hn] at h'
    exact absurd hx (not_lt.2 h')
  have h_step_13236 : v (algebraMap aux_sym_7787 F π) = s.v π := hP.const π
  have h_step_14575 : algebraMap aux_sym_7787 F π ≠ 0 := (map_ne_zero _).2 aux_sym_5293
  have hle : v (x / algebraMap aux_sym_7787 F π) ≤ 1 := by
    rw [map_div₀, h_step_13236, hn, div_le_one₀ h_step_7470]
    calc s.v π ^ n ≤ s.v π ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h_step_7470 h_step_13317.le hn1
      _ = s.v π := zpow_one _
  have ex : algebraMap aux_sym_7787 F π * (x / algebraMap aux_sym_7787 F π) = x := by field_simp
  have e : δ x = algebraMap aux_sym_7787 F π * δ (x / algebraMap aux_sym_7787 F π) := by
    conv_lhs => rw [← ex]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  rw [e, map_mul, h_step_13236]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hO _ hle)) h_step_13317

public theorem aux_lem_8082 : derivationKaehlerSumDef_2 := by
  intro h_step_43326 F _ _ s v g T hT hP
  classical
  have h_step_49776 := h_step_43326 aux_sym_7787 F g T
  obtain ⟨D₀, hD⟩ := ((h_step_49776.2.2 hT.basis).2.2)
  have hli : LinearIndependent F fun j => KaehlerDifferential.D aux_sym_7787 F (T j) := by
    by_contra h
    apply h_step_49776.2.1.1 hT.basis.1
    simp only [aux_sym_198, one_smul]
    exact AlternatingMap.map_linearDependent _ _ h
  have huniq : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D aux_sym_7787 F f = ∑ j, a j • KaehlerDifferential.D aux_sym_7787 F (T j) → ∀ j, D₀ j f = a j := by
    intro f a h j
    have h0 := Fintype.linearIndependent_iff.1 hli (fun k => D₀ k f - a k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← h, sub_self])
    exact sub_eq_zero.1 (h0 j)
  have hO : ∀ j x, v x ≤ 1 → v (D₀ j x) ≤ 1 := by
    intro j x hx
    obtain ⟨b, hb, hdx⟩ := hT.span x hx
    rw [huniq x b hdx j]
    exact hb j
  have hdesc := fun j => aux_lem_4996 v (D₀ j) (hO j) fun x hx => aux_lt_lem_228 hP (D₀ j) (hO j) hx
  refine ⟨fun j => (hdesc j).choose, fun i j => ?_, fun f hf a ha aux_sym_7270 j => ?_⟩
  · rw [(hdesc i).choose_spec]
    have hT' : KaehlerDifferential.D aux_sym_7787 F (T j) =
        ∑ k, (if k = j then (1 : F) else 0) • KaehlerDifferential.D aux_sym_7787 F (T k) := by
      simp
    have e := huniq (T j) _ hT' i
    split_ifs with hij
    · subst hij
      rw [eq_of_valuation_nnreal_lem_10 v _ (by simp) (e.trans (if_pos rfl)), aux_eq_lem_9408]
    · rw [eq_of_valuation_nnreal_lem_10 v _ (by simp) (e.trans (if_neg hij)), aux_eq_zero_lem_597]
  · rw [(hdesc j).choose_spec]
    exact eq_of_valuation_nnreal_lem_10 v _ _ (huniq f a aux_sym_7270 j)

end aux_sym_5167.aux_sym_6953.Dual.AuxNs5030
