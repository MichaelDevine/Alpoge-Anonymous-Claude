module
public import Proofs.SchemesCurves.ArtinGaloisNs2296PolynomialRingsIff

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem schemes_curves_eq_lem_770 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : x = y) :
    polynomialRingsDef_1170 v x hx = polynomialRingsDef_1170 v y hy := by
  subst h
  rfl

theorem polynomial_rings_eq_lem_4900 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x + y) ≤ 1) :
    polynomialRingsDef_1170 v (x + y) h = polynomialRingsDef_1170 v x hx + polynomialRingsDef_1170 v y hy := by
  rw [polynomialRingsDef_1170, polynomialRingsDef_1170, polynomialRingsDef_1170, ← map_add]
  rfl

theorem schemes_curves_eq_lem_1088 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x - y) ≤ 1) :
    polynomialRingsDef_1170 v (x - y) h = polynomialRingsDef_1170 v x hx - polynomialRingsDef_1170 v y hy := by
  rw [polynomialRingsDef_1170, polynomialRingsDef_1170, polynomialRingsDef_1170, ← map_sub]
  rfl

theorem polynomial_rings_eq_lem_4084 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x * y) ≤ 1) :
    polynomialRingsDef_1170 v (x * y) h = polynomialRingsDef_1170 v x hx * polynomialRingsDef_1170 v y hy := by
  rw [polynomialRingsDef_1170, polynomialRingsDef_1170, polynomialRingsDef_1170, ← map_mul]
  rfl

theorem polynomial_rings_le_lem_1108 (v : Valuation F ℝ≥0) (h : v 1 ≤ 1) : polynomialRingsDef_1170 v 1 h = 1 :=
  map_one (IsLocalRing.residue v.valuationSubring)

theorem polynomial_rings_eq_zero_lem_162 (v : Valuation F ℝ≥0) (h : v 0 ≤ 1) : polynomialRingsDef_1170 v 0 h = 0 :=
  map_zero (IsLocalRing.residue v.valuationSubring)

theorem schemes_curves_le_lem_94 (v : Valuation F ℝ≥0) (y : CoreArithmeticNs2216 v) : ∃ x, ∃ hx : v x ≤ 1, polynomialRingsDef_1170 v x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, hx, rfl⟩

theorem schemes_curves_le_lem_68 (v : Valuation F ℝ≥0) {R : Type} [CommRing R] [Algebra R F] (δ : Derivation R F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) (hM : ∀ x, v x < 1 → v (δ x) < 1) :
    ∃ δ' : Derivation ℤ (CoreArithmeticNs2216 v) (CoreArithmeticNs2216 v),
      ∀ x (hx : v x ≤ 1), δ' (polynomialRingsDef_1170 v x hx) = polynomialRingsDef_1170 v (δ x) (hO x hx) := by
  classical
  let lift : CoreArithmeticNs2216 v → F := fun y => (schemes_curves_le_lem_94 v y).choose
  have hlift : ∀ y, v (lift y) ≤ 1 := fun y => (schemes_curves_le_lem_94 v y).choose_spec.choose
  have hres : ∀ y, polynomialRingsDef_1170 v (lift y) (hlift y) = y := fun y => (schemes_curves_le_lem_94 v y).choose_spec.choose_spec
  let f : CoreArithmeticNs2216 v → CoreArithmeticNs2216 v := fun y => polynomialRingsDef_1170 v (δ (lift y)) (hO _ (hlift y))
  have key : ∀ x (hx : v x ≤ 1), f (polynomialRingsDef_1170 v x hx) = polynomialRingsDef_1170 v (δ x) (hO x hx) := by
    intro x hx
    have hd : v (lift (polynomialRingsDef_1170 v x hx) - x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hlift _) hx)
    have h0 : v (lift (polynomialRingsDef_1170 v x hx) - x) < 1 := by
      rw [← polynomial_rings_iff_lem_384 v _ hd, schemes_curves_eq_lem_1088 v (hlift _) hx, hres, sub_self]
    have hδ : v (δ (lift (polynomialRingsDef_1170 v x hx)) - δ x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hO _ (hlift _)) (hO _ hx))
    have h1 : v (δ (lift (polynomialRingsDef_1170 v x hx)) - δ x) < 1 := by
      rw [← map_sub]
      exact hM _ h0
    rw [← sub_eq_zero, ← schemes_curves_eq_lem_1088 v _ _ hδ, polynomial_rings_iff_lem_384]
    exact h1
  have matrix_linear_le_lem_250 : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, hx, rfl⟩ := schemes_curves_le_lem_94 v a
    obtain ⟨y, hy, rfl⟩ := schemes_curves_le_lem_94 v b
    have hxy : v (x + y) ≤ 1 := (Valuation.map_add v _ _).trans (max_le hx hy)
    rw [← polynomial_rings_eq_lem_4900 v hx hy hxy, key, key, key, ← polynomial_rings_eq_lem_4900 v (hO x hx) (hO y hy)
      ((Valuation.map_add v _ _).trans (max_le (hO x hx) (hO y hy)))]
    exact schemes_curves_eq_lem_770 v _ _ (map_add δ x y)
  refine ⟨Derivation.mk' (AddMonoidHom.mk' f matrix_linear_le_lem_250).toIntLinearMap fun a b => ?_, fun x hx => key x hx⟩
  obtain ⟨x, hx, rfl⟩ := schemes_curves_le_lem_94 v a
  obtain ⟨y, hy, rfl⟩ := schemes_curves_le_lem_94 v b
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  have h1 : v (x * δ y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx (hO y hy)
  have h2 : v (y * δ x) ≤ 1 := by rw [map_mul]; exact mul_le_one' hy (hO x hx)
  have h3 : v (x * δ y + y * δ x) ≤ 1 := (Valuation.map_add v _ _).trans (max_le h1 h2)
  change f (polynomialRingsDef_1170 v x hx * polynomialRingsDef_1170 v y hy) =
    polynomialRingsDef_1170 v x hx * f (polynomialRingsDef_1170 v y hy) + polynomialRingsDef_1170 v y hy * f (polynomialRingsDef_1170 v x hx)
  rw [← polynomial_rings_eq_lem_4084 v hx hy hxy, key, key, key, ← polynomial_rings_eq_lem_4084 v hx (hO y hy) h1,
    ← polynomial_rings_eq_lem_4084 v hy (hO x hx) h2, ← polynomial_rings_eq_lem_4900 v h1 h2 h3]
  refine schemes_curves_eq_lem_770 v _ _ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra ArtinGaloisStruct462 F] {g : ℕ}

theorem schemes_curves_lt_lem_28 {s : ArtinGaloisDefsNs6} {v : Valuation F ℝ≥0} (hP : CoreArithmeticNs1794 s v) (δ : Derivation ArtinGaloisStruct462 F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) {x : F} (hx : v x < 1) : v (δ x) < 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨K, π, hS, -, nat_deg_lt_fld_2, h_step_hyp_15080, zmodDef_48⟩ := hP.level {x}
  obtain ⟨n, hn⟩ := zmodDef_48 x (hS (by simp)) hx0
  have h_lt_hyp_294 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2)
  have hn1 : 1 ≤ n := by
    by_contra h
    have h' : 1 ≤ s.v π ^ n := one_le_zpow_of_nonpos₀ h_lt_hyp_294 h_step_hyp_15080.le (by omega)
    rw [← hn] at h'
    exact absurd hx (not_lt.2 h')
  have h_val_ne_zero_hyp_6 : v (algebraMap ArtinGaloisStruct462 F π) = s.v π := hP.const π
  have h_mem_hyp_1174 : algebraMap ArtinGaloisStruct462 F π ≠ 0 := (map_ne_zero _).2 nat_deg_lt_fld_2
  have hle : v (x / algebraMap ArtinGaloisStruct462 F π) ≤ 1 := by
    rw [map_div₀, h_val_ne_zero_hyp_6, hn, div_le_one₀ h_lt_hyp_294]
    calc s.v π ^ n ≤ s.v π ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h_lt_hyp_294 h_step_hyp_15080.le hn1
      _ = s.v π := zpow_one _
  have ex : algebraMap ArtinGaloisStruct462 F π * (x / algebraMap ArtinGaloisStruct462 F π) = x := by field_simp
  have e : δ x = algebraMap ArtinGaloisStruct462 F π * δ (x / algebraMap ArtinGaloisStruct462 F π) := by
    conv_lhs => rw [← ex]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  rw [e, map_mul, h_val_ne_zero_hyp_6]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hO _ hle)) h_step_hyp_15080

public theorem schemes_curves_eq_lem_980 : IsSumExistsPred112 := by
  intro h_step_hyp_48964 F _ _ s v g T hT hP
  classical
  have h_eq_hyp_8708 := h_step_hyp_48964 ArtinGaloisStruct462 F g T
  obtain ⟨D₀, hD⟩ := ((h_eq_hyp_8708.2.2 hT.basis).2.2)
  have hli : LinearIndependent F fun j => KaehlerDifferential.D ArtinGaloisStruct462 F (T j) := by
    by_contra h
    apply h_eq_hyp_8708.2.1.1 hT.basis.1
    simp only [sum_eq_lem_32, one_smul]
    exact AlternatingMap.map_linearDependent _ _ h
  have huniq : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D ArtinGaloisStruct462 F f = ∑ j, a j • KaehlerDifferential.D ArtinGaloisStruct462 F (T j) → ∀ j, D₀ j f = a j := by
    intro f a h j
    have h0 := Fintype.linearIndependent_iff.1 hli (fun k => D₀ k f - a k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← h, sub_self])
    exact sub_eq_zero.1 (h0 j)
  have hO : ∀ j x, v x ≤ 1 → v (D₀ j x) ≤ 1 := by
    intro j x hx
    obtain ⟨b, hb, hdx⟩ := hT.span x hx
    rw [huniq x b hdx j]
    exact hb j
  have hdesc := fun j => schemes_curves_le_lem_68 v (D₀ j) (hO j) fun x hx => schemes_curves_lt_lem_28 hP (D₀ j) (hO j) hx
  refine ⟨fun j => (hdesc j).choose, fun i j => ?_, fun f hf a ha artin_galois_eq_lem_6832 j => ?_⟩
  · rw [(hdesc i).choose_spec]
    have hT' : KaehlerDifferential.D ArtinGaloisStruct462 F (T j) =
        ∑ k, (if k = j then (1 : F) else 0) • KaehlerDifferential.D ArtinGaloisStruct462 F (T k) := by
      simp
    have e := huniq (T j) _ hT' i
    split_ifs with hij
    · subst hij
      rw [schemes_curves_eq_lem_770 v _ (by simp) (e.trans (if_pos rfl)), polynomial_rings_le_lem_1108]
    · rw [schemes_curves_eq_lem_770 v _ (by simp) (e.trans (if_neg hij)), polynomial_rings_eq_zero_lem_162]
  · rw [(hdesc j).choose_spec]
    exact schemes_curves_eq_lem_770 v _ _ (huniq f a artin_galois_eq_lem_6832 j)

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
