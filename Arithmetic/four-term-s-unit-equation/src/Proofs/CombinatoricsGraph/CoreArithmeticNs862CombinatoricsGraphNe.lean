import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace CombinatoricsGraphNs1076

theorem combinatorics_graph_ne_zero_lem_312 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold matrixLinearDef_900
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem combinatorics_graph_le_lem_2856 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : IsPolynomialRingsIffPred48 x = 0)
    (hy0 : IsPolynomialRingsIffPred48 y = 0) (h : matrixLinearDef_900 x ≤ matrixLinearDef_900 y) : x ≤ y := by
  unfold matrixLinearDef_900 at h
  unfold IsPolynomialRingsIffPred48 at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem combinatorics_graph_iff_lem_446 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.polynomial_rings_lt_lem_158 g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem combinatorics_graph_le_lem_60 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply combinatorics_graph_le_lem_2856 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.prop_fld_810 g) (S.prop_fld_810 h)
  rw [← S.size d g, ← S.size d h]
  exact combinatorics_graph_ne_zero_lem_312 hgd hgh

theorem combinatorics_graph_eq_lem_3580 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 h :=
  le_antisymm (combinatorics_graph_le_lem_60 S d hgh.le) (combinatorics_graph_le_lem_60 S d hgh.ge)

namespace CombinatoricsGraphNs266

theorem combinatorics_graph_eq_lem_2004 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : IsPolynomialRingsIffPred48 x = 0)
    (hy0 : IsPolynomialRingsIffPred48 y = 0) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : x = y :=
  le_antisymm (combinatorics_graph_le_lem_2856 hx hy hx0 hy0 h.le)
    (combinatorics_graph_le_lem_2856 hy hx hy0 hx0 h.ge)

theorem combinatorics_graph_ne_zero_lem_54 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u = Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ∧
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≠ 0 := by
  intro G MatrixLinearNs972 K F _ _ _ _ _ D u h_exists_hyp_20 h_le_hyp_8720 B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have mvpoly_poly_coeff_eq_lem_106 : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← mvpoly_poly_coeff_eq_lem_106]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).polynomial_rings_lt_lem_158 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have core_arithmetic_exists_lem_718 : (C.S y).w d 2 = (C.S y).polynomial_rings_lt_lem_158 2 := by
    refine combinatorics_graph_eq_lem_2004 ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).prop_fld_810 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [mvpoly_poly_coeff_eq_lem_106] at this
  have h_lt_hyp_250 : (C.S y).w d 2 < 1 := core_arithmetic_exists_lem_718 ▸ polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨t, hBt, -⟩ := C.prop_fld_2232 y
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := G.1.1.1 K F D u h_exists_hyp_20 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 t polynomial_rings_eq_of_mvpoly_poly_lem_560 (C.S y).matrix_linear_eq_lem_1908 hBt.1
  have h_step_hyp_14068 := (G.1.2.1 K F D u h_exists_hyp_20 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 (C.S y).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).1
  have h_step_hyp_33862 := (G.1.2.1 K F D u h_exists_hyp_20 ((C.S y).w d) ((C.S y).δ d) (C.q y d) h_lt_hyp_250 ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u h_exists_hyp_20 (C.S y) q0 (C.q y) ⟨t, hBt⟩ polynomial_rings_eq_lem_1442 (C.frob y) d
  have hodd : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (MatrixLinearNs972 K F D u h_exists_hyp_20 h_le_hyp_8720 B hB C).1.2 y |>.1 d
  have complex_analytic_mem_lem_58 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u h_exists_hyp_20 (C.S y).polynomial_rings_lt_lem_158 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).prop_fld_810 g
  exact ⟨combinatorics_graph_eq_lem_2004 h_step_hyp_33862 h_step_hyp_14068 hodd complex_analytic_mem_lem_58 hlg, h_step_hyp_14068⟩

theorem combinatorics_graph_prop_lem_626 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, hij⟩ := h.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem combinatorics_graph_eq_lem_3658 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold matrixLinearDef_900 IsPolynomialRingsIffPred48
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem combinatorics_graph_nonempty_lem_6 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {t : F} (ht : IsCombinatoricsGraphExistsPred26 S.polynomial_rings_lt_lem_158 t) : Nonempty S.Dir := by
  by_contra coeff_ne_zero_of_val_lem
  rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => coeff_ne_zero_of_val_lem.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have h_step_hyp_22396 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) * S.polynomial_rings_lt_lem_158 (t / algebraMap K F c - algebraMap K F c') <
      S.polynomial_rings_lt_lem_158 (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 h_step_hyp_22396) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem combinatorics_graph_le_lem_2812 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : nu_2 w v (a + b) ≤ max (nu_2 w v a) (nu_2 w v b) := by
  have key : ∀ x y : F, w x ≤ w y → nu_2 w v x ≤ nu_2 w v y := by
    intro x y h
    unfold nu_2
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem combinatorics_graph_le_lem_1166 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {R : Γ} (hR : IsPolynomialRingsIffPred48 R = 0) (h_step_hyp_14068 : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have h_nat_deg_le_hyp_12 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := combinatorics_graph_eq_lem_3658 h_nat_deg_le_hyp_12 h_step_hyp_14068
  obtain ⟨convexMeasureDef_642, artin_galois_eq_lem_252⟩ := combinatorics_graph_eq_lem_3658 infPlaceFinPlaceDiscrDef h_step_hyp_14068
  apply combinatorics_graph_le_lem_2856 ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero infPlaceFinPlaceDiscrDef h_step_hyp_14068) (S.prop_fld_810 g)
    (by rw [artin_galois_eq_lem_252, S.prop_fld_810 h, hR, add_zero])
  rw [convexMeasureDef_642, ← S.size d g, ← S.size d h, ← l1]
  exact combinatorics_graph_ne_zero_lem_312 hgd hgh

theorem combinatorics_graph_le_lem_1296 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, CombinatoricsGraphStruct30 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0) ∧ ∀ q0 : F → F, CombinatoricsGraphStruct30 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 →
      AbelianHeightsNs112 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 (u ∘ σ) E →
        nu_2 (C.S y).polynomial_rings_lt_lem_158 (u ∘ σ) E ≤ (C.S y).polynomial_rings_lt_lem_158 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.prop_fld_2232 y
  have h_step_hyp_47216 : (C.S y).polynomial_rings_lt_lem_158 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u h_step_hyp_55496 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 t h_step_hyp_47216 (C.S y).matrix_linear_eq_lem_1908 ht.1, ?_⟩
  intro q0 polynomial_rings_eq_lem_1442
  have h_exists_hyp_260 : ∃ t, ArtinGaloisNs758 (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := combinatorics_graph_nonempty_lem_6 (C.S y) ht.1
  obtain ⟨h_step_hyp_33862, h_step_hyp_14068⟩ := combinatorics_graph_ne_zero_lem_54 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d
  obtain ⟨h_step_hyp_5276, h_step_hyp_19510⟩ := hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u) = 0 := by
    have h := (h_step_hyp_5276.2 y).1 d
    unfold Arithmetic2.LevelSeven.MatrixLinearNs108 at h
    rwa [h_step_hyp_33862] at h
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
    unfold IsPolynomialRingsIffPred48
    rw [dif_neg one_ne_zero]
    rfl
  have h_step_hyp_43548 : (C.S y).w d 2 < 1 := by
    have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := combinatorics_graph_ne_zero_lem_312 one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (combinatorics_graph_le_lem_2856 one_ne_zero ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_740) h_step_hyp_4370
      ((C.S y).prop_fld_810 2) h) (not_le.2 h_step_hyp_47216)
  have hsymm := hG.1.2.1 K F D u h_step_hyp_55496 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 h_step_hyp_47216 (C.S y).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have hbound : ∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 (u ∘ σ) E →
      nu_2 (C.S y).polynomial_rings_lt_lem_158 (u ∘ σ) E ≤ (C.S y).polynomial_rings_lt_lem_158 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', h_exp_le_hyp_114⟩ := (hG.1.2.2.2.1 K F D u h_step_hyp_55496 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      h_step_hyp_43548 ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsCombinatoricsGraphLtPred2 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', h_exp_le_hyp_114⟩
    have h_eq_hyp_8556 : matrixDef_726 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        nu_2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold matrixDef_726
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at h_eq_hyp_8556 hc
    obtain ⟨hc0, norm_le_lem_26⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (combinatorics_graph_prop_lem_626 h_step_hyp_55496 σ) (C.S y) q0 (C.q y)
      h_exists_hyp_260 polynomial_rings_eq_lem_1442 (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact norm_le_lem_26)
    rw [hsymm.2.1 σ] at hA
    have h_eq_hyp_2426 : nu_2 (C.S y).polynomial_rings_lt_lem_158 (u ∘ σ) c.2 = nu_2 (C.S y).polynomial_rings_lt_lem_158 (u ∘ c.1) c.2 := by
      unfold nu_2
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : nu_2 (C.S y).polynomial_rings_lt_lem_158 (u ∘ c.1) c.2 ≤
        (C.S y).polynomial_rings_lt_lem_158 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u := by
      have hq := h_step_hyp_19510 y d (σ 0)
      rw [h_eq_hyp_8556, h_step_hyp_33862] at hq
      unfold nu_2 at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact combinatorics_graph_le_lem_1166 (C.S y) d matrix_linear_exists_of_mvpoly_poly_lem_80 h_step_hyp_14068 hq
    have hsum := combinatorics_graph_le_lem_2812 (C.S y).polynomial_rings_lt_lem_158 (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, h_eq_hyp_2426] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have core_arithmetic_exists_lem_718 : (C.S y).polynomial_rings_lt_lem_158 2 ^ 49 < 1 := pow_lt_one₀ zero_le h_step_hyp_47216 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 h_step_hyp_14068) core_arithmetic_exists_lem_718)

theorem combinatorics_graph_lt_lem_404 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (combinatorics_graph_le_lem_2856 hd hw0 matrix_linear_eq_lem_1488 (S.prop_fld_810 2) (by rw [S.size d 2])) h0

theorem combinatorics_graph_le_lem_2418 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : nu_2 w v E ≤ max (nu_2 w v (E - E')) (nu_2 w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold nu_2
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem combinatorics_graph_prop_lem_800 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, hij⟩ := h.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem combinatorics_graph_le_lem_2560 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, AbelianHeightsNs112 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      IsCombinatoricsGraphLtPred2 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        nu_2 ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d
  have hBA := combinatorics_graph_ne_zero_lem_54 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d
  have hQ' := hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C
  obtain ⟨⟨hAlg, h_step_hyp_38768, h_step_hyp_40530, h_step_hyp_42776, h_step_hyp_1878, h_eq_hyp_6508⟩, -⟩ := hG
  have h2 := combinatorics_graph_lt_lem_404 (C.S y) d
  have h_eq_hyp_6110 := (C.S y).ap d
  have h_step_hyp_39358 := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      IsCombinatoricsGraphLtPred2 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → nu_2 ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u)
        (matrixDef_726 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsCombinatoricsGraphLtPred2 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have h_eq_hyp_8556 : matrixDef_726 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        nu_2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold matrixDef_726; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((h_step_hyp_42776 K F D (u ∘ σ) (combinatorics_graph_prop_lem_800 h_step_hyp_55496 σ) _ _ _ h2 h_eq_hyp_6110 h_step_hyp_39358).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(h_step_hyp_38768 K F D u h_step_hyp_55496 _ _ _ h2 h_eq_hyp_6110 h_step_hyp_39358).2.1 σ] at hN
    have h_step_hyp_50286 : nu_2 ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        nu_2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold nu_2
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [h_eq_hyp_8556, ← h_step_hyp_50286]
    exact le_trans (combinatorics_graph_le_lem_2418 _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, h_le_hyp_11368, h_mem_hyp_2592⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt h_le_hyp_11368 h_mem_hyp_2592

theorem combinatorics_graph_eq_lem_2692 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem combinatorics_graph_eq_lem_3262 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  have h1 : artinGaloisDef_26 D (g / h * h) = artinGaloisDef_26 D (g / h) + artinGaloisDef_26 D h :=
    combinatorics_graph_eq_lem_2692 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem combinatorics_graph_eq_lem_3026 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    artinGaloisDef_26 D (a / c) = artinGaloisDef_26 D (a / b) + artinGaloisDef_26 D (b / c) := by
  rw [combinatorics_graph_eq_lem_3262 D ha hc, combinatorics_graph_eq_lem_3262 D ha hb,
    combinatorics_graph_eq_lem_3262 D hb hc]; ring

theorem combinatorics_graph_prop_lem_908 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_5812 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem combinatorics_graph_eq_lem_2706 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [combinatorics_graph_eq_lem_5812]; rfl

theorem combinatorics_graph_eq_lem_3542 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : artinGaloisDef_26 D (u j / u i) = -artinGaloisDef_26 D (u i / u j) := by
    rw [combinatorics_graph_eq_lem_3262 D (hu j) (hu i), combinatorics_graph_eq_lem_3262 D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_6358 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_2706]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem combinatorics_graph_prop_lem_984 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (u ∘ σ) = Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u) (hL : AbelianHeightsNs112 D w δ q u)
    (τ : Perm (Fin 4)) : AbelianHeightsNs112 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem combinatorics_graph_eq_lem_6158 {F : Type} (u : Fin 4 → F) :
    core_arithmetic_prop_lem_170 u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_lt_lem_312 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem combinatorics_graph_eq_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 u) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
  rw [combinatorics_graph_eq_lem_6158]
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_2706, combinatorics_graph_eq_lem_2706]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem combinatorics_graph_eq_lem_3986 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (core_arithmetic_eq_lem_22340 w u) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
  rw [combinatorics_graph_lt_lem_312]
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_2706, combinatorics_graph_eq_lem_2706]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, combinatorics_graph_eq_lem_3542 D w hu 1 0,
    combinatorics_graph_eq_lem_3542 D w hu 3 2]

theorem combinatorics_graph_le_lem_2318 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem combinatorics_graph_eq_zero_lem_174 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp artinGaloisDef_26
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem combinatorics_graph_le_lem_832 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : artinGaloisDef_26 D (u 2 / u 3) = -artinGaloisDef_26 D (u 3 / u 2) := by
    rw [combinatorics_graph_eq_lem_3262 D (hu 2) (hu 3), combinatorics_graph_eq_lem_3262 D (hu 3) (hu 2)]; ring
  unfold pp
  rw [combinatorics_graph_eq_lem_3026 D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (artinGaloisDef_26 D (u 3 / u 2))) (w (artinGaloisDef_26 D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (artinGaloisDef_26 D (u i * (u 3)⁻¹) + artinGaloisDef_26 D (u 3 * (u 2)⁻¹)) ≤ w (artinGaloisDef_26 D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (artinGaloisDef_26 D (u i * (u 3)⁻¹) + artinGaloisDef_26 D (u 3 * (u 2)⁻¹)) ≤ w (artinGaloisDef_26 D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem combinatorics_graph_le_lem_252 {s Θ t : Γ} (ht : t < 1) (h_le_hyp_2356 : Θ ≤ t) (h_step_hyp_55768 : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have h_le_hyp_10286 : Θ ≤ 1 := h_le_hyp_2356.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le h_le_hyp_10286)
  have h_le_hyp_13608 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 h_le_hyp_13608), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) h_le_hyp_10286
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le h_step_hyp_55768 3

theorem combinatorics_graph_le_lem_656 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (matrix_linear_eq_lem_12938 : w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : artinGaloisDef_26 D (b 0 / b 3) = lam D b * (artinGaloisDef_970 D b + 1) := by
    rw [combinatorics_graph_eq_lem_3026 D (hb 0) (hb 1) (hb 3)]
    have hl' : artinGaloisDef_26 D (b 1 / b 3) ≠ 0 := hl
    unfold artinGaloisDef_970 lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (artinGaloisDef_970 D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (artinGaloisDef_970 D b)) 1 with h | h
    · have : w (artinGaloisDef_970 D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (artinGaloisDef_970 D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact matrix_linear_le_lem_662
    · have e : w (artinGaloisDef_970 D b + 1) = w (artinGaloisDef_970 D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (artinGaloisDef_970 D b) ^ 7 = w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have val_fld_1682 : lam D b = artinGaloisDef_26 D (b 1 / b 3) := rfl
  rw [hz, ← val_fld_1682, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (artinGaloisDef_970 D b + 1) ^ 7)
      = (w (b 0) * w (artinGaloisDef_970 D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem combinatorics_graph_eq_of_sum_lem_18 {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = norm_le_lem w b)
    (hs : w (b 0 + b 1) < norm_le_lem w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem combinatorics_graph_eq_of_sum_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = norm_le_lem w b) (hs : w (b 0 + b 1) < norm_le_lem w b) (hL : w (lam D b) ≠ 0)
    (matrix_linear_eq_lem_12938 : w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ 1) (hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b = pp D w b 1 3 := by
  have h_sum_mem_hyp_66 := combinatorics_graph_eq_of_sum_lem_18 w hsum h23 h3 hs
  have core_arithmetic_eq_lem_1894 := combinatorics_graph_le_lem_656 D w hb matrix_linear_le_lem_662 hL matrix_linear_eq_lem_12938
  have h_ne_zero_hyp_410 : w (b 0) ≤ w (b 3) := matrix_linear_le_lem_662.trans (h3 ▸ combinatorics_graph_le_lem_2318 w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ combinatorics_graph_le_lem_2318 w b 1
  have h_le_hyp_4778 := combinatorics_graph_le_lem_832 D w hb 0 h_ne_zero_hyp_410 h_sum_mem_hyp_66
  have matrix_linear_iff_lem_1236 := combinatorics_graph_le_lem_832 D w hb 1 h13 h_sum_mem_hyp_66
  have IsMatrixSumEqPred2 := combinatorics_graph_eq_lem_3542 D w hb
  have h_ne_hyp_146 : pp D w b 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b := le_max_left _ _
  have h_ne_hyp_416 : pp D w b 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b) := by
    intro i j
    have A := le_trans h_ne_hyp_146 (le_max_right X (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b))
    have B := le_trans h_ne_hyp_416 (le_max_right X (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b))
    have C := le_trans core_arithmetic_eq_lem_1894 (le_max_left X (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b))
    have E := h_le_hyp_4778.trans (max_le_max core_arithmetic_eq_lem_1894 h_ne_hyp_416)
    have G := matrix_linear_iff_lem_1236.trans (max_le_max (le_refl X) h_ne_hyp_416)
    have H := le_max_left X (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combinatorics_graph_eq_zero_lem_174 D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [IsMatrixSumEqPred2]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [IsMatrixSumEqPred2]; exact E
    · rw [IsMatrixSumEqPred2]; exact G
    · exact zero_le
    · exact B
    · rw [IsMatrixSumEqPred2]; exact C
    · rw [IsMatrixSumEqPred2]; exact H
    · rw [IsMatrixSumEqPred2]; exact B
    · exact zero_le
  have hle : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b ≤ max X (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have IsSumExistsPred28 : X ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ IsSumExistsPred28
  rcases le_total X (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem combinatorics_graph_eq_lem_1394 {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = norm_le_lem w b) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w b = w (b 1 / b 3) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [max_eq_right matrix_linear_le_lem_662, max_eq_right h23,
    min_eq_left (h3 ▸ combinatorics_graph_le_lem_2318 w b 1), ← h3, Valuation.map_div]

theorem combinatorics_graph_eq_lem_5070 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = norm_le_lem w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem combinatorics_graph_prop_of_sum_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = norm_le_lem w b) (hs : w (b 0 + b 1) < norm_le_lem w b) (hL : w (lam D b) ≠ 0)
    (matrix_linear_eq_lem_12938 : w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ 1) (hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b)
    (val_fld_5822 : ¬ MatrixLinearExpansionNs D w b → Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b = (matrix_linear_eq_of_mvpoly_poly_lem_4 w b * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b) ^ 14)
    (val_fld_6406 : MatrixLinearExpansionNs D w b → Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b = (matrix_linear_eq_of_mvpoly_poly_lem_4 w b * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * combinatoricsGraphDef_558 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [combinatorics_graph_eq_of_sum_lem_30 D w hb hsum matrix_linear_le_lem_662 h23 h3 hs hL matrix_linear_eq_lem_12938 hnn,
      combinatorics_graph_eq_lem_5070 D w hb h3]
  have mvpoly_poly_supp_mem_lem_114 := combinatorics_graph_eq_lem_1394 w matrix_linear_le_lem_662 h23 h3
  have h_eq_hyp_9768 : MatrixLinearExpansionNs D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [val_fld_6406 (h_eq_hyp_9768.2 hc), mvpoly_poly_supp_mem_lem_114, hep]
    have h_eq_hyp_6922 : w (b 0) = w (b 1) := by
      refine le_antisymm matrix_linear_le_lem_662 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_sum_mem_hyp_66 := combinatorics_graph_eq_of_sum_lem_18 w hsum h23 h3 hs
    have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ b = w (b 1 * b 1 * b 3 * b 3 * combinatoricsGraphDef_558 D δ b ^ 7 * b 3 ^ 3) := by
      unfold Arithmetic2.LevelSeven.prodDef_92
      rw [if_pos (h_eq_hyp_9768.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_eq_hyp_6922, h_sum_mem_hyp_66]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ MatrixLinearExpansionNs D w b := fun h => hc (h_eq_hyp_9768.1 h)
    rw [val_fld_5822 hn, mvpoly_poly_supp_mem_lem_114, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem combinatorics_graph_le_lem_272 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w u 0) ≤ w (core_arithmetic_eq_lem_22340 w u 1) ∧ w (core_arithmetic_eq_lem_22340 w u 2) ≤ w (core_arithmetic_eq_lem_22340 w u 3) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem combinatorics_graph_eq_lem_3438 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1 = u 0 + u 1 := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem combinatorics_graph_eq_lem_3632 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (core_arithmetic_prop_lem_170 b) = -lam D b := by
  show artinGaloisDef_26 D (b 3 / b 1) = -artinGaloisDef_26 D (b 1 / b 3)
  rw [combinatorics_graph_eq_lem_3262 D (hb 3) (hb 1), combinatorics_graph_eq_lem_3262 D (hb 1) (hb 3)]; ring

theorem combinatorics_graph_ne_zero_lem_504 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → ConvexMeasureNs14 2 w δ → CombinatoricsGraphStruct30 w δ q → AbelianHeightsNs112 D w δ q u → Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u →
    w (u 0 + u 1) < norm_le_lem w u → w (lam D (core_arithmetic_eq_lem_22340 w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b →
      if w (b 0 + b 1) < w (b 1) then
        Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * combinatoricsGraphDef_558 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap h_coeff_sum_eq_hyp_2 polynomial_rings_le_of_mvpoly_poly_lem_152 hnn hs h_le_hyp_4022 _ h_le_hyp_2356 polynomial_rings_eq_lem_148 b artin_galois_exists_lem_376 h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap h_coeff_sum_eq_hyp_2).2.1
  have coeff_ne_zero_of_val_lem := hu.ne
  obtain ⟨c1, -, matrix_linear_eq_lem_12938⟩ := polynomial_rings_eq_lem_148 b artin_galois_exists_lem_376 h3
  have h_lt_hyp_1526 : b = core_arithmetic_eq_lem_22340 w u ∨ b = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by simpa using artin_galois_exists_lem_376
  obtain ⟨σ, h_step_hyp_62584, matrix_linear_le_lem_662, h23, finrank_le_lem_260, h_ne_zero_hyp_1758, h_eq_hyp_9798⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < norm_le_lem w u ∧ w (lam D b) ≠ 0 ∧
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    have polynomial_rings_eq_lem_5442 := combinatorics_graph_le_lem_272 w u
    rcases h_lt_hyp_1526 with h | h <;> rw [h]
    · exact ⟨_, combinatorics_graph_lt_lem_312 w u, polynomial_rings_eq_lem_5442.1, polynomial_rings_eq_lem_5442.2, by rw [combinatorics_graph_eq_lem_3438]; exact hs,
        h_le_hyp_4022, combinatorics_graph_eq_lem_3986 D w coeff_ne_zero_of_val_lem⟩
    · have hsn : ∀ i, core_arithmetic_eq_lem_22340 w u i ≠ 0 := by
        rw [combinatorics_graph_lt_lem_312]; exact fun i => coeff_ne_zero_of_val_lem _
      have hss : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (core_arithmetic_eq_lem_22340 w u) := by
        rw [combinatorics_graph_lt_lem_312]; exact combinatorics_graph_prop_lem_908 hu _
      have e : core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) 0 + core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) 1 = -(core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), core_arithmetic_eq_lem_22340 w u = u ∘ π := ⟨_, combinatorics_graph_lt_lem_312 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [combinatorics_graph_eq_lem_6158, hπ]; rfl, polynomial_rings_eq_lem_5442.2, polynomial_rings_eq_lem_5442.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, combinatorics_graph_eq_lem_3438]; exact hs
      · rw [combinatorics_graph_eq_lem_3632 D hsn, Valuation.map_neg]; exact h_le_hyp_4022
      · rw [combinatorics_graph_eq_lem_262, combinatorics_graph_eq_lem_3986 D w coeff_ne_zero_of_val_lem]
  subst h_step_hyp_62584
  have hbs : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) := combinatorics_graph_prop_lem_908 hu σ
  have hb := hbs.ne
  have h_zmod_mem_hyp_2 : AbelianHeightsNs112 D w δ q (u ∘ σ) := combinatorics_graph_prop_lem_984 hsy polynomial_rings_le_of_mvpoly_poly_lem_152 σ
  have hnn' : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) := by
    rw [h_eq_hyp_9798, combinatorics_graph_eq_lem_6358]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_coeff_sum_eq_hyp_2 h_zmod_mem_hyp_2 hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have h_eq_hyp_6766 := matrix_linear_eq_lem_12938.trans (combinatorics_graph_le_lem_252 h2 h_le_hyp_2356 c1 hs0)
  have := combinatorics_graph_prop_of_sum_lem_18 D w δ hb hbs.eq matrix_linear_le_lem_662 h23 h3
    (by rw [combinatorics_graph_eq_lem_5812]; exact finrank_le_lem_260) h_ne_zero_hyp_1758 h_eq_hyp_6766 hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def combinatoricsGraphDef_412 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem combinatorics_graph_eq_lem_4394 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    combinatoricsGraphDef_412 (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem combinatorics_graph_ne_zero_lem_178 (x : Γ) (hx : x ≠ 0) :
    combinatoricsGraphDef_412 x ≠ 0 ∧ matrixLinearDef_900 (combinatoricsGraphDef_412 x) = matrixLinearDef_900 x ∧
      IsPolynomialRingsIffPred48 (combinatoricsGraphDef_412 x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [combinatorics_graph_eq_lem_4394]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold matrixLinearDef_900
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold IsPolynomialRingsIffPred48
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem mono_abs_eq_lem_8 (x : Γ) (hx : IsPolynomialRingsIffPred48 x = 0) : combinatoricsGraphDef_412 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold IsPolynomialRingsIffPred48 at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [combinatorics_graph_eq_lem_4394]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem mono_ne_zero_lem_6 : Monotone combinatoricsGraphDef_412 := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := combinatorics_graph_ne_zero_lem_178 x hx
  obtain ⟨hy1, hy2, h_eq_hyp_7082⟩ := combinatorics_graph_ne_zero_lem_178 y hy
  exact combinatorics_graph_le_lem_2856 hx1 hy1 hx3 h_eq_hyp_7082 (by rw [hx2, hy2]; exact combinatorics_graph_ne_zero_lem_312 hx h)

theorem combinatorics_graph_eq_lem_5122 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) :
    combinatoricsGraphDef_412 (S.w d g) = S.polynomial_rings_lt_lem_158 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, matrix_linear_eq_lem_1488⟩ := combinatorics_graph_ne_zero_lem_178 _ h1
  apply le_antisymm
  · exact combinatorics_graph_le_lem_2856 hr h0 matrix_linear_eq_lem_1488 (S.prop_fld_810 g) (by rw [hlg, S.size])
  · exact combinatorics_graph_le_lem_2856 h0 hr (S.prop_fld_810 g) matrix_linear_eq_lem_1488 (by rw [hlg, S.size])

theorem combinatorics_graph_eq_lem_2284 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  by_cases hg : g = 0
  · simp [artinGaloisDef_26, hg]
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_4336 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * artinGaloisDef_26 D (g / h) ^ 7) = v (h * g * artinGaloisDef_26 D (h / g) ^ 7) := by
  rw [← inv_div g h, combinatorics_graph_eq_lem_2284, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem combinatorics_graph_eq_lem_1758 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    norm_le_lem w b = max (w (b 1)) (w (b 3)) := by
  unfold norm_le_lem
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left matrix_linear_le_lem_662
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem combinatorics_graph_exists_lem_450 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, core_arithmetic_eq_lem_22340 w u i = u j) ∧
    (core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1 = u 0 + u 1 ∧ core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (core_arithmetic_eq_lem_22340 w u 0 * core_arithmetic_eq_lem_22340 w u 1 * artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 w u 0 / core_arithmetic_eq_lem_22340 w u 1) ^ 7) =
        v (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7) ∧
      v (core_arithmetic_eq_lem_22340 w u 2 * core_arithmetic_eq_lem_22340 w u 3 * artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 w u 2 / core_arithmetic_eq_lem_22340 w u 3) ^ 7) =
        v (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7)) ∧
    w (core_arithmetic_eq_lem_22340 w u 0) ≤ w (core_arithmetic_eq_lem_22340 w u 1) ∧ w (core_arithmetic_eq_lem_22340 w u 2) ≤ w (core_arithmetic_eq_lem_22340 w u 3) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using combinatorics_graph_eq_lem_4336 D v (u 1) (u 0),
      by simpa using combinatorics_graph_eq_lem_4336 D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using combinatorics_graph_eq_lem_4336 D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using combinatorics_graph_eq_lem_4336 D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem combinatorics_graph_ne_zero_lem_500 {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem combinatorics_graph_prop_lem_1022 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (matrix_linear_le_lem_662 : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (h_le_hyp_2356 : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (matrix_linear_eq_lem_12938 : v (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * artinGaloisDef_26 D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * artinGaloisDef_26 D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7) := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : artinGaloisDef_26 D (b 1 / b 3) ≠ 0 := hl
  have h_log_le_hyp_782 : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have h_eq_hyp_4984 : 0 < Θ := zero_lt_iff.mpr hΘ
  have h_le_hyp_10286 : Θ < 1 := lt_of_le_of_lt h_le_hyp_2356 h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (combinatorics_graph_ne_zero_lem_500 h2 6)
        (Right.pow_le_one_of_le h_le_hyp_10286.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left h_eq_hyp_4984 this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left h_eq_hyp_4984 (combinatorics_graph_ne_zero_lem_500 h_le_hyp_10286 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans h_le_hyp_10286))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left h_log_le_hyp_782 he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ h_log_le_hyp_782).mpr h13
  have h_norm_lt_hyp_42 : 0 < v (b 1 / b 3) := lt_of_lt_of_le h_eq_hyp_4984 c1
  have hrX : v (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp matrix_linear_eq_lem_12938 with hr | hr
    · have h_le_hyp_8760 : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ h_norm_lt_hyp_42.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ h_norm_lt_hyp_42.ne')
      have linear_recurrence_eq_lem_486 : v (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ h_le_hyp_8760).mp hr
      have linear_recurrence_eq_lem_500 : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (combinatorics_graph_ne_zero_lem_500 h2 6)
          (Right.pow_le_one_of_le h_le_hyp_10286.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have linear_recurrence_eq_lem_320 : v (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
      exact lt_of_mul_lt_mul_right' linear_recurrence_eq_lem_320
    · calc v (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact combinatorics_graph_ne_zero_lem_500 h_le_hyp_10286 6
  have h_le_hyp_9974 : 0 < v (b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ polynomial_rings_mem_of_mvpoly_poly_lem_170)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * artinGaloisDef_26 D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * artinGaloisDef_970 D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7) := by
      unfold artinGaloisDef_970 lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left h_le_hyp_9974 hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have matrix_linear_eq_lem_4296 : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have h_ne_zero_hyp_740 : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at matrix_linear_eq_lem_4296
    exact h3 ((Valuation.zero_iff v).1 matrix_linear_eq_lem_4296.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * artinGaloisDef_26 D (b 0 / b 1) + (b 0 + b 1) / b 3 * artinGaloisDef_26 D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold artinGaloisDef_26
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have h_le_hyp_9506 : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero h_norm_lt_hyp_42.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have h_step_hyp_54958 : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * artinGaloisDef_26 D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * artinGaloisDef_26 D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * artinGaloisDef_26 D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * artinGaloisDef_970 D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold artinGaloisDef_970
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr matrix_linear_le_lem_662
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left h_le_hyp_9506
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * artinGaloisDef_26 D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold artinGaloisDef_26
    field_simp
  have matrix_linear_eq_lem_9940 : b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, matrix_linear_eq_lem_4296, div_self h_log_le_hyp_782.ne']
  rw [e2, matrix_linear_eq_lem_9940, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) h_step_hyp_54958

theorem combinatorics_graph_le_lem_888 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem combinatorics_graph_lt_lem_188 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (i j : Fin 4)
    (matrix_linear_le_lem_662 : w (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7) < w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7) < w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7)) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  have hA : 0 < norm_le_lem w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 0)))
    (combinatorics_graph_le_lem_888 w u 0)
  have hinv : 0 < (norm_le_lem w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (norm_le_lem w u ^ 2), div_eq_mul_inv _ (norm_le_lem w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv matrix_linear_le_lem_662
  · simp only [pp]
    rw [div_eq_mul_inv _ (norm_le_lem w u ^ 2), div_eq_mul_inv _ (norm_le_lem w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem combinatorics_graph_lt_lem_478 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0) (h2 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
  obtain ⟨val_fld_4140, -, h_le_hyp_1782, h_step_hyp_49376⟩ := h1
  obtain ⟨core_arithmetic_prop_lem_2620, ⟨h_step_hyp_26216, h_le_hyp_3828⟩, hP, h_step_hyp_24466, h_step_hyp_42376⟩ := combinatorics_graph_exists_lem_450 D (S.w d) u
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have val_fld_1682 : lam D (core_arithmetic_eq_lem_22340 (S.w d) u) ≠ 0 := fun h => hL (by rw [← val_fld_4140, h, Valuation.map_zero])
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : lam D (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) ≠ 0 := by
    have e : lam D (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) = -lam D (core_arithmetic_eq_lem_22340 (S.w d) u) := by
      unfold lam
      rw [← combinatorics_graph_eq_lem_2284, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr val_fld_1682
  have hsum' : core_arithmetic_eq_lem_22340 (S.w d) u 0 + core_arithmetic_eq_lem_22340 (S.w d) u 1 + core_arithmetic_eq_lem_22340 (S.w d) u 2 + core_arithmetic_eq_lem_22340 (S.w d) u 3 = 0 := by
    rw [add_assoc (core_arithmetic_eq_lem_22340 (S.w d) u 0 + core_arithmetic_eq_lem_22340 (S.w d) u 1), h_step_hyp_26216, h_le_hyp_3828, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = norm_le_lem (S.w d) b →
      MatrixLinearNs2836 D (S.w d) (S.δ d) b Θ →
      S.polynomial_rings_lt_lem_158 (b 0 + b 1) < S.polynomial_rings_lt_lem_158 (b 3) ∧
      S.polynomial_rings_lt_lem_158 (b 0 * b 1 * artinGaloisDef_26 D (b 0 / b 1) ^ 7) < S.polynomial_rings_lt_lem_158 (b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7) ∧
      S.polynomial_rings_lt_lem_158 (b 2 * b 3 * artinGaloisDef_26 D (b 2 / b 3) ^ 7) < S.polynomial_rings_lt_lem_158 (b 1 * b 3 * artinGaloisDef_26 D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs matrix_linear_le_lem_662 h3 hH
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938, -, -⟩ := hH h3
    have h_step_hyp_9938 : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact coeff_ne_zero_of_val_lem j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ combinatorics_graph_le_lem_888 (S.w d) b 1
    have h_eq_hyp_2988 := mono_ne_zero_lem_6 c1
    have h_le_hyp_13938 := mono_ne_zero_lem_6 c2
    have h_eq_hyp_6766 := mono_ne_zero_lem_6 matrix_linear_eq_lem_12938
    simp only [map_pow, map_mul, map_div₀, mono_ne_zero_lem_6.map_max,
      mono_abs_eq_lem_8 Θ h_step_hyp_15772, combinatorics_graph_eq_lem_5122] at h_eq_hyp_2988 h_le_hyp_13938 h_eq_hyp_6766
    exact combinatorics_graph_prop_lem_1022 D S.polynomial_rings_lt_lem_158 b Θ hbs (h_step_hyp_9938 0) (h_step_hyp_9938 1) (h_step_hyp_9938 3) hl
      (combinatorics_graph_le_lem_60 S d matrix_linear_le_lem_662) (combinatorics_graph_le_lem_60 S d h13) core_arithmetic_exists_lem_718 hΘ h2
      (by simpa only [map_div₀] using h_eq_hyp_2988) (by simpa only [map_pow, map_mul, map_div₀] using h_le_hyp_13938)
      (by simpa only [map_pow, map_mul, map_div₀] using h_eq_hyp_6766)
  rcases le_total (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 1)) (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 3)) with hc | hc
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := key (core_arithmetic_eq_lem_22340 (S.w d) u) core_arithmetic_prop_lem_2620 val_fld_1682 hsum' h_step_hyp_24466
      (by rw [combinatorics_graph_eq_lem_1758 (S.w d) _ h_step_hyp_24466 h_step_hyp_42376, max_eq_right hc]) (h_le_hyp_1782)
    obtain ⟨i, hi⟩ := core_arithmetic_prop_lem_2620 1
    obtain ⟨j, hj⟩ := core_arithmetic_prop_lem_2620 3
    refine ⟨?_, ?_⟩
    · rw [← h_step_hyp_26216]
      exact lt_of_lt_of_le linear_recurrence_eq_lem_486 (hj ▸ combinatorics_graph_le_lem_888 S.polynomial_rings_lt_lem_158 u j)
    · apply combinatorics_graph_lt_lem_188 D S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem i j
      · rw [← (hP S.polynomial_rings_lt_lem_158).1, ← hi, ← hj]
        exact linear_recurrence_eq_lem_500
      · rw [← (hP S.polynomial_rings_lt_lem_158).2, ← hi, ← hj]
        exact linear_recurrence_eq_lem_320
  · have hnA : norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) =
        max (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 3)) (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 1)) :=
      combinatorics_graph_eq_lem_1758 (S.w d) (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) h_step_hyp_42376 h_step_hyp_24466
    have hbu : ∀ i, ∃ j, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact core_arithmetic_prop_lem_2620 2
      · exact core_arithmetic_prop_lem_2620 3
      · exact core_arithmetic_prop_lem_2620 0
      · exact core_arithmetic_prop_lem_2620 1
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := key (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) hbu polynomial_rings_mem_of_mvpoly_poly_lem_170
      (by
        change core_arithmetic_eq_lem_22340 (S.w d) u 2 + core_arithmetic_eq_lem_22340 (S.w d) u 3 + core_arithmetic_eq_lem_22340 (S.w d) u 0 + core_arithmetic_eq_lem_22340 (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      h_step_hyp_42376 (by rw [hnA, max_eq_right hc]; rfl) h_step_hyp_49376
    change S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 2 + core_arithmetic_eq_lem_22340 (S.w d) u 3) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 1) at linear_recurrence_eq_lem_486
    change S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 2 * core_arithmetic_eq_lem_22340 (S.w d) u 3 * artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 (S.w d) u 2 / core_arithmetic_eq_lem_22340 (S.w d) u 3) ^ 7) <
      S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 3 * core_arithmetic_eq_lem_22340 (S.w d) u 1 * artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 (S.w d) u 3 / core_arithmetic_eq_lem_22340 (S.w d) u 1) ^ 7) at linear_recurrence_eq_lem_500
    change S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 0 * core_arithmetic_eq_lem_22340 (S.w d) u 1 * artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 (S.w d) u 0 / core_arithmetic_eq_lem_22340 (S.w d) u 1) ^ 7) <
      S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 3 * core_arithmetic_eq_lem_22340 (S.w d) u 1 * artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 (S.w d) u 3 / core_arithmetic_eq_lem_22340 (S.w d) u 1) ^ 7) at linear_recurrence_eq_lem_320
    obtain ⟨i, hi⟩ := core_arithmetic_prop_lem_2620 3
    obtain ⟨j, hj⟩ := core_arithmetic_prop_lem_2620 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(core_arithmetic_eq_lem_22340 (S.w d) u 2 + core_arithmetic_eq_lem_22340 (S.w d) u 3) := by
        rw [h_le_hyp_3828]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le linear_recurrence_eq_lem_486 (hj ▸ combinatorics_graph_le_lem_888 S.polynomial_rings_lt_lem_158 u j)
    · apply combinatorics_graph_lt_lem_188 D S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem i j
      · rw [← (hP S.polynomial_rings_lt_lem_158).1, ← hi, ← hj]
        exact linear_recurrence_eq_lem_320
      · rw [← (hP S.polynomial_rings_lt_lem_158).2, ← hi, ← hj]
        exact linear_recurrence_eq_lem_500

theorem combinatorics_graph_exists_lem_416 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem (C.S y).polynomial_rings_lt_lem_158 u ∧ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_step_hyp_55496.eq
    rwa [Fin.sum_univ_four] at this
  exact combinatorics_graph_lt_lem_478 u hsum h_step_hyp_55496.ne (C.S y) d L Θ hL hΘ h_step_hyp_15772 h2 h1

theorem combinatorics_graph_eq_lem_1002 (c : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem combinatorics_graph_eq_zero_lem_8 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_1002]
  rw [combinatorics_graph_eq_lem_1002] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem abs_eq_zero_lem_268 {x : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, combinatorics_graph_eq_lem_1002]; simp
  | succ n ih => rw [pow_succ]; exact combinatorics_graph_eq_zero_lem_8 ih hx

theorem abs_eq_zero_lem_412 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem combinatorics_graph_lt_lem_128 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) : S.polynomial_rings_lt_lem_158 2 < 1 := by
  have := S.small
  simpa using this

theorem combinatorics_graph_le_lem_1826 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : IsPolynomialRingsIffPred48 M = 0)
    (h : S.w d g ≤ M) : S.polynomial_rings_lt_lem_158 g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have prop_fld_1538 : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply combinatorics_graph_le_lem_2856 ((Valuation.ne_zero_iff _).2 hg) prop_fld_1538 (S.prop_fld_810 g) hM
  rw [← S.size d g]
  exact combinatorics_graph_ne_zero_lem_312 hgd h

theorem combinatorics_graph_le_lem_1594 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : IsPolynomialRingsIffPred48 M = 0)
    (h : M ≤ S.w d g) : M ≤ S.polynomial_rings_lt_lem_158 g := by
  by_cases prop_fld_1538 : M = 0
  · rw [prop_fld_1538]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    prop_fld_1538 (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply combinatorics_graph_le_lem_2856 prop_fld_1538 ((Valuation.ne_zero_iff _).2 hg) hM (S.prop_fld_810 g)
  rw [← S.size d g]
  exact combinatorics_graph_ne_zero_lem_312 prop_fld_1538 h

theorem combinatorics_graph_eq_lem_4842 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : IsPolynomialRingsIffPred48 M = 0)
    (h : S.w d g = M) : S.polynomial_rings_lt_lem_158 g = M :=
  le_antisymm (combinatorics_graph_le_lem_1826 S d hM h.le) (combinatorics_graph_le_lem_1594 S d hM h.ge)

theorem combinatorics_graph_eq_lem_5050 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (combinatorics_graph_eq_lem_4842 S d h rfl).symm

theorem combinatorics_graph_eq_lem_5402 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_le_lem w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [norm_le_lem, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem combinatorics_graph_lt_lem_178 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    core_arithmetic_eq_lem_22340 w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    core_arithmetic_eq_lem_22340 w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    core_arithmetic_eq_lem_22340 w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem combinatorics_graph_eq_lem_2432 {F : Type} (a : Fin 4 → F) :
    core_arithmetic_prop_lem_170 a 0 = a 2 ∧ core_arithmetic_prop_lem_170 a 1 = a 3 ∧ core_arithmetic_prop_lem_170 a 2 = a 0 ∧ core_arithmetic_prop_lem_170 a 3 = a 1 := by
  simp [core_arithmetic_prop_lem_170]

theorem combinatorics_graph_eq_lem_226 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(combinatorics_graph_lt_lem_178 w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem combinatorics_graph_eq_lem_1366 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(combinatorics_graph_lt_lem_178 w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem combinatorics_graph_le_lem_2936 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w u 0) ≤ w (core_arithmetic_eq_lem_22340 w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := combinatorics_graph_lt_lem_178 w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem combinatorics_graph_le_lem_3176 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w u 2) ≤ w (core_arithmetic_eq_lem_22340 w u 3) := by
  obtain ⟨-, -, e2, matrix_linear_eq_lem_9940⟩ := combinatorics_graph_lt_lem_178 w u
  rw [e2, matrix_linear_eq_lem_9940]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem combinatorics_graph_eq_lem_2348 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1 = u 0 + u 1 ∧ core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, matrix_linear_eq_lem_9940⟩ := combinatorics_graph_lt_lem_178 w u
  rw [e0, e1, e2, matrix_linear_eq_lem_9940]
  constructor <;> split_ifs <;> ring

theorem combinatorics_graph_ne_zero_lem_48 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (i : Fin 4) : core_arithmetic_eq_lem_22340 w u i ≠ 0 := by
  simp only [core_arithmetic_eq_lem_22340, Function.comp]
  exact coeff_ne_zero_of_val_lem _

theorem combinatorics_graph_eq_lem_788 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_eq_lem_22340 w u) = max (w (core_arithmetic_eq_lem_22340 w u 1)) (w (core_arithmetic_eq_lem_22340 w u 3)) ∧
    norm_le_lem w (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)) = max (w (core_arithmetic_eq_lem_22340 w u 3)) (w (core_arithmetic_eq_lem_22340 w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := combinatorics_graph_eq_lem_2432 (core_arithmetic_eq_lem_22340 w u)
  rw [combinatorics_graph_eq_lem_5402, combinatorics_graph_eq_lem_5402, a0, a1, a2, a3,
    max_eq_right (combinatorics_graph_le_lem_2936 w u), max_eq_right (combinatorics_graph_le_lem_3176 w u)]
  exact ⟨rfl, rfl⟩

theorem combinatorics_graph_eq_lem_4758 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 1) = max (S.polynomial_rings_lt_lem_158 (u 0)) (S.polynomial_rings_lt_lem_158 (u 1)) ∧
    S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 (S.w d) u 3) = max (S.polynomial_rings_lt_lem_158 (u 2)) (S.polynomial_rings_lt_lem_158 (u 3)) := by
  obtain ⟨-, e1, -, matrix_linear_eq_lem_9940⟩ := combinatorics_graph_lt_lem_178 (S.w d) u
  rw [e1, matrix_linear_eq_lem_9940]
  constructor
  · split_ifs with h
    · exact (max_eq_left (combinatorics_graph_le_lem_60 S d h.le)).symm
    · exact (max_eq_right (combinatorics_graph_le_lem_60 S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (combinatorics_graph_le_lem_60 S d h.le)).symm
    · exact (max_eq_right (combinatorics_graph_le_lem_60 S d (not_lt.1 h))).symm

theorem combinatorics_graph_eq_lem_5506 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_prop_lem_744 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (hL : L ≠ 0) (h_lt_hyp_576 : IsPolynomialRingsIffPred48 L = 0) (h2 : Θ ≤ S.polynomial_rings_lt_lem_158 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < norm_le_lem (S.w d) a)
    (hH : MatrixLinearNs2836 D (S.w d) (S.δ d) a Θ) (val_fld_4140 : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 (a 0) = S.polynomial_rings_lt_lem_158 (a 1)) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have h_step_hyp_31388 : S.w d (a 3) = norm_le_lem (S.w d) a := by
    rw [combinatorics_graph_eq_lem_5402] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, -⟩ := hH h_step_hyp_31388
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := combinatorics_graph_lt_lem_128 S
  have h_le_hyp_10286 : Θ ≤ 1 := h2.trans polynomial_rings_eq_of_mvpoly_poly_lem_560.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have hb : S.w d (a 0 / a 1 * artinGaloisDef_970 D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine matrix_linear_eq_lem_12938.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right h_le_hyp_10286 _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, combinatorics_graph_eq_lem_5050]
      exact pow_le_pow_left' h2 7
  have h0 := combinatorics_graph_le_lem_60 S d hb
  have h_le_hyp_11608 : S.polynomial_rings_lt_lem_158 (lam D a) = L := combinatorics_graph_eq_lem_4842 S d h_lt_hyp_576 val_fld_4140
  have hq : S.polynomial_rings_lt_lem_158 (a 0 / a 1) = 1 := by
    rw [map_div₀, h_exists_hyp_8, div_self ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, artinGaloisDef_970, map_div₀, h_le_hyp_11608] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 polynomial_rings_eq_of_mvpoly_poly_lem_560)

theorem combinatorics_graph_eq_lem_836 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = -artinGaloisDef_26 D (h / g) := by
  rw [combinatorics_graph_eq_lem_5506 hg hh, combinatorics_graph_eq_lem_5506 hh hg]
  ring

theorem combinatorics_graph_lt_lem_576 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_lt_hyp_576 : IsPolynomialRingsIffPred48 L = 0)
    (h2 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1 / core_arithmetic_eq_lem_22340 (S.w d) u 1)) < L ∧
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3 / core_arithmetic_eq_lem_22340 (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, h_step_hyp_60686, h_analytic_hyp_18⟩ := h1
  have h_step_hyp_9938 := combinatorics_graph_ne_zero_lem_48 (S.w d) u coeff_ne_zero_of_val_lem
  obtain ⟨hb01, h_step_hyp_55124⟩ := combinatorics_graph_eq_lem_2348 (S.w d) u
  obtain ⟨hnb, hna⟩ := combinatorics_graph_eq_lem_788 (S.w d) u
  have h_eq_hyp_2426 : norm_le_lem (S.w d) u = max (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 1)) (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 3)) := by
    rw [combinatorics_graph_eq_lem_5402, combinatorics_graph_eq_lem_226, combinatorics_graph_eq_lem_1366]
  obtain ⟨c0, c1, c2, matrix_linear_eq_lem_12938⟩ := combinatorics_graph_lt_lem_178 S.polynomial_rings_lt_lem_158 u
  obtain ⟨e0, e1, e2, matrix_linear_eq_lem_9940⟩ := combinatorics_graph_lt_lem_178 (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := combinatorics_graph_eq_lem_2432 (core_arithmetic_eq_lem_22340 (S.w d) u)
  have hom1 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (coeff_ne_zero_of_val_lem 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (combinatorics_graph_le_lem_60 S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := combinatorics_graph_prop_lem_744 S d (core_arithmetic_eq_lem_22340 (S.w d) u) L Θ h_step_hyp_9938 hL h_lt_hyp_576 h2
        (combinatorics_graph_le_lem_3176 (S.w d) u) (by rw [hb01, hnb, ← h_eq_hyp_2426]; exact hs) h_step_hyp_60686 hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (combinatorics_graph_le_lem_60 S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (coeff_ne_zero_of_val_lem 1), hom1, Valuation.map_zero]; exact hpos
  · rw [matrix_linear_eq_lem_12938, matrix_linear_eq_lem_9940]
    by_cases h0 : S.polynomial_rings_lt_lem_158 (u 3) < S.polynomial_rings_lt_lem_158 (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (coeff_ne_zero_of_val_lem 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (combinatorics_graph_le_lem_60 S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ h_step_hyp_9938 2
        · exact a1 ▸ h_step_hyp_9938 3
        · exact a2 ▸ h_step_hyp_9938 0
        · exact a3 ▸ h_step_hyp_9938 1
      have val_fld_4140 : S.w d (lam D (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, combinatorics_graph_eq_lem_836 (h_step_hyp_9938 3) (h_step_hyp_9938 1), Valuation.map_neg]
      have ht := combinatorics_graph_prop_lem_744 S d (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) L Θ hane hL h_lt_hyp_576 h2
        (by rw [a2, a3]; exact combinatorics_graph_le_lem_2936 (S.w d) u)
        (by rw [a0, a1, h_step_hyp_55124, hsum, Valuation.map_neg, hna, max_comm, ← h_eq_hyp_2426]; exact hs) h_analytic_hyp_18 val_fld_4140
        (by rw [a0, a1, e2, matrix_linear_eq_lem_9940, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, matrix_linear_eq_lem_9940, if_pos hd, if_pos hd]
            exact le_antisymm (combinatorics_graph_le_lem_60 S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, matrix_linear_eq_lem_9940, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (coeff_ne_zero_of_val_lem 3), hom1, Valuation.map_zero]; exact hpos

theorem combinatorics_graph_eq_lem_4802 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_lt_hyp_576 : IsPolynomialRingsIffPred48 L = 0)
    (h2 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) = L := by
  obtain ⟨hx, hy⟩ := combinatorics_graph_lt_lem_576 S d u L Θ coeff_ne_zero_of_val_lem hsum hL h_lt_hyp_576 h2 h1
  have hlb : S.polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (S.w d) u)) = L := combinatorics_graph_eq_lem_4842 S d h_lt_hyp_576 h1.1
  have h_step_hyp_9938 := combinatorics_graph_ne_zero_lem_48 (S.w d) u coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_144 := combinatorics_graph_ne_zero_lem_48 S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem
  have key : lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) = lam D (core_arithmetic_eq_lem_22340 (S.w d) u) +
      (artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1 / core_arithmetic_eq_lem_22340 (S.w d) u 1) - artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3 / core_arithmetic_eq_lem_22340 (S.w d) u 3)) := by
    simp only [lam]
    rw [combinatorics_graph_eq_lem_5506 (h_ne_zero_hyp_144 1) (h_ne_zero_hyp_144 3), combinatorics_graph_eq_lem_5506 (h_step_hyp_9938 1) (h_step_hyp_9938 3),
      combinatorics_graph_eq_lem_5506 (h_ne_zero_hyp_144 1) (h_step_hyp_9938 1), combinatorics_graph_eq_lem_5506 (h_ne_zero_hyp_144 3) (h_step_hyp_9938 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem combinatorics_graph_prop_lem_1088 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (x1 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_1694 h_val_hyp_172 : F) (Θ : Γ)
    (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0) (h2 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (hx3 : core_arithmetic_le_lem_5916 ≠ 0) (e1 : S.polynomial_rings_lt_lem_158 x1 = S.polynomial_rings_lt_lem_158 core_arithmetic_le_lem_1694)
    (matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 core_arithmetic_le_lem_5916 = S.polynomial_rings_lt_lem_158 h_val_hyp_172) (hd : S.w d h_val_hyp_172 = max (S.w d core_arithmetic_le_lem_1694) (S.w d h_val_hyp_172) → Θ ≤ S.w d (core_arithmetic_le_lem_1694 / h_val_hyp_172))
    (hc : S.polynomial_rings_lt_lem_158 core_arithmetic_le_lem_5916 = max (S.polynomial_rings_lt_lem_158 x1) (S.polynomial_rings_lt_lem_158 core_arithmetic_le_lem_5916)) : Θ ≤ S.polynomial_rings_lt_lem_158 (x1 / core_arithmetic_le_lem_5916) := by
  rcases lt_or_ge (S.w d h_val_hyp_172) (S.w d core_arithmetic_le_lem_1694) with h | h
  · have h' := combinatorics_graph_le_lem_60 S d h.le
    have heq : S.polynomial_rings_lt_lem_158 x1 = S.polynomial_rings_lt_lem_158 core_arithmetic_le_lem_5916 :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, matrix_linear_eq_lem_9940]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (combinatorics_graph_lt_lem_128 S).le
  · have := combinatorics_graph_le_lem_1594 S d h_step_hyp_15772 (hd (max_eq_right h).symm)
    rw [map_div₀, e1, matrix_linear_eq_lem_9940, ← map_div₀]
    exact this

theorem combinatorics_graph_le_lem_1916 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : IsPolynomialRingsIffPred48 M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.polynomial_rings_lt_lem_158 t = S.polynomial_rings_lt_lem_158 s) (hr : S.polynomial_rings_lt_lem_158 x = S.polynomial_rings_lt_lem_158 r) :
    S.polynomial_rings_lt_lem_158 (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact combinatorics_graph_le_lem_1826 S d hM (by rw [map_pow]; exact hd)

theorem combinatorics_graph_le_lem_314 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0)
    (h2 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)], S.polynomial_rings_lt_lem_158 (b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 b →
      Θ ≤ S.polynomial_rings_lt_lem_158 (b 1 / b 3) ∧ S.polynomial_rings_lt_lem_158 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, h_step_hyp_60686, h_analytic_hyp_18⟩ := h1
  have h_ne_zero_hyp_144 := combinatorics_graph_ne_zero_lem_48 S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem
  obtain ⟨h_le_hyp_6492, h_le_hyp_9020⟩ := combinatorics_graph_eq_lem_2348 S.polynomial_rings_lt_lem_158 u
  obtain ⟨hb01, h_step_hyp_55124⟩ := combinatorics_graph_eq_lem_2348 (S.w d) u
  obtain ⟨hnb, hna⟩ := combinatorics_graph_eq_lem_788 (S.w d) u
  obtain ⟨hnc, hnca⟩ := combinatorics_graph_eq_lem_788 S.polynomial_rings_lt_lem_158 u
  obtain ⟨a0, a1, a2, a3⟩ := combinatorics_graph_eq_lem_2432 (core_arithmetic_eq_lem_22340 (S.w d) u)
  obtain ⟨linear_recurrence_eq_lem_96, f1, f2, linear_recurrence_eq_lem_228⟩ := combinatorics_graph_eq_lem_2432 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)
  obtain ⟨g1, coreArithmeticDef_2204⟩ := combinatorics_graph_eq_lem_4758 S d u
  have linear_recurrence_eq_lem_486 := combinatorics_graph_eq_lem_226 S.polynomial_rings_lt_lem_158 u
  have linear_recurrence_eq_lem_320 := combinatorics_graph_eq_lem_1366 S.polynomial_rings_lt_lem_158 u
  have hM : IsPolynomialRingsIffPred48 (max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    abs_eq_zero_lem_412 (combinatorics_graph_eq_zero_lem_8 (abs_eq_zero_lem_268 (S.prop_fld_810 2) 7)
      (abs_eq_zero_lem_268 h_step_hyp_15772 4)) (abs_eq_zero_lem_268 h_step_hyp_15772 7)
  have h23 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) = S.polynomial_rings_lt_lem_158 (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have h_eq_hyp_2426 : norm_le_lem S.polynomial_rings_lt_lem_158 u = max (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1)) (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3)) := by
    rw [combinatorics_graph_eq_lem_5402, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320]
  have hD : ∃ s r : F, S.polynomial_rings_lt_lem_158 s = S.polynomial_rings_lt_lem_158 (u 0 + u 1) ∧ S.polynomial_rings_lt_lem_158 r = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧
      S.w d (s / r) ^ 7 ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← combinatorics_graph_eq_lem_5050 S d]
    rcases le_total (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 1)) (S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (h_step_hyp_60686 (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := combinatorics_graph_le_lem_60 S d h
      rw [h_eq_hyp_2426, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320, ← g1, ← coreArithmeticDef_2204, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, h_step_hyp_55124, h23], ?_, (h_analytic_hyp_18 (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := combinatorics_graph_le_lem_60 S d h
      rw [a3, h_eq_hyp_2426, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320, ← g1, ← coreArithmeticDef_2204, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb h_mem_hyp_4052
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, combinatorics_graph_le_lem_1916 S d s r _ _ _ hM hsr (by rw [h_le_hyp_6492, hs])
      (by rw [h_mem_hyp_4052, hr, hnc, h_eq_hyp_2426])⟩
    refine combinatorics_graph_prop_lem_1088 S d _ _ (core_arithmetic_eq_lem_22340 (S.w d) u 1) (core_arithmetic_eq_lem_22340 (S.w d) u 3) Θ h_step_hyp_15772 h2 (h_ne_zero_hyp_144 3)
      (by rw [linear_recurrence_eq_lem_486, g1]) (by rw [linear_recurrence_eq_lem_320, coreArithmeticDef_2204]) (fun h => (h_step_hyp_60686 (by rw [hnb]; exact h)).1) (h_mem_hyp_4052.trans hnc)
  · refine ⟨?_, combinatorics_graph_le_lem_1916 S d s r _ _ _ hM hsr (by rw [linear_recurrence_eq_lem_96, f1, h_le_hyp_9020, h23, hs])
      (by rw [h_mem_hyp_4052, hr, hnca, h_eq_hyp_2426]; exact max_comm _ _)⟩
    rw [f1, linear_recurrence_eq_lem_228]
    refine combinatorics_graph_prop_lem_1088 S d _ _ (core_arithmetic_eq_lem_22340 (S.w d) u 3) (core_arithmetic_eq_lem_22340 (S.w d) u 1) Θ h_step_hyp_15772 h2 (h_ne_zero_hyp_144 1)
      (by rw [linear_recurrence_eq_lem_320, coreArithmeticDef_2204]) (by rw [linear_recurrence_eq_lem_486, g1])
      (fun h => by have := (h_analytic_hyp_18 (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := h_mem_hyp_4052.trans hnca; rwa [linear_recurrence_eq_lem_228] at h)

theorem combinatorics_graph_exists_lem_440 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) = L ∧
      ∀ b ∈ [core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)], (C.S y).polynomial_rings_lt_lem_158 (b 3) = norm_le_lem (C.S y).polynomial_rings_lt_lem_158 b →
        Θ ≤ (C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3) ∧ (C.S y).polynomial_rings_lt_lem_158 ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := h_step_hyp_55496.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨combinatorics_graph_eq_lem_4802 (C.S y) d u L Θ h_step_hyp_55496.ne hsum hL h_lt_hyp_576 h2 h1,
    combinatorics_graph_le_lem_314 (C.S y) d u L Θ h_step_hyp_55496.ne hsum h_step_hyp_15772 h2 h1⟩

def combinatoricsGraphDef_144 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem combinatorics_graph_eq_lem_3102 {γ : Γ} (h : γ ≠ 0) :
    combinatoricsGraphDef_144 γ =
      ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold combinatoricsGraphDef_144 matrixLinearDef_900
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem mono_ne_zero_lem_2 : Monotone combinatoricsGraphDef_144 := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := combinatorics_graph_ne_zero_lem_312 ha hab
  rw [combinatorics_graph_eq_lem_3102 ha, combinatorics_graph_eq_lem_3102 hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem combinatorics_graph_eq_zero_lem_608 {γ : Γ} (h : IsPolynomialRingsIffPred48 γ = 0) : combinatoricsGraphDef_144 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [combinatorics_graph_eq_lem_3102 h0]
  unfold matrixLinearDef_900
  unfold IsPolynomialRingsIffPred48 at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem combinatorics_graph_eq_lem_3202 (a b : Γ) :
    combinatoricsGraphDef_144 (max a b) = max (combinatoricsGraphDef_144 a) (combinatoricsGraphDef_144 b) :=
  mono_ne_zero_lem_2.map_max

theorem combinatorics_graph_eq_lem_5440 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) :
    combinatoricsGraphDef_144 (S.w d g) = S.polynomial_rings_lt_lem_158 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← combinatorics_graph_eq_zero_lem_608 (S.prop_fld_810 g), combinatorics_graph_eq_lem_3102 h1,
    combinatorics_graph_eq_lem_3102 h2, S.size]

theorem combinatorics_graph_eq_lem_2936 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_1204 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (b / a) = -artinGaloisDef_26 D (a / b) := by
  rw [combinatorics_graph_eq_lem_2936 D hb ha, combinatorics_graph_eq_lem_2936 D ha hb]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_132 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (core_arithmetic_prop_lem_170 x) = -lam D x := by
  unfold lam
  exact combinatorics_graph_eq_lem_1204 D h1 h3

theorem combinatorics_graph_lt_lem_232 {F : Type} (x : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 x) = x := by
  funext i
  fin_cases i <;> rfl

theorem combinatorics_graph_eq_lem_494 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [core_arithmetic_eq_lem_22340, core_arithmetic_prop_lem_170, h1, h2, swap_apply_def]

theorem combinatorics_graph_eq_lem_4254 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    norm_le_lem w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem combinatorics_graph_eq_lem_5376 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (v ∘ σ) = norm_le_lem w v := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_3802 {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_eq_lem_22340 w' v) = norm_le_lem w v := by
  unfold core_arithmetic_eq_lem_22340
  rw [← Equiv.Perm.coe_mul]
  exact combinatorics_graph_eq_lem_5376 w v _

theorem combinatorics_graph_eq_lem_4894 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 v) = norm_le_lem w v := by
  rw [combinatorics_graph_eq_lem_4254, combinatorics_graph_eq_lem_4254]
  exact max_comm _ _

theorem combinatorics_graph_ne_zero_lem_8 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : core_arithmetic_eq_lem_22340 w v i ≠ 0 := by
  unfold core_arithmetic_eq_lem_22340
  exact h _

theorem combinatorics_graph_eq_lem_2984 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem combinatorics_graph_lt_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (combinatorics_graph_le_lem_60 S d (not_lt.1 hc)) (not_le.2 hgh)

theorem combinatorics_graph_eq_lem_1166 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = norm_le_lem (S.w d) v) : S.polynomial_rings_lt_lem_158 (v i) = norm_le_lem S.polynomial_rings_lt_lem_158 v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => combinatorics_graph_le_lem_60 S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem combinatorics_graph_lt_lem_292 {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (h_le_hyp_2356 : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have h_lt_hyp_556 : 0 < Θ := zero_lt_iff.2 hΘ
  have h_le_hyp_10286 : Θ < 1 := lt_of_le_of_lt h_le_hyp_2356 h2
  have h_le_hyp_15196 : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le h_lt_hyp_556 hX) 3
  apply max_lt
  · rw [div_lt_one₀ h_le_hyp_15196]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos h_lt_hyp_556 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) h_le_hyp_10286)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le h_le_hyp_10286 (by norm_num)

theorem combinatorics_graph_le_lem_1722 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0) (hH : MatrixLinearNs2836 D (S.w d) (S.δ d) b Θ) (h_mem_hyp_4052 : S.w d (b 3) = norm_le_lem (S.w d) b) :
    Θ ≤ S.polynomial_rings_lt_lem_158 (b 1 / b 3) ∧ S.polynomial_rings_lt_lem_158 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.polynomial_rings_lt_lem_158 (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 / S.polynomial_rings_lt_lem_158 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH h_mem_hyp_4052
  have hw := combinatorics_graph_eq_lem_5440 S d
  have h_ne_zero_hyp_1552 := combinatorics_graph_eq_zero_lem_608 h_step_hyp_15772
  refine ⟨?_, ?_, ?_⟩
  · have := mono_ne_zero_lem_2 h1
    rwa [h_ne_zero_hyp_1552, hw] at this
  · have := mono_ne_zero_lem_2 h2
    simp only [combinatorics_graph_eq_lem_3202, map_div₀, map_mul, map_pow, hw, h_ne_zero_hyp_1552] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := mono_ne_zero_lem_2 h3
    simp only [combinatorics_graph_eq_lem_3202, map_div₀, map_mul, map_pow, hw, h_ne_zero_hyp_1552] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem combinatorics_graph_le_lem_1376 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (h_exists_hyp_8 : w (b 0) = w (b 1))
    (val_fld_4140 : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ M := by
  unfold artinGaloisDef_970 lam at *
  simp only [h0, h1, h3] at h val_fld_4140
  have hx : artinGaloisDef_26 D (b 1 / b 0) = -artinGaloisDef_26 D (b 0 / b 1) := combinatorics_graph_eq_lem_1204 D (hb 0) (hb 1)
  have hxy : artinGaloisDef_26 D (b 0 / b 3) = artinGaloisDef_26 D (b 0 / b 1) + artinGaloisDef_26 D (b 1 / b 3) := by
    rw [combinatorics_graph_eq_lem_2936 D (hb 0) (hb 3), combinatorics_graph_eq_lem_2936 D (hb 0) (hb 1),
      combinatorics_graph_eq_lem_2936 D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at val_fld_4140
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_exists_hyp_8, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have h_le_hyp_1728 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_exists_hyp_8, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, h_le_hyp_1728, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize artinGaloisDef_26 D (b 0 / b 1) = x at h val_fld_4140 ⊢
  generalize artinGaloisDef_26 D (b 1 / b 3) = y at h val_fld_4140 ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 val_fld_4140)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem combinatorics_graph_eq_lem_3192 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (h_step_hyp_14018 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem combinatorics_graph_le_lem_2340 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * artinGaloisDef_970 D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (core_arithmetic_prop_lem_170 v 0 / core_arithmetic_prop_lem_170 v 1 * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 v) ^ 7) ≤ M := by
  have e0 : core_arithmetic_prop_lem_170 v 0 = v 2 := rfl
  have e1 : core_arithmetic_prop_lem_170 v 1 = v 3 := rfl
  have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 v 3 = v 1 := rfl
  have h_le_hyp_7358 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (core_arithmetic_eq_lem_15176 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self h_le_hyp_7358]
  have h_step_hyp_12084 : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self h_le_hyp_7358]
  have h_step_hyp_51156 : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self h_le_hyp_7358]
  unfold artinGaloisDef_970 lam at hA ⊢
  rw [e0, e1, matrix_linear_eq_lem_9940]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, h_step_hyp_51156, one_mul, map_pow]
  by_cases hl : artinGaloisDef_26 D (v 1 / v 3) = 0
  · rw [combinatorics_graph_eq_lem_1204 D (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : artinGaloisDef_26 D (v 2 / v 3) / artinGaloisDef_26 D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (artinGaloisDef_26 D (v 0 / v 1) / artinGaloisDef_26 D (v 1 / v 3)) := by
    have := core_arithmetic_eq_lem_15176 0
    have := core_arithmetic_eq_lem_15176 1
    have := core_arithmetic_eq_lem_15176 3
    have matrix_linear_eq_lem_4296 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [matrix_linear_eq_lem_4296]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have h_ne_zero_hyp_410 : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (core_arithmetic_eq_lem_15176 2) (core_arithmetic_eq_lem_15176 3)
    have h_step_hyp_14018 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold artinGaloisDef_26; rw [h, zero_div])
    rw [combinatorics_graph_eq_lem_1204 D (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3), he, h_ne_zero_hyp_410]
    unfold artinGaloisDef_26
    rw [hr]
    exact combinatorics_graph_eq_lem_3192 D _ _ (div_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1)) (div_ne_zero (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3)) hr0 h_step_hyp_14018
  have hT : w (artinGaloisDef_26 D (v 2 / v 3) / artinGaloisDef_26 D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (artinGaloisDef_26 D (v 0 / v 1) / artinGaloisDef_26 D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, h_step_hyp_51156, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, h_step_hyp_12084, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (artinGaloisDef_26 D (v 0 / v 1) / artinGaloisDef_26 D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem combinatorics_graph_prop_lem_178 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0)
    (h_le_hyp_2356 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (hc : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hd : S.w d (u 0 + u 1) < norm_le_lem (S.w d) u) (val_fld_4140 : lam D (core_arithmetic_eq_lem_22340 (S.w d) u) ≠ 0)
    (h_le_hyp_1782 : MatrixLinearNs2836 D (S.w d) (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) u) Θ)
    (h_step_hyp_49376 : MatrixLinearNs2836 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) Θ)
    (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) :
    S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 0 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1 * artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) ^ 7) ≤
      max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 / S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  have h_step_hyp_14074 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_step_hyp_51978 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [h_step_hyp_14074, Valuation.map_neg]; exact hc
  have h_step_hyp_47132 : S.w d (u 2 + u 3) < norm_le_lem (S.w d) u := by rw [h_step_hyp_14074, Valuation.map_neg]; exact hd
  rw [combinatorics_graph_eq_lem_3802] at h3
  have hn3 : ¬ S.polynomial_rings_lt_lem_158 (u 3) < S.polynomial_rings_lt_lem_158 (u 2) := by
    intro hlt
    have hs : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3 = u 2 := by
      unfold core_arithmetic_eq_lem_22340
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.polynomial_rings_lt_lem_158 (u 2 + u 3) = S.polynomial_rings_lt_lem_158 (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at h_step_hyp_51978
    exact lt_irrefl _ h_step_hyp_51978
  have h_step_hyp_42368 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3 = u 3 := by
    unfold core_arithmetic_eq_lem_22340
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [h_step_hyp_42368] at h3
  have h_le_hyp_7634 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) :=
    combinatorics_graph_eq_lem_2984 _ (by rw [add_comm, h3]; exact h_step_hyp_51978)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i)
  by_cases h_poly_hyp_102 : S.w d (u 3) = norm_le_lem (S.w d) u
  · have h_step_hyp_11814 : S.w d (u 2) = S.w d (u 3) :=
      combinatorics_graph_eq_lem_2984 _ (by rw [add_comm, h_poly_hyp_102]; exact h_step_hyp_47132)
    have h_not_hyp_124 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_step_hyp_11814]; exact lt_irrefl _
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (u 0)) (S.polynomial_rings_lt_lem_158 (u 1)) with matrix_linear_le_lem_662 | matrix_linear_le_lem_662 | matrix_linear_le_lem_662
    · have hn : ¬ S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0) := not_lt.2 matrix_linear_le_lem_662.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (combinatorics_graph_lt_lem_12 S d matrix_linear_le_lem_662).le
      have hsA : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by unfold core_arithmetic_eq_lem_22340; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : core_arithmetic_eq_lem_22340 (S.w d) u = u := by unfold core_arithmetic_eq_lem_22340; rw [if_neg hnd, if_neg h_not_hyp_124]; rfl
      rw [hsB] at h_le_hyp_1782
      rw [hsA]
      exact (combinatorics_graph_le_lem_1722 S d u Θ h_step_hyp_15772 h_le_hyp_1782 h_poly_hyp_102).2.2
    · have hn : ¬ S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0) := by rw [matrix_linear_le_lem_662]; exact lt_irrefl _
      have hsA : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by unfold core_arithmetic_eq_lem_22340; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : core_arithmetic_eq_lem_22340 (S.w d) u = u ∘ swap 0 1 :=     by unfold core_arithmetic_eq_lem_22340; rw [if_pos hb, if_neg h_not_hyp_124]; rfl
        rw [hsB] at h_le_hyp_1782 val_fld_4140
        have h_mem_hyp_4052 : S.w d ((u ∘ swap 0 1) 3) = norm_le_lem  (S.w d) (u ∘ swap 0 1) := by
          rw [combinatorics_graph_eq_lem_5376]
          simpa [swap_apply_def] using h_poly_hyp_102
        obtain ⟨c1, -, matrix_linear_eq_lem_12938⟩ := combinatorics_graph_le_lem_1722                 S d _ Θ h_step_hyp_15772 h_le_hyp_1782 h_mem_hyp_4052
        have hX : S.polynomial_rings_lt_lem_158 ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.polynomial_rings_lt_lem_158 (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, matrix_linear_le_lem_662]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 matrix_linear_eq_lem_12938
        exact combinatorics_graph_le_lem_1376 D S.polynomial_rings_lt_lem_158 u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) coeff_ne_zero_of_val_lem matrix_linear_le_lem_662 val_fld_4140 (combinatorics_graph_lt_lem_292 hΘ h_le_hyp_2356 h2 c1) matrix_linear_eq_lem_12938
      · have hsB : core_arithmetic_eq_lem_22340 (S.w d) u = u := by unfold      core_arithmetic_eq_lem_22340; rw [if_neg hb, if_neg h_not_hyp_124]; rfl
        rw [hsB] at h_le_hyp_1782
        exact (combinatorics_graph_le_lem_1722 S d u Θ h_step_hyp_15772          h_le_hyp_1782             h_poly_hyp_102).2.2
    · have h_ne_hyp_312 : S.w d (u 1) < S.w d (u 0) := combinatorics_graph_lt_lem_12 S d matrix_linear_le_lem_662
      have hsA : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u ∘ swap 0 1 := by unfold core_arithmetic_eq_lem_22340; rw [if_pos matrix_linear_le_lem_662, if_neg hn3]; rfl
      have hsB : core_arithmetic_eq_lem_22340 (S.w d) u = u ∘ swap 0 1 := by unfold core_arithmetic_eq_lem_22340; rw [if_pos h_ne_hyp_312, if_neg h_not_hyp_124]; rfl
      rw [hsB] at h_le_hyp_1782
      rw [hsA]
      have h_mem_hyp_4052 : S.w d ((u ∘ swap 0 1) 3) = norm_le_lem (S.w d) (u ∘ swap 0 1) := by
        rw [combinatorics_graph_eq_lem_5376]
        simpa [swap_apply_def] using h_poly_hyp_102
      exact (combinatorics_graph_le_lem_1722 S d _ Θ h_step_hyp_15772 h_le_hyp_1782 h_mem_hyp_4052).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = norm_le_lem (S.w d) u := hi.symm
    have h_mem_hyp_3832 : S.w d (u 0) = norm_le_lem (S.w d) u ∧ S.w d (u 1) = norm_le_lem (S.w d) u := by
      fin_cases i
      · have h1 := combinatorics_graph_eq_lem_2984 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := combinatorics_graph_eq_lem_2984 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := combinatorics_graph_eq_lem_2984 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact h_step_hyp_47132)
        exact absurd (h1.trans hi') h_poly_hyp_102
      · exact absurd hi' h_poly_hyp_102
    have h_ne_zero_hyp_1368 : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_1166 S d u 0 h_mem_hyp_3832.1
    have hA1 : S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_1166 S d u 1 h_mem_hyp_3832.2
    have hn : ¬ S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0) := by rw [h_ne_zero_hyp_1368, hA1]; exact lt_irrefl _
    have hsA : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by unfold core_arithmetic_eq_lem_22340; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have h_step_hyp_42296 : S.polynomial_rings_lt_lem_158 (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have h_step_hyp_32490 : S.polynomial_rings_lt_lem_158 (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have h_step_hyp_32716 : S.polynomial_rings_lt_lem_158 (u 2 / u 1) = 1 := by rw [map_div₀, h_le_hyp_7634, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [h_mem_hyp_3832.1, h_mem_hyp_3832.2]; exact lt_irrefl _
    have key : S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u 0 / core_arithmetic_prop_lem_170 u 1 * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) ^ 7) ≤
        max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.polynomial_rings_lt_lem_158 ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : core_arithmetic_eq_lem_22340 (S.w d) u = u ∘ swap 2 3 := by unfold core_arithmetic_eq_lem_22340; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at h_step_hyp_49376 val_fld_4140
        have h_mem_hyp_4052 : S.w d (core_arithmetic_prop_lem_170 (u ∘ swap 2 3) 3) = norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 (u ∘ swap 2 3)) := by
          rw [combinatorics_graph_eq_lem_4894, combinatorics_graph_eq_lem_5376]
          simpa [core_arithmetic_prop_lem_170, swap_apply_def] using h_mem_hyp_3832.2
        obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := combinatorics_graph_le_lem_1722 S d            _ Θ h_step_hyp_15772 h_step_hyp_49376 h_mem_hyp_4052
        have e0 : core_arithmetic_prop_lem_170 (u ∘ swap 2 3) 0 = u 3 := by simp [core_arithmetic_prop_lem_170, swap_apply_def]
        have e1 : core_arithmetic_prop_lem_170 (u ∘ swap 2 3) 1 = u 2 := by simp [core_arithmetic_prop_lem_170, swap_apply_def]
        have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 (u ∘ swap 2 3) 3 = u 1 := by simp [core_arithmetic_prop_lem_170, swap_apply_def]
        rw [e0, e1, matrix_linear_eq_lem_9940, h_step_hyp_32716, one_pow, div_one] at matrix_linear_eq_lem_12938
        rw [e0, e1, matrix_linear_eq_lem_9940, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (core_arithmetic_prop_lem_170 (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [combinatorics_graph_eq_lem_132 D _ (by simpa                        [swap_apply_def] using coeff_ne_zero_of_val_lem 1)
            (by simpa [swap_apply_def] using coeff_ne_zero_of_val_lem 2)]
          exact neg_ne_zero.2 val_fld_4140
        have hM : max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := combinatorics_graph_lt_lem_292 (X := 1) hΘ h_le_hyp_2356              h2 (le_trans h_le_hyp_2356 h2.le)
          rwa [one_pow, div_one] at this
        exact combinatorics_graph_le_lem_1376 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u) (core_arithmetic_prop_lem_170     (u ∘ swap 2 3))
          (by simp [core_arithmetic_prop_lem_170, swap_apply_def]) (by simp [core_arithmetic_prop_lem_170, swap_apply_def])
          (by simp [core_arithmetic_prop_lem_170, swap_apply_def]) (fun j =>    by fin_cases j <;> exact coeff_ne_zero_of_val_lem _)
          (by simpa [core_arithmetic_prop_lem_170] using h_le_hyp_7634) hl' hM matrix_linear_eq_lem_12938
      · have hsB : core_arithmetic_eq_lem_22340 (S.w d) u = u := by unfold core_arithmetic_eq_lem_22340; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at h_step_hyp_49376
        have h_mem_hyp_4052 : S.w d (core_arithmetic_prop_lem_170 u 3) = norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 u) := by
          rw [combinatorics_graph_eq_lem_4894]
          exact h_mem_hyp_3832.2
        obtain ⟨-, c2, matrix_linear_eq_lem_12938⟩ := combinatorics_graph_le_lem_1722      S d _ Θ h_step_hyp_15772 h_step_hyp_49376 h_mem_hyp_4052
        have e1 : core_arithmetic_prop_lem_170 u 1 = u 3 := rfl
        have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 u 3 = u 1 := rfl
        have e0 : core_arithmetic_prop_lem_170 u 0 = u 2 := rfl
        rw [e1, matrix_linear_eq_lem_9940, h_step_hyp_42296, one_pow, div_one] at matrix_linear_eq_lem_12938
        rw [e0, e1, matrix_linear_eq_lem_9940] at c2
        exact ⟨matrix_linear_eq_lem_12938, c2⟩
    have core_arithmetic_eq_lem_15176 := combinatorics_graph_le_lem_2340 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact coeff_ne_zero_of_val_lem _)
      (show S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 1) by rw [h_le_hyp_7634, h3, hA1])
      (show S.polynomial_rings_lt_lem_158 (u 3) = S.polynomial_rings_lt_lem_158 (u 1) by rw [h3, hA1])
      (show S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) by rw [h_ne_zero_hyp_1368, hA1]) key.1 key.2
    rw [combinatorics_graph_lt_lem_232] at core_arithmetic_eq_lem_15176
    rw [h_step_hyp_32490, one_pow, div_one]
    exact core_arithmetic_eq_lem_15176

theorem combinatorics_graph_exists_lem_64 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)], (C.S y).polynomial_rings_lt_lem_158 (b 3) = norm_le_lem (C.S y).polynomial_rings_lt_lem_158 b →
        (C.S y).polynomial_rings_lt_lem_158 (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ max ((C.S y).polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 / (C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hE := combinatorics_graph_exists_lem_416 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  obtain ⟨h_eq_hyp_5348, h_diff_on_diff_hyp_6, h_le_hyp_1782, h_step_hyp_49376⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_step_hyp_55496.eq
    rwa [Fin.sum_univ_four] at this
  have coeff_ne_zero_of_val_lem := h_step_hyp_55496.ne
  have val_fld_4140 : lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← h_eq_hyp_5348, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact combinatorics_graph_prop_lem_178 (C.S y) d u Θ hsum coeff_ne_zero_of_val_lem hΘ h_step_hyp_15772 h2 hE.1 h_diff_on_diff_hyp_6 val_fld_4140 h_le_hyp_1782 h_step_hyp_49376 h3
  · have h_step_hyp_14074 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := combinatorics_graph_prop_lem_178 (C.S y) d                   (core_arithmetic_prop_lem_170 u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact coeff_ne_zero_of_val_lem _) hΘ h_step_hyp_15772 h2
      (by
        show (C.S y).polynomial_rings_lt_lem_158 (u 2 + u 3) < _
        rw [h_step_hyp_14074, Valuation.map_neg, combinatorics_graph_eq_lem_4894]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [h_step_hyp_14074, Valuation.map_neg, combinatorics_graph_eq_lem_4894]
        exact h_diff_on_diff_hyp_6)
      (by
        rw [combinatorics_graph_eq_lem_494, combinatorics_graph_eq_lem_132                       D _
          (combinatorics_graph_ne_zero_lem_8 _ u coeff_ne_zero_of_val_lem 1) (combinatorics_graph_ne_zero_lem_8         _ u coeff_ne_zero_of_val_lem 3)]
        exact neg_ne_zero.2 val_fld_4140)
      (by rw [combinatorics_graph_eq_lem_494]; exact                      h_step_hyp_49376)
      (by rw [combinatorics_graph_eq_lem_494, combinatorics_graph_lt_lem_232];                   exact h_le_hyp_1782)
      (by rw [combinatorics_graph_eq_lem_494]; exact                      h3)
    rw [combinatorics_graph_eq_lem_494] at hm
    exact hm

theorem combinatorics_graph_eq_zero_lem_572 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem combinatorics_graph_le_lem_754 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem combinatorics_graph_le_lem_1202 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : ConvexMeasureNs14 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have matrix_linear_eq_lem_9940 := h2 _ _ hx hy
  have matrix_linear_eq_lem_662 := combinatorics_graph_le_lem_754 h
  rw [hs, combinatorics_graph_eq_zero_lem_572 h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) matrix_linear_eq_lem_9940) matrix_linear_eq_lem_662
  rw [Valuation.map_neg]; exact e1

theorem combinatorics_graph_eq_lem_2094 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_548 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (artinGaloisDef_26 D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * artinGaloisDef_26 D k := by
    unfold symbol artinGaloisDef_26
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem combinatorics_graph_le_lem_3076 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (artinGaloisDef_26 D k) := by
  have e : symbol D δ 1 k = δ 1 * artinGaloisDef_26 D k := by
    unfold symbol artinGaloisDef_26
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (combinatorics_graph_le_lem_754 h) le_rfl

theorem combinatorics_graph_eq_lem_6012 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem combinatorics_graph_eq_zero_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem combinatorics_graph_le_lem_2758 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ' g k - combinatoricsGraphDef_306 D δ g k) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => core_arithmetic_exists_lem_718 (by rw [h, map_zero])
  have e : combinatoricsGraphDef_306 D δ' g k - combinatoricsGraphDef_306 D δ g k = ((δ' g - δ g - φ * D g) / g * artinGaloisDef_26 D k -
      (δ' k - δ k - φ * D k) / k * artinGaloisDef_26 D g) / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem combinatorics_graph_le_lem_1958 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) :
    w (mvpolyPolyDef_1070 D δ' v - mvpolyPolyDef_1070 D δ v) ≤ max 1 (w (artinGaloisDef_970 D v)) := by
  unfold mvpolyPolyDef_1070 artinGaloisDef_970 lam
  by_cases hl : artinGaloisDef_26 D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (artinGaloisDef_26 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (combinatorics_graph_le_lem_2758 D φ core_arithmetic_exists_lem_718 hc (div_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1))
    (div_ne_zero (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3))).trans (max_le ?_ ?_)
  · calc w (artinGaloisDef_26 D (v 0 / v 1)) = w (artinGaloisDef_26 D (v 0 / v 1)) / w (artinGaloisDef_26 D (v 1 / v 3)) *
          w (artinGaloisDef_26 D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (artinGaloisDef_26 D (v 1 / v 3)) = 1 * w (artinGaloisDef_26 D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem combinatorics_graph_le_lem_140 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    (v v' : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (artinGaloisDef_970 D v) < 1) : w (mvpolyPolyDef_1070 D δ v) ≤ max 1 (w (mvpolyPolyDef_1070 D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => core_arithmetic_exists_lem_718 (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have mvpolyPolyDef_862 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (core_arithmetic_eq_lem_15176 1)]
  unfold mvpolyPolyDef_1070 lam at ⊢
  unfold artinGaloisDef_970 lam at ht
  rw [eg, mvpolyPolyDef_862]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : artinGaloisDef_26 D k = 0
  · simp [hl]
  have hp : 0 < w (artinGaloisDef_26 D k) := (Valuation.pos_iff w).2 hl
  have hgk := combinatorics_graph_eq_lem_2094 D hg hk
  have core_arithmetic_eq_lem_3266 : w (artinGaloisDef_26 D g) < w (artinGaloisDef_26 D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have h_step_hyp_47592 : w (artinGaloisDef_26 D (g * k)) = w (artinGaloisDef_26 D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right core_arithmetic_eq_lem_3266
  have h_step_hyp_24508 : artinGaloisDef_26 D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at h_step_hyp_47592; exact hl ((Valuation.zero_iff w).1 h_step_hyp_47592.symm)
  have A1 := combinatorics_graph_le_lem_548 D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := combinatorics_graph_le_lem_3076 D h (g * k)
  have MatrixLinearNs2338 := combinatorics_graph_le_lem_548 D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [combinatorics_graph_eq_zero_lem_80, combinatorics_graph_eq_lem_6012 D δ k g] at MatrixLinearNs2338
  have coreArithmeticDef_222 : combinatoricsGraphDef_306 D δ g k + combinatoricsGraphDef_306 D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold combinatoricsGraphDef_306
    rw [combinatorics_graph_eq_lem_6012 D δ g (g * k)]
    ring
  have hE : w (combinatoricsGraphDef_306 D δ g k + combinatoricsGraphDef_306 D δ g⁻¹ (g * k)) ≤ w (artinGaloisDef_26 D k) := by
    rw [coreArithmeticDef_222, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (artinGaloisDef_26 D (g * k)) ≤ w 2 * w (artinGaloisDef_26 D k) := by rw [h_step_hyp_47592]
    have hc : w 2 * w (artinGaloisDef_26 D g) ≤ w 2 * w (artinGaloisDef_26 D k) := mul_le_mul' le_rfl core_arithmetic_eq_lem_3266.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (MatrixLinearNs2338.trans hc)
  have eq : combinatoricsGraphDef_306 D δ g k / artinGaloisDef_26 D k = (combinatoricsGraphDef_306 D δ g k + combinatoricsGraphDef_306 D δ g⁻¹ (g * k)) / artinGaloisDef_26 D k -
      combinatoricsGraphDef_306 D δ g⁻¹ (g * k) / artinGaloisDef_26 D (g * k) * (artinGaloisDef_26 D (g * k) / artinGaloisDef_26 D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (artinGaloisDef_26 D (g * k)), h_step_hyp_47592, div_self hp.ne', mul_one]

theorem combinatorics_graph_le_lem_2226 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (artinGaloisDef_970 D v) ≤ 1) :
    w (mvpolyPolyDef_1070 D δ v) ≤ max 1 (w (mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 v))) ∧
      w (mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 v)) ≤ max 1 (w (mvpolyPolyDef_1070 D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => core_arithmetic_exists_lem_718 (by rw [h, map_zero])
  have matrix_linear_eq_lem_13958 : mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_306 D δ (v 2 / v 3) (v 3 / v 1) / artinGaloisDef_26 D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (core_arithmetic_eq_lem_15176 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [core_arithmetic_eq_lem_15176 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3)
  have h_step_hyp_21172 : v 2 / v 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 2) (core_arithmetic_eq_lem_15176 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have matrix_linear_eq_lem_13028 := hw 2
  unfold artinGaloisDef_970 lam at ht
  rw [matrix_linear_eq_lem_13958]
  unfold mvpolyPolyDef_1070 lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at h_step_hyp_21172 matrix_linear_eq_lem_13028 hs' ht ⊢
  have h_step_hyp_40996 : artinGaloisDef_26 D y⁻¹ = -artinGaloisDef_26 D y := by
    have := combinatorics_graph_eq_lem_2094 D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : artinGaloisDef_26 D 1 = 0 := by unfold artinGaloisDef_26; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [h_step_hyp_40996]
  by_cases hl : artinGaloisDef_26 D y = 0
  · simp [hl]
  have hp : 0 < w (artinGaloisDef_26 D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := combinatorics_graph_eq_lem_2094 D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (artinGaloisDef_26 D x) ≤ w (artinGaloisDef_26 D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (artinGaloisDef_26 D z) ≤ w (artinGaloisDef_26 D y) := by
    have complexAnalyticDef_58 : artinGaloisDef_26 D z = -(x * artinGaloisDef_26 D x + y * artinGaloisDef_26 D y) / z := by
      unfold artinGaloisDef_26; field_simp; linear_combination hD
    rw [complexAnalyticDef_58, map_div₀, matrix_linear_eq_lem_13028, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have WittSubspaceNs1172 := combinatorics_graph_le_lem_548 D h hx0 (inv_ne_zero hy0) hy0
  have SchemesCurvesNs650 := combinatorics_graph_le_lem_548 D h hy0 (inv_ne_zero hy0) hy0
  have CoreArithmeticNs626 := combinatorics_graph_le_lem_548 D h hy0 (inv_ne_zero hy0) h_step_hyp_21172
  rw [mul_inv_cancel₀ hy0, combinatorics_graph_eq_zero_lem_80] at SchemesCurvesNs650
  rw [mul_inv_cancel₀ hy0] at CoreArithmeticNs626
  have S1 := combinatorics_graph_le_lem_3076 D h y
  have CoreArithmeticNs2740 := combinatorics_graph_le_lem_3076 D h z
  have ArtinGaloisNs1758 : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * artinGaloisDef_26 D y := by
    have h_coeff_ne_zero_hyp_14 : D x = -D y - D z := by linear_combination hD
    unfold symbol artinGaloisDef_26
    rw [h_coeff_ne_zero_hyp_14]
    field_simp
    ring
  have val_fld_3474 : w ((δ x + δ y + δ z) * artinGaloisDef_26 D y) ≤ w 2 * w (artinGaloisDef_26 D y) := by
    rw [map_mul]
    exact mul_le_mul' (combinatorics_graph_le_lem_1202 h hs' hx1.le hy1.le matrix_linear_eq_lem_13028.le) le_rfl
  have coreArithmeticDef_1016 : x * (combinatoricsGraphDef_306 D δ (x * y⁻¹) y / artinGaloisDef_26 D y) + z * (combinatoricsGraphDef_306 D δ z y⁻¹ / -artinGaloisDef_26 D y) =
      ((δ x + δ y + δ z) * artinGaloisDef_26 D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * artinGaloisDef_26 D y) := by
    rw [← ArtinGaloisNs1758]
    unfold combinatoricsGraphDef_306
    rw [combinatorics_graph_eq_lem_6012 D δ z y⁻¹, combinatorics_graph_eq_lem_6012 D δ y z]
    field_simp
    ring
  have hR : w (x * (combinatoricsGraphDef_306 D δ (x * y⁻¹) y / artinGaloisDef_26 D y) + z * (combinatoricsGraphDef_306 D δ z y⁻¹ / -artinGaloisDef_26 D y)) ≤ 1 := by
    rw [coreArithmeticDef_1016, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 core_arithmetic_exists_lem_718) hp),
      map_mul]
    have hb : w 2 * w (artinGaloisDef_26 D z) ≤ w 2 * w (artinGaloisDef_26 D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (artinGaloisDef_26 D y) → w (x * t) ≤ w 2 * w (artinGaloisDef_26 D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have h_norm_sum_le_hyp_2 : ∀ t, w t ≤ w 2 * w (artinGaloisDef_26 D y) → w (z * t) ≤ w 2 * w (artinGaloisDef_26 D y) := fun t ht' => by
      rw [map_mul, matrix_linear_eq_lem_13028, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le val_fld_3474
      (hxm _ WittSubspaceNs1172)) (hxm _ S1)) (hxm _ SchemesCurvesNs650)) (h_norm_sum_le_hyp_2 _ (CoreArithmeticNs2740.trans hb))) (h_norm_sum_le_hyp_2 _ (CoreArithmeticNs626.trans hb))
  constructor
  · have ex : combinatoricsGraphDef_306 D δ (x * y⁻¹) y / artinGaloisDef_26 D y = x⁻¹ * ((x * (combinatoricsGraphDef_306 D δ (x * y⁻¹) y / artinGaloisDef_26 D y) +
        z * (combinatoricsGraphDef_306 D δ z y⁻¹ / -artinGaloisDef_26 D y)) - z * (combinatoricsGraphDef_306 D δ z y⁻¹ / -artinGaloisDef_26 D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, matrix_linear_eq_lem_13028, one_mul]
  · have complexAnalyticDef_58 : combinatoricsGraphDef_306 D δ z y⁻¹ / -artinGaloisDef_26 D y = z⁻¹ * ((x * (combinatoricsGraphDef_306 D δ (x * y⁻¹) y / artinGaloisDef_26 D y) +
        z * (combinatoricsGraphDef_306 D δ z y⁻¹ / -artinGaloisDef_26 D y)) - x * (combinatoricsGraphDef_306 D δ (x * y⁻¹) y / artinGaloisDef_26 D y)) := by
      field_simp; ring
    rw [complexAnalyticDef_58, map_mul, map_inv₀, matrix_linear_eq_lem_13028, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem combinatorics_graph_eq_lem_3610 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  have := combinatorics_graph_eq_lem_2094 D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : artinGaloisDef_26 D 1 = 0 := by unfold artinGaloisDef_26; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem combinatorics_graph_le_lem_2700 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (ht : w (artinGaloisDef_970 D v) ≤ 1) (hd : w (mvpolyPolyDef_1070 D δ' v) ≤ 1) : w (mvpolyPolyDef_1070 D δ v) ≤ 1 := by
  have h1 := combinatorics_graph_le_lem_1958 D φ core_arithmetic_exists_lem_718 hc v core_arithmetic_eq_lem_15176
  rw [max_eq_left ht] at h1
  have e : mvpolyPolyDef_1070 D δ v = mvpolyPolyDef_1070 D δ' v - (mvpolyPolyDef_1070 D δ' v - mvpolyPolyDef_1070 D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem combinatorics_graph_le_lem_1644 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : ConvexMeasureNs14 2 w δ) (φ : F)
    (core_arithmetic_exists_lem_718 : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (artinGaloisDef_970 D v) < 1) (hd : w (mvpolyPolyDef_1070 D δ' v') ≤ 1) : w (mvpolyPolyDef_1070 D δ v) ≤ 1 := by
  by_cases hl : artinGaloisDef_26 D (v 1 / v 3) = 0
  · unfold mvpolyPolyDef_1070 lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (artinGaloisDef_26 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3)
  have core_arithmetic_eq_lem_3266 : w (artinGaloisDef_26 D (v 0 / v 1)) < w (artinGaloisDef_26 D (v 1 / v 3)) := by
    unfold artinGaloisDef_970 lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (artinGaloisDef_970 D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have mvpolyPolyDef_862 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (core_arithmetic_eq_lem_15176 1)]
    unfold artinGaloisDef_970 lam
    rw [eg, mvpolyPolyDef_862, combinatorics_graph_eq_lem_3610 D hg, combinatorics_graph_eq_lem_2094 D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right core_arithmetic_eq_lem_3266]
    exact (div_le_one₀ hp).2 core_arithmetic_eq_lem_3266.le
  have hj' := combinatorics_graph_le_lem_2700 D φ core_arithmetic_exists_lem_718 hc v' hv' ht' hd
  exact (combinatorics_graph_le_lem_140 D h core_arithmetic_exists_lem_718 v v' core_arithmetic_eq_lem_15176 h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem combinatorics_graph_le_lem_108 {a j diff_matrix_det_eq_lem t c : Γ} (hj : j ≤ max diff_matrix_det_eq_lem (max 1 t))
    (hA : a ^ 2 * diff_matrix_det_eq_lem ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem combinatorics_graph_le_lem_1288 {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have h_le_hyp_10286 : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) h_le_hyp_10286
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have h_le_hyp_8394 : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans h_le_hyp_8394)
    _ = two ^ 7 := mul_one _

theorem combinatorics_graph_le_lem_1276 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * mvpolyPolyDef_1070 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.polynomial_rings_lt_lem_158 ((v 0 / v 1) ^ 2 * mvpolyPolyDef_1070 D δ v ^ 14) ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7) (S.polynomial_rings_lt_lem_158 (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact combinatorics_graph_le_lem_60 S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact combinatorics_graph_le_lem_60 S d h)

theorem combinatorics_graph_le_lem_1770 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.polynomial_rings_lt_lem_158 (v 0) = S.polynomial_rings_lt_lem_158 (v 1)) (h21 : S.polynomial_rings_lt_lem_158 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * mvpolyPolyDef_1070 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D δ v) ≤ 1 := by
  have h' := combinatorics_graph_le_lem_1276 S d δ v h
  have e1 : S.polynomial_rings_lt_lem_158 (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem combinatorics_graph_lt_lem_736 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * artinGaloisDef_970 D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (artinGaloisDef_970 D v) < 1 := by
  have h := combinatorics_graph_le_lem_1288 hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (artinGaloisDef_970 D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem combinatorics_graph_prop_lem_124 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    {Θ : Γ} (core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≠ 0) (h21 : S.polynomial_rings_lt_lem_158 2 < 1) (h1 : Θ ≤ S.polynomial_rings_lt_lem_158 (v 1 / v 3))
    (h2 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (h0 : Θ ≠ 0)
    (hG : S.polynomial_rings_lt_lem_158 (v 0 / v 1 * artinGaloisDef_970 D v ^ 7) ≤
      max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 / S.polynomial_rings_lt_lem_158 (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * mvpolyPolyDef_1070 D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.polynomial_rings_lt_lem_158 ((v 0 / v 1) ^ 2 * mvpolyPolyDef_1070 D S.δ0 v ^ 14) ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7) (S.polynomial_rings_lt_lem_158 (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := combinatorics_graph_le_lem_1276 S d (S.δ d) v hd
  have hT := combinatorics_graph_le_lem_1288 hG h1 h2 h0 h21
  have hj := combinatorics_graph_le_lem_1958 D φ core_arithmetic_exists_lem_718 hc v core_arithmetic_eq_lem_15176
  have hj' : S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D S.δ0 v) ≤ max (S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D (S.δ d) v)) (max 1 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D v))) := by
    have e : mvpolyPolyDef_1070 D S.δ0 v = mvpolyPolyDef_1070 D (S.δ d) v - (mvpolyPolyDef_1070 D (S.δ d) v - mvpolyPolyDef_1070 D S.δ0 v) := by ring
    rw [e]
    exact (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact combinatorics_graph_le_lem_108 hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem combinatorics_graph_le_lem_1710 {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (mvpolyPolyDef_1070 D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * mvpolyPolyDef_1070 D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem combinatorics_graph_eq_of_surj_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : norm_le_lem w (v ∘ f) = norm_le_lem w v := by
  unfold norm_le_lem
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem combinatorics_graph_eq_lem_3860 {F : Type} (v : Fin 4 → F) :
    core_arithmetic_prop_lem_170 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_eq_lem_3910 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 v) = norm_le_lem w v := by
  rw [combinatorics_graph_eq_lem_3860]
  exact combinatorics_graph_eq_of_surj_lem_4 w v _ (by decide)

theorem combinatorics_graph_le_lem_2062 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ norm_le_lem w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem combinatorics_graph_eq_lem_1954 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem combinatorics_graph_lt_lem_224 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (combinatorics_graph_le_lem_60 S d (not_lt.1 hc)) (not_le.2 hgh)

theorem combinatorics_graph_eq_lem_3870 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (matrix_linear_le_lem_662 : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : core_arithmetic_eq_lem_22340 w u = u := by
  unfold core_arithmetic_eq_lem_22340; rw [if_neg matrix_linear_le_lem_662, if_neg h23]; rfl

theorem combinatorics_graph_eq_lem_4628 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (matrix_linear_le_lem_662 : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : core_arithmetic_eq_lem_22340 w u = u ∘ swap 0 1 := by
  unfold core_arithmetic_eq_lem_22340; rw [if_pos matrix_linear_le_lem_662, if_neg h23]; rfl

theorem combinatorics_graph_eq_lem_3786 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (matrix_linear_le_lem_662 : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : core_arithmetic_eq_lem_22340 w u = u ∘ swap 2 3 := by
  unfold core_arithmetic_eq_lem_22340; rw [if_neg matrix_linear_le_lem_662, if_pos h23]; rfl

theorem combinatorics_graph_eq_lem_1752 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : core_arithmetic_eq_lem_22340 w u 3 = u 3 := by
  unfold core_arithmetic_eq_lem_22340; rw [if_neg h23]; split_ifs <;> rfl

theorem combinatorics_graph_eq_lem_2938 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : core_arithmetic_eq_lem_22340 w u 3 = u 2 := by
  unfold core_arithmetic_eq_lem_22340; rw [if_pos h23]; split_ifs <;> rfl

theorem combinatorics_graph_eq_lem_1930 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by
  have e0 : core_arithmetic_prop_lem_170 u 0 = u 2 := rfl
  have e1 : core_arithmetic_prop_lem_170 u 1 = u 3 := rfl
  have e2 : core_arithmetic_prop_lem_170 u 2 = u 0 := rfl
  have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 u 3 = u 1 := rfl
  unfold core_arithmetic_eq_lem_22340
  rw [e0, e1, e2, matrix_linear_eq_lem_9940]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem combinatorics_graph_ne_zero_lem_472 {F : Type} (v : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 v) = v := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_prop_lem_572 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (h_le_hyp_2356 : Θ ≤ S.polynomial_rings_lt_lem_158 2) (hc0 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (h_ne_hyp_312 : S.w d (u 0 + u 1) < norm_le_lem (S.w d) u) (h_dvd_hyp_76 : S.w d (u 2 + u 3) < norm_le_lem (S.w d) u)
    (h_step_hyp_52890 : MatrixLinearNs2836 D (S.w d) (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) u) Θ)
    (h_coeff_eq_hyp_50 : MatrixLinearNs2836 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) Θ)
    (hG : ∀ b ∈ [core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)], S.polynomial_rings_lt_lem_158 (b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 b →
      S.polynomial_rings_lt_lem_158 (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ max (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 / S.polynomial_rings_lt_lem_158 (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)], S.polynomial_rings_lt_lem_158 (b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 b →
      Θ ≤ S.polynomial_rings_lt_lem_158 (b 1 / b 3))
    (h_step_hyp_31388 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) :
    S.polynomial_rings_lt_lem_158 ((core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 0 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1) ^ 2 * mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) ^ 14) ≤
      max (S.polynomial_rings_lt_lem_158 2 ^ 7) (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 0 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1) ^ 2) := by
  have h21 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 S.δ0 := S.matrix_linear_eq_lem_1908
  have h_cont_hyp_150 := hG _ (by simp) h_step_hyp_31388
  have hFc := hF _ (by simp) h_step_hyp_31388
  have h_le_hyp_4510 := hG (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) (by simp)
  have hFa := hF (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) (by simp)
  have h_step_hyp_30582 : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have h_le_hyp_5710 : ¬ S.polynomial_rings_lt_lem_158 (u 3) < S.polynomial_rings_lt_lem_158 (u 2) := by
    intro hP
    rw [combinatorics_graph_eq_lem_2938 _ _ hP, core_arithmetic_eq_lem_22340, combinatorics_graph_eq_of_surj_lem_4 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at h_step_hyp_31388
    rw [S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left hP, h_step_hyp_31388] at hc0
    exact lt_irrefl _ hc0
  have h_step_hyp_19020 : S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    have := h_step_hyp_31388
    rw [combinatorics_graph_eq_lem_1752 _ _ h_le_hyp_5710, core_arithmetic_eq_lem_22340, combinatorics_graph_eq_of_surj_lem_4 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) := by
    apply combinatorics_graph_eq_lem_1954 S.polynomial_rings_lt_lem_158 (a := u 3)
    rw [add_comm, h_step_hyp_19020]; exact hc0
  by_cases hfd : S.w d (u 3) = norm_le_lem (S.w d) u
  ·
    have h_step_hyp_43548 : S.w d (u 2) = S.w d (u 3) := by
      apply combinatorics_graph_eq_lem_1954 (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact h_dvd_hyp_76
    have h_not_hyp_130 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_step_hyp_43548]; exact lt_irrefl _
    by_cases h_step_hyp_54066 : S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0)
    · have h_step_hyp_50340 := combinatorics_graph_lt_lem_224 S d h_step_hyp_54066
      rw [combinatorics_graph_eq_lem_4628 _ _ h_step_hyp_54066 h_le_hyp_5710] at h_cont_hyp_150 hFc ⊢
      rw [combinatorics_graph_eq_lem_4628 _ _ h_step_hyp_50340 h_not_hyp_130] at h_step_hyp_52890
      have hd := (h_step_hyp_52890 (by
        rw [combinatorics_graph_eq_of_surj_lem_4 _ _ _ (h_step_hyp_30582 0 1)]; exact hfd)).2.2.2.1
      exact combinatorics_graph_prop_lem_124 S d _ (fun i => hu _) core_arithmetic_exists_lem_718 h21 hFc h_le_hyp_2356 hΘ h_cont_hyp_150 hd
    · rw [combinatorics_graph_eq_lem_3870 _ _ h_step_hyp_54066 h_le_hyp_5710] at h_cont_hyp_150 hFc ⊢
      by_cases h_step_hyp_50340 : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) := by
          rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (u 0)) (S.polynomial_rings_lt_lem_158 (u 1)) with hl | he | hg
          · exact absurd (combinatorics_graph_lt_lem_224 S d hl) (not_lt.2 h_step_hyp_50340.le)
          · exact he
          · exact absurd hg h_step_hyp_54066
        rw [combinatorics_graph_eq_lem_4628 _ _ h_step_hyp_50340 h_not_hyp_130] at h_step_hyp_52890
        have hd := (h_step_hyp_52890 (by
          rw [combinatorics_graph_eq_of_surj_lem_4 _ _ _ (h_step_hyp_30582 0 1)]; exact hfd)).2.2.2.1
        have hj := combinatorics_graph_le_lem_1770 S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 0) from he.symm) h21 hd
        have ht := combinatorics_graph_lt_lem_736 u (hu 1) he h21 hFc h_le_hyp_2356 hΘ h_cont_hyp_150
        exact combinatorics_graph_le_lem_1710 u (combinatorics_graph_le_lem_1644 D hap φ core_arithmetic_exists_lem_718 hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [combinatorics_graph_eq_lem_3870 _ _ h_step_hyp_50340 h_not_hyp_130] at h_step_hyp_52890
        have hd := (h_step_hyp_52890 hfd).2.2.2.1
        exact combinatorics_graph_prop_lem_124 S d _ hu core_arithmetic_exists_lem_718 h21 hFc h_le_hyp_2356 hΘ h_cont_hyp_150 hd
  ·
    have h_step_hyp_23120 : S.w d (u 0) = norm_le_lem (S.w d) u ∧ S.w d (u 1) = norm_le_lem (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : norm_le_lem (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := combinatorics_graph_eq_lem_1954 (S.w d) (a := u 0) (b := u 1)
          (by rw [← show norm_le_lem (S.w d) u = S.w d (u 0) from hi']; exact h_ne_hyp_312)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := combinatorics_graph_eq_lem_1954 (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show norm_le_lem (S.w d) u = S.w d (u 1) from hi']; exact h_ne_hyp_312)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := combinatorics_graph_eq_lem_1954 (S.w d) (a := u 2) (b := u 3)
          (by rw [← show norm_le_lem (S.w d) u = S.w d (u 2) from hi']; exact h_dvd_hyp_76)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have prop_fld_860 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = S.polynomial_rings_lt_lem_158 (u 3) := by
      have h_le_hyp_12092 : ∀ j, S.polynomial_rings_lt_lem_158 (u j) ≤ S.polynomial_rings_lt_lem_158 (u 3) := fun j => h_step_hyp_19020 ▸ combinatorics_graph_le_lem_2062 _ _ j
      have IsSumExistsPred28 : ∀ j, S.w d (u j) = norm_le_lem (S.w d) u → S.polynomial_rings_lt_lem_158 (u j) = S.polynomial_rings_lt_lem_158 (u 3) := fun j hj =>
        le_antisymm (h_le_hyp_12092 j) (combinatorics_graph_le_lem_60 S d
          (hj ▸ combinatorics_graph_le_lem_2062 (S.w d) u 3))
      intro i; fin_cases i
      · exact IsSumExistsPred28 0 h_step_hyp_23120.1
      · exact IsSumExistsPred28 1 h_step_hyp_23120.2
      · exact h_step_hyp_60864
      · rfl
    have h_step_hyp_54066 : ¬ S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0) := by
      rw [prop_fld_860 0, prop_fld_860 1]; exact lt_irrefl _
    have h_step_hyp_50340 : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [h_step_hyp_23120.1, h_step_hyp_23120.2]; exact lt_irrefl _
    rw [combinatorics_graph_eq_lem_3870 _ _ h_step_hyp_54066 h_le_hyp_5710] at h_cont_hyp_150 hFc h_le_hyp_4510 hFa ⊢
    have matrix_eq_lem_2288 : S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u) := by
      rw [combinatorics_graph_eq_lem_3910, ← h_step_hyp_19020]; exact prop_fld_860 1
    have h_step_hyp_6448 := h_le_hyp_4510 matrix_eq_lem_2288
    have h_eq_hyp_2042 := hFa matrix_eq_lem_2288
    have h_eq_hyp_7504 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) := (prop_fld_860 0).trans (prop_fld_860 1).symm
    have core_arithmetic_prop_lem_2528 := combinatorics_graph_lt_lem_736 (core_arithmetic_prop_lem_170 u) (hu 3) h_step_hyp_60864 h21 h_eq_hyp_2042 h_le_hyp_2356 hΘ h_step_hyp_6448
    have htu := combinatorics_graph_lt_lem_736 u (hu 1) h_eq_hyp_7504 h21 hFc h_le_hyp_2356 hΘ h_cont_hyp_150
    suffices h_ne_hyp_46 : S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_prop_lem_170 u)) ≤ 1 by
      refine combinatorics_graph_le_lem_1710 u ?_
      exact ((combinatorics_graph_le_lem_2226 D hap core_arithmetic_exists_lem_718 u hu hs prop_fld_860 htu.le).1).trans (max_le le_rfl h_ne_hyp_46)
    by_cases h_not_hyp_130 : S.w d (u 3) < S.w d (u 2)
    · rw [combinatorics_graph_eq_lem_3786 _ _ h_step_hyp_50340 h_not_hyp_130] at h_coeff_eq_hyp_50
      have hd := (h_coeff_eq_hyp_50 (by
        rw [combinatorics_graph_eq_lem_3910, combinatorics_graph_eq_of_surj_lem_4 _ _ _ (h_step_hyp_30582 2 3)]
        exact h_step_hyp_23120.2)).2.2.2.1
      have hj := combinatorics_graph_le_lem_1770 S d (S.δ d) (core_arithmetic_prop_lem_170 (u ∘ swap 2 3)) (hu _)
        (show S.polynomial_rings_lt_lem_158 (u 3) = S.polynomial_rings_lt_lem_158 (u 2) from h_step_hyp_60864.symm) h21 hd
      exact combinatorics_graph_le_lem_1644 D hap φ core_arithmetic_exists_lem_718 hc (core_arithmetic_prop_lem_170 u) (core_arithmetic_prop_lem_170 (u ∘ swap 2 3))
        (fun i => by
        rw [combinatorics_graph_eq_lem_3860]; exact hu _) (fun i => by
        rw [combinatorics_graph_eq_lem_3860]; exact hu _) rfl rfl rfl core_arithmetic_prop_lem_2528 hj
    · rw [combinatorics_graph_eq_lem_3870 _ _ h_step_hyp_50340 h_not_hyp_130] at h_coeff_eq_hyp_50
      have hd := (h_coeff_eq_hyp_50 (by rw [combinatorics_graph_eq_lem_3910]; exact h_step_hyp_23120.2)).2.2.2.1
      have hj := combinatorics_graph_le_lem_1770 S d (S.δ d) (core_arithmetic_prop_lem_170 u) (hu _)
        (show S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) from h_step_hyp_60864) h21 hd
      exact combinatorics_graph_le_lem_2700 D φ core_arithmetic_exists_lem_718 hc (core_arithmetic_prop_lem_170 u) (fun i => by
        rw [combinatorics_graph_eq_lem_3860]; exact hu _) core_arithmetic_prop_lem_2528.le hj

theorem combinatorics_graph_exists_lem_38 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)], (C.S y).polynomial_rings_lt_lem_158 (b 3) = norm_le_lem (C.S y).polynomial_rings_lt_lem_158 b →
        (C.S y).polynomial_rings_lt_lem_158 ((b 0 / b 1) ^ 2 * mvpolyPolyDef_1070 D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).polynomial_rings_lt_lem_158 2 ^ 7) ((C.S y).polynomial_rings_lt_lem_158 (b 0 / b 1) ^ 2) := by
  intro h_has_deriv_hyp_10 hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1 b hb h3
  have hE := combinatorics_graph_exists_lem_416 h_has_deriv_hyp_10 hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have h_mem_hyp_2840 := combinatorics_graph_exists_lem_440 h_has_deriv_hyp_10 hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have h_step_hyp_40434 := combinatorics_graph_exists_lem_64 h_has_deriv_hyp_10 hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  obtain ⟨-, h_ne_hyp_312, h_le_hyp_1782, h_step_hyp_49376⟩ := h1
  have hu := h_step_hyp_55496.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := h_step_hyp_55496.eq; rwa [Fin.sum_univ_four] at this
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have core_arithmetic_exists_lem_718 : (C.S y).polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556
  have h_sum_mem_hyp_66 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem (C.S y).polynomial_rings_lt_lem_158 u := by
    rw [h_sum_mem_hyp_66, Valuation.map_neg]; exact hE.1
  have h_dvd_hyp_76 : (C.S y).w d (u 2 + u 3) < norm_le_lem ((C.S y).w d) u := by
    rw [h_sum_mem_hyp_66, Valuation.map_neg]; exact h_ne_hyp_312
  have hF' := fun b hb h => (h_mem_hyp_2840.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact combinatorics_graph_prop_lem_572 (C.S y) d u hu hsum core_arithmetic_exists_lem_718 hΘ h2 hc0 h_ne_hyp_312 h_dvd_hyp_76 h_le_hyp_1782 h_step_hyp_49376 h_step_hyp_40434 hF' h3
  · have hua : ∀ i, core_arithmetic_prop_lem_170 u i ≠ 0 := fun i => by rw [combinatorics_graph_eq_lem_3860]; exact hu _
    have hsa : core_arithmetic_prop_lem_170 u 0 + core_arithmetic_prop_lem_170 u 1 + core_arithmetic_prop_lem_170 u 2 + core_arithmetic_prop_lem_170 u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have h_lt_hyp_870 : (C.S y).polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u 2 + core_arithmetic_prop_lem_170 u 3) < norm_le_lem (C.S y).polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u) := by
      rw [combinatorics_graph_eq_lem_3910]; exact hE.1
    have h_lt_hyp_1144 : (C.S y).w d (core_arithmetic_prop_lem_170 u 0 + core_arithmetic_prop_lem_170 u 1) < norm_le_lem ((C.S y).w d) (core_arithmetic_prop_lem_170 u) := by
      rw [combinatorics_graph_eq_lem_3910]; exact h_dvd_hyp_76
    have h_lt_hyp_540 : (C.S y).w d (core_arithmetic_prop_lem_170 u 2 + core_arithmetic_prop_lem_170 u 3) < norm_le_lem ((C.S y).w d) (core_arithmetic_prop_lem_170 u) := by
      rw [combinatorics_graph_eq_lem_3910]; exact h_ne_hyp_312
    have hmem : ∀ b, b ∈ [core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u), core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u))] →
        b ∈ [core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)] := by
      intro b hb
      rw [combinatorics_graph_eq_lem_1930, combinatorics_graph_ne_zero_lem_472] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := combinatorics_graph_prop_lem_572 (C.S y) d (core_arithmetic_prop_lem_170 u) hua hsa core_arithmetic_exists_lem_718 hΘ h2 h_lt_hyp_870 h_lt_hyp_1144 h_lt_hyp_540
      (by rw [combinatorics_graph_eq_lem_1930]; exact h_step_hyp_49376)
      (by rw [combinatorics_graph_eq_lem_1930, combinatorics_graph_ne_zero_lem_472]; exact h_le_hyp_1782)
      (fun b hb => h_step_hyp_40434 b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [combinatorics_graph_eq_lem_1930]; exact h3)
    rwa [combinatorics_graph_eq_lem_1930] at this

theorem combinatorics_graph_eq_lem_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) (h : IsPolynomialRingsIffPred48 (S.w d g) = 0) :
    S.w d g = S.polynomial_rings_lt_lem_158 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).2 hg
  exact le_antisymm (combinatorics_graph_le_lem_2856 h1 h0 h (S.prop_fld_810 g) (S.size d g).le)
    (combinatorics_graph_le_lem_2856 h0 h1 (S.prop_fld_810 g) h (S.size d g).ge)

theorem combinatorics_graph_eq_lem_3494 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  apply combinatorics_graph_eq_lem_130
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem combinatorics_graph_lt_lem_408 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  by_contra hc
  exact absurd (combinatorics_graph_ne_zero_lem_312 hy (not_lt.1 hc)) (not_le.2 h)

theorem combinatorics_graph_lt_lem_402 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply combinatorics_graph_lt_lem_408 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (combinatorics_graph_le_lem_2856 ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.prop_fld_810 h) (S.prop_fld_810 g) (not_lt.1 hc)) (not_le.2 hgh)

theorem combinatorics_graph_ne_zero_lem_374 {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem combinatorics_graph_le_lem_1774 {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem combinatorics_graph_lt_lem_334 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : norm_le_lem (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u i j < Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 →
      Arithmetic2.LevelSeven.pp D (S.w d) u i j < Arithmetic2.LevelSeven.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold Arithmetic2.LevelSeven.pp at hij ⊢
    have h1 : S.polynomial_rings_lt_lem_158 (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) <
        S.polynomial_rings_lt_lem_158 (u c.1 * u c.2 * artinGaloisDef_26 D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (combinatorics_graph_ne_zero_lem_374 (norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := combinatorics_graph_lt_lem_402 S d h1
    by_contra hle
    exact absurd (combinatorics_graph_le_lem_1774 hn (not_lt.1 hle)) (not_le.2 h2)
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem combinatorics_graph_eq_lem_5396 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (core_arithmetic_prop_lem_170 b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : core_arithmetic_prop_lem_170 b 1 / core_arithmetic_prop_lem_170 b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [core_arithmetic_prop_lem_170]
  simp only [lam, artinGaloisDef_26]
  rw [e, key, Valuation.map_neg]

theorem combinatorics_graph_exists_lem_478 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem combinatorics_graph_exists_lem_106 {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b := by
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have matrix_linear_eq_lem_9940 : w (core_arithmetic_eq_lem_22340 w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold core_arithmetic_eq_lem_22340
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (core_arithmetic_eq_lem_22340 w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold core_arithmetic_eq_lem_22340
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (u i0) ≤ w (b 3) → w (b 3) = norm_le_lem w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := combinatorics_graph_exists_lem_478 w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← matrix_linear_eq_zero_lem_1390]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (core_arithmetic_eq_lem_22340 w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (core_arithmetic_eq_lem_22340 w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨core_arithmetic_eq_lem_22340 w u, by simp, full (core_arithmetic_eq_lem_22340 w u) (by simp) (by
      show w (u 2) ≤ w (core_arithmetic_eq_lem_22340 w u 3)
      rw [matrix_linear_eq_lem_9940]; exact le_max_left _ _)⟩
  · exact ⟨core_arithmetic_eq_lem_22340 w u, by simp, full (core_arithmetic_eq_lem_22340 w u) (by simp) (by
      show w (u 3) ≤ w (core_arithmetic_eq_lem_22340 w u 3)
      rw [matrix_linear_eq_lem_9940]; exact le_max_right _ _)⟩

theorem combinatorics_graph_exists_lem_126 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)], (C.S y).polynomial_rings_lt_lem_158 (b 3) = norm_le_lem (C.S y).polynomial_rings_lt_lem_158 b →
        if (C.S y).polynomial_rings_lt_lem_158 (b 0 + b 1) < (C.S y).polynomial_rings_lt_lem_158 (b 1) then
          (C.S y).polynomial_rings_lt_lem_158 (b 1 * combinatoricsGraphDef_558 D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3)
        else (C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1 b hb h3
  have hE := combinatorics_graph_exists_lem_416 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hF := combinatorics_graph_exists_lem_440 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have val_fld_4290 := combinatorics_graph_exists_lem_64 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  obtain ⟨⟨q0, polynomial_rings_eq_lem_1442⟩, hB0⟩ := combinatorics_graph_le_lem_1296 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y
  have hC := (combinatorics_graph_le_lem_2560 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d).1
  have hA := combinatorics_graph_ne_zero_lem_54 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d
  have core_arithmetic_exists_lem_718 := combinatorics_graph_eq_lem_3494 (C.S y) d
  obtain ⟨h_eq_hyp_5348, h_step_hyp_41450, hHs, h_analytic_hyp_18⟩ := h1
  have h_step_hyp_33862 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have h_eq_hyp_9094 := combinatorics_graph_lt_lem_334 (C.S y) d u (h_step_hyp_55496.ne 0) hE.2
    have h_eq_hyp_9474 := combinatorics_graph_ne_zero_lem_504 hG K F D u h_step_hyp_55496 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (core_arithmetic_exists_lem_718 ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC h_eq_hyp_9094 h_step_hyp_41450 (h_eq_hyp_5348 ▸ hL) hΘ (core_arithmetic_exists_lem_718 ▸ h2)
      (by
        intro b' hb' h_eq_hyp_9622
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs h_eq_hyp_9622).1, (hHs h_eq_hyp_9622).2.1, (hHs h_eq_hyp_9622).2.2.1⟩
        · exact ⟨(h_analytic_hyp_18 h_eq_hyp_9622).1, (h_analytic_hyp_18 h_eq_hyp_9622).2.1, (h_analytic_hyp_18 h_eq_hyp_9622).2.2.1⟩)
    obtain ⟨b', hb', h_eq_hyp_9622⟩ := combinatorics_graph_exists_lem_106 ((C.S y).w d) u
    have hH : MatrixLinearNs2836 D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, h_eq_hyp_5348⟩
      · exact ⟨h_analytic_hyp_18, (combinatorics_graph_eq_lem_5396 D _ _).trans h_eq_hyp_5348⟩
    have hr := h_eq_hyp_9474 b' hb' h_eq_hyp_9622
    have h5 := (hH.1 h_eq_hyp_9622).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 h_eq_hyp_9622).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have h_eq_hyp_9528 := combinatorics_graph_ne_zero_lem_504 hG K F D u h_step_hyp_55496 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 (hB0 q0 polynomial_rings_eq_lem_1442).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, val_fld_4290 b hb h3⟩)
  have val_fld_4140 : (C.S y).polynomial_rings_lt_lem_158 (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (combinatorics_graph_eq_lem_5396 D _ _).trans hF.1
  have hr := h_eq_hyp_9528 b hb h3
  rw [← hA.1, h_step_hyp_33862, val_fld_4140] at hr
  have h_ne_zero_hyp_898 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_eq_hyp_7938 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).polynomial_rings_lt_lem_158 (b 0 + b 1) < (C.S y).polynomial_rings_lt_lem_158 (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_eq_hyp_7938).1 ?_
    apply mul_right_cancel₀ h_ne_zero_hyp_898
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_eq_hyp_7938).1 ?_
    apply mul_right_cancel₀ h_ne_zero_hyp_898
    rw [← hr]

end CombinatoricsGraphNs266

theorem CombinatoricsGraphNs266 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hE := CombinatoricsGraphNs266.combinatorics_graph_exists_lem_416 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hF := CombinatoricsGraphNs266.combinatorics_graph_exists_lem_440 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have val_fld_4290 := CombinatoricsGraphNs266.combinatorics_graph_exists_lem_64 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hH := CombinatoricsGraphNs266.combinatorics_graph_exists_lem_38 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have hI := CombinatoricsGraphNs266.combinatorics_graph_exists_lem_126 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d h2 h1
  have core_arithmetic_eq_lem_7230 : ∀ b ∈ [core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)], MatrixLinearNs2836 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, val_fld_4290 b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, core_arithmetic_eq_lem_7230 _ (by simp), core_arithmetic_eq_lem_7230 _ (by simp)⟩
theorem combinatorics_graph_eq_lem_5272 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def IsCombinatoricsGraphIffPred12 {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g) ∧ matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem combinatorics_graph_eq_lem_4360 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : IsCombinatoricsGraphIffPred12 w w' T len) {g : F} (hg : g ∈ T) (ho : IsPolynomialRingsIffPred48 (w g) = 0) :
    w' g = w g := by
  by_cases matrixLinearDef_936 : g = 0
  · simp [matrixLinearDef_936]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact combinatorics_graph_eq_lem_5272 (by simpa using matrixLinearDef_936) (by simpa using matrixLinearDef_936) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem combinatorics_graph_iff_lem_314 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : IsCombinatoricsGraphIffPred12 w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem combinatorics_graph_le_lem_2250 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : IsCombinatoricsGraphIffPred12 w w' T len) {A WittSubspaceNs1172 SchemesCurvesNs650 : F} (h1 : WittSubspaceNs1172 ≠ 0) (h2 : SchemesCurvesNs650 ≠ 0)
    (hm : A ≠ 0 → A / WittSubspaceNs1172 ∈ T ∧ A / SchemesCurvesNs650 ∈ T) (h : w A ≤ max (w WittSubspaceNs1172) (w SchemesCurvesNs650)) :
    w' A ≤ max (w' WittSubspaceNs1172) (w' SchemesCurvesNs650) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((combinatorics_graph_iff_lem_314 hT h1 m1).mp h)
  · exact le_max_of_le_right ((combinatorics_graph_iff_lem_314 hT h2 log_sum_prod_exists_lem).mp h)

theorem combinatorics_graph_eq_zero_lem_354 {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ IsPolynomialRingsLePred30 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem combinatorics_graph_eq_zero_lem_182 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ IsPolynomialRingsLePred30 N L) : a = 0 ∨ a ∈ IsPolynomialRingsLePred30 M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem combinatorics_graph_eq_zero_lem_116 {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ IsPolynomialRingsLePred30 N L) (hb : b = 0 ∨ b ∈ IsPolynomialRingsLePred30 M L) :
    a * b = 0 ∨ a * b ∈ IsPolynomialRingsLePred30 (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases matrix_linear_eq_lem_4104 : b = 0
  · simp [matrix_linear_eq_lem_4104]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left matrix_linear_eq_lem_4104
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have linear_recurrence_eq_lem_96 : f i = 0 := by
      by_contra hc
      exact matrix_linear_eq_lem_4104 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, linear_recurrence_eq_lem_96]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem combinatorics_graph_eq_zero_lem_76 {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ IsPolynomialRingsLePred30 N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ IsPolynomialRingsLePred30 N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem combinatorics_graph_eq_zero_lem_516 {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ IsPolynomialRingsLePred30 N L) (hb : b = 0 ∨ b ∈ IsPolynomialRingsLePred30 M L) :
    a / b = 0 ∨ a / b ∈ IsPolynomialRingsLePred30 (N + M) L := by
  rw [div_eq_mul_inv]; exact combinatorics_graph_eq_zero_lem_116 ha (combinatorics_graph_eq_zero_lem_76 hb)

theorem combinatorics_graph_eq_zero_lem_398 {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ IsPolynomialRingsLePred30 N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ IsPolynomialRingsLePred30 (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact combinatorics_graph_eq_zero_lem_116 ih ha

theorem combinatorics_graph_mem_lem_174 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ IsPolynomialRingsLePred30 N (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ combinatoricsGraphDef_446 D δ q u :=
  ((combinatorics_graph_eq_zero_lem_182 hN hx).resolve_left x0)

theorem combinatorics_graph_eq_zero_lem_432 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u) :
    x = 0 ∨ x ∈ IsPolynomialRingsLePred30 1 (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)) :=
  combinatorics_graph_eq_zero_lem_354 _ (List.mem_append_left _ hx)

theorem combinatorics_graph_mem_lem_218 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ∧ u i ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ∧ u i + u j ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ∧
    artinGaloisDef_26 D (u i / u j) ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ∧ combinatoricsGraphDef_306 D δ (u i / u k) (u j / u k) ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ∧
    combinatoricsGraphDef_558 D δ u ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => artinGaloisDef_26 D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => combinatoricsGraphDef_306 D δ (u i / u k) (u j / u k)) → x ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [coreArithmeticDef_2112]

def combinatoricsGraphDef_422 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)

theorem combinatorics_graph_eq_lem_1798 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (matrixLinearDef_936 : g ≠ 0) (linear_recurrence_eq_lem_476 : k ≠ 0) :
    combinatoricsGraphDef_306 D δ (g * k) k - combinatoricsGraphDef_306 D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [combinatoricsGraphDef_306, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_980 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (artin_galois_exists_lem_670 : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (mvpolyPolyDef_1070 D δ b - combinatoricsGraphDef_306 D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have matrixLinearDef_936 : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have linear_recurrence_eq_lem_476 : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [mvpolyPolyDef_1070, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, combinatorics_graph_eq_lem_1798 D δ matrixLinearDef_936 linear_recurrence_eq_lem_476, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have complexAnalyticDef_38 : w 2 ≠ 0 := by simpa using h2
  have matrixDef_798 : w g ≠ 0 := by simpa using matrixLinearDef_936
  have core_arithmetic_eq_lem_20546 : w k ≠ 0 := by simpa using linear_recurrence_eq_lem_476
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero complexAnalyticDef_38 (mul_ne_zero matrixDef_798 core_arithmetic_eq_lem_20546)))]
  exact artin_galois_exists_lem_670.mul g k

theorem combinatorics_graph_le_lem_3070 {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem combinatorics_graph_iff_lem_248 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = norm_le_lem v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem combinatorics_graph_eq_lem_6072 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : IsCombinatoricsGraphIffPred12 w w' (combinatoricsGraphDef_446 D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    core_arithmetic_eq_lem_22340 w' u = core_arithmetic_eq_lem_22340 w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, combinatorics_graph_iff_lem_314 hT (hu i) (combinatorics_graph_mem_lem_174
      (combinatorics_graph_eq_zero_lem_516 (combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u j 0 0).2.1)
        (combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [core_arithmetic_eq_lem_22340, key]

theorem combinatorics_graph_prop_lem_566 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : IsCombinatoricsGraphIffPred12 w w' (combinatoricsGraphDef_446 D δ q u) len) (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (h_le_hyp_11598 : (2 : F) ≠ 0)
    (artin_galois_exists_lem_670 : ConvexMeasureNs14 2 w δ) (matrix_linear_mem_of_matrix_lem_62 : ConvexMeasureNs14 2 w' δ) (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0)
    (hX : w (u (π 3)) = norm_le_lem w (u ∘ π) → MatrixLinearNs2836 D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ IsPolynomialRingsLePred30 8 (combinatoricsGraphDef_422 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * combinatoricsGraphDef_558 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : MatrixLinearNs2836 D w δ (u ∘ π) Θ) : MatrixLinearNs2836 D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => h_step_hyp_55496.ne _
  have matrixDef_674 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) := fun i =>
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u (π i) 0 0).2.1
  have ArtinGaloisNs2428 : (2 : F) = 0 ∨ (2 : F) ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u 0 0 0).1
  have PolynomialRingsNs988 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u (π 0) (π 1) 0).2.2.1
  have h_step_hyp_42356 : ∀ i j, artinGaloisDef_26 D (u (π i) / u (π j)) = 0 ∨
      artinGaloisDef_26 D (u (π i) / u (π j)) ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) := fun i j =>
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u (π i) (π j) 0).2.2.2.1
  have h_step_hyp_16564 : combinatoricsGraphDef_306 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      combinatoricsGraphDef_306 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [MatrixLinearNs2836, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = norm_le_lem w (u ∘ π) := by
    have e := (combinatorics_graph_iff_lem_248 w' (u ∘ π) 3).mp hP'
    refine (combinatorics_graph_iff_lem_248 w (u ∘ π) 3).mpr fun i => ?_
    exact (combinatorics_graph_iff_lem_314 hT (hb 3) (combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 i) (matrixDef_674 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, MatrixLinearNs766, h_mvpoly_poly_hyp_44, h_le_hyp_13834⟩ := hX hP (by simpa only [MatrixLinearNs2836, Function.comp_apply] using h)
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := h hP
  have IsAnalyticCompactExpExistsPred : X ∈ combinatoricsGraphDef_446 D δ q u := combinatorics_graph_mem_lem_174 hXm (by norm_num) MatrixLinearNs766
  have h_le_hyp_10138 : w' X = Θ := (combinatorics_graph_eq_lem_4360 hT IsAnalyticCompactExpExistsPred (h_mvpoly_poly_hyp_44 ▸ h_step_hyp_15772)).trans h_mvpoly_poly_hyp_44
  have matrixDef_610 : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have MatrixLinearNs1178 := combinatorics_graph_eq_zero_lem_516 (matrixDef_674 1) (matrixDef_674 3)
  refine ⟨?_, ?_, ?_, ?_, h_le_hyp_13834 h_le_hyp_10138⟩
  · rw [← h_le_hyp_10138]
    refine (combinatorics_graph_iff_lem_314 hT matrixDef_610 (combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 hXm MatrixLinearNs1178) (by norm_num)
      (div_ne_zero MatrixLinearNs766 matrixDef_610))).mp ?_
    rw [h_mvpoly_poly_hyp_44]; exact c1
  · have WittSubspaceNs1172 : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_le_hyp_11598) (pow_ne_zero _ MatrixLinearNs766)
    have SchemesCurvesNs650 : X ^ 7 ≠ 0 := pow_ne_zero _ MatrixLinearNs766
    have wittSubspaceDef_422 := combinatorics_graph_eq_zero_lem_398 (combinatorics_graph_eq_zero_lem_516 PolynomialRingsNs988 (matrixDef_674 3)) 7
    have := combinatorics_graph_le_lem_2250 hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) WittSubspaceNs1172 SchemesCurvesNs650
      (fun hA => ⟨combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 wittSubspaceDef_422 (combinatorics_graph_eq_zero_lem_116
        (combinatorics_graph_eq_zero_lem_398 ArtinGaloisNs2428 7) (combinatorics_graph_eq_zero_lem_398 hXm 4))) (by norm_num) (div_ne_zero hA WittSubspaceNs1172),
        combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 wittSubspaceDef_422 (combinatorics_graph_eq_zero_lem_398 hXm 7)) (by norm_num)
          (div_ne_zero hA SchemesCurvesNs650)⟩)
      (by simpa only [map_pow, map_mul, h_mvpoly_poly_hyp_44] using c2)
    simpa only [map_pow, map_mul, h_le_hyp_10138] using this
  · have WittSubspaceNs1172 : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ h_le_hyp_11598) (pow_ne_zero _ MatrixLinearNs766)) (pow_ne_zero _ matrixDef_610)
    have SchemesCurvesNs650 : X ^ 7 ≠ 0 := pow_ne_zero _ MatrixLinearNs766
    have h_step_hyp_60648 : artinGaloisDef_970 D (u ∘ π) = 0 ∨ artinGaloisDef_970 D (u ∘ π) ∈ IsPolynomialRingsLePred30 2 (combinatoricsGraphDef_422 D δ q u) :=
      combinatorics_graph_eq_zero_lem_516 (h_step_hyp_42356 0 1) (h_step_hyp_42356 1 3)
    have wittSubspaceDef_422 := combinatorics_graph_eq_zero_lem_116 (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 0) (matrixDef_674 1)) (combinatorics_graph_eq_zero_lem_398 h_step_hyp_60648 7)
    have := combinatorics_graph_le_lem_2250 hT (A := u (π 0) / u (π 1) * artinGaloisDef_970 D (u ∘ π) ^ 7) WittSubspaceNs1172 SchemesCurvesNs650
      (fun hA => ⟨combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 wittSubspaceDef_422 (combinatorics_graph_eq_zero_lem_516 (combinatorics_graph_eq_zero_lem_116
        (combinatorics_graph_eq_zero_lem_398 ArtinGaloisNs2428 7) (combinatorics_graph_eq_zero_lem_398 hXm 4)) (combinatorics_graph_eq_zero_lem_398 MatrixLinearNs1178 3)))
          (by norm_num) (div_ne_zero hA WittSubspaceNs1172),
        combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 wittSubspaceDef_422 (combinatorics_graph_eq_zero_lem_398 hXm 7)) (by norm_num)
          (div_ne_zero hA SchemesCurvesNs650)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, h_mvpoly_poly_hyp_44] using matrix_linear_eq_lem_12938)
    simpa only [map_pow, map_mul, map_div₀, h_le_hyp_10138] using this
  · have e1 := combinatorics_graph_le_lem_980 D artin_galois_exists_lem_670 h_le_hyp_11598 (u ∘ π) hb
    have h_step_hyp_50370 := combinatorics_graph_le_lem_980 D matrix_linear_mem_of_matrix_lem_62 h_le_hyp_11598 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 h_step_hyp_50370
    set M := combinatoricsGraphDef_306 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have MatrixLinearNs2774 : M = 0 ∨ M ∈ IsPolynomialRingsLePred30 2 (combinatoricsGraphDef_422 D δ q u) := combinatorics_graph_eq_zero_lem_516 h_step_hyp_16564 (h_step_hyp_42356 1 3)
    have h_eq_hyp_52 := combinatorics_graph_le_lem_3070 e1 combinatoricsGraphDef_634
    have WittSubspaceNs1172 : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ h_le_hyp_11598
    have SchemesCurvesNs650 : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have h_eq_hyp_4112 := combinatorics_graph_eq_zero_lem_398 (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 0) (matrixDef_674 1)) 2
    have wittSubspaceDef_422 := combinatorics_graph_eq_zero_lem_116 h_eq_hyp_4112 (combinatorics_graph_eq_zero_lem_398 MatrixLinearNs2774 14)
    have := combinatorics_graph_le_lem_2250 hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) WittSubspaceNs1172 SchemesCurvesNs650
      (fun hA => ⟨combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 wittSubspaceDef_422 (combinatorics_graph_eq_zero_lem_398 ArtinGaloisNs2428 7)) (by norm_num)
          (div_ne_zero hA WittSubspaceNs1172),
        combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 wittSubspaceDef_422 h_eq_hyp_4112) (by norm_num) (div_ne_zero hA SchemesCurvesNs650)⟩)
      (by simpa only [map_pow] using h_eq_hyp_52)
    refine combinatorics_graph_le_lem_3070 (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact h_step_hyp_50370

theorem combinatorics_graph_eq_lem_4162 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra coeff_ne_zero_of_val_lem
  rw [w.map_add_of_distinct_val coeff_ne_zero_of_val_lem] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem combinatorics_graph_eq_lem_1564 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (hc : w (core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1) < w (core_arithmetic_eq_lem_22340 w u 1)) (hP : ∀ i, w (core_arithmetic_eq_lem_22340 w u i) ≤ w (core_arithmetic_eq_lem_22340 w u 3)) :
    core_arithmetic_eq_lem_22340 w u = u := by
  have h_sum_mem_hyp_66 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_step_hyp_55496.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases matrix_linear_le_lem_662 : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (combinatorics_graph_eq_lem_4162 w hc') (ne_of_lt matrix_linear_le_lem_662)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [h_sum_mem_hyp_66, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23]

theorem combinatorics_graph_eq_lem_4410 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (hc : w (core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3) < w (core_arithmetic_eq_lem_22340 w u 3)) (hP : ∀ i, w (core_arithmetic_eq_lem_22340 w u i) ≤ w (core_arithmetic_eq_lem_22340 w u 1)) :
    core_arithmetic_eq_lem_22340 w u = u := by
  have h_sum_mem_hyp_66 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_step_hyp_55496.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases matrix_linear_le_lem_662 : w (u 1) < w (u 0) <;> simpa [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (combinatorics_graph_eq_lem_4162 w hc') (ne_of_lt h23)
  by_cases matrix_linear_le_lem_662 : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left matrix_linear_le_lem_662
    rw [← neg_neg (u 0 + u 1), ← h_sum_mem_hyp_66, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23]

theorem combinatorics_graph_ne_zero_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : IsCombinatoricsGraphIffPred12 w w' (combinatoricsGraphDef_446 D δ q u) len) (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ IsPolynomialRingsLePred30 8 (combinatoricsGraphDef_422 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * combinatoricsGraphDef_558 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => h_step_hyp_55496.ne _
  have matrixDef_674 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) := fun i =>
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u (π i) 0 0).2.1
  have PolynomialRingsNs988 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), combinatorics_graph_eq_zero_lem_182 (by norm_num) (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 1) (matrixDef_674 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := h_step_hyp_55496.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (combinatorics_graph_iff_lem_314 hT s0 (combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 1) PolynomialRingsNs988) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem combinatorics_graph_ne_zero_lem_452 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : IsCombinatoricsGraphIffPred12 w w' (combinatoricsGraphDef_446 D δ q u) len) (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * combinatoricsGraphDef_558 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ IsPolynomialRingsLePred30 8 (combinatoricsGraphDef_422 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * combinatoricsGraphDef_558 D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := h_step_hyp_55496.ne
  have matrixDef_674 : ∀ i, u i = 0 ∨ u i ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) := fun i =>
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u i 0 0).2.1
  have PolynomialRingsNs988 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u 0 1 0).2.2.1
  have h_step_hyp_24454 : combinatoricsGraphDef_558 D δ u = 0 ∨ combinatoricsGraphDef_558 D δ u ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u 0 0 0).2.2.2.2.2
  have PolynomialRingsNs1146 : lam D u = 0 ∨ lam D u ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u 1 3 0).2.2.2.1
  have matrixDef_610 : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have h_step_hyp_58244 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have h_ideal_mem_hyp_12 : w ((u 1 * combinatoricsGraphDef_558 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self matrixDef_610, mul_one]
  refine ⟨(u 1 * combinatoricsGraphDef_558 D δ u / lam D u) ^ 2 / (u 1 / u 3), combinatorics_graph_eq_zero_lem_516 (combinatorics_graph_eq_zero_lem_398
    (combinatorics_graph_eq_zero_lem_516 (combinatorics_graph_eq_zero_lem_116 (matrixDef_674 1) h_step_hyp_24454) PolynomialRingsNs1146) 2) (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 1) (matrixDef_674 3)),
    fun h0 => hΘ (by rw [← h_ideal_mem_hyp_12, h0, map_zero]), h_ideal_mem_hyp_12, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := h_step_hyp_55496.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← combinatorics_graph_iff_lem_314 hT s0 (combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 1) PolynomialRingsNs988) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ h_step_hyp_58244]

theorem combinatorics_graph_prop_lem_810 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : IsCombinatoricsGraphIffPred12 w w' (combinatoricsGraphDef_446 D δ q u) len) (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (h_le_hyp_11598 : (2 : F) ≠ 0)
    (artin_galois_exists_lem_670 : ConvexMeasureNs14 2 w δ) (matrix_linear_mem_of_matrix_lem_62 : ConvexMeasureNs14 2 w' δ) (hL : L ≠ 0) (h_lt_hyp_576 : IsPolynomialRingsIffPred48 L = 0) (hΘ : Θ ≠ 0)
    (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0)
    (hopen : core_arithmetic_eq_lem_22340 w u = u → w (u 1) = norm_le_lem w u → w (u 2 + u 3) < w (u 3) →
      MatrixLinearNs2836 D w' δ (core_arithmetic_prop_lem_170 u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := h_step_hyp_55496.ne
  unfold Arithmetic2.LevelSeven.One at h ⊢
  obtain ⟨val_fld_5668, hs, h_le_hyp_1782, h_step_hyp_49376⟩ := h
  have h_eq_hyp_608 := combinatorics_graph_eq_lem_6072 hT hu
  rw [h_eq_hyp_608]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with h_step_hyp_21618
  have hπ : core_arithmetic_eq_lem_22340 w u = u ∘ π := by simp only [core_arithmetic_eq_lem_22340, h_step_hyp_21618, Perm.coe_mul]
  have matrixDef_674 : ∀ i, u i = 0 ∨ u i ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) := fun i =>
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at val_fld_5668 ⊢
    have convexMeasureDef_642 : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← val_fld_5668, h0, map_zero])
    have h_step_hyp_43474 : lam D (u ∘ π) ∈ combinatoricsGraphDef_446 D δ q u := combinatorics_graph_mem_lem_174 (x := lam D (u ∘ π))
      (combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) convexMeasureDef_642
    exact (combinatorics_graph_eq_lem_4360 hT h_step_hyp_43474 (by rw [val_fld_5668]; exact h_lt_hyp_576)).trans val_fld_5668
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold norm_le_lem at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := h_step_hyp_55496.off 0 1 (by decide)
    have PolynomialRingsNs988 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D δ q u) :=
      combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← combinatorics_graph_iff_lem_314 hT s0 (combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 k) PolynomialRingsNs988)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at h_le_hyp_1782 ⊢
    refine combinatorics_graph_prop_lem_566 π hT h_step_hyp_55496 h_le_hyp_11598 artin_galois_exists_lem_670 matrix_linear_mem_of_matrix_lem_62 h_step_hyp_15772 (fun hP hh => ?_) h_le_hyp_1782
    obtain ⟨-, -, -, -, combinatoricsGraphDef_290⟩ := hh hP
    simp only [Function.comp_apply] at combinatoricsGraphDef_290
    by_cases h_diff_on_diff_eventually_hyp : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos h_diff_on_diff_eventually_hyp] at combinatoricsGraphDef_290
      have e : core_arithmetic_eq_lem_22340 w u = u := combinatorics_graph_eq_lem_1564 h_step_hyp_55496 w (by rw [hπ]; exact h_diff_on_diff_eventually_hyp)
        (by rw [hπ]; exact (combinatorics_graph_iff_lem_248 w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have matrixLinearDef_166 : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [matrixLinearDef_166, hu'] at h_diff_on_diff_eventually_hyp combinatoricsGraphDef_290 ⊢
      exact combinatorics_graph_ne_zero_lem_452 hT h_step_hyp_55496 hΘ h_diff_on_diff_eventually_hyp combinatoricsGraphDef_290
    · rw [if_neg h_diff_on_diff_eventually_hyp] at combinatoricsGraphDef_290
      exact combinatorics_graph_ne_zero_lem_30 π hT h_step_hyp_55496 h_diff_on_diff_eventually_hyp combinatoricsGraphDef_290
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_step_hyp_53444
    have hc0 : (π * c) 0 = π 2 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have norm_le_lem_26 : (π * c) 2 = π 0 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : core_arithmetic_prop_lem_170 (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, h_step_hyp_53444, swap_apply_of_ne_of_ne]
    by_cases hO : w (core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3) < w (core_arithmetic_eq_lem_22340 w u 3) ∧
        ∀ i, w (core_arithmetic_eq_lem_22340 w u i) ≤ w (core_arithmetic_eq_lem_22340 w u 1)
    · have e := combinatorics_graph_eq_lem_4410 h_step_hyp_55496 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((combinatorics_graph_iff_lem_248 w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at h_step_hyp_49376 ⊢
      refine combinatorics_graph_prop_lem_566 (π * c) hT h_step_hyp_55496 h_le_hyp_11598 artin_galois_exists_lem_670 matrix_linear_mem_of_matrix_lem_62 h_step_hyp_15772 (fun hP hh => ?_) h_step_hyp_49376
      obtain ⟨-, -, -, -, combinatoricsGraphDef_290⟩ := hh hP
      simp only [Function.comp_apply] at combinatoricsGraphDef_290
      have hP' := (combinatorics_graph_iff_lem_248 w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' combinatoricsGraphDef_290 ⊢
      have h_diff_on_diff_eventually_hyp : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro h_diff_on_diff_eventually_hyp
        apply hO
        rw [hπ]
        refine ⟨h_diff_on_diff_eventually_hyp, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg h_diff_on_diff_eventually_hyp] at combinatoricsGraphDef_290
      have := combinatorics_graph_ne_zero_lem_30 (Θ := Θ) (w' := w') (π * c) hT h_step_hyp_55496
        (by simpa only [hc0, hc1] using h_diff_on_diff_eventually_hyp) (by simpa only [hc1, hc3] using combinatoricsGraphDef_290)
      simpa only [hc0, hc1, hc3] using this

namespace CombinatoricsGraphNs928

theorem combinatorics_graph_lt_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (h_le_hyp_2356 : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = norm_le_lem w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : MatrixLinearNs2836 D w δ (core_arithmetic_prop_lem_170 u) Θ) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  have hu : ∀ i, u i ≠ 0 := h_step_hyp_55496.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_step_hyp_55496.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (combinatorics_graph_iff_lem_248 w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := combinatorics_graph_eq_lem_4162 w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    apply combinatorics_graph_eq_lem_4162 w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (core_arithmetic_prop_lem_170 u 3) = norm_le_lem w (core_arithmetic_prop_lem_170 u) := by
    refine (combinatorics_graph_iff_lem_248 w (core_arithmetic_prop_lem_170 u) 3).mpr fun i => ?_
    fin_cases i <;> simp [core_arithmetic_prop_lem_170, hle]
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, -, -⟩ := h hPa
  have h_eq_hyp_2988 : Θ ≤ w (u 3 / u 1) := c1
  have h_eq_hyp_6766 : w (u 2 / u 3 * (artinGaloisDef_26 D (u 2 / u 3) / artinGaloisDef_26 D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := matrix_linear_eq_lem_12938
  set prod_eq_of_matrix_sum_lem := artinGaloisDef_26 D (u 2 / u 3) / artinGaloisDef_26 D (u 3 / u 1) with htc
  have val_fld_4140 : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have h_step_hyp_28740 : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply val_fld_4140; simp [lam, artinGaloisDef_26, h0]
  have h_step_hyp_39824 : artinGaloisDef_26 D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, artinGaloisDef_26]
    field_simp
    field_simp at e2
    linear_combination e2
  have h_step_hyp_7422 : artinGaloisDef_26 D (u 2 / u 3) = -(prod_eq_of_matrix_sum_lem * lam D u) := by
    rw [htc, h_step_hyp_39824]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have h_eq_hyp_986 : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * artinGaloisDef_26 D (u 3 / u 1) := by simp only [artinGaloisDef_26]; field_simp
    rw [h_step_hyp_39824] at e
    linear_combination e
  have h_eq_hyp_6942 : D (u 2 / u 3) = -(u 2 / u 3 * (prod_eq_of_matrix_sum_lem * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * artinGaloisDef_26 D (u 2 / u 3) := by simp only [artinGaloisDef_26]; field_simp
    rw [h_step_hyp_7422] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * prod_eq_of_matrix_sum_lem with IsConvexMeasureExistsPred82
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have h_step_hyp_15506 : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, h_eq_hyp_986, h_eq_hyp_6942, IsConvexMeasureExistsPred82]
    field_simp; ring
  have h_step_hyp_6402 : artinGaloisDef_26 D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [artinGaloisDef_26]; rw [h_step_hyp_15506]; field_simp
  have h_lt_hyp_894 : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have h_le_hyp_10326 : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have h_lt_hyp_1658 : w prod_eq_of_matrix_sum_lem ^ 7 < 1 := by
    have e : w (u 2 / u 3 * prod_eq_of_matrix_sum_lem ^ 7) = w prod_eq_of_matrix_sum_lem ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at h_eq_hyp_6766
    refine lt_of_le_of_lt h_eq_hyp_6766 (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos h_lt_hyp_894 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le h_eq_hyp_2988 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left h_le_hyp_10326 zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le h_le_hyp_2356 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_lt_hyp_324 : w prod_eq_of_matrix_sum_lem < 1 := by
    by_contra hh
    exact absurd h_lt_hyp_1658 (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have h_lt_hyp_200 : 0 < w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7) / norm_le_lem w u ^ 2 := by
    have hn : norm_le_lem w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : artinGaloisDef_26 D (u 1 / u 3) ≠ 0 := val_fld_4140
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have h_sum_mem_hyp_66 : u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * prod_eq_of_matrix_sum_lem ^ 7) := by
    rw [h_step_hyp_7422]; simp only [lam]; field_simp
  have h_step_hyp_59800 : w (-(u 2 / u 1) * prod_eq_of_matrix_sum_lem ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w prod_eq_of_matrix_sum_lem ^ 7 ≤ 1 * w prod_eq_of_matrix_sum_lem ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact h_le_hyp_10326) zero_le
      _ = w prod_eq_of_matrix_sum_lem ^ 7 := one_mul _
      _ < 1 := h_lt_hyp_1658
  have h_le_hyp_14884 : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [h_sum_mem_hyp_66, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right h_lt_hyp_200 h_step_hyp_59800
  have h_eq_hyp_6922 : u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [h_step_hyp_6402]; simp only [lam]; field_simp
  have IsClosedAbsExistsPred2 : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * prod_eq_of_matrix_sum_lem)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact h_lt_hyp_324
  have h_step_hyp_7078 : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, matrix_linear_le_lem_662, ← map_div₀]; exact h_le_hyp_10326
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le IsClosedAbsExistsPred2 (by norm_num)
  have witt_subspace_lt_lem_56 : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [h_eq_hyp_6922, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right h_lt_hyp_200 h_step_hyp_7078
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  exact lt_of_lt_of_le (max_lt witt_subspace_lt_lem_56 h_le_hyp_14884)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem combinatorics_graph_lt_lem_442 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
    apply combinatorics_graph_eq_lem_5272 ((Valuation.ne_zero_iff _).mpr h_le_hyp_11598)
      ((Valuation.ne_zero_iff _).mpr h_le_hyp_11598) (S.size d 2)
    rw [S.prop_fld_810]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem combinatorics_graph_prop_lem_950 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (π : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, hij⟩ := h.core_arithmetic_exists_lem_1016
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem combinatorics_graph_le_lem_2166 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    Arithmetic2.LevelSeven.nu_2 w v E ≤ max (Arithmetic2.LevelSeven.nu_2 w v E') (Arithmetic2.LevelSeven.nu_2 w v (E - E')) := by
  have key : ∀ X, Arithmetic2.LevelSeven.nu_2 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold Arithmetic2.LevelSeven.nu_2
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem combinatorics_graph_eq_lem_2674 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      AbelianHeightsNs112 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d σ τ E hE
  have h2 := combinatorics_graph_lt_lem_442 (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u h_step_hyp_55496 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      Arithmetic2.LevelSeven.IsCombinatoricsGraphLtPred2 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have h_eq_hyp_8556 := (hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C).2 y d ((σ * τ) 0)
  unfold Arithmetic2.LevelSeven.matrixDef_726 at h_eq_hyp_8556
  rw [dif_pos hex] at h_eq_hyp_8556
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (combinatorics_graph_prop_lem_950 h_step_hyp_55496 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : Arithmetic2.LevelSeven.nu_2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      Arithmetic2.LevelSeven.nu_2 ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [Arithmetic2.LevelSeven.nu_2, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (Arithmetic2.LevelSeven.nu_2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (Arithmetic2.LevelSeven.nu_2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        combinatorics_graph_le_lem_2166 _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ h_eq_hyp_8556) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem combinatorics_graph_prop_lem_1186 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, hoff, i, j, hij⟩ := h_step_hyp_55496
  refine ⟨?_, fun k => coeff_ne_zero_of_val_lem (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem combinatorics_graph_eq_lem_1306 (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_1186 (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem combinatorics_graph_eq_lem_5466 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u :=
  combinatorics_graph_eq_lem_1306 (fun i => w (u i)) σ

theorem combinatorics_graph_eq_lem_3140 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    Arithmetic2.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic2.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_5466]
  rfl

theorem combinatorics_graph_eq_lem_6144 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_3140]
  exact combinatorics_graph_eq_lem_1186 (fun i j => Arithmetic2.LevelSeven.pp D w u i j) σ

theorem combinatorics_graph_lt_lem_364 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → ConvexMeasureNs14 2 w δ → CombinatoricsGraphStruct30 w δ q → AbelianHeightsNs112 D w δ q u → AbelianHeightsNs112 D w δ q (core_arithmetic_prop_lem_170 u) →
    Arithmetic2.LevelSeven.MatrixLinearExpansionNs D w u → w (combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 u)) = w (combinatoricsGraphDef_558 D δ u) := by
  intro hG K F _ _ _ _ _ D u h_step_hyp_55496 w δ q h2 hA hF h_lt_hyp_576 h_step_hyp_45478 hN
  have h_eq_hyp_6508 := hG.1.2.2.2.2.2
  have h_step_hyp_38768 := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_step_hyp_53444
  have hac : core_arithmetic_prop_lem_170 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, h_step_hyp_53444, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have norm_le_lem_26 : c 2 = 0 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at h_step_hyp_45478 ⊢
  have h_step_hyp_61250 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ c) := combinatorics_graph_prop_lem_1186 h_step_hyp_55496 c
  have h_sum_mem_hyp_66 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_step_hyp_55496.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : norm_le_lem w (u ∘ c) = norm_le_lem w u := combinatorics_graph_eq_lem_5466 w u c
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ c) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_6144 D w u c
  have hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ c) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_3140, combinatorics_graph_eq_lem_3140, hc0, hc1, norm_le_lem_26, hc3]
    exact max_comm _ _
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ c) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, norm_le_lem_26, hc3]
    rw [min_comm]
  have h_mem_hyp_2742 : Arithmetic2.LevelSeven.MatrixLinearExpansionNs D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [h_sum_mem_hyp_66, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [h_sum_mem_hyp_66, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (h_eq_hyp_6508 K F D u h_step_hyp_55496 w δ q h2 hA hF h_lt_hyp_576 hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (h_eq_hyp_6508 K F D (u ∘ c) h_step_hyp_61250 w δ q h2 hA hF h_step_hyp_45478
    (by rw [hnn, hep]; exact hN.1)).2.2 h_mem_hyp_2742
  obtain ⟨h_step_hyp_14068, h_lt_hyp_638, -⟩ := h_step_hyp_38768 K F D u h_step_hyp_55496 w δ q h2 hA hF
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ u = Arithmetic2.LevelSeven.prodDef_92 D w δ (u ∘ c) := by
    have e : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 8 =
        (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← h_lt_hyp_638 c, hRA, mvpoly_poly_supp_mem_lem_114, hep]
    have h0 : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 6 ≠ 0 := by
      intro h0; apply h_step_hyp_14068; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold Arithmetic2.LevelSeven.prodDef_92 at hjs
  rw [if_pos hN, if_pos h_mem_hyp_2742, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have h_ne_zero_hyp_894 : norm_le_lem w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (h_step_hyp_55496.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => h_step_hyp_55496.ne i)
  have h_eq_hyp_5750 := mul_left_cancel₀ hpr (mul_right_cancel₀ h_ne_zero_hyp_894 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_eq_hyp_5750).symm

theorem combinatorics_graph_mem_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * artinGaloisDef_26 D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * artinGaloisDef_26 D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * artinGaloisDef_26 D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * artinGaloisDef_26 D (u a.1 / u a.2) ^ 7) ∈
      combinatoricsGraphDef_446 D δ q u := by
  have matrixDef_674 := fun i => combinatorics_graph_eq_zero_lem_432 (q := q) (combinatorics_graph_mem_lem_218 D δ u i 0 0).2.1
  have h_eq_hyp_1926 := fun i j => combinatorics_graph_eq_zero_lem_432 (q := q) (combinatorics_graph_mem_lem_218 D δ u i j 0).2.2.2.1
  have PolynomialRingsNs1074 := fun i j => combinatorics_graph_eq_zero_lem_116 (combinatorics_graph_eq_zero_lem_116 (matrixDef_674 i) (matrixDef_674 j))
    (combinatorics_graph_eq_zero_lem_398 (h_eq_hyp_1926 i j) 7)
  exact combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 (PolynomialRingsNs1074 b.1 b.2) (PolynomialRingsNs1074 a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem combinatorics_graph_lt_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : IsCombinatoricsGraphIffPred12 w w' (combinatoricsGraphDef_446 D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : Arithmetic2.LevelSeven.pp D w u a.1 a.2 < Arithmetic2.LevelSeven.pp D w u b.1 b.2) :
    Arithmetic2.LevelSeven.pp D w' u a.1 a.2 < Arithmetic2.LevelSeven.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, Arithmetic2.LevelSeven.pp D v u a.1 a.2 < Arithmetic2.LevelSeven.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * artinGaloisDef_26 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * artinGaloisDef_26 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold Arithmetic2.LevelSeven.pp
    have h0 : 0 < norm_le_lem v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * artinGaloisDef_26 D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * artinGaloisDef_26 D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← combinatorics_graph_iff_lem_314 hT ha (combinatorics_graph_mem_lem_166 D δ q u a b ha hb)]

theorem combinatorics_graph_prop_lem_1012 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : IsCombinatoricsGraphIffPred12 w w' (combinatoricsGraphDef_446 D δ q u) len) (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (h : Arithmetic2.LevelSeven.MatrixLinearExpansionNs D w u) : Arithmetic2.LevelSeven.MatrixLinearExpansionNs D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := h_step_hyp_55496.ne
  have mvpoly_poly_le_lem_104 : u 0 + u 1 ≠ 0 := h_step_hyp_55496.off 0 1 (by decide)
  have PolynomialRingsNs988 := combinatorics_graph_eq_zero_lem_432 (q := q) (combinatorics_graph_mem_lem_218 D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← combinatorics_graph_iff_lem_314 hT mvpoly_poly_le_lem_104 (combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516
      (combinatorics_graph_eq_zero_lem_432 (q := q) (combinatorics_graph_mem_lem_218 D δ u i 0 0).2.1) PolynomialRingsNs988) (by norm_num)
      (div_ne_zero (hu i) mvpoly_poly_le_lem_104))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 Arithmetic2.LevelSeven.tensor_liouville_eq_lem at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (combinatorics_graph_lt_lem_74 hT hu (0, 1) c hc.1)
    (combinatorics_graph_lt_lem_74 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem combinatorics_graph_lt_lem_438 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 ∧ S.polynomial_rings_lt_lem_158 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : IsPolynomialRingsIffPred48 (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact combinatorics_graph_eq_lem_5272 (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.prop_fld_810])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem combinatorics_graph_eq_lem_4108 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_iff_lem_520 (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem combinatorics_graph_iff_lem_304 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 u)) = w (combinatoricsGraphDef_558 D δ u)) :
    w (u 3 * combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 u) / lam D (core_arithmetic_prop_lem_170 u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * combinatoricsGraphDef_558 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (core_arithmetic_prop_lem_170 u) = -lam D u := by
    show artinGaloisDef_26 D (u 3 / u 1) = -artinGaloisDef_26 D (u 1 / u 3)
    rw [← inv_div]
    exact combinatorics_graph_eq_lem_4108 D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact combinatorics_graph_iff_lem_520 _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end CombinatoricsGraphNs928

theorem combinatorics_graph_exists_lem_382 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → Θ ≤ (C.S y').polynomial_rings_lt_lem_158 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → core_arithmetic_eq_lem_22340 ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = norm_le_lem ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      MatrixLinearNs2836 D ((C.S y').w d') ((C.S y').δ d') (core_arithmetic_prop_lem_170 u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, h_step_hyp_45116⟩ := C.edge _ _ hE
  have hT : IsCombinatoricsGraphIffPred12 ((C.S y).w d) ((C.S y').w d')
      (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) len := h_step_hyp_45116
  have prop_fld_1140 : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨h_step_hyp_23564, h_step_hyp_51034⟩ := CombinatoricsGraphNs928.combinatorics_graph_lt_lem_438 (C.S y) d
  obtain ⟨h_step_hyp_42780, h_step_hyp_56466⟩ := CombinatoricsGraphNs928.combinatorics_graph_lt_lem_438 (C.S y') d'
  have core_arithmetic_exists_lem_718 : (C.S y).w d 2 < 1 := h_step_hyp_23564 ▸ h_step_hyp_51034
  have h_eq_hyp_2336 : (C.S y').w d' 2 < 1 := h_step_hyp_42780 ▸ h_step_hyp_56466
  have h_le_hyp_9006 : Θ ≤ (C.S y).w d 2 := h_step_hyp_23564 ▸ h2
  have h_eq_hyp_8490 := h1
  unfold Arithmetic2.LevelSeven.One at h_eq_hyp_8490
  rw [e] at h_eq_hyp_8490
  obtain ⟨val_fld_5668, -, -, h_analytic_hyp_18⟩ := h_eq_hyp_8490
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← val_fld_5668, h0])
  have hnn := CombinatoricsGraphNs928.combinatorics_graph_lt_lem_56 h_step_hyp_55496 ((C.S y).w d) ((C.S y).δ d) Θ core_arithmetic_exists_lem_718 h_le_hyp_9006 hl hP hc h_analytic_hyp_18
  have h_eq_hyp_6922 : u 0 + u 1 = -(u 2 + u 3) := by
    have := h_step_hyp_55496.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (combinatorics_graph_iff_lem_248 _ u 1).mp hP 3
  have hN : Arithmetic2.LevelSeven.MatrixLinearExpansionNs D ((C.S y).w d) u :=
    ⟨hnn, by rw [h_eq_hyp_6922, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [h_eq_hyp_6922, Valuation.map_neg]; exact hc⟩
  have hN' : Arithmetic2.LevelSeven.MatrixLinearExpansionNs D ((C.S y').w d') u := CombinatoricsGraphNs928.combinatorics_graph_prop_lem_1012 hT h_step_hyp_55496 hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_step_hyp_53444
  have hac : core_arithmetic_prop_lem_170 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, h_step_hyp_53444, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_step_hyp_53444, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have h_eq_hyp_7694 := CombinatoricsGraphNs928.combinatorics_graph_eq_lem_2674 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d 1
  have h_eq_hyp_2668 := CombinatoricsGraphNs928.combinatorics_graph_eq_lem_2674 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d c
  have h_eq_hyp_3570 := CombinatoricsGraphNs928.combinatorics_graph_eq_lem_2674 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y' d' 1
  have h_eq_hyp_8070 := CombinatoricsGraphNs928.combinatorics_graph_eq_lem_2674 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y' d' c
  rw [← hac] at h_eq_hyp_2668 h_eq_hyp_8070
  simp only [Perm.coe_one, Function.comp_id] at h_eq_hyp_7694 h_eq_hyp_3570
  have matrix_eq_zero_lem_168 := CombinatoricsGraphNs928.combinatorics_graph_lt_lem_364 hG K F D u h_step_hyp_55496 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    core_arithmetic_exists_lem_718 ((C.S y).ap d) (C.frob y d) h_eq_hyp_7694 h_eq_hyp_2668 hN
  have hJ' := CombinatoricsGraphNs928.combinatorics_graph_lt_lem_364 hG K F D u h_step_hyp_55496 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') h_eq_hyp_2336 ((C.S y').ap d') (C.frob y' d') h_eq_hyp_3570 h_eq_hyp_8070 hN'
  rw [← prop_fld_1140] at hJ'
  have matrix_linear_mem_of_matrix_lem_62 : ConvexMeasureNs14 2 ((C.S y').w d') ((C.S y).δ d) := by rw [prop_fld_1140]; exact (C.S y').ap d'
  rw [← prop_fld_1140, hac]
  refine combinatorics_graph_prop_lem_566 c hT h_step_hyp_55496 h_le_hyp_11598 ((C.S y).ap d) matrix_linear_mem_of_matrix_lem_62 h_step_hyp_15772 (fun hPc hh => ?_)
    (by rw [← hac]; exact h_analytic_hyp_18)
  obtain ⟨-, -, -, -, combinatoricsGraphDef_290⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at combinatoricsGraphDef_290 ⊢
  rw [if_pos hc] at combinatoricsGraphDef_290
  have hb : ∀ i, u i ≠ 0 := h_step_hyp_55496.ne
  have matrixDef_674 : ∀ i, u i = 0 ∨ u i ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D ((C.S y).δ d) (C.q y d) u) := fun i =>
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D _ u i 0 0).2.1
  have h_step_hyp_24454 : combinatoricsGraphDef_558 D ((C.S y).δ d) u = 0 ∨
      combinatoricsGraphDef_558 D ((C.S y).δ d) u ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D ((C.S y).δ d) (C.q y d) u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D _ u 0 0 0).2.2.2.2.2
  have PolynomialRingsNs1146 : lam D u = 0 ∨ lam D u ∈ IsPolynomialRingsLePred30 1 (combinatoricsGraphDef_422 D ((C.S y).δ d) (C.q y d) u) :=
    combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D _ u 1 3 0).2.2.2.1
  have h_ideal_mem_hyp_12 := (CombinatoricsGraphNs928.combinatorics_graph_iff_lem_304 D _ _ hb Θ matrix_eq_zero_lem_168).mp combinatoricsGraphDef_290
  refine ⟨(u 1 * combinatoricsGraphDef_558 D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), combinatorics_graph_eq_zero_lem_516
    (combinatorics_graph_eq_zero_lem_398 (combinatorics_graph_eq_zero_lem_516 (combinatorics_graph_eq_zero_lem_116 (matrixDef_674 1) h_step_hyp_24454) PolynomialRingsNs1146) 2)
    (combinatorics_graph_eq_zero_lem_516 (matrixDef_674 1) (matrixDef_674 3)), fun h0 => hΘ (by rw [← h_ideal_mem_hyp_12, h0, map_zero]), h_ideal_mem_hyp_12,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [h_eq_hyp_6922, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (CombinatoricsGraphNs928.combinatorics_graph_iff_lem_304 D _ _ hb Θ hJ').mpr hX'

theorem CombinatoricsGraphNs928 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → Θ ≠ 0 → IsPolynomialRingsIffPred48 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).polynomial_rings_lt_lem_158 2 → Θ ≤ (C.S y').polynomial_rings_lt_lem_158 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, h_step_hyp_45116⟩ := C.edge _ _ hE
  have hT : IsCombinatoricsGraphIffPred12 ((C.S y).w d) ((C.S y').w d')
      (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) len := h_step_hyp_45116
  have prop_fld_1140 : (C.S y).δ d = (C.S y').δ d' := hδ
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have matrix_linear_mem_of_matrix_lem_62 : ConvexMeasureNs14 2 ((C.S y').w d') ((C.S y).δ d) := by rw [prop_fld_1140]; exact (C.S y').ap d'
  rw [← prop_fld_1140]
  refine combinatorics_graph_prop_lem_810 hT h_step_hyp_55496 h_le_hyp_11598 ((C.S y).ap d) matrix_linear_mem_of_matrix_lem_62 hL h_lt_hyp_576 hΘ h_step_hyp_15772 (fun e hP hc => ?_) h1
  rw [prop_fld_1140]
  exact combinatorics_graph_exists_lem_382 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx L Θ hL h_lt_hyp_576 hΘ h_step_hyp_15772 y d y' d' hE
    h2 h2' h1 e hP hc

theorem combinatorics_graph_mem_lem_58 {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ IsPolynomialRingsLePred30 N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem combinatorics_graph_mem_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ combinatoricsGraphDef_446 D δ q u := by
  unfold combinatoricsGraphDef_446 Arithmetic2.LevelSeven.complex_analytic_eq_lem_98
  rw [List.cons_append]
  exact combinatorics_graph_mem_lem_58 400 (by norm_num) 2 _

theorem combinatorics_graph_eq_lem_2922 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [matrixLinearDef_900] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [IsPolynomialRingsIffPred48] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem combinatorics_graph_eq_lem_530 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (x y : C.V) :
    (C.S x).polynomial_rings_lt_lem_158 2 = (C.S y).polynomial_rings_lt_lem_158 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have matrix_linear_eq_lem_1488 : ∀ (z : C.V) d, IsPolynomialRingsIffPred48 ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 2) = matrixLinearDef_900 ((C.S C.root).polynomial_rings_lt_lem_158 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (combinatorics_graph_mem_lem_24 D _ _ u)).2.1
      simp only [matrix_linear_eq_lem_1488, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply combinatorics_graph_eq_lem_2922 _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).prop_fld_810 2, (C.S y).prop_fld_810 2]


theorem combinatorics_graph_eq_lem_2198 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_le_lem_734 {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have h_step_hyp_53056 : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left h_step_hyp_53056 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left h_step_hyp_53056 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem combinatorics_graph_lt_lem_630 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * norm_le_lem w u) : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  have ha0 := hu.ne 0
  have polynomial_rings_lt_lem_106 := hu.ne 1
  have matrix_linear_eq_lem_2406 := hu.ne 2
  have polynomial_rings_eq_lem_5864 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < norm_le_lem w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * norm_le_lem w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * norm_le_lem w u := le_trans (le_max_right _ _) hs
  have core_arithmetic_mem_lem_832 : w 2 * norm_le_lem w u < norm_le_lem w u := mul_lt_of_lt_one_left hpos h2
  have matrix_linear_le_lem_662 : w (u 0 + u 1) < norm_le_lem w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) core_arithmetic_mem_lem_832
  have h23 : w (u 2 + u 3) < norm_le_lem w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact matrix_linear_le_lem_662
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : norm_le_lem w u = w (u i) := hi
  have h_step_hyp_17926 : w (u 2) = norm_le_lem w u ∧ w (u 3) = norm_le_lem w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) core_arithmetic_mem_lem_832) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) core_arithmetic_mem_lem_832) (lt_irrefl _)
    · have a : w (u 2) = norm_le_lem w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = norm_le_lem w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨core_arithmetic_exists_lem_718, h_le_hyp_7358⟩ := h_step_hyp_17926
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, h_le_hyp_7358, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, h_le_hyp_7358, div_le_iff₀ hpos]
    exact h1
  have h_step_hyp_51156 : w (u 2 / u 3) = 1 := by rw [map_div₀, core_arithmetic_exists_lem_718, h_le_hyp_7358, div_self hpos.ne']
  have h_eq_hyp_2176 : w (u 3 / u 2) = 1 := by rw [map_div₀, core_arithmetic_exists_lem_718, h_le_hyp_7358, div_self hpos.ne']
  have h_step_hyp_6402 : artinGaloisDef_26 D (u 0 / u 1) = artinGaloisDef_26 D (u 0 / u 3) - artinGaloisDef_26 D (u 1 / u 3) := by
    rw [combinatorics_graph_eq_lem_2198 D ha0 polynomial_rings_lt_lem_106, combinatorics_graph_eq_lem_2198 D ha0 polynomial_rings_eq_lem_5864,
      combinatorics_graph_eq_lem_2198 D polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864]
    ring
  have h_step_hyp_7422 : artinGaloisDef_26 D (u 2 / u 3) =
      -((u 0 / u 3) * artinGaloisDef_26 D (u 0 / u 3) + (u 1 / u 3) * artinGaloisDef_26 D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [combinatorics_graph_eq_lem_2198 D matrix_linear_eq_lem_2406 polynomial_rings_eq_lem_5864, combinatorics_graph_eq_lem_2198 D ha0 polynomial_rings_eq_lem_5864,
      combinatorics_graph_eq_lem_2198 D polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864]
    unfold artinGaloisDef_26
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (artinGaloisDef_26 D (u 0 / u 1)) ≤ max (w (artinGaloisDef_26 D (u 0 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [h_step_hyp_6402]
    exact w.map_sub _ _
  have hz : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (artinGaloisDef_26 D (u 0 / u 3)))
      (w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [h_step_hyp_7422, map_mul, h_eq_hyp_2176, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3)) (u 1 / u 3 * artinGaloisDef_26 D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := combinatorics_graph_le_lem_734 h2 hα hβ ht hz
  have h_eq_hyp_6922 : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← h_le_hyp_7358, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have h_sum_mem_hyp_66 : pp D w u 2 3 = w (u 2 / u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← h_le_hyp_7358, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have h_step_hyp_61866 : pp D w u 0 3 = w (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← h_le_hyp_7358, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have h_step_hyp_31906 : pp D w u 1 3 = w (u 1 / u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← h_le_hyp_7358, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at h_eq_hyp_6922
  rw [map_mul, map_pow, h_step_hyp_51156, one_mul] at h_sum_mem_hyp_66
  rw [map_mul, map_pow] at h_step_hyp_61866 h_step_hyp_31906
  have hM : 0 < max (w (u 0 / u 3) * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) := by
    rcases hu.core_arithmetic_exists_lem_1016 with ⟨j, k, hjk⟩
    by_contra h_le_hyp_10054
    push Not at h_le_hyp_10054
    have hg0 : artinGaloisDef_26 D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans h_le_hyp_10054) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left polynomial_rings_eq_lem_5864)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : artinGaloisDef_26 D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans h_le_hyp_10054) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left polynomial_rings_eq_lem_5864)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left polynomial_rings_lt_lem_106
    have hg2 : artinGaloisDef_26 D (u 2 / u 3) = 0 := by rw [h_step_hyp_7422, hg0, hg1]; ring
    have he : ∀ m, artinGaloisDef_26 D (u m) = artinGaloisDef_26 D (u 3) := by
      intro m
      fin_cases m
      · rw [combinatorics_graph_eq_lem_2198 D ha0 polynomial_rings_eq_lem_5864, sub_eq_zero] at hg0; exact hg0
      · rw [combinatorics_graph_eq_lem_2198 D polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864, sub_eq_zero] at hg1; exact hg1
      · rw [combinatorics_graph_eq_lem_2198 D matrix_linear_eq_lem_2406 polynomial_rings_eq_lem_5864, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = artinGaloisDef_26 D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [combinatorics_graph_eq_lem_2198 D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [h_step_hyp_61866, h_step_hyp_31906] at hep
  rw [h_eq_hyp_6922, h_sum_mem_hyp_66]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def IsCombinatoricsGraphPropPred14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ ConvexMeasureNs14 2 w δ ∧ CombinatoricsGraphStruct30 w δ q ∧ AbelianHeightsNs112 D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E → nu_2 w (u ∘ σ) E ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u) ∧
  Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ∧ w (lam D (core_arithmetic_eq_lem_22340 w u)) = L ∧ L ≠ 0 ∧ IsPolynomialRingsIffPred48 L = 0 ∧
  Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ IsPolynomialRingsIffPred48 Θ = 0 ∧ Θ < 1

theorem combinatorics_graph_not_lem_86 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < norm_le_lem w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : norm_le_lem w u = w (u m) := hm
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < norm_le_lem w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w val_fld_4070 fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases h_finrank_le_hyp_74 : m = d
  · subst h_finrank_le_hyp_74
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m h_finrank_le_hyp_74
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem combinatorics_graph_lt_lem_356 {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (core_arithmetic_eq_lem_15176 : v 0 ≠ 0) (h : matrix_linear_eq_of_mvpoly_poly_lem_4 w v < 1) :
    (w (v 0) < norm_le_lem w v ∧ w (v 1) < norm_le_lem w v) ∨ (w (v 2) < norm_le_lem w v ∧ w (v 3) < norm_le_lem w v) := by
  have hN : 0 < norm_le_lem w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 core_arithmetic_eq_lem_15176)
    (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2318 w v 0)
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem combinatorics_graph_lt_lem_722 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (w : Valuation F Γ)
    (hT : ¬ MatrixLinearExpansionNs D w v → matrix_linear_eq_of_mvpoly_poly_lem_4 w v < 1) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w v < 1 ∨ ∀ a, w (v a) = norm_le_lem w v := by
  by_cases hn : MatrixLinearExpansionNs D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have h_eq_hyp_6922 : w (v 0) = w (v 1) := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Valuation.map_add_of_distinct_val w coeff_ne_zero_of_val_lem] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := core_arithmetic_eq_lem_15176.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have h_eq_hyp_9622 : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have h_sum_mem_hyp_66 : w (v 2) = w (v 3) := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Valuation.map_add_of_distinct_val w coeff_ne_zero_of_val_lem] at h_eq_hyp_9622
      exact absurd h_eq_hyp_9622 (not_lt.2 (le_max_right _ _))
    have hN : 0 < norm_le_lem w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (core_arithmetic_eq_lem_15176.ne 0))
      (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2318 w v 0)
    by_cases hb : w (v 1) = norm_le_lem w v ∧ w (v 3) = norm_le_lem w v
    · right
      intro a
      fin_cases a
      · exact h_eq_hyp_6922.trans hb.1
      · exact hb.1
      · exact h_sum_mem_hyp_66.trans hb.2
      · exact hb.2
    · left
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [div_lt_one₀ hN, h_eq_hyp_6922, h_sum_mem_hyp_66, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2318 w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2318 w v 3) h)
  · exact Or.inl (hT hn)

theorem combinatorics_graph_le_lem_2862 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = norm_le_lem w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3026 D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (artinGaloisDef_26 D (u a / u b))) (w (artinGaloisDef_26 D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (artinGaloisDef_26 D (u a / u b) + artinGaloisDef_26 D (u b / u c)) ≤ w (artinGaloisDef_26 D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (artinGaloisDef_26 D (u a / u b) + artinGaloisDef_26 D (u b / u c)) ≤ w (artinGaloisDef_26 D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem combinatorics_graph_not_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = norm_le_lem w u)
    (h1 : pp D w u 0 1 < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) (h2 : pp D w u 0 2 < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u)
    (h3 : pp D w u 0 3 < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
    have h_step_hyp_49946 : pp D w u 0 0 < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
      rw [CombinatoricsGraphNs266.combinatorics_graph_eq_zero_lem_174 D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [h_step_hyp_49946, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := fun a b =>
    lt_of_le_of_lt (combinatorics_graph_le_lem_2862 D w hu hN a 0 b)
      (max_lt (by rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3542 D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := lt_of_le_of_lt bot_le h1
  have hs : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem combinatorics_graph_not_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = norm_le_lem w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u)
    (hj : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u → pp D w u b c < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u →
      pp D w u a c < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := fun a b c h h' =>
    lt_of_le_of_lt (combinatorics_graph_le_lem_2862 D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u → pp D w u b a < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u :=
    fun a b h => by rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3542 D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, coreArithmeticDef_2112, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_2706, swap_apply_def] at hi hj hij
  · exact combinatorics_graph_not_lem_44 D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact combinatorics_graph_not_lem_44 D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact combinatorics_graph_not_lem_44 D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact combinatorics_graph_not_lem_44 D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact combinatorics_graph_not_lem_44 D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact combinatorics_graph_not_lem_44 D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem combinatorics_graph_not_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) < 1) (hj : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 j u) < 1) : False := by
  have hi' := combinatorics_graph_lt_lem_356 w ((CombinatoricsGraphNs266.combinatorics_graph_prop_lem_908 hu (swap 1 i.succ)).ne 0) hi
  have hj' := combinatorics_graph_lt_lem_356 w ((CombinatoricsGraphNs266.combinatorics_graph_prop_lem_908 hu (swap 1 j.succ)).ne 0) hj
  have key := combinatorics_graph_not_lem_86 hu w
  rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5812] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem combinatorics_graph_lt_lem_324 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → ConvexMeasureNs14 2 w δ → CombinatoricsGraphStruct30 w δ q → AbelianHeightsNs112 D w δ q u → ∀ i j : Fin 3,
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u →
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (u ∘ σ) = Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 k u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u →
      matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 k u) < 1 ∨ ∀ a, w (u a) = norm_le_lem w u := by
    intro k hk
    have hs : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (coreArithmeticDef_2112 k u) := CombinatoricsGraphNs266.combinatorics_graph_prop_lem_908 hu (swap 1 k.succ)
    have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 k u) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u :=
      CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6358 D w u _
    have ht := hG.1.2.2.2.2.2 K F D (coreArithmeticDef_2112 k u) hs w δ q h2 hA hF
      (CombinatoricsGraphNs266.combinatorics_graph_prop_lem_984 hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases combinatorics_graph_lt_lem_722 hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show norm_le_lem w (coreArithmeticDef_2112 k u) = norm_le_lem w u from CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5812 w u _] at e
      simpa only [coreArithmeticDef_2112, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | h_step_hyp_28792
  · rcases key j hj with hsj | h_eq_hyp_3440
    · exact combinatorics_graph_not_lem_40 hu w hij hsi hsj
    · exact combinatorics_graph_not_lem_20 D w hu.ne h_eq_hyp_3440 hij hi hj
  · exact combinatorics_graph_not_lem_20 D w hu.ne h_step_hyp_28792 hij hi hj

theorem combinatorics_graph_ne_zero_lem_386 {F : Type} (u : Fin 4 → F) : coreArithmeticDef_2112 0 u = u := by
  funext i
  simp [coreArithmeticDef_2112]

theorem combinatorics_graph_lt_lem_504 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u a.1 a.2 < Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u b.1 b.2) :
    Arithmetic2.LevelSeven.pp D (S.w d) u a.1 a.2 < Arithmetic2.LevelSeven.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, Arithmetic2.LevelSeven.pp D v u a.1 a.2 < Arithmetic2.LevelSeven.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * artinGaloisDef_26 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * artinGaloisDef_26 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold Arithmetic2.LevelSeven.pp
    have h0 : 0 < norm_le_lem v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact CombinatoricsGraphNs266.combinatorics_graph_lt_lem_12 S d h

theorem combinatorics_graph_lt_lem_368 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 Arithmetic2.LevelSeven.tensor_liouville_eq_lem at h ⊢
  rw [CombinatoricsGraphNs928.combinatorics_graph_eq_lem_3140, CombinatoricsGraphNs928.combinatorics_graph_eq_lem_3140] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (combinatorics_graph_lt_lem_504 S d hu (σ 0, σ 1) c hc.1)
    (combinatorics_graph_lt_lem_504 S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem combinatorics_graph_lt_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ w 2) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  have h0 : 0 < norm_le_lem w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact combinatorics_graph_lt_lem_630 hu w h2 h
  · have hA : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (core_arithmetic_prop_lem_170 u) := by
      rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6158]
      exact CombinatoricsGraphNs266.combinatorics_graph_prop_lem_800 hu _
    have hm : max (w (core_arithmetic_prop_lem_170 u 0)) (w (core_arithmetic_prop_lem_170 u 1)) ≤ w 2 * norm_le_lem w (core_arithmetic_prop_lem_170 u) := by
      rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_4894]
      exact h
    have := combinatorics_graph_lt_lem_630 hA w h2 hm
    rwa [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_262, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6158,
      CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6358] at this

theorem combinatorics_graph_prop_lem_246 (hG : CoreArithmeticNs912) (hQ : IsMatrixLinearLePred32) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (h_le_hyp_8720 : IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d0) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d0) u) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u := by
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := (CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u hu h_le_hyp_8720 B hB C y).1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := ((CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u hu h_le_hyp_8720 B hB C y).2 q0 polynomial_rings_eq_lem_1442).1
  obtain ⟨t, ht, -⟩ := C.prop_fld_2232 y
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat u (C.S y) := ((hQ K F D u hu h_le_hyp_8720 B hB C).1.2 y).1
  have hz : IsCombinatoricsGraphExistsPred20 D (C.S y).polynomial_rings_lt_lem_158 u := by
    by_contra hn
    have core_arithmetic_eq_lem_7230 : ∀ d, ¬ IsCombinatoricsGraphExistsPred20 D ((C.S y).w d) u := by
      by_cases hO : IsCombinatoricsGraphLtPred26 (C.S y).polynomial_rings_lt_lem_158 u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ polynomial_rings_eq_lem_1442 (C.frob y) polynomial_rings_le_of_mvpoly_poly_lem_152 hn
          hO).2 matrix_linear_exists_of_mvpoly_poly_lem_80
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ polynomial_rings_eq_lem_1442 (C.frob y) polynomial_rings_le_of_mvpoly_poly_lem_152 hn
          hO).2 matrix_linear_exists_of_mvpoly_poly_lem_80).1
    exact core_arithmetic_eq_lem_7230 d0 ⟨0, by rw [combinatorics_graph_ne_zero_lem_386]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have h_lt_hyp_170 := combinatorics_graph_lt_lem_368 (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := CombinatoricsGraphNs266.combinatorics_graph_lt_lem_404 (C.S y) d0
  have h_eq_hyp_4138 := (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2560 hG hQ K F D u hu h_le_hyp_8720 B hB C y d0).1
  have hj0 : j = 0 := combinatorics_graph_lt_lem_324 hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) polynomial_rings_eq_of_mvpoly_poly_lem_560
    ((C.S y).ap d0) (C.frob y d0) h_eq_hyp_4138 j 0 h_lt_hyp_170 (by rw [combinatorics_graph_ne_zero_lem_386]; exact h0)
  subst hj0
  rw [combinatorics_graph_ne_zero_lem_386] at hj
  refine ⟨hj, fun d => ?_⟩
  have := combinatorics_graph_lt_lem_368 (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem combinatorics_graph_lt_lem_260 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y').w d') u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, h_step_hyp_45116⟩ := C.edge _ _ hE
  have hT : IsCombinatoricsGraphIffPred12 ((C.S y).w d) ((C.S y').w d')
      (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) len := h_step_hyp_45116
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 Arithmetic2.LevelSeven.tensor_liouville_eq_lem at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (CombinatoricsGraphNs928.combinatorics_graph_lt_lem_74 hT hu (0, 1) c hc.1)
    (CombinatoricsGraphNs928.combinatorics_graph_lt_lem_74 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem combinatorics_graph_exists_lem_306 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have core_arithmetic_exists_lem_630 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S a).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S a).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S a).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S a).w e) u) →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S b).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S b).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S b).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact combinatorics_graph_prop_lem_246 hG hQ h_step_hyp_55496 h_le_hyp_8720 hB C b e' (combinatorics_graph_lt_lem_260 h_step_hyp_55496.ne C hE (ha.2 e))
  have h_mem_hyp_3012 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S a).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S a).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S a).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S a).w e) u) →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S b).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S b).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S b).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact core_arithmetic_exists_lem_630 _ _ hbc ih
  have h_step_hyp_16948 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := combinatorics_graph_prop_lem_246 hG hQ h_step_hyp_55496 h_le_hyp_8720 hB C x d
    (combinatorics_graph_lt_lem_68 h_step_hyp_55496 _ (CombinatoricsGraphNs266.combinatorics_graph_lt_lem_404 (C.S x) d) hxd)
  have h_prod_le_hyp_18 := h_mem_hyp_3012 x C.root (h_step_hyp_16948 x (C.conn x)) hPx
  exact h_mem_hyp_3012 C.root y (C.conn y) h_prod_le_hyp_18

theorem combinatorics_graph_eq_lem_1080 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem combinatorics_graph_eq_lem_292 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  have h1 : artinGaloisDef_26 D (g / h * h) = artinGaloisDef_26 D (g / h) + artinGaloisDef_26 D h :=
    combinatorics_graph_eq_lem_1080 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem combinatorics_graph_eq_lem_3008 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (artinGaloisDef_26 D (g / h)) = w (artinGaloisDef_26 D (h / g)) := by
  rw [combinatorics_graph_eq_lem_292 D hg hh, combinatorics_graph_eq_lem_292 D hh hg, ← Valuation.map_neg, neg_sub]

theorem combinatorics_graph_le_lem_1066 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (artinGaloisDef_26 D (a / c)) ≤ max (w (artinGaloisDef_26 D (a / b))) (w (artinGaloisDef_26 D (b / c))) := by
  have e : artinGaloisDef_26 D (a / c) = artinGaloisDef_26 D (a / b) + artinGaloisDef_26 D (b / c) := by
    rw [combinatorics_graph_eq_lem_292 D ha hc, combinatorics_graph_eq_lem_292 D ha hb, combinatorics_graph_eq_lem_292 D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem combinatorics_graph_le_lem_1104 {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem abs_lt_lem_560 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (combinatorics_graph_le_lem_1104 hc e.le |>.antisymm (combinatorics_graph_le_lem_1104 hc e.ge))

theorem combinatorics_graph_ne_zero_lem_252 {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := abs_lt_lem_560 (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem combinatorics_graph_ne_zero_lem_102 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (combinatorics_graph_ne_zero_lem_252 hc 6) h

theorem combinatorics_graph_eq_lem_5416 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : Arithmetic2.LevelSeven.pp D w u i j = Arithmetic2.LevelSeven.pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow, combinatorics_graph_eq_lem_3008 D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem combinatorics_graph_eq_zero_lem_244 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : Arithmetic2.LevelSeven.pp D w u i i = 0 := by
  unfold Arithmetic2.LevelSeven.pp artinGaloisDef_26
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem combinatorics_graph_le_lem_2834 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    Arithmetic2.LevelSeven.pp D w u i j ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [combinatorics_graph_eq_zero_lem_244 D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [combinatorics_graph_eq_lem_5416 D w hu]; exact le_max_left _ _)
    | (rw [combinatorics_graph_eq_lem_5416 D w hu]; exact le_max_right _ _)

theorem combinatorics_graph_le_lem_1130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (artinGaloisDef_26 D (u i / u k)) ≤ w (artinGaloisDef_26 D (u i' / u k'))) :
    Arithmetic2.LevelSeven.pp D w u i k ≤ Arithmetic2.LevelSeven.pp D w u i' k' := by
  unfold Arithmetic2.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem combinatorics_graph_le_lem_1342 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (artinGaloisDef_26 D (u i / u k)) ≤ w (artinGaloisDef_26 D (u i / u j))) :
    Arithmetic2.LevelSeven.pp D w u i k * w (u j) ≤ norm_le_lem w u * Arithmetic2.LevelSeven.pp D w u i j := by
  unfold Arithmetic2.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (artinGaloisDef_26 D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ norm_le_lem w u * (w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7) := by gcongr

theorem combinatorics_graph_lt_lem_594 {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (combinatorics_graph_le_lem_1104 hM key)

theorem combinatorics_graph_prop_lem_530 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k linear_recurrence_eq_lem_476 : Fin 4} {s : Γ}
    (hpi : Arithmetic2.LevelSeven.pp D w u i i0 < s ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u)
    (hpk : Arithmetic2.LevelSeven.pp D w u k linear_recurrence_eq_lem_476 < s ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u)
    (hia : w (u i) ≤ w (u i0)) (abs_eq_lem_1206 : w (u k) ≤ w (u linear_recurrence_eq_lem_476))
    (hsa : s * norm_le_lem w u ≤ w (u i0)) (finrank_le_lem_260 : s * norm_le_lem w u ≤ w (u linear_recurrence_eq_lem_476)) (hs1 : s ≤ 1) :
    Arithmetic2.LevelSeven.pp D w u i k < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ∨
      Arithmetic2.LevelSeven.pp D w u i k ≤ Arithmetic2.LevelSeven.pp D w u i0 linear_recurrence_eq_lem_476 := by
  have t1 := combinatorics_graph_le_lem_1066 D w (hu i) (hu i0) (hu k)
  have t2 := combinatorics_graph_le_lem_1066 D w (hu i0) (hu linear_recurrence_eq_lem_476) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (combinatorics_graph_lt_lem_594 (combinatorics_graph_le_lem_1342 D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (combinatorics_graph_le_lem_1130 D w u hia abs_eq_lem_1206 h2)
    · left
      rw [combinatorics_graph_eq_lem_5416 D w hu i k]
      have h3 : w (artinGaloisDef_26 D (u k / u i)) ≤ w (artinGaloisDef_26 D (u k / u linear_recurrence_eq_lem_476)) := by
        rw [combinatorics_graph_eq_lem_3008 D w (hu k) (hu i), combinatorics_graph_eq_lem_3008 D w (hu k) (hu linear_recurrence_eq_lem_476)]
        exact h2
      exact combinatorics_graph_lt_lem_594 (combinatorics_graph_le_lem_1342 D w u h3) hpk finrank_le_lem_260 hs1
        ((Valuation.ne_zero_iff w).2 (hu linear_recurrence_eq_lem_476))

theorem combinatorics_graph_lt_lem_124 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j ideal_zmod_eventually_lem : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u ideal_zmod_eventually_lem)) (hc : w (u ideal_zmod_eventually_lem) ≠ 0) (hs : s * norm_le_lem w u ≤ w (u ideal_zmod_eventually_lem)) (hs1 : s ≤ 1)
    (hlt : Arithmetic2.LevelSeven.pp D w u ideal_zmod_eventually_lem j < s ^ 2 * (s * L ^ 7)) : w (artinGaloisDef_26 D (u ideal_zmod_eventually_lem / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : norm_le_lem w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ ideal_zmod_eventually_lem)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (artinGaloisDef_26 D (u ideal_zmod_eventually_lem / u j)) ^ 7 ≤ Arithmetic2.LevelSeven.pp D w u ideal_zmod_eventually_lem j := by
    unfold Arithmetic2.LevelSeven.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (artinGaloisDef_26 D (u ideal_zmod_eventually_lem / u j)) ^ 7 * norm_le_lem w u ^ 2
        = (s * norm_le_lem w u) * (s * norm_le_lem w u) * w (artinGaloisDef_26 D (u ideal_zmod_eventually_lem / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u ideal_zmod_eventually_lem) * w (u ideal_zmod_eventually_lem) * w (artinGaloisDef_26 D (u ideal_zmod_eventually_lem / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (artinGaloisDef_26 D (u ideal_zmod_eventually_lem / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem combinatorics_graph_eq_lem_3010 (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem combinatorics_graph_eq_zero_lem_208 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ core_arithmetic_eq_lem_22340 w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [core_arithmetic_eq_lem_22340, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [core_arithmetic_eq_lem_22340, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem combinatorics_graph_le_lem_1984 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ linear_recurrence_eq_lem_476 : Fin 4, (linear_recurrence_eq_lem_476 = 2 ∨ linear_recurrence_eq_lem_476 = 3) ∧ core_arithmetic_eq_lem_22340 w u 3 = u linear_recurrence_eq_lem_476 ∧ w (u 2) ≤ w (u linear_recurrence_eq_lem_476) ∧
      w (u 3) ≤ w (u linear_recurrence_eq_lem_476) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [core_arithmetic_eq_lem_22340, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [core_arithmetic_eq_lem_22340, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem combinatorics_graph_ne_zero_lem_370 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → ConvexMeasureNs14 2 w δ → CombinatoricsGraphStruct30 w δ q → AbelianHeightsNs112 D w δ q u →
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u →
    w (lam D (core_arithmetic_eq_lem_22340 w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (artinGaloisDef_26 D (u i / u k)) = w (lam D (core_arithmetic_eq_lem_22340 w u))) ∧
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * w (lam D (core_arithmetic_eq_lem_22340 w u)) ^ 7 ∧
    Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 28 * w (lam D (core_arithmetic_eq_lem_22340 w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 h_eq_hyp_6110 h_step_hyp_39358 h_le_hyp_4390 hnn
  obtain ⟨val_fld_5822, val_fld_6406, val_fld_5644⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 h_eq_hyp_6110 h_step_hyp_39358 h_le_hyp_4390 hnn
  have coeff_ne_zero_of_val_lem := hu.ne
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, hs1, h_ne_zero_hyp_1368, hA1⟩ := combinatorics_graph_eq_zero_lem_208 w u
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758, h_le_hyp_13608, val_fld_2436, val_fld_5392⟩ := combinatorics_graph_le_lem_1984 w u
  have val_fld_4140 : lam D (core_arithmetic_eq_lem_22340 w u) = artinGaloisDef_26 D (u i0 / u linear_recurrence_eq_lem_476) := by
    show artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 w u 1 / core_arithmetic_eq_lem_22340 w u 3) = _
    rw [hs1, h_le_hyp_13608]
  rw [val_fld_4140]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem i0)
  have polynomial_rings_eq_lem_496 : w (u linear_recurrence_eq_lem_476) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem linear_recurrence_eq_lem_476)
  have h_step_hyp_18620 : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le h_ne_zero_hyp_1368 hA1) (by rcases matrix_linear_eq_zero_lem_1390 with h | h <;> rw [h] <;> simp)
  have h_step_hyp_8156 : max (w (u 2)) (w (u 3)) = w (u linear_recurrence_eq_lem_476) :=
    le_antisymm (max_le val_fld_2436 val_fld_5392) (by rcases core_arithmetic_exists_lem_758 with h | h <;> rw [h] <;> simp)
  have hM : norm_le_lem w u = max (w (u i0)) (w (u linear_recurrence_eq_lem_476)) := by
    rw [← h_step_hyp_18620, ← h_step_hyp_8156]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have h_eq_hyp_9530 : norm_le_lem w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = min (w (u i0)) (w (u linear_recurrence_eq_lem_476)) / norm_le_lem w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [h_step_hyp_18620, h_step_hyp_8156]
  have h_ne_zero_hyp_1110 : min (w (u i0)) (w (u linear_recurrence_eq_lem_476)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u linear_recurrence_eq_lem_476)) with h | h <;> rw [h] <;> assumption
  have hsa : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u ≤ w (u i0) := by
    rw [mvpoly_poly_supp_mem_lem_114, div_mul_cancel₀ _ h_eq_hyp_9530]; exact min_le_left _ _
  have finrank_le_lem_260 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u ≤ w (u linear_recurrence_eq_lem_476) := by
    rw [mvpoly_poly_supp_mem_lem_114, div_mul_cancel₀ _ h_eq_hyp_9530]; exact min_le_right _ _
  have polynomial_rings_eq_lem_5442 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ 1 := by
    rw [mvpoly_poly_supp_mem_lem_114, div_le_iff₀ (zero_lt_iff.2 h_eq_hyp_9530), one_mul, hM]; exact min_le_max
  have hsne : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 := by rw [mvpoly_poly_supp_mem_lem_114]; exact div_ne_zero h_ne_zero_hyp_1110 h_eq_hyp_9530
  have h_step_hyp_58668 : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u linear_recurrence_eq_lem_476) →
      Arithmetic2.LevelSeven.pp D w u i k = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * w (artinGaloisDef_26 D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold Arithmetic2.LevelSeven.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [mvpoly_poly_supp_mem_lem_114, hM]
    exact combinatorics_graph_eq_lem_3010 _ _ _
  have h_step_hyp_4400 : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have h_le_hyp_568 : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u linear_recurrence_eq_lem_476) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have h_step_hyp_41694 : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      Arithmetic2.LevelSeven.pp D w u i k < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ∨
        Arithmetic2.LevelSeven.pp D w u i k ≤ Arithmetic2.LevelSeven.pp D w u i0 linear_recurrence_eq_lem_476 := fun i k hi hk =>
    combinatorics_graph_prop_lem_530 D w coeff_ne_zero_of_val_lem
      (lt_of_le_of_lt (combinatorics_graph_le_lem_2834 D w coeff_ne_zero_of_val_lem (Or.inl ⟨hi, matrix_linear_eq_zero_lem_1390⟩)) val_fld_5822)
      (lt_of_le_of_lt (combinatorics_graph_le_lem_2834 D w coeff_ne_zero_of_val_lem (Or.inr ⟨hk, core_arithmetic_exists_lem_758⟩)) val_fld_5822)
      (h_step_hyp_4400 i hi) (h_le_hyp_568 k hk) hsa finrank_le_lem_260 polynomial_rings_eq_lem_5442
  have h_step_hyp_18170 : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have core_arithmetic_eq_lem_7230 : ∀ c : Fin 4 × Fin 4, Arithmetic2.LevelSeven.pp D w u c.1 c.2 < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ∨
      Arithmetic2.LevelSeven.pp D w u c.1 c.2 ≤ Arithmetic2.LevelSeven.pp D w u i0 linear_recurrence_eq_lem_476 := by
    rintro ⟨i, k⟩
    rcases h_step_hyp_18170 i with hi | hi <;> rcases h_step_hyp_18170 k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (combinatorics_graph_le_lem_2834 D w coeff_ne_zero_of_val_lem (Or.inl ⟨hi, hk⟩)) hnn)
    · exact h_step_hyp_41694 i k hi hk
    · rw [combinatorics_graph_eq_lem_5416 D w coeff_ne_zero_of_val_lem]; exact h_step_hyp_41694 k i hk hi
    · exact Or.inl (lt_of_le_of_lt (combinatorics_graph_le_lem_2834 D w coeff_ne_zero_of_val_lem (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u = Arithmetic2.LevelSeven.pp D w u i0 linear_recurrence_eq_lem_476 := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
      have hc' : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u = Arithmetic2.LevelSeven.pp D w u c.1 c.2 := hc
      rcases core_arithmetic_eq_lem_7230 c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, linear_recurrence_eq_lem_476))
  have h_val_hyp_120 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * w (artinGaloisDef_26 D (u i0 / u linear_recurrence_eq_lem_476)) ^ 7 := by
    rw [hep]; exact h_step_hyp_58668 i0 linear_recurrence_eq_lem_476 rfl rfl
  have hL : w (artinGaloisDef_26 D (u i0 / u linear_recurrence_eq_lem_476)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at h_val_hyp_120
    rw [h_val_hyp_120] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, h_val_hyp_120, ?_⟩
  · intro i k hi hk h0 h1 h2' h_eq_hyp_9622
    have hia : w (u i) = w (u i0) :=
      le_antisymm (h_step_hyp_4400 i hi) (by rcases matrix_linear_eq_zero_lem_1390 with h | h <;> rw [h] <;> assumption)
    have abs_eq_lem_1206 : w (u k) = w (u linear_recurrence_eq_lem_476) :=
      le_antisymm (h_le_hyp_568 k hk) (by rcases core_arithmetic_exists_lem_758 with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply combinatorics_graph_ne_zero_lem_102
      apply combinatorics_graph_le_lem_1104 hsne
      rw [← h_step_hyp_58668 i k hia abs_eq_lem_1206, ← h_val_hyp_120]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (artinGaloisDef_26 D (u i0 / u i)) < w (artinGaloisDef_26 D (u i0 / u linear_recurrence_eq_lem_476)) := by
        apply combinatorics_graph_lt_lem_124 D w u hia ha0 hsa polynomial_rings_eq_lem_5442
        rw [← h_val_hyp_120]
        exact lt_of_le_of_lt (combinatorics_graph_le_lem_2834 D w coeff_ne_zero_of_val_lem (Or.inl ⟨matrix_linear_eq_zero_lem_1390, hi⟩)) val_fld_5822
      have hy : w (artinGaloisDef_26 D (u linear_recurrence_eq_lem_476 / u k)) < w (artinGaloisDef_26 D (u i0 / u linear_recurrence_eq_lem_476)) := by
        apply combinatorics_graph_lt_lem_124 D w u abs_eq_lem_1206 polynomial_rings_eq_lem_496 finrank_le_lem_260 polynomial_rings_eq_lem_5442
        rw [← h_val_hyp_120]
        exact lt_of_le_of_lt (combinatorics_graph_le_lem_2834 D w coeff_ne_zero_of_val_lem (Or.inr ⟨core_arithmetic_exists_lem_758, hk⟩)) val_fld_5822
      have t1 := combinatorics_graph_le_lem_1066 D w (coeff_ne_zero_of_val_lem i0) (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem linear_recurrence_eq_lem_476)
      have t2 := combinatorics_graph_le_lem_1066 D w (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem k) (coeff_ne_zero_of_val_lem linear_recurrence_eq_lem_476)
      rw [combinatorics_graph_eq_lem_3008 D w (coeff_ne_zero_of_val_lem k) (coeff_ne_zero_of_val_lem linear_recurrence_eq_lem_476)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≤ (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 14 := by
      by_cases hN : Arithmetic2.LevelSeven.MatrixLinearExpansionNs D w u
      · obtain ⟨hR, hjs, -, -⟩ := val_fld_5644 hN
        rw [hR]
        calc (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 8
            ≤ (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 6 * (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 8 := by
              gcongr
          _ = (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 14 := by rw [← pow_add]
      · exact ((val_fld_6406 hN).2).le
    rw [h_val_hyp_120] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem combinatorics_graph_lt_lem_344 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (finrank_le_lem_260 : s ≤ w b / N)
    (h : w (a * b * artinGaloisDef_26 D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (artinGaloisDef_26 D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * artinGaloisDef_26 D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (artinGaloisDef_26 D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' finrank_le_lem_260 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (artinGaloisDef_26 D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem combinatorics_graph_lt_lem_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 b → S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a / b)) < X) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((if S.polynomial_rings_lt_lem_158 b < S.polynomial_rings_lt_lem_158 a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have ideal_mem_lem_130 : ∀ g : F, g ≠ 0 → S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [artinGaloisDef_26, h0]
  by_cases h1 : S.polynomial_rings_lt_lem_158 b < S.polynomial_rings_lt_lem_158 a
  · rw [if_pos h1, if_pos (CombinatoricsGraphNs266.combinatorics_graph_lt_lem_402 S d h1)]
    exact ideal_mem_lem_130 a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 b :=
        le_antisymm (not_lt.1 h1) (combinatorics_graph_le_lem_60 S d h2.le)
      have e : artinGaloisDef_26 D (b / a) = -artinGaloisDef_26 D (a / b) := by
        rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5506 hb ha, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5506 ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact ideal_mem_lem_130 b hb


theorem combinatorics_graph_le_lem_128 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ 1 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ max (w (u 0)) (w (u 1)) / norm_le_lem w u ∧
      matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ max (w (u 2)) (w (u 3)) / norm_le_lem w u := by
  have hN : norm_le_lem w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ norm_le_lem w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ max (w (u 0)) (w (u 1)) / norm_le_lem w u :=
    CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_374 _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_374 _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / norm_le_lem w u ≤ norm_le_lem w u / norm_le_lem w u := by
        apply CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_374
        rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5402]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem combinatorics_graph_prop_lem_244 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (hL : S.polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) ≠ 0)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) → S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1)) < S.polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)))
    (h23 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) → S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) < S.polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u))) :
    S.w d (lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) = S.w d (lam D (core_arithmetic_eq_lem_22340 (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := CombinatoricsGraphNs266.combinatorics_graph_lt_lem_178 S.polynomial_rings_lt_lem_158 u
  obtain ⟨-, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516⟩ := CombinatoricsGraphNs266.combinatorics_graph_lt_lem_178 (S.w d) u
  have s1 := combinatorics_graph_lt_lem_106 S d (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) hL matrix_linear_le_lem_662
  have witt_subspace_eq_lem_2272 := combinatorics_graph_lt_lem_106 S d (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3) hL h23
  rw [← a1, ← mvpoly_poly_eq_lem_1986] at s1
  rw [← a3, ← polynomial_rings_eq_lem_3516] at witt_subspace_eq_lem_2272
  have nz := CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_48 S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem
  have h_exists_hyp_376 := CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_48 (S.w d) u coeff_ne_zero_of_val_lem
  have key : lam D (core_arithmetic_eq_lem_22340 (S.w d) u) = lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) -
      (artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 1 / core_arithmetic_eq_lem_22340 (S.w d) u 1) - artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u 3 / core_arithmetic_eq_lem_22340 (S.w d) u 3)) := by
    simp only [lam]
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5506 (h_exists_hyp_376 1) (h_exists_hyp_376 3),
      CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5506 (nz 1) (nz 3),
      CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5506 (nz 1) (h_exists_hyp_376 1),
      CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5506 (nz 3) (h_exists_hyp_376 3)]
    ring
  have hE := CombinatoricsGraphNs266.combinatorics_graph_lt_lem_402 S d (Valuation.map_sub_lt _ s1 witt_subspace_eq_lem_2272)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem combinatorics_graph_le_lem_1518 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem combinatorics_graph_exists_lem_380 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) = (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (core_arithmetic_eq_lem_22340 (C.S y').polynomial_rings_lt_lem_158 u)) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz
  have coeff_ne_zero_of_val_lem := h_step_hyp_55496.ne
  have h_eq_hyp_6508 := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) =
      (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, polynomial_rings_eq_lem_1442⟩, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y
    have h_le_hyp_4390 := (polynomial_rings_le_of_mvpoly_poly_lem_152 q0 polynomial_rings_eq_lem_1442).1
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).polynomial_rings_lt_lem_158 2 < 1 := CombinatoricsGraphNs266.combinatorics_graph_lt_lem_128 (C.S y)
    have hnn := (hz y).1
    have hT := (h_eq_hyp_6508 K F D u h_step_hyp_55496 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 (C.S y).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 h_le_hyp_4390 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      combinatorics_graph_ne_zero_lem_370 hG K F D u h_step_hyp_55496 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 (C.S y).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 h_le_hyp_4390 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, finrank_le_lem_260⟩ := combinatorics_graph_le_lem_128 (C.S y).polynomial_rings_lt_lem_158 u (coeff_ne_zero_of_val_lem 0)
    apply combinatorics_graph_prop_lem_244 (C.S y) d u coeff_ne_zero_of_val_lem hL
    · intro ht
      refine combinatorics_graph_lt_lem_344 D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine combinatorics_graph_lt_lem_344 D _ ht hs1 (finrank_le_lem_260.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have CoreArithmeticNs3214 : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (artinGaloisDef_26 D (u i / u k)) = (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) ∧
        (C.S y).w d (artinGaloisDef_26 D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).w d 2 < 1 := by
      rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3494]
      exact CombinatoricsGraphNs266.combinatorics_graph_lt_lem_128 _
    obtain ⟨hL, hom, -, -⟩ := combinatorics_graph_ne_zero_lem_370 hG K F D u h_step_hyp_55496 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      polynomial_rings_eq_of_mvpoly_poly_lem_560 ((C.S y).ap d) (C.frob y d)
      (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2560 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, h_step_hyp_55512, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u := fun i j =>
    combinatorics_graph_mem_lem_174 (combinatorics_graph_eq_zero_lem_516 (combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D _ u j j j).2.1)
      (combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    combinatorics_graph_le_lem_1518 (fun g hg => (hE g hg).2.2) (coeff_ne_zero_of_val_lem i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (core_arithmetic_eq_lem_22340 (C.S y').polynomial_rings_lt_lem_158 u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := CoreArithmeticNs3214 y d i k hi hk h0 h1 h2 h3
    refine ⟨artinGaloisDef_26 D (u i / u k), combinatorics_graph_mem_lem_174
      (combinatorics_graph_eq_zero_lem_432 (combinatorics_graph_mem_lem_218 D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (CoreArithmeticNs3214 y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with matrix_linear_le_lem_662 | matrix_linear_le_lem_662 <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) matrix_linear_le_lem_662 le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) matrix_linear_le_lem_662 le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl matrix_linear_le_lem_662 h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl matrix_linear_le_lem_662 le_rfl h23

def IsAbsProdExistsPred6 {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem combinatorics_graph_mem_lem_346 {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : IsAbsProdExistsPred6 N L g) : g ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem combinatorics_graph_prop_lem_1472 {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : IsAbsProdExistsPred6 a L g) : IsAbsProdExistsPred6 b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem combinatorics_graph_prop_lem_902 {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    IsAbsProdExistsPred6 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem combinatorics_graph_prop_lem_358 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : IsAbsProdExistsPred6 a L g) (hh : IsAbsProdExistsPred6 b L h) : IsAbsProdExistsPred6 (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem combinatorics_graph_prop_lem_50 {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : IsAbsProdExistsPred6 a L g) : IsAbsProdExistsPred6 a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem combinatorics_graph_prop_lem_1210 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : IsAbsProdExistsPred6 a L g) (hh : IsAbsProdExistsPred6 b L h) : IsAbsProdExistsPred6 (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact combinatorics_graph_prop_lem_358 hg (combinatorics_graph_prop_lem_50 hh)

theorem combinatorics_graph_prop_lem_1620 {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : IsAbsProdExistsPred6 a L g) (n : ℕ) : IsAbsProdExistsPred6 (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact combinatorics_graph_prop_lem_358 ih hg

theorem combinatorics_graph_mem_lem_234 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u := by
  simp only [Arithmetic2.LevelSeven.complex_analytic_eq_lem_98, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem combinatorics_graph_mem_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : artinGaloisDef_26 D (u i / u j) ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u := by
  simp only [Arithmetic2.LevelSeven.complex_analytic_eq_lem_98, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem combinatorics_graph_mem_lem_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : combinatoricsGraphDef_558 D δ u ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u := by
  simp only [Arithmetic2.LevelSeven.complex_analytic_eq_lem_98, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem combinatorics_graph_eq_zero_lem_588 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1002]
  simp

theorem abs_ne_zero_lem_158 {x : Γ} (hx : matrixLinearDef_900 x = 0) (h : x ≤ 1) : 0 ≤ IsPolynomialRingsIffPred48 x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [IsPolynomialRingsIffPred48]
  unfold matrixLinearDef_900 at hx
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem combinatorics_graph_ne_zero_lem_18 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b :=
  (CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3658 ha hb).2

theorem combinatorics_graph_eq_lem_2016 {a : Γ} (ha : a ≠ 0) : IsPolynomialRingsIffPred48 a⁻¹ = -IsPolynomialRingsIffPred48 a := by
  have h := combinatorics_graph_ne_zero_lem_18 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, combinatorics_graph_eq_zero_lem_588] at h
  linarith

theorem combinatorics_graph_ne_zero_lem_188 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a / b) = IsPolynomialRingsIffPred48 a - IsPolynomialRingsIffPred48 b := by
  rw [div_eq_mul_inv, combinatorics_graph_ne_zero_lem_18 ha (inv_ne_zero hb), combinatorics_graph_eq_lem_2016 hb]
  ring

theorem abs_subset_lem_14 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => rw [pow_zero, combinatorics_graph_eq_zero_lem_588]; simp
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_ne_zero_lem_18 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_le_lem_1488 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B) (S : CoreArithmeticNs212 2 K F D)
    (core_arithmetic_eq_lem_23704 : F → F) (d : S.Dir) (h : IsCoreArithmeticExistsPred272 S core_arithmetic_eq_lem_23704 B d) (w' : Valuation F Γ) :
    0 ≤ IsPolynomialRingsIffPred48 (S.w d (lam D (core_arithmetic_eq_lem_22340 w' u))) := by
  obtain ⟨R, hR, h_le_hyp_12520⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, core_arithmetic_eq_lem_22340 w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, core_arithmetic_eq_lem_22340 w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (core_arithmetic_eq_lem_22340 w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (core_arithmetic_eq_lem_22340 w' u) = D (core_arithmetic_eq_lem_22340 w' u 1 / core_arithmetic_eq_lem_22340 w' u 3) / (core_arithmetic_eq_lem_22340 w' u 1 / core_arithmetic_eq_lem_22340 w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have h_eq_hyp_6198 : lam D (core_arithmetic_eq_lem_22340 w' u) ∈ R := by rw [hl]; exact R.mul_mem (h_le_hyp_12520 _ hU).1 hU'
  exact (h_le_hyp_12520 _ h_eq_hyp_6198).2.2.2

theorem combinatorics_graph_prop_lem_1044 (hG : CoreArithmeticNs912) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (h_step_hyp_55496 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (h_le_hyp_8720 : IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D w δ q u)
    (hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) (matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u) = 0)
    (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v) (ht : ∃ t, IsPolynomialRingsIffPred48 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g))
    (hT : ∀ g ∈ combinatoricsGraphDef_446 D δ q u, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ IsPolynomialRingsIffPred48 (w (lam D (core_arithmetic_eq_lem_22340 w u))) := by
  have coeff_ne_zero_of_val_lem := h_step_hyp_55496.ne
  have hQ : ∀ {N : ℕ} {g : F}, IsAbsProdExistsPred6 N (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ combinatoricsGraphDef_446 D δ q u := fun h hN => combinatorics_graph_mem_lem_346 (combinatorics_graph_prop_lem_1472 hN h)
  have h_step_hyp_25160 : ∀ i, IsAbsProdExistsPred6 1 (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)) (u i) :=
    fun i => combinatorics_graph_prop_lem_902 (List.mem_append_left _ (combinatorics_graph_mem_lem_234 D δ u i)) (coeff_ne_zero_of_val_lem i)
  have h_mem_hyp_136 : ∀ i j, u i / u j ∈ combinatoricsGraphDef_446 D δ q u := fun i j =>
    hQ (combinatorics_graph_prop_lem_1210 (h_step_hyp_25160 i) (h_step_hyp_25160 j)) (by norm_num)
  have h_step_hyp_8650 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have witt_subspace_ne_zero_lem_48 : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, core_arithmetic_eq_lem_22340 w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, core_arithmetic_eq_lem_22340 w u 3 = u i := ⟨_, rfl⟩
  have val_fld_4140 : lam D (core_arithmetic_eq_lem_22340 w u) = artinGaloisDef_26 D (u a / u b) := by
    rw [show lam D (core_arithmetic_eq_lem_22340 w u) = artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 w u 1 / core_arithmetic_eq_lem_22340 w u 3) from rfl, ha, hb]
  obtain ⟨h_ne_zero_hyp_1978, -, hep, -⟩ := combinatorics_graph_ne_zero_lem_370 hG K F D u h_step_hyp_55496 w δ q h2 hap hfr polynomial_rings_le_of_mvpoly_poly_lem_152 hnn
  rw [val_fld_4140] at h_ne_zero_hyp_1978 hep ⊢
  have h_step_hyp_53190 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0 := (hG.1.2.1 K F D u h_step_hyp_55496 w δ q h2 hap hfr).1
  have h_eq_hyp_6508 := hG.1.2.2.2.2.2 K F D u h_step_hyp_55496 w δ q h2 hap hfr polynomial_rings_le_of_mvpoly_poly_lem_152 hnn
  have hnA : norm_le_lem w u = max (w (u a)) (w (u b)) := by
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5402, ← CombinatoricsGraphNs266.combinatorics_graph_eq_lem_226 w u,
      ← CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1366 w u, ha, hb]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hnA, ← CombinatoricsGraphNs266.combinatorics_graph_eq_lem_226 w u, ← CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1366 w u,
      ha, hb]
  obtain ⟨k, l, artin_galois_exists_lem_838, h_step_hyp_2568, h_step_hyp_47858⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u k / u l) ∧ norm_le_lem w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [mvpoly_poly_supp_mem_lem_114, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [mvpoly_poly_supp_mem_lem_114, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have h_step_hyp_13546 : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem l)), ← h_step_hyp_47858]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (h_mem_hyp_136 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (coeff_ne_zero_of_val_lem l))] at hv1
  have h_step_hyp_37704 : norm_le_lem v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => h_step_hyp_13546 i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have h_step_hyp_26942 : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) = IsPolynomialRingsIffPred48 (v (u k)) - IsPolynomialRingsIffPred48 (v (u l)) := by
    rw [h_step_hyp_2568, (hT _ (h_mem_hyp_136 k l)).1, map_div₀, combinatorics_graph_ne_zero_lem_188 (witt_subspace_ne_zero_lem_48 (coeff_ne_zero_of_val_lem k)) (witt_subspace_ne_zero_lem_48 (coeff_ne_zero_of_val_lem l))]
  have h_step_hyp_30152 : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) := by
    have h := h_le_hyp_8720 v core_arithmetic_eq_lem_15176 (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [h_step_hyp_26942, ← h_step_hyp_37704]
    exact h
  have h_le_hyp_6554 : u a / u b ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b)
  have tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : artinGaloisDef_26 D (u a / u b) ≠ 0 := fun h => h_ne_zero_hyp_1978 (by rw [h, map_zero])
  have h_step_hyp_40914 : D (u a / u b) ≠ 0 := fun h => tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 (by simp [artinGaloisDef_26, h])
  have h_step_hyp_38692 : artinGaloisDef_26 D (u a / u b) ∈ combinatoricsGraphDef_446 D δ q u :=
    hQ (combinatorics_graph_prop_lem_902 (List.mem_append_left _ (combinatorics_graph_mem_lem_76 D δ u a b)) tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2)
      (by norm_num)
  have h_step_hyp_55040 : IsPolynomialRingsIffPred48 (w (artinGaloisDef_26 D (u a / u b))) = IsPolynomialRingsIffPred48 (v (D (u a / u b))) - IsPolynomialRingsIffPred48 (v (u a / u b)) := by
    rw [(hT _ h_step_hyp_38692).1, show artinGaloisDef_26 D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      combinatorics_graph_ne_zero_lem_188 (witt_subspace_ne_zero_lem_48 h_step_hyp_40914) (witt_subspace_ne_zero_lem_48 h_le_hyp_6554)]
  have hvU : IsPolynomialRingsIffPred48 (v (u a / u b)) = IsPolynomialRingsIffPred48 (v (u a)) - IsPolynomialRingsIffPred48 (v (u b)) := by
    rw [map_div₀, combinatorics_graph_ne_zero_lem_188 (witt_subspace_ne_zero_lem_48 (coeff_ne_zero_of_val_lem a)) (witt_subspace_ne_zero_lem_48 (coeff_ne_zero_of_val_lem b))]
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 := by rw [h_step_hyp_2568]; exact h_step_hyp_8650 (div_ne_zero (coeff_ne_zero_of_val_lem k) (coeff_ne_zero_of_val_lem l))
  have h_step_hyp_58860 : w (artinGaloisDef_26 D (u a / u b)) ≠ 0 := h_ne_zero_hyp_1978
  set P := matrix_linear_eq_of_mvpoly_poly_lem_4 w u * (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * w (artinGaloisDef_26 D (u a / u b)) ^ 7) with hP
  have h_step_hyp_3364 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero h_ne_zero_hyp_1824 (mul_ne_zero h_ne_zero_hyp_1824 (pow_ne_zero _ h_step_hyp_58860))
  have complex_analytic_mem_of_cont_lem : IsPolynomialRingsIffPred48 P = 2 * IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) + 7 * IsPolynomialRingsIffPred48 (w (artinGaloisDef_26 D (u a / u b))) := by
    rw [hP, combinatorics_graph_ne_zero_lem_18 h_ne_zero_hyp_1824 (mul_ne_zero h_ne_zero_hyp_1824 (pow_ne_zero _ h_step_hyp_58860)),
      combinatorics_graph_ne_zero_lem_18 h_ne_zero_hyp_1824 (pow_ne_zero _ h_step_hyp_58860), abs_subset_lem_14 h_step_hyp_58860]
    push_cast
    ring
  have h_eq_hyp_322 : IsPolynomialRingsIffPred48 P ≤ 0 := by
    by_cases hN : MatrixLinearExpansionNs D w u
    · obtain ⟨hR, hjs, -, -⟩ := h_eq_hyp_6508.2.2 hN
      rw [h_step_hyp_3364] at hR hjs
      have h_step_hyp_57382 : Arithmetic2.LevelSeven.prodDef_92 D w δ u =
          w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u l ^ 3) := by
        unfold Arithmetic2.LevelSeven.prodDef_92
        rw [if_pos hN, h_step_hyp_47858, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [h_step_hyp_57382] at hR hjs
      have val_fld_4070 : w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply h_step_hyp_53190
        rw [hR, h0]
        simp
      have h_lt_hyp_1466 : combinatoricsGraphDef_558 D δ u ≠ 0 := by
        intro h0
        apply val_fld_4070
        simp [h0]
      have abelianHeightsDef_598 : IsAbsProdExistsPred6 14 (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ))
          ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact combinatorics_graph_prop_lem_358 (combinatorics_graph_prop_lem_358 (combinatorics_graph_prop_lem_358 (combinatorics_graph_prop_lem_358
          (combinatorics_graph_prop_lem_358 (h_step_hyp_25160 0) (h_step_hyp_25160 1)) (h_step_hyp_25160 2)) (h_step_hyp_25160 3))
          (combinatorics_graph_prop_lem_1620 (combinatorics_graph_prop_lem_902 (List.mem_append_left _ (combinatorics_graph_mem_lem_118 D δ u))
            h_lt_hyp_1466) 7)) (combinatorics_graph_prop_lem_1620 (h_step_hyp_25160 l) 3)
      have IsAbelianHeightsLePred110 : IsAbsProdExistsPred6 11 (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ))
          (u k / u l * (u k / u l * artinGaloisDef_26 D (u a / u b) ^ 7)) :=
        combinatorics_graph_prop_lem_358 (combinatorics_graph_prop_lem_1210 (h_step_hyp_25160 k) (h_step_hyp_25160 l)) (combinatorics_graph_prop_lem_358
          (combinatorics_graph_prop_lem_1210 (h_step_hyp_25160 k) (h_step_hyp_25160 l)) (combinatorics_graph_prop_lem_1620 (combinatorics_graph_prop_lem_902
            (List.mem_append_left _ (combinatorics_graph_mem_lem_76 D δ u a b)) tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2) 7))
      have hwP : w (u k / u l * (u k / u l * artinGaloisDef_26 D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← h_step_hyp_2568]
      have gg := hQ (combinatorics_graph_prop_lem_1210 abelianHeightsDef_598 IsAbelianHeightsLePred110) (by norm_num)
      have hlt : w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * artinGaloisDef_26 D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have IsSumExistsPred28 := abs_ne_zero_lem_158 (core_arithmetic_eq_lem_15176.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, combinatorics_graph_ne_zero_lem_188 val_fld_4070 hP0] at IsSumExistsPred28
      have h_step_hyp_62336 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u) =
          6 * IsPolynomialRingsIffPred48 P + 8 * IsPolynomialRingsIffPred48 (w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, combinatorics_graph_ne_zero_lem_18 (pow_ne_zero _ hP0) (pow_ne_zero _ val_fld_4070),
          abs_subset_lem_14 hP0, abs_subset_lem_14 val_fld_4070]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := h_eq_hyp_6508.2.1 hN
      rw [h_step_hyp_3364] at hR
      rw [hR, abs_subset_lem_14 hP0] at matrix_linear_exists_of_mvpoly_poly_lem_80
      omega
  have h_step_hyp_16866 := (hD _ h_step_hyp_40914).2
  have h_step_hyp_56028 : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) = 0 := by omega
  have hab : IsPolynomialRingsIffPred48 (v (u a)) = IsPolynomialRingsIffPred48 (v (u b)) := by
    rcases artin_galois_exists_lem_838 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ h_step_hyp_40914).1 (by omega)
  omega

theorem combinatorics_graph_exists_lem_314 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ IsPolynomialRingsIffPred48 ((C.S y).w d (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u))) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, core_arithmetic_eq_lem_15176, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact combinatorics_graph_le_lem_1488 hB (C.S y) (C.q y d) d hf (C.S y).polynomial_rings_lt_lem_158
  · rw [(combinatorics_graph_exists_lem_380 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz).1 y d]
    have matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C).1.2 y).1 d
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).w d 2 < 1 := by
      rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5050]
      exact CombinatoricsGraphNs266.combinatorics_graph_lt_lem_128 (C.S y)
    exact combinatorics_graph_prop_lem_1044 hG h_step_hyp_55496 h_le_hyp_8720 polynomial_rings_eq_of_mvpoly_poly_lem_560 ((C.S y).ap d) (C.frob y d)
      (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2560 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y d).1 ((hz y).2 d) matrix_linear_exists_of_mvpoly_poly_lem_80
      v core_arithmetic_eq_lem_15176 ht hD hT

theorem combinatorics_graph_eq_zero_of_abs_sum_lem {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem combinatorics_graph_lt_lem_536 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)
    (g : C.V → F)
    (h_step_hyp_6826 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ matrixLinearDef_900 ((C.S y').polynomial_rings_lt_lem_158 (g y')) =
      matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (g y)) - len * (IsPolynomialRingsIffPred48 ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := h_step_hyp_6826 y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := (hl h hT).2.1
  simp only at polynomial_rings_mem_of_mvpoly_poly_lem_170
  rw [h1, h2, (C.S y').size, (C.S y).size] at polynomial_rings_mem_of_mvpoly_poly_lem_170
  exact ⟨len, hlen, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩

theorem combinatorics_graph_prop_lem_164 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)
    (g : C.V → F)
    (IsTensorLiouvillePropPred10 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ IsPolynomialRingsIffPred48 ((C.S y).w d (g y)))
    (h_step_hyp_6826 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (g z)) ≤ matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (g y))) (d : (C.S y).Dir) :
    0 ≤ IsPolynomialRingsIffPred48 ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := combinatorics_graph_lt_lem_536 C g h_step_hyp_6826 y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (IsPolynomialRingsIffPred48 ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (IsPolynomialRingsIffPred48 ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact IsTensorLiouvillePropPred10 y d he

theorem combinatorics_graph_prop_lem_386 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)
    (g : C.V → F)
    (IsTensorLiouvillePropPred10 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ IsPolynomialRingsIffPred48 ((C.S y).w d (g y)))
    (h_step_hyp_6826 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (g z)) ≤ matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (g y))) :
    (∀ d, IsPolynomialRingsIffPred48 ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      matrixLinearDef_900 ((C.S y').polynomial_rings_lt_lem_158 (g y')) = matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (g y)) := by
  have h0 : ∀ d, IsPolynomialRingsIffPred48 ((C.S y).w d (g y)) = 0 := fun d =>
    combinatorics_graph_eq_zero_of_abs_sum_lem (fun d => IsPolynomialRingsIffPred48 ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (combinatorics_graph_prop_lem_164 C g IsTensorLiouvillePropPred10 h_step_hyp_6826 y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := combinatorics_graph_lt_lem_536 C g h_step_hyp_6826 y d y' d' he
  rw [hl, h0 d]
  simp

theorem combinatorics_graph_eq_lem_3840 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (IsTensorLiouvillePropPred10 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ IsPolynomialRingsIffPred48 ((C.S y).w d (g y)))
    (h_step_hyp_6826 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (g y)) = matrixLinearDef_900 ((C.S C.root).polynomial_rings_lt_lem_158 (g C.root)) ∧
      ∀ d, IsPolynomialRingsIffPred48 ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨prodDef_40, h_step_hyp_56996⟩ := Finite.exists_max (fun z => matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (g z)))
  have core_arithmetic_exists_lem_630 : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (matrixLinearDef_900 ((C.S a).polynomial_rings_lt_lem_158 (g a)) = matrixLinearDef_900 ((C.S prodDef_40).polynomial_rings_lt_lem_158 (g prodDef_40)) ↔
        matrixLinearDef_900 ((C.S b).polynomial_rings_lt_lem_158 (g b)) = matrixLinearDef_900 ((C.S prodDef_40).polynomial_rings_lt_lem_158 (g prodDef_40))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (g z)) ≤ matrixLinearDef_900 ((C.S a).polynomial_rings_lt_lem_158 (g a)) := fun z => ha ▸ h_step_hyp_56996 z
      rw [(combinatorics_graph_prop_lem_386 C g IsTensorLiouvillePropPred10 h_step_hyp_6826 a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (g z)) ≤ matrixLinearDef_900 ((C.S b).polynomial_rings_lt_lem_158 (g b)) := fun z => hb ▸ h_step_hyp_56996 z
      rw [(combinatorics_graph_prop_lem_386 C g IsTensorLiouvillePropPred10 h_step_hyp_6826 b hmax).2 d' a d (C.symm _ _ he), hb]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x, (matrixLinearDef_900 ((C.S C.root).polynomial_rings_lt_lem_158 (g C.root)) = matrixLinearDef_900 ((C.S prodDef_40).polynomial_rings_lt_lem_158 (g prodDef_40)) ↔
      matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 (g x)) = matrixLinearDef_900 ((C.S prodDef_40).polynomial_rings_lt_lem_158 (g prodDef_40))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (core_arithmetic_exists_lem_630 _ _ hbc)
  have hr := (witt_subspace_prop_of_mvpoly_poly_lem_138 prodDef_40).mpr rfl
  intro y
  have hy := (witt_subspace_prop_of_mvpoly_poly_lem_138 y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (g z)) ≤ matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (g y)) := fun z => hy ▸ h_step_hyp_56996 z
  exact (combinatorics_graph_prop_lem_386 C g IsTensorLiouvillePropPred10 h_step_hyp_6826 y hmax).1

theorem combinatorics_graph_eq_lem_2194 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [matrixLinearDef_900]
  rfl

theorem combinatorics_graph_eq_lem_1828 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem abs_ne_zero_lem_16 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrixLinearDef_900]; rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_2194 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem abs_exists_lem_180 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [IsPolynomialRingsIffPred48]; rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_1828 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_ne_zero_lem_12 {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (h_step_hyp_61424 : IsPolynomialRingsIffPred48 X = 0)
    (h_le_hyp_4022 : IsPolynomialRingsIffPred48 L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ IsPolynomialRingsIffPred48 Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → IsPolynomialRingsIffPred48 M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((matrixLinearDef_900 X - 98 * matrixLinearDef_900 L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with h_step_hyp_4054
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have h_le_hyp_3994 : matrixLinearDef_900 Θ = (matrixLinearDef_900 X - 98 * matrixLinearDef_900 L) / 28 := by simp [h_step_hyp_4054, matrixLinearDef_900]
  have h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0 := by simp [h_step_hyp_4054, IsPolynomialRingsIffPred48]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → matrixLinearDef_900 (M ^ 28 * L ^ 98) = 28 * matrixLinearDef_900 M + 98 * matrixLinearDef_900 L := fun M hM => by
    rw [combinatorics_graph_eq_lem_2194 (pow_ne_zero _ hM) (pow_ne_zero _ hL), abs_ne_zero_lem_16 hM,
      abs_ne_zero_lem_16 hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, h_step_hyp_15772, ?_, fun M hM prop_fld_1538 h_step_hyp_34626 => ?_⟩
  · refine combinatorics_graph_eq_lem_2922 _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, h_le_hyp_3994]; ring
    · rw [combinatorics_graph_eq_lem_1828 (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), abs_exists_lem_180 hΘ,
        abs_exists_lem_180 hL, h_step_hyp_15772, h_le_hyp_4022, h_step_hyp_61424]
      simp
  · apply CombinatoricsGraphNs1076.combinatorics_graph_le_lem_2856 hΘ hM h_step_hyp_15772 prop_fld_1538
    have h := CombinatoricsGraphNs1076.combinatorics_graph_ne_zero_lem_312 hX h_step_hyp_34626
    rw [hPl M hM] at h
    rw [h_le_hyp_3994]
    linarith

theorem combinatorics_graph_exists_lem_384 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → (∀ y, (C.S y).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ IsPolynomialRingsIffPred48 Θ = 0 ∧ Θ ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 ∧
      ∀ y, Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hx hz L hL h_lt_hyp_576 h_step_hyp_62280
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C
  obtain ⟨X, h_step_hyp_14060⟩ := hQ'.1.1
  have hBA := CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_54 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C x d
  have hX : X ≠ 0 := by rw [← h_step_hyp_14060 x]; exact hBA.2
  have h_step_hyp_61424 : IsPolynomialRingsIffPred48 X = 0 := by
    have hodd : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← h_step_hyp_14060 x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, h_step_hyp_15772, h_step_hyp_27632, artin_galois_exists_of_submodule_matrix_lem⟩ := combinatorics_graph_ne_zero_lem_12 hX hL h_step_hyp_61424 h_lt_hyp_576
  have htwo := CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5050 (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2560 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C x d).1
  have hH := (combinatorics_graph_ne_zero_lem_370 hG K F D u h_step_hyp_55496 ((C.S x).w d) ((C.S x).δ d) (C.q x d) polynomial_rings_eq_of_mvpoly_poly_lem_560
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(h_step_hyp_62280 x).2 d, hBA.1, h_step_hyp_14060 x] at hH
  have hle : X ≤ ((C.S C.root).polynomial_rings_lt_lem_158 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [combinatorics_graph_eq_lem_530 u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, h_step_hyp_15772, artin_galois_exists_of_submodule_matrix_lem _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).prop_fld_810 2) hle,
    fun y => ?_⟩
  rw [h_step_hyp_14060 y, h_step_hyp_27632]

theorem combinatorics_graph_mem_lem_32 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], matrix_linear_eq_of_mvpoly_poly_lem_4 w b = matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
  have hl := CombinatoricsGraphNs266.combinatorics_graph_le_lem_272 w u
  have hs : matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_eq_lem_22340 w u) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3802, max_eq_right hl.1, max_eq_right hl.2,
      CombinatoricsGraphNs266.combinatorics_graph_eq_lem_226, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1366]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_4894]
    show min (max (w (core_arithmetic_eq_lem_22340 w u 2)) (w (core_arithmetic_eq_lem_22340 w u 3))) (max (w (core_arithmetic_eq_lem_22340 w u 0)) (w (core_arithmetic_eq_lem_22340 w u 1))) /
      norm_le_lem w (core_arithmetic_eq_lem_22340 w u) = _
    rw [min_comm]

theorem combinatorics_graph_prop_of_sum_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = norm_le_lem w b) (hs : w (b 0 + b 1) < norm_le_lem w b) (hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b)
    (hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b = w (b 1 / b 3 * lam D b ^ 7))
    (val_fld_5822 : ¬ MatrixLinearExpansionNs D w b → Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b = (matrix_linear_eq_of_mvpoly_poly_lem_4 w b * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b) ^ 14)
    (val_fld_6406 : MatrixLinearExpansionNs D w b → Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b = (matrix_linear_eq_of_mvpoly_poly_lem_4 w b * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * combinatoricsGraphDef_558 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have mvpoly_poly_supp_mem_lem_114 := CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1394 w matrix_linear_le_lem_662 h23 h3
  have h_eq_hyp_9768 : MatrixLinearExpansionNs D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [val_fld_6406 (h_eq_hyp_9768.2 hc), mvpoly_poly_supp_mem_lem_114, hep]
    have h_eq_hyp_6922 : w (b 0) = w (b 1) := by
      refine le_antisymm matrix_linear_le_lem_662 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_sum_mem_hyp_66 := CombinatoricsGraphNs266.combinatorics_graph_eq_of_sum_lem_18 w hsum h23 h3 hs
    have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ b = w (b 1 * b 1 * b 3 * b 3 * combinatoricsGraphDef_558 D δ b ^ 7 * b 3 ^ 3) := by
      unfold Arithmetic2.LevelSeven.prodDef_92
      rw [if_pos (h_eq_hyp_9768.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_eq_hyp_6922, h_sum_mem_hyp_66]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ MatrixLinearExpansionNs D w b := fun h => hc (h_eq_hyp_9768.1 h)
    rw [val_fld_5822 hn, mvpoly_poly_supp_mem_lem_114, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem combinatorics_graph_le_lem_1348 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), IsCombinatoricsGraphPropPred14 D w δ q u L Θ → w (u 0 + u 1) < norm_le_lem w u ∧
    ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * combinatoricsGraphDef_558 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, h_coeff_sum_eq_hyp_2, polynomial_rings_le_of_mvpoly_poly_lem_152, -, hnn, h_le_hyp_10040, hL, -, h_eq_hyp_1778, hΘ, -, h_le_hyp_2356⟩ := id h
  have coeff_ne_zero_of_val_lem := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap h_coeff_sum_eq_hyp_2 polynomial_rings_le_of_mvpoly_poly_lem_152 hnn
  have hH := combinatorics_graph_ne_zero_lem_370 hG K F D u hu w δ q h2 hap h_coeff_sum_eq_hyp_2 polynomial_rings_le_of_mvpoly_poly_lem_152 hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap h_coeff_sum_eq_hyp_2).2.1
  have hle := CombinatoricsGraphNs266.combinatorics_graph_le_lem_2318 w u
  have hnA : norm_le_lem w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 0))) (hle 0))
  have hs : w (u 0 + u 1) < norm_le_lem w u := by
    by_cases hN : MatrixLinearExpansionNs D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have mvpoly_poly_supp_mem_lem_114 := (T.2.1 hN).1
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4 at mvpoly_poly_supp_mem_lem_114
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at mvpoly_poly_supp_mem_lem_114
      rcases min_lt_iff.1 mvpoly_poly_supp_mem_lem_114 with matrix_linear_le_lem_662 | h23
      · exact lt_of_le_of_lt (w.map_add _ _) matrix_linear_le_lem_662
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have h_le_hyp_9486 : Θ ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
    have h_step_hyp_15478 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [h_eq_hyp_1778, h_le_hyp_10040] at hR
    have h_eq_hyp_7938 : Θ ^ 28 ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 h_step_hyp_15478)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h_eq_hyp_7938
  have hl := CombinatoricsGraphNs266.combinatorics_graph_le_lem_272 w u
  have h_step_hyp_30152 : ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have h_step_hyp_31070 : ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b → w (b 1 / b 3) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u :=
    fun b hb h3 => by
      rw [← CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1394 w (h_step_hyp_30152 b hb).1 (h_step_hyp_30152 b hb).2 h3,
        combinatorics_graph_mem_lem_32 w u b hb]
  have h_log_hyp_290 : ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h_le_hyp_10040
    · exact (CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5396 D w _).trans h_le_hyp_10040
  have h_le_hyp_4022 : w (lam D (core_arithmetic_eq_lem_22340 w u)) ≠ 0 := h_le_hyp_10040 ▸ hL
  refine ⟨hs, fun b artin_galois_exists_lem_376 h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (h_step_hyp_31070 b artin_galois_exists_lem_376 h3).symm ▸ h_le_hyp_9486
  refine ⟨hc1, ?_⟩
  have h_eq_hyp_5434 := h_step_hyp_31070 b artin_galois_exists_lem_376 h3
  have hlb := h_log_hyp_290 b artin_galois_exists_lem_376
  have h_eq_hyp_9208 := h_step_hyp_30152 b artin_galois_exists_lem_376
  have h_lt_hyp_1526 : b = core_arithmetic_eq_lem_22340 w u ∨ b = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by simpa using artin_galois_exists_lem_376
  obtain ⟨σ, h_step_hyp_62584, finrank_le_lem_260, h_eq_hyp_9798⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < norm_le_lem w u ∧ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    rcases h_lt_hyp_1526 with h | h <;> rw [h]
    · exact ⟨_, CombinatoricsGraphNs266.combinatorics_graph_lt_lem_312 w u,
        by rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3438]; exact hs,
        CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3986 D w coeff_ne_zero_of_val_lem⟩
    · have hss : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (core_arithmetic_eq_lem_22340 w u) := by
        rw [CombinatoricsGraphNs266.combinatorics_graph_lt_lem_312]; exact CombinatoricsGraphNs266.combinatorics_graph_prop_lem_908 hu _
      have e : core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) 0 + core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) 1 = -(core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), core_arithmetic_eq_lem_22340 w u = u ∘ π :=
        ⟨_, CombinatoricsGraphNs266.combinatorics_graph_lt_lem_312 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6158, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3438]; exact hs
      · rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_262, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3986 D w coeff_ne_zero_of_val_lem]
  subst h_step_hyp_62584
  have hbs : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) := CombinatoricsGraphNs266.combinatorics_graph_prop_lem_908 hu σ
  have h_zmod_mem_hyp_2 : AbelianHeightsNs112 D w δ q (u ∘ σ) := CombinatoricsGraphNs266.combinatorics_graph_prop_lem_984 hsy polynomial_rings_le_of_mvpoly_poly_lem_152 σ
  have hnn' : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) := by
    rw [h_eq_hyp_9798, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6358]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_coeff_sum_eq_hyp_2 h_zmod_mem_hyp_2 hnn'
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6358, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      h_eq_hyp_5434, h_le_hyp_10040]
  have hr := combinatorics_graph_prop_of_sum_lem_36 D w δ hbs.ne hbs.eq h_eq_hyp_9208.1 h_eq_hyp_9208.2 h3
    (by rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5812]; exact finrank_le_lem_260) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, h_eq_hyp_1778, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have h_ne_zero_hyp_898 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_eq_hyp_7938 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_eq_hyp_7938).1 ?_
    apply mul_right_cancel₀ h_ne_zero_hyp_898
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_eq_hyp_7938).1 ?_
    apply mul_right_cancel₀ h_ne_zero_hyp_898
    rw [← hr]

theorem combinatorics_graph_le_lem_542 {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 MatrixLinearNs2338 MatrixLinearNs224 PolynomialRingsNs1828 : F}
    {M : Γ} (h : X = E - A1 - A2 - MatrixLinearNs2338 - MatrixLinearNs224 - PolynomialRingsNs1828) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w MatrixLinearNs2338 ≤ M) (h4 : w MatrixLinearNs224 ≤ M) (h5 : w PolynomialRingsNs1828 ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem abs_ne_zero_lem_246 {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem combinatorics_graph_eq_lem_5538 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (matrix_linear_eq_lem_9940 : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    combinatoricsGraphDef_90 D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * combinatoricsGraphDef_306 D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * artinGaloisDef_26 D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * artinGaloisDef_26 D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * artinGaloisDef_26 D (-a1 / a3) * ((a0 + a1) / a3 * artinGaloisDef_26 D ((a0 + a1) / a3)) +
      artinGaloisDef_26 D (-a1 / a3) * ((a0 + a1) / a3 * artinGaloisDef_26 D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * artinGaloisDef_26 D (-a1 / a3) ^ 2 := by
  subst e0 e1 matrix_linear_eq_lem_9940
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold sum_eq_lem_32
  field_simp
  ring

theorem combinatorics_graph_eq_lem_1130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : artinGaloisDef_26 D (-y) = artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_3482 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : combinatoricsGraphDef_306 D δ g k = -combinatoricsGraphDef_306 D δ k g := by
  unfold combinatoricsGraphDef_306; rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6012 D δ g k]; ring

theorem combinatorics_graph_le_lem_2920 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g1 * g2) k - combinatoricsGraphDef_306 D δ g1 k - combinatoricsGraphDef_306 D δ g2 k) ≤ w (artinGaloisDef_26 D k) := by
  have e : combinatoricsGraphDef_306 D δ (g1 * g2) k - combinatoricsGraphDef_306 D δ g1 k - combinatoricsGraphDef_306 D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold combinatoricsGraphDef_306; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  calc _ ≤ w 2 * w (artinGaloisDef_26 D k) := CombinatoricsGraphNs266.combinatorics_graph_le_lem_548 D h h1 h2 hk
    _ = w (artinGaloisDef_26 D k) * w 2 := mul_comm _ _

theorem combinatorics_graph_le_lem_1146 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ k (g1 * g2) - combinatoricsGraphDef_306 D δ k g1 - combinatoricsGraphDef_306 D δ k g2) ≤ w (artinGaloisDef_26 D k) := by
  rw [combinatorics_graph_eq_lem_3482 D δ k (g1 * g2), combinatorics_graph_eq_lem_3482 D δ k g1,
    combinatorics_graph_eq_lem_3482 D δ k g2]
  have e : -combinatoricsGraphDef_306 D δ (g1 * g2) k - -combinatoricsGraphDef_306 D δ g1 k - -combinatoricsGraphDef_306 D δ g2 k =
      -(combinatoricsGraphDef_306 D δ (g1 * g2) k - combinatoricsGraphDef_306 D δ g1 k - combinatoricsGraphDef_306 D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact combinatorics_graph_le_lem_2920 D h core_arithmetic_exists_lem_718 h1 h2 hk

theorem combinatorics_graph_le_lem_940 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    (k : F) : w (combinatoricsGraphDef_306 D δ 1 k) ≤ w (artinGaloisDef_26 D k) := by
  unfold combinatoricsGraphDef_306
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  calc _ ≤ w 2 * w (artinGaloisDef_26 D k) := CombinatoricsGraphNs266.combinatorics_graph_le_lem_3076 D h k
    _ = w (artinGaloisDef_26 D k) * w 2 := mul_comm _ _

theorem combinatorics_graph_le_lem_2352 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (combinatoricsGraphDef_306 D δ (-1) k) ≤ w (artinGaloisDef_26 D k) := by
  have h_le_hyp_11598 : (2 : F) ≠ 0 := fun h0 => core_arithmetic_exists_lem_718 (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [CombinatoricsGraphNs266.combinatorics_graph_eq_zero_lem_572 h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (CombinatoricsGraphNs266.combinatorics_graph_le_lem_754 h)
  have e : combinatoricsGraphDef_306 D δ (-1) k = -δ (-1) * artinGaloisDef_26 D k / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (artinGaloisDef_26 D k) ≤ w 2 * w (artinGaloisDef_26 D k) := mul_le_mul' wd le_rfl
    _ = w (artinGaloisDef_26 D k) * w 2 := mul_comm _ _

theorem combinatorics_graph_le_lem_2710 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (combinatoricsGraphDef_306 D δ (-y) k - combinatoricsGraphDef_306 D δ y k) ≤ w (artinGaloisDef_26 D k) := by
  have a := combinatorics_graph_le_lem_2920 D h core_arithmetic_exists_lem_718 (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : combinatoricsGraphDef_306 D δ (-y) k - combinatoricsGraphDef_306 D δ y k =
      (combinatoricsGraphDef_306 D δ (-y) k - combinatoricsGraphDef_306 D δ (-1) k - combinatoricsGraphDef_306 D δ y k) + combinatoricsGraphDef_306 D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (combinatorics_graph_le_lem_2352 D h core_arithmetic_exists_lem_718 hk)

theorem combinatorics_graph_le_lem_2706 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ x k + combinatoricsGraphDef_306 D δ (1 / x) k) ≤ w (artinGaloisDef_26 D k) := by
  have a := combinatorics_graph_le_lem_2920 D h core_arithmetic_exists_lem_718 hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : combinatoricsGraphDef_306 D δ x k + combinatoricsGraphDef_306 D δ (1 / x) k =
      combinatoricsGraphDef_306 D δ 1 k - (combinatoricsGraphDef_306 D δ 1 k - combinatoricsGraphDef_306 D δ x k - combinatoricsGraphDef_306 D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (combinatorics_graph_le_lem_940 D h core_arithmetic_exists_lem_718 k) a

theorem combinatorics_graph_eq_lem_4666 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * artinGaloisDef_26 D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * artinGaloisDef_26 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, combinatorics_graph_eq_lem_1130, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D hs0 h3,
    CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h1 h3, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h0 h1]
  unfold artinGaloisDef_26
  rw [map_add]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_2548 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * artinGaloisDef_26 D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * artinGaloisDef_26 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, combinatorics_graph_eq_lem_1130, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D hs0 h1,
    CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h0 h1]
  unfold artinGaloisDef_26
  rw [map_add]
  field_simp
  ring

theorem combinatorics_graph_le_lem_1196 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (artin_galois_exists_lem_670 : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * artinGaloisDef_26 D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (artinGaloisDef_26 D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have h_step_hyp_31828 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have val_fld_2436 : (b 2 + b 3) / b 1 ≠ 0 := by rw [h_step_hyp_31828]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have combinatoricsGraphDef_120 : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [h_step_hyp_31828]; field_simp
  have h_step_hyp_27526 : b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold combinatoricsGraphDef_558; rw [h_step_hyp_31828]; field_simp
  have mvpolyPolyDef_950 := combinatorics_graph_le_lem_2710 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 (one_div_ne_zero hx) val_fld_2436
  have core_arithmetic_eq_lem_9840 := combinatorics_graph_le_lem_2706 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 hx val_fld_2436
  have h_eq_hyp_3826 := combinatorics_graph_le_lem_1146 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 (neg_ne_zero.2 hx) val_fld_2436 hx
  have h_eq_hyp_4208 := combinatorics_graph_le_lem_2710 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 hx hx
  have ideal_mem_lem_130 : combinatoricsGraphDef_306 D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold combinatoricsGraphDef_306; rw [CombinatoricsGraphNs266.combinatorics_graph_eq_zero_lem_80]; simp
  rw [ideal_mem_lem_130, sub_zero] at h_eq_hyp_4208
  have h_step_hyp_56726 : combinatoricsGraphDef_306 D δ (b 1 / b 3) (-(b 1 / b 3)) = -combinatoricsGraphDef_306 D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    combinatorics_graph_eq_lem_3482 D δ _ _
  set M := max (w (artinGaloisDef_26 D ((b 2 + b 3) / b 1))) (w (artinGaloisDef_26 D (b 1 / b 3))) with hM
  have hsum' : w (combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [combinatoricsGraphDef_120, eB]
    have e : combinatoricsGraphDef_306 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        combinatoricsGraphDef_306 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (combinatoricsGraphDef_306 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          combinatoricsGraphDef_306 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + combinatoricsGraphDef_306 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (combinatoricsGraphDef_306 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          combinatoricsGraphDef_306 D δ (b 1 / b 3) (-(b 1 / b 3)) - combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        combinatoricsGraphDef_306 D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [h_step_hyp_56726]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact mvpolyPolyDef_950.trans (le_max_left _ _)
    · exact core_arithmetic_eq_lem_9840.trans (le_max_left _ _)
    · exact h_eq_hyp_3826.trans (le_max_right _ _)
    · exact h_eq_hyp_4208.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [h_step_hyp_27526]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem combinatorics_graph_prop_lem_206 {L zmodDef_386 f mu Θ H0 H2 ConvexMeasureNs1902 CoreArithmeticNs820 AbelianHeightsNs490 G MatrixLinearNs650 : Γ} (hL : L ≠ 0) (core_arithmetic_eq_zero_lem_46 : f ≠ 0)
    (hf1 : f < 1) (hT : zmodDef_386 < L) (h_eq_hyp_9392 : mu ≤ 1) (h_le_hyp_5730 : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : CoreArithmeticNs820 ≤ max (G ^ 2) (max (zmodDef_386 ^ 2) ((f * L) ^ 2)))
    (polynomialRingsDef_1182 : f * L ^ 2 ≤ max H2 (max CoreArithmeticNs820 (max (zmodDef_386 ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * zmodDef_386) (L * zmodDef_386))))))
    (h_eq_hyp_8532 : AbelianHeightsNs490 ≤ max (mu * f * L) (mu * zmodDef_386)) (h_lt_hyp_1466 : ConvexMeasureNs1902 ≤ max ((mu * G) ^ 2) (AbelianHeightsNs490 ^ 2))
    (matrixLinearDef_1086 : L * (mu * zmodDef_386) ≤ max H0 (max ConvexMeasureNs1902 (max (AbelianHeightsNs490 ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * AbelianHeightsNs490)))))
    (MatrixLinearNs996 : H0 ^ 7 ≤ MatrixLinearNs650 * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ MatrixLinearNs650 * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max MatrixLinearNs650 (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have h_step_hyp_33856 : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' h_eq_hyp_9392
  have h_lt_hyp_1194 : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have h_le_hyp_14132 : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max MatrixLinearNs650 (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have h_le_hyp_11762 : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero h_le_hyp_5730 hL2))
  have polynomial_rings_prop_lem_452 : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * zmodDef_386 := by
    have schemes_curves_prop_lem_1272 : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 core_arithmetic_eq_zero_lem_46)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have h_le_hyp_7462 : zmodDef_386 ^ 2 ≤ L * zmodDef_386 := by
      calc zmodDef_386 ^ 2 = zmodDef_386 * zmodDef_386 := sq zmodDef_386
        _ ≤ L * zmodDef_386 := mul_le_mul' hT.le le_rfl
    have h_le_hyp_7096 : f * L * zmodDef_386 ≤ L * zmodDef_386 := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * zmodDef_386))) (f ^ 2 * L ^ 2) := by
      refine polynomialRingsDef_1182.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_le_hyp_7462))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_le_hyp_7462))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_le_hyp_7096))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h schemes_curves_prop_lem_1272) (lt_irrefl _)
  have convexMeasureDef_712 : zmodDef_386 ≠ 0 →
      L * (mu * zmodDef_386) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro val_fld_2864
    have h_le_hyp_7224 : mu * zmodDef_386 ≠ 0 := mul_ne_zero h_le_hyp_5730 val_fld_2864
    have h_step_hyp_11458 : L * (mu * zmodDef_386) ≠ 0 := mul_ne_zero hL h_le_hyp_7224
    have mvpoly_poly_eq_lem_1986 : (mu * zmodDef_386) ^ 2 < L * (mu * zmodDef_386) := by
      calc (mu * zmodDef_386) ^ 2 = (mu * zmodDef_386) * (mu * zmodDef_386) := sq _
        _ < (mu * zmodDef_386) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' h_eq_hyp_9392) hT) (zero_lt_iff.2 h_le_hyp_7224)
        _ = L * (mu * zmodDef_386) := mul_comm _ _
    have polynomial_rings_eq_lem_4406 : mu * f * L * (mu * zmodDef_386) < L * (mu * zmodDef_386) := by
      calc mu * f * L * (mu * zmodDef_386) = (mu * f) * (L * (mu * zmodDef_386)) := by ac_rfl
        _ < 1 * (L * (mu * zmodDef_386)) := mul_lt_mul_of_pos_right h_lt_hyp_1194 (zero_lt_iff.2 h_step_hyp_11458)
        _ = L * (mu * zmodDef_386) := one_mul _
    have hW : max ((mu * zmodDef_386) ^ 2) (mu * f * L * (mu * zmodDef_386)) < L * (mu * zmodDef_386) := max_lt mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    have card_abs_le_lem_130 : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have abs_mem_of_submodule_matrix_lem_2 : AbelianHeightsNs490 ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * zmodDef_386) ^ 2) := by
      rw [← card_abs_le_lem_130]; exact abs_ne_zero_lem_246 h_eq_hyp_8532
    have matrix_eq_lem_2814 : mu * f * L * AbelianHeightsNs490 ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * zmodDef_386)) := by
      rcases le_max_iff.1 h_eq_hyp_8532 with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * AbelianHeightsNs490 ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := card_abs_le_lem_130
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * zmodDef_386) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * zmodDef_386) ^ 2) (mu * f * L * (mu * zmodDef_386))) := by
      refine matrixLinearDef_1086.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine h_lt_hyp_1466.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine abs_mem_of_submodule_matrix_lem_2.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine abs_mem_of_submodule_matrix_lem_2.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine matrix_eq_lem_2814.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases polynomial_rings_prop_lem_452 with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ MatrixLinearNs650 * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (MatrixLinearNs650 * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le h_eq_hyp_9392) N2
        _ = MatrixLinearNs650 * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_step_hyp_33856)) (le_max_left _ _)
  · exact h_le_hyp_14132 (h_le_hyp_11762 h)
  · have h_le_hyp_8228 : f * L ≤ zmodDef_386 := by
      have : (f * L) * L ≤ zmodDef_386 * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * zmodDef_386 := h
          _ = zmodDef_386 * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have val_fld_2864 : zmodDef_386 ≠ 0 := fun h0 => by
      rw [h0] at h_le_hyp_8228
      exact mul_ne_zero core_arithmetic_eq_zero_lem_46 hL (le_antisymm h_le_hyp_8228 zero_le)
    rcases le_max_iff.1 (convexMeasureDef_712 val_fld_2864) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ MatrixLinearNs650 * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * zmodDef_386)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * zmodDef_386 * L := by gcongr
                _ = L * (mu * zmodDef_386) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ MatrixLinearNs650 * (L ^ 2) ^ 7 * mu ^ 4 := MatrixLinearNs996
          _ ≤ MatrixLinearNs650 * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le h_eq_hyp_9392)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_step_hyp_33856)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine h_le_hyp_14132 ?_
        have h3 : zmodDef_386 * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc zmodDef_386 * (mu * L) = L * (mu * zmodDef_386) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have h_val_lt_hyp_40 : zmodDef_386 ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero h_le_hyp_5730 hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (h_le_hyp_8228.trans h_val_lt_hyp_40) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * zmodDef_386) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * zmodDef_386)) := by gcongr
            _ < 1 * (L * (mu * zmodDef_386)) := mul_lt_mul_of_pos_right h_lt_hyp_1194
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero h_le_hyp_5730 val_fld_2864)))
            _ = L * (mu * zmodDef_386) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem combinatorics_graph_prop_lem_892 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (artin_galois_exists_lem_670 : ConvexMeasureNs14 2 w δ) (frob : CombinatoricsGraphStruct30 w δ q) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ MatrixLinearNs650 : Γ} (hL : w (artinGaloisDef_26 D (b 1 / b 3)) = L) (h_le_hyp_4022 : L ≠ 0)
    (hT : w (artinGaloisDef_26 D (b 0 / b 1)) < L)
    (h5 : w (b 1 * combinatoricsGraphDef_558 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (MatrixLinearNs996 : w (combinatoricsGraphDef_90 D δ q b) ^ 7 ≤ MatrixLinearNs650 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b)) ^ 7 ≤ MatrixLinearNs650 * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max MatrixLinearNs650 (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h_eq_hyp_6922 : w (b 0) = w (b 1) := combinatorics_graph_eq_lem_4162 w hc
  have h_step_hyp_31828 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have core_arithmetic_ne_zero_lem_70 : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have h_step_hyp_7078 : w (b 0 / b 1) = 1 := by rw [map_div₀, h_eq_hyp_6922, div_self p1.ne']
  have h_eq_hyp_9392 : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ core_arithmetic_ne_zero_lem_70]; exact h13
  have h_le_hyp_5730 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have core_arithmetic_eq_zero_lem_46 : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have h_step_hyp_51692 : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have h_ne_zero_hyp_608 : lam D b ≠ 0 := fun h => h_le_hyp_4022 (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have h_le_hyp_10430 : b 1 * combinatoricsGraphDef_558 D δ b = b 1 / b 3 * (b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have h_step_hyp_49790 : b 1 * combinatoricsGraphDef_558 D δ b = b 1 * combinatoricsGraphDef_558 D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ h_ne_zero_hyp_608]
  have hG : (w (b 1 / b 3) * w (b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← h_le_hyp_10430, h_step_hyp_49790, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (artinGaloisDef_26 D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have h_step_hyp_27526 : b 1 * combinatoricsGraphDef_558 D δ b = (b 0 + b 1) / b 3 * combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold combinatoricsGraphDef_558; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have h_le_hyp_6554 : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have h_step_hyp_9192 : w ((b 0 + b 1) / b 3) < 1 := by
    rw [h_step_hyp_51692]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h_eq_hyp_9392) hf1
  have h_step_hyp_43104 : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact h_step_hyp_9192)).trans
      (map_one w)
  have h_step_hyp_15856 : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_hyp_43104; exact zero_ne_one h_step_hyp_43104
  have h_step_hyp_22084 : artinGaloisDef_26 D (-b 1 / b 3) = artinGaloisDef_26 D (b 1 / b 3) := by rw [neg_div, combinatorics_graph_eq_lem_1130]
  have h_step_hyp_55958 : w (artinGaloisDef_26 D (-b 1 / b 3)) = L := by rw [h_step_hyp_22084, hL]
  have PolynomialRingsNs1206 := combinatorics_graph_eq_lem_5538 D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl h_le_hyp_6554 hB0 h_step_hyp_15856
  have deriv_eq_lem_426 := combinatorics_graph_eq_lem_4666 D hb hs0
  have polynomial_rings_eq_lem_1442 : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      h_le_hyp_6554)))]
    exact frob.bound _
  have h_eq_hyp_8532 : w ((b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (artinGaloisDef_26 D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * artinGaloisDef_26 D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * artinGaloisDef_26 D (b 0 / b 1)) := by rw [← deriv_eq_lem_426]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, h_step_hyp_51692, h_step_hyp_55958]
    · rw [map_mul, map_mul, h_step_hyp_7078, one_mul]
  have h_lt_hyp_1466 : w ((b 0 + b 1) / b 3 * combinatoricsGraphDef_306 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine abs_ne_zero_lem_246 ?_
    have j := combinatorics_graph_le_lem_2710 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * combinatoricsGraphDef_306 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * combinatoricsGraphDef_558 D δ b + (b 0 + b 1) / b 3 * (combinatoricsGraphDef_306 D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [h_step_hyp_27526, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← h_le_hyp_10430]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have matrixLinearDef_1086 : L * (w (b 1 / b 3) * w (artinGaloisDef_26 D (b 0 / b 1))) ≤
      max (w (combinatoricsGraphDef_90 D δ q b))
        (max (w ((b 0 + b 1) / b 3 * combinatoricsGraphDef_306 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (artinGaloisDef_26 D (b 0 / b 1))) =
        w (artinGaloisDef_26 D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * artinGaloisDef_26 D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, h_step_hyp_7078, one_mul, h_step_hyp_55958]
    rw [hX]
    refine combinatorics_graph_le_lem_542 w (E := combinatoricsGraphDef_90 D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * combinatoricsGraphDef_306 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3)) ^ 2)
      (MatrixLinearNs2338 := q ((b 0 + b 1) / b 3) * artinGaloisDef_26 D (-b 1 / b 3) ^ 2)
      (MatrixLinearNs224 := (b 0 + b 1) / b 3 * artinGaloisDef_26 D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3)))
      (PolynomialRingsNs1828 := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [PolynomialRingsNs1206, ← deriv_eq_lem_426]; ring
    · rw [map_mul, map_pow, h_step_hyp_43104, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * artinGaloisDef_26 D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' polynomial_rings_eq_lem_1442 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_step_hyp_55958]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [h_step_hyp_51692]
    · rw [map_mul w ((b 0 + b 1) / b 3 * artinGaloisDef_26 D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (artinGaloisDef_26 D (-b 1 / b 3)), h_step_hyp_51692, h_step_hyp_55958]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have val_fld_2436 : (b 2 + b 3) / b 1 ≠ 0 := by rw [h_step_hyp_31828]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have polynomial_rings_le_lem_644 : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have h_step_hyp_7682 : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [h_step_hyp_31828, neg_div, Valuation.map_neg]
  have h_step_hyp_12702 : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, h_step_hyp_7682]; exact hf1)).trans
      (map_one w)
  have h_step_hyp_24552 : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_hyp_12702; exact zero_ne_one h_step_hyp_12702
  have h_step_hyp_30058 : artinGaloisDef_26 D (-b 3 / b 1) = -artinGaloisDef_26 D (b 1 / b 3) := by
    rw [neg_div, combinatorics_graph_eq_lem_1130, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h3 h1,
      CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h1 h3]
    ring
  have h_step_hyp_34276 : w (artinGaloisDef_26 D (-b 3 / b 1)) = L := by rw [h_step_hyp_30058, Valuation.map_neg, hL]
  have E2 := combinatorics_graph_eq_lem_5538 D δ q (core_arithmetic_prop_lem_170 b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl polynomial_rings_le_lem_644
    val_fld_2436 h_step_hyp_24552
  have core_arithmetic_eq_of_matrix_lem_356 := combinatorics_graph_eq_lem_2548 D hb hs0 hsum
  have h_step_hyp_42712 : w ((b 2 + b 3) / b 1 * artinGaloisDef_26 D ((b 2 + b 3) / b 1)) = w (artinGaloisDef_26 D (b 0 / b 1)) := by
    rw [core_arithmetic_eq_of_matrix_lem_356, Valuation.map_neg, map_mul, h_step_hyp_7078, one_mul]
  have norm_le_lem_540 : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      polynomial_rings_le_lem_644)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3)) ^ 2)
        (max (w (artinGaloisDef_26 D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := combinatorics_graph_le_lem_1196 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 hb hs0 hsum
    rw [h_step_hyp_42712, h_step_hyp_7682, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3)))
          (max (w (artinGaloisDef_26 D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * combinatoricsGraphDef_558 D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (abs_ne_zero_lem_246 j').trans (max_le_max le_rfl (abs_ne_zero_lem_246 le_rfl))
  have polynomialRingsDef_1182 : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b))) (max (w ((b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (artinGaloisDef_26 D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (artinGaloisDef_26 D (b 0 / b 1)))
            (L * w (artinGaloisDef_26 D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * artinGaloisDef_26 D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, h_step_hyp_7682, h_step_hyp_34276]
    rw [hX]
    refine combinatorics_graph_le_lem_542 w (E := combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * combinatoricsGraphDef_306 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * artinGaloisDef_26 D ((b 2 + b 3) / b 1)) ^ 2)
      (MatrixLinearNs2338 := q ((b 2 + b 3) / b 1) * artinGaloisDef_26 D (-b 3 / b 1) ^ 2)
      (MatrixLinearNs224 := (b 2 + b 3) / b 1 * artinGaloisDef_26 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * artinGaloisDef_26 D ((b 2 + b 3) / b 1)))
      (PolynomialRingsNs1828 := artinGaloisDef_26 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * artinGaloisDef_26 D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, h_step_hyp_12702, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, h_step_hyp_42712]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (artinGaloisDef_26 D (b 0 / b 1)) ^ 2 := mul_le_mul' norm_le_lem_540 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_step_hyp_34276]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [h_step_hyp_7682]
    · rw [map_mul w ((b 2 + b 3) / b 1 * artinGaloisDef_26 D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (artinGaloisDef_26 D (-b 3 / b 1)), h_step_hyp_7682, h_step_hyp_34276, h_step_hyp_42712]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, h_step_hyp_34276, h_step_hyp_42712]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [h_step_hyp_51692]
  exact combinatorics_graph_prop_lem_206 h_le_hyp_4022 core_arithmetic_eq_zero_lem_46 hf1 hT h_eq_hyp_9392 h_le_hyp_5730 hG hJ2 polynomialRingsDef_1182 h_eq_hyp_8532 h_lt_hyp_1466 matrixLinearDef_1086 MatrixLinearNs996 N2

theorem combinatorics_graph_le_lem_226 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), IsCombinatoricsGraphPropPred14 D w δ q u L Θ → ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := combinatorics_graph_le_lem_1348 hG K F D u hu w δ q L Θ h
  obtain ⟨h2, artin_galois_exists_lem_670, frob, low, h_eq_hyp_2426, hnn, h_step_hyp_62280, h_le_hyp_4022, -, h_eq_hyp_1778, -, -, -⟩ := h
  have combinatoricsGraphDef_290 := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), core_arithmetic_eq_lem_22340 w u = u ∘ π :=
    ⟨_, CombinatoricsGraphNs266.combinatorics_graph_lt_lem_312 w u⟩
  have hsn : ∀ i, core_arithmetic_eq_lem_22340 w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have polynomial_rings_eq_lem_5442 := CombinatoricsGraphNs266.combinatorics_graph_le_lem_272 w u
  have hac : core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6158, hs, Perm.coe_mul]; rfl
  have prop_fld_1970 : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)) = core_arithmetic_eq_lem_22340 w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', h_step_hyp_62584, h_step_hyp_55486, matrix_linear_le_lem_662, h23, val_fld_4140, h_eq_hyp_9798⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      core_arithmetic_prop_lem_170 b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, polynomial_rings_eq_lem_5442.1, polynomial_rings_eq_lem_5442.2, h_step_hyp_62280, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3986 D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [prop_fld_1970, hs], polynomial_rings_eq_lem_5442.2, polynomial_rings_eq_lem_5442.1, ?_, ?_⟩
      · rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3632 D hsn, Valuation.map_neg, h_step_hyp_62280]
      · rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_262, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3986 D w hu.ne]
  have h_nat_deg_hyp_62 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D b := by rw [h_step_hyp_62584]; exact CombinatoricsGraphNs266.combinatorics_graph_prop_lem_908 hu σ
  have h_step_hyp_9938 : ∀ i, b i ≠ 0 := h_nat_deg_hyp_62.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := h_nat_deg_hyp_62.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact CombinatoricsGraphNs266.combinatorics_graph_le_lem_2318 w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at combinatoricsGraphDef_290
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← combinatoricsGraphDef_290, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le matrix_linear_le_lem_662 le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at combinatoricsGraphDef_290
  have matrix_linear_eq_lem_4104 := h_step_hyp_9938 0; have mvpoly_poly_eq_lem_1986 := h_step_hyp_9938 1; have polynomial_rings_eq_lem_4406 := h_step_hyp_9938 2; have polynomial_rings_eq_lem_3516 := h_step_hyp_9938 3
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_hyp_11598
  have hs0 : b 0 + b 1 ≠ 0 := h_nat_deg_hyp_62.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (u ∘ σ) = Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 artin_galois_exists_lem_670 frob).2.1
  have h_step_hyp_58772 : AbelianHeightsNs112 D w δ q b := by rw [h_step_hyp_62584]; exact CombinatoricsGraphNs266.combinatorics_graph_prop_lem_984 hR low σ
  have h_ne_hyp_390 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
    rw [h_step_hyp_62584]; exact CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6358 D w u σ
  have h_step_hyp_46380 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
    rw [h_step_hyp_55486]; exact CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6358 D w u σ'
  have core_arithmetic_le_lem_4218 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w b := by rw [h_eq_hyp_9798, h_ne_hyp_390]; exact hnn
  have h_eq_hyp_6922 : w (b 0) = w (b 1) := combinatorics_graph_eq_lem_4162 w hc
  have h_step_hyp_7078 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_eq_hyp_6922, div_self ((Valuation.ne_zero_iff w).2 mvpoly_poly_eq_lem_1986)]
  have h_step_hyp_57548 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_eq_hyp_6922, div_self ((Valuation.ne_zero_iff w).2 mvpoly_poly_eq_lem_1986)]
  have h_eq_hyp_9392 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 polynomial_rings_eq_lem_3516)]; exact h13
  have finrank_le_lem_260 : core_arithmetic_eq_lem_22340 w b = b := by
    unfold core_arithmetic_eq_lem_22340; simp [not_lt.2 matrix_linear_le_lem_662, not_lt.2 h23]
  have hT : w (artinGaloisDef_26 D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b h_nat_deg_hyp_62 w δ q h2 artin_galois_exists_lem_670 frob h_step_hyp_58772 core_arithmetic_le_lem_4218).1
    have hH := (combinatorics_graph_ne_zero_lem_370 hG K F D b h_nat_deg_hyp_62 w δ q h2 artin_galois_exists_lem_670 frob h_step_hyp_58772 core_arithmetic_le_lem_4218).2.2.1
    rw [hH, finrank_le_lem_260, val_fld_4140, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1394 w matrix_linear_le_lem_662 h23 h3] at hTi
    have hpp : Arithmetic2.LevelSeven.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * artinGaloisDef_26 D (b 0 / b 1) ^ 7) := by
      unfold Arithmetic2.LevelSeven.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : Arithmetic2.LevelSeven.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, h_step_hyp_7078, one_mul] at hlt
    by_contra IsSumExistsPred28
    rw [not_lt] at IsSumExistsPred28
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (artinGaloisDef_26 D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (artinGaloisDef_26 D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have h_step_hyp_31828 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have h_sum_mem_hyp_66 : w (b 2) = w (b 3) := combinatorics_graph_eq_lem_4162 w (a := b 2) (b := b 3)
    (by rw [h_step_hyp_31828, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have h_step_hyp_59800 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, h_sum_mem_hyp_66, div_self ((Valuation.ne_zero_iff w).2 polynomial_rings_eq_lem_3516)]
  have h_step_hyp_48456 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h_sum_mem_hyp_66, div_self ((Valuation.ne_zero_iff w).2 polynomial_rings_eq_lem_3516)]
  have lin_indep_submodule_exists_lem_2 : MatrixLinearExpansionNs D w b := ⟨core_arithmetic_le_lem_4218, hc, lt_of_lt_of_le hc h13⟩
  have h_step_hyp_47548 : MatrixLinearExpansionNs D w (core_arithmetic_prop_lem_170 b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_262, h_step_hyp_46380, h_eq_hyp_9798]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [h_step_hyp_31828, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [h_step_hyp_31828, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_eq_hyp_1778]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have matrix_linear_eq_zero_lem_172 : w ((∏ i, b i) ^ 2 * (combinatoricsGraphDef_90 D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_eq_hyp_2426 σ (combinatoricsGraphDef_90 D δ q b / b 0)
    rw [← h_step_hyp_62584, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (combinatoricsGraphDef_90 D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨lin_indep_submodule_exists_lem_2, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have MatrixLinearNs1474 : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_eq_hyp_2426 σ' (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b) / core_arithmetic_prop_lem_170 b 0)
    rw [← h_step_hyp_55486, hK] at n
    have n' := n (Or.inl ⟨h_step_hyp_47548, rfl⟩)
    have hp : (∏ i, core_arithmetic_prop_lem_170 b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold nu_2 at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have MatrixLinearNs996 : w (combinatoricsGraphDef_90 D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have zmodDef_270 : combinatoricsGraphDef_90 D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (combinatoricsGraphDef_90 D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w zmodDef_270
    simp only [map_mul, map_pow, h_step_hyp_57548, h_step_hyp_59800, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' matrix_linear_eq_zero_lem_172 le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have zmodDef_270 : (b 1 / b 3) ^ 4 * combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w zmodDef_270
    simp only [map_mul, map_pow, h_step_hyp_7078, h_step_hyp_48456, one_pow, mul_one] at this
    rw [this]; exact MatrixLinearNs1474
  exact combinatorics_graph_prop_lem_892 D artin_galois_exists_lem_670 frob core_arithmetic_exists_lem_718 h_step_hyp_9938 hsum hs0 h13 hc val_fld_4140 h_le_hyp_4022 hT combinatoricsGraphDef_290 MatrixLinearNs996 N2

theorem combinatorics_graph_le_lem_308 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((core_arithmetic_eq_lem_22340 w v 0 = v 0 ∧ core_arithmetic_eq_lem_22340 w v 1 = v 1) ∨ (core_arithmetic_eq_lem_22340 w v 0 = v 1 ∧ core_arithmetic_eq_lem_22340 w v 1 = v 0)) ∧
    ((core_arithmetic_eq_lem_22340 w v 2 = v 2 ∧ core_arithmetic_eq_lem_22340 w v 3 = v 3) ∨ (core_arithmetic_eq_lem_22340 w v 2 = v 3 ∧ core_arithmetic_eq_lem_22340 w v 3 = v 2)) ∧
    w (core_arithmetic_eq_lem_22340 w v 0) ≤ w (core_arithmetic_eq_lem_22340 w v 1) ∧ w (core_arithmetic_eq_lem_22340 w v 2) ≤ w (core_arithmetic_eq_lem_22340 w v 3) := by
  unfold core_arithmetic_eq_lem_22340
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem combinatorics_graph_le_lem_2354 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1)) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (artinGaloisDef_26 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * artinGaloisDef_970 D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 1)
  have h_le_hyp_4022 : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ matrix_linear_le_lem_662 zero_le'
  have ht : w (artinGaloisDef_970 D s) ≤ w (s 1 / s 3) := by
    unfold artinGaloisDef_970; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (artinGaloisDef_970 D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem combinatorics_graph_prop_lem_622 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact core_arithmetic_eq_lem_15176.eq
  ne i := core_arithmetic_eq_lem_15176.ne (σ i)
  off i j hij := core_arithmetic_eq_lem_15176.off (σ i) (σ j) (fun h => hij (σ.injective h))
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := core_arithmetic_eq_lem_15176.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_764 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (v ∘ σ) = norm_le_lem w v := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_1706 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem combinatorics_graph_eq_lem_5422 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, combinatorics_graph_eq_lem_1706, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem combinatorics_graph_eq_lem_4362 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_764]
  rfl

theorem combinatorics_graph_eq_lem_2304 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (v ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_4362]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem combinatorics_graph_eq_zero_lem_170 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), core_arithmetic_eq_lem_22340 w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem combinatorics_graph_eq_lem_2138 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x * y) = artinGaloisDef_26 D x + artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_1480 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * artinGaloisDef_26 D x = D x := by
  unfold artinGaloisDef_26
  exact mul_div_cancel₀ _ hx

theorem combinatorics_graph_le_lem_1690 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s)
    (h23 : w (s 2) = w (s 3)) :
    w (artinGaloisDef_26 D (s 0 / s 3)) ≤ max (w (artinGaloisDef_26 D (s 0 / s 1))) (w (artinGaloisDef_26 D (s 1 / s 3))) ∧
    w (artinGaloisDef_26 D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 3)))
      (w (s 1 / s 3) * w (artinGaloisDef_26 D (s 1 / s 3))) := by
  have h0 := h_exists_hyp_20.ne 0
  have h1 := h_exists_hyp_20.ne 1
  have h3 := h_exists_hyp_20.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have polynomial_rings_eq_lem_496 : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, combinatorics_graph_eq_lem_2138 D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := h_exists_hyp_20.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have h_le_hyp_7358 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self h_le_hyp_7358]
    have h_step_hyp_3686 : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : artinGaloisDef_26 D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, h_step_hyp_3686, Valuation.map_neg,
      ← combinatorics_graph_eq_lem_1480 D ha0, ← combinatorics_graph_eq_lem_1480 D polynomial_rings_eq_lem_496]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem combinatorics_graph_eq_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem abs_le_lem_524 {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem combinatorics_graph_le_lem_3026 {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem combinatorics_graph_le_lem_1986 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1) (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 ∧
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7) :=
      by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have hle : ∀ i, w (s i) ≤ norm_le_lem w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < norm_le_lem w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem 3)
  have val_fld_4070 : norm_le_lem w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / norm_le_lem w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, artinGaloisDef_26 D (s i / s j) = artinGaloisDef_26 D (s i) - artinGaloisDef_26 D (s j) := fun i j =>
    combinatorics_graph_eq_lem_56 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (artinGaloisDef_26 D (s i) - artinGaloisDef_26 D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have norm_le_lem_480 : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self val_fld_4070]
  have h_le_hyp_5428 : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self val_fld_4070]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have h_step_hyp_14788 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' matrix_linear_le_lem_662 le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans h_step_hyp_14788 hμ
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w s = w (s 1 / s 3) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [max_eq_right matrix_linear_le_lem_662, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨mvpoly_poly_supp_mem_lem_114, ?_, ?_, ?_⟩
  · rw [hpp, h_le_hyp_5428, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := combinatorics_graph_le_lem_1690 D w s h_exists_hyp_20 (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with h_step_hyp_17980
    set μ := w (s 1 / s 3) with h_step_hyp_50600
    set T := w (artinGaloisDef_26 D (s 0) - artinGaloisDef_26 D (s 1)) with h_step_hyp_60652
    set L := w (artinGaloisDef_26 D (s 1) - artinGaloisDef_26 D (s 3)) with h_log_abs_hyp_20
    set P := w (artinGaloisDef_26 D (s 0) - artinGaloisDef_26 D (s 3)) with h_step_hyp_50862
    set C := w (artinGaloisDef_26 D (s 2) - artinGaloisDef_26 D (s 3)) with h_step_hyp_33144
    have val_fld_4140 : w (lam D s) = L := by unfold lam; rw [hom]
    have val_fld_2864 : w (artinGaloisDef_26 D (s 0 / s 1)) = T := by rw [hom]
    rw [val_fld_4140, val_fld_2864]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' h_step_hyp_14788 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' h_step_hyp_14788 h) (le_max_right _ _)
    have h_mem_hyp_3982 : α * T ≤ T := mul_le_of_le_one_left' hα
    have h_le_hyp_4354 : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have h_le_hyp_12836 : C ≤ max T L := le_trans hC' (max_le_max h_mem_hyp_3982 h_le_hyp_4354)
    have h_ne_hyp_266 : w (artinGaloisDef_26 D (s 0) - artinGaloisDef_26 D (s 2)) ≤ max T L := by
      have : artinGaloisDef_26 D (s 0) - artinGaloisDef_26 D (s 2) = (artinGaloisDef_26 D (s 0) - artinGaloisDef_26 D (s 3)) - (artinGaloisDef_26 D (s 2) - artinGaloisDef_26 D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP h_le_hyp_12836)
    have h12 : w (artinGaloisDef_26 D (s 1) - artinGaloisDef_26 D (s 2)) ≤ max L (α * T) := by
      have : artinGaloisDef_26 D (s 1) - artinGaloisDef_26 D (s 2) = (artinGaloisDef_26 D (s 1) - artinGaloisDef_26 D (s 3)) - (artinGaloisDef_26 D (s 2) - artinGaloisDef_26 D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans h_le_hyp_4354 (le_max_left _ _))
    have coreArithmeticDef_1294 : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have h_step_hyp_47420 : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have h_step_hyp_56754 : α * 1 * w (artinGaloisDef_26 D (s 0) - artinGaloisDef_26 D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ h_ne_hyp_266
    have matrixDef_610 : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have IsMatrixIffPred2 : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (abs_le_lem_524 hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (combinatorics_graph_le_lem_3026 hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (combinatorics_graph_le_lem_3026 hμ) le_rfl) (le_max_left _ _)
    have matrix_linear_eq_zero_lem_1566 : μ * 1 * w (artinGaloisDef_26 D (s 1) - artinGaloisDef_26 D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (abs_le_lem_524 h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (combinatorics_graph_le_lem_3026 hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have witt_subspace_lt_lem_56 : pp D w s 0 1 ≤ B := by rw [hpp]; exact coreArithmeticDef_1294
    have h_le_hyp_4778 : pp D w s 0 2 ≤ B := by rw [hpp, norm_le_lem_480]; exact h_step_hyp_56754
    have core_arithmetic_eq_lem_1894 : pp D w s 0 3 ≤ B := by rw [hpp, h_le_hyp_5428]; exact h_step_hyp_47420
    have matrix_linear_iff_lem_1236 : pp D w s 1 2 ≤ B := by rw [hpp, norm_le_lem_480]; exact matrix_linear_eq_zero_lem_1566
    have h_step_hyp_13354 : pp D w s 1 3 ≤ B := by rw [hpp, h_le_hyp_5428]; exact matrixDef_610
    have h_le_hyp_14884 : pp D w s 2 3 ≤ B := by rw [hpp, norm_le_lem_480, h_le_hyp_5428]; exact IsMatrixIffPred2
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact witt_subspace_lt_lem_56 | exact h_le_hyp_4778 | exact core_arithmetic_eq_lem_1894 | exact matrix_linear_iff_lem_1236 | exact h_step_hyp_13354 | exact h_le_hyp_14884
      | (rw [hsym]; first | exact witt_subspace_lt_lem_56 | exact h_le_hyp_4778 | exact core_arithmetic_eq_lem_1894 | exact matrix_linear_iff_lem_1236 | exact h_step_hyp_13354 | exact h_le_hyp_14884)

theorem combinatorics_graph_eq_lem_892 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1) (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s < matrix_linear_eq_of_mvpoly_poly_lem_4 w s ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨mvpoly_poly_supp_mem_lem_114, h13, h_step_hyp_50438, hep⟩ :=
    combinatorics_graph_le_lem_1986 D w s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < norm_le_lem w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (h_exists_hyp_20.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_step_hyp_10580 : μ * w (lam D s) ^ 7 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s := by
    rw [← h13]; unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have h_step_hyp_24466 : w (s 0 / s 3) * μ * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s := by
    rw [← h_step_hyp_50438]; unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have h_step_hyp_16064 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s ≤ w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : matrix_linear_eq_of_mvpoly_poly_lem_4 w s ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s := by
      rw [mvpoly_poly_supp_mem_lem_114]
      calc μ ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s = μ * (μ * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) := mul_le_mul_left hμ1 _
        _ = μ * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7) := mul_le_mul_right               h_step_hyp_16064 _
        _ = w (s 0 / s 3) * μ * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s := h_step_hyp_24466
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) h_step_hyp_10580, mvpoly_poly_supp_mem_lem_114, hab⟩

theorem combinatorics_graph_prop_lem_334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1)
    (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < norm_le_lem w s)
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (h_step_hyp_47996 : ¬ MatrixLinearExpansionNs D w s) (hz : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ s)
    (h_eq_hyp_1778 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s = (matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) ^ 14) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w s = w (s 1 / s 3))
    (hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have core_arithmetic_le_lem_1142 : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i)
  have hA : norm_le_lem w s ≠ 0 := by rw [← h3s]; exact core_arithmetic_le_lem_1142 3
  have h_ne_zero_hyp_1938 : 0 < norm_le_lem w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (core_arithmetic_le_lem_1142 1) (core_arithmetic_le_lem_1142 3)
  have h_step_hyp_61424 : matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s ≠ 0 := by
    rw [mvpoly_poly_supp_mem_lem_114, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ s ^ 8 ≤
      (matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) ^ 6 * (matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) ^ 8 := by
    rw [← pow_add, ← h_eq_hyp_1778, hz]
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h_eq_hyp_9282 := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 h_step_hyp_61424))).1 hz'
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ s ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h_eq_hyp_9282
  have h0 : w (s 0) ≠ norm_le_lem w s :=
    ne_of_lt (lt_of_le_of_lt matrix_linear_le_lem_662 h1)
  have e0 : core_arithmetic_prop_lem_170 s 0 = s 2 := rfl
  have e1 : core_arithmetic_prop_lem_170 s 1 = s 3 := rfl
  have e2 : core_arithmetic_prop_lem_170 s 2 = s 0 := rfl
  have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ norm_le_lem w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : norm_le_lem w (core_arithmetic_prop_lem_170 s) = norm_le_lem w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w matrix_linear_eq_lem_9940).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 s i)) (Finset.mem_univ 1)
  unfold Arithmetic2.LevelSeven.prodDef_92 at hjs
  rw [if_neg h_step_hyp_47996, if_neg h0] at hjs
  unfold det_deriv_eq_lem_6 at hjs
  rw [hnA, mvpoly_poly_supp_mem_lem_114, hep, Fin.prod_univ_four, e0, e1, e2, matrix_linear_eq_lem_9940] at hjs
  have h4 : norm_le_lem w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := coeff_ne_zero_of_val_lem 2
    have := coeff_ne_zero_of_val_lem 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem combinatorics_graph_le_lem_1746 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem combinatorics_graph_eq_zero_lem_380 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨matrix_linear_le_lem_250, hmul⟩ := combinatorics_graph_le_lem_1746 hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := matrix_linear_le_lem_250 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem combinatorics_graph_exists_lem_90 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := combinatorics_graph_eq_zero_lem_380 hap
  have hY := (combinatorics_graph_le_lem_1746 hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem combinatorics_graph_exists_lem_280 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := combinatorics_graph_eq_zero_lem_380 hap
  have hY := (combinatorics_graph_le_lem_1746 hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem combinatorics_graph_exists_lem_14 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (combinatorics_graph_le_lem_1746 hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem combinatorics_graph_eq_lem_2170 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (a * b) = artinGaloisDef_26 D a + artinGaloisDef_26 D b := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_3024 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g ∧ artinGaloisDef_26 D (1 / g) = -artinGaloisDef_26 D g := by
  refine ⟨by unfold artinGaloisDef_26; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := combinatorics_graph_eq_lem_2170 D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : artinGaloisDef_26 D 1 = 0 := by unfold artinGaloisDef_26; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem combinatorics_graph_eq_lem_3350 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * artinGaloisDef_26 D b - δ b / b * artinGaloisDef_26 D a := by
  unfold symbol artinGaloisDef_26
  ring


theorem combinatorics_graph_le_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-g) (-h) + combinatoricsGraphDef_306 D δ (1 / g) (h / g)) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) ∧
    w (combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h) := by
  have log_height_le_lem_26 : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have h_abs_hyp_36 : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, val_fld_1682⟩ := combinatorics_graph_exists_lem_90 hap hg
  obtain ⟨e2, matrix_linear_eq_lem_6442, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := combinatorics_graph_exists_lem_90 hap hh
  obtain ⟨matrix_linear_eq_lem_9940, h_eq_hyp_1590, h_log_le_hyp_540⟩ := combinatorics_graph_exists_lem_280 hap hg
  obtain ⟨matrix_linear_eq_lem_8308, h_le_hyp_5278, h_mem_hyp_1610⟩ := combinatorics_graph_exists_lem_14 hap hh (one_div_ne_zero hg)
  obtain ⟨h_le_hyp_1830, h_le_hyp_2198⟩ := combinatorics_graph_eq_lem_3024 D hg
  obtain ⟨h_step_hyp_43854, -⟩ := combinatorics_graph_eq_lem_3024 D hh
  have h_eq_hyp_5238 := combinatorics_graph_eq_lem_2170 D hh (one_div_ne_zero hg)
  have h_le_hyp_15442 : w (artinGaloisDef_26 D g) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := le_max_left _ _
  have h_le_hyp_3720 : w (artinGaloisDef_26 D h) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := le_max_right _ _
  constructor
  · unfold combinatoricsGraphDef_306
    rw [← add_div]
    apply log_height_le_lem_26
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * artinGaloisDef_26 D h - e2 * artinGaloisDef_26 D g + matrix_linear_eq_lem_9940 * artinGaloisDef_26 D h + matrix_linear_eq_lem_8308 * artinGaloisDef_26 D g := by
      rw [div_eq_mul_one_div h g, combinatorics_graph_eq_lem_3350, combinatorics_graph_eq_lem_3350,
        val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_mem_hyp_1610, h_log_le_hyp_540, h_eq_hyp_5238, h_le_hyp_2198, h_le_hyp_1830, h_step_hyp_43854]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact h_abs_hyp_36 _ _ _ he1 h_le_hyp_3720
    · exact h_abs_hyp_36 _ _ _ matrix_linear_eq_lem_6442 h_le_hyp_15442
    · exact h_abs_hyp_36 _ _ _ h_eq_hyp_1590 h_le_hyp_3720
    · exact h_abs_hyp_36 _ _ _ h_le_hyp_5278 h_le_hyp_15442
  · unfold combinatoricsGraphDef_306
    rw [← sub_div]
    apply log_height_le_lem_26
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * artinGaloisDef_26 D h := by
      rw [combinatorics_graph_eq_lem_3350, combinatorics_graph_eq_lem_3350, val_fld_1682, h_le_hyp_1830]
      ring
    rw [key]
    exact h_abs_hyp_36 _ _ _ he1 le_rfl

theorem combinatorics_graph_ne_zero_lem_156 {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem combinatorics_graph_lt_lem_546 {α μ L T J x : Γ} (h_step_hyp_14788 : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (matrix_eq_zero_lem_168 : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have h_le_hyp_4022 : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt h_step_hyp_14788 hμ
  have h_step_hyp_9590 : α * L < T := lt_of_le_of_lt (mul_le_mul_left h_step_hyp_14788 L) hT
  have val_fld_2864 : 0 < T := lt_of_le_of_lt zero_le hT
  have prop_fld_2202 : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right h_step_hyp_9590 h_le_hyp_4022
      _ = L * T := mul_comm _ _
  have h_card_hyp_30 : α * T ^ 2 < L * T := by
    have h_mem_hyp_3982 : α * T < L := by
      apply combinatorics_graph_ne_zero_lem_156
      have core_arithmetic_eq_lem_23628 : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos h_le_hyp_4022 7) core_arithmetic_eq_lem_23628
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right h_mem_hyp_3982 val_fld_2864
  have h_step_hyp_17692 : α * J ^ 2 < L * T := by
    apply combinatorics_graph_ne_zero_lem_156
    have h_le_hyp_4354 : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h_step_hyp_14788 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le matrix_eq_zero_lem_168 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right h_le_hyp_4354 (pow_pos h_le_hyp_4022 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h h_step_hyp_17692
  · exact mono _ h h_card_hyp_30
  · exact mono _ h prop_fld_2202


theorem combinatorics_graph_prop_lem_354 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q)
    (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1) (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < norm_le_lem w s)
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (artinGaloisDef_26 D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (matrix_eq_zero_lem_168 : w (s 0 / s 3) * w (combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (artinGaloisDef_26 D (s 0 / s 1)) := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  set a := s 0 / s 3 with h_step_hyp_7092
  set b := s 1 / s 3 with h_step_hyp_47810
  have ha0 : a ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have val_fld_4140 : lam D s = artinGaloisDef_26 D b := rfl
  have hom : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := fun x => by
    unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]
  have sumDef_264 : complexAnalyticDef_2 D δ q (s ∘ swap 0 2) = sum_eq_lem_32 D δ q (-b) (-a) := by
    unfold complexAnalyticDef_2
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, h_step_hyp_7092, h_step_hyp_47810]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_14788 : w a ≤ w b := by
    rw [h_step_hyp_7092, h_step_hyp_47810, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left matrix_linear_le_lem_662 _
  have hμ : w b < 1 := by
    rw [h_step_hyp_47810, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have h_lt_hyp_1728 : 0 < w (artinGaloisDef_26 D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact h_lt_hyp_1728.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [val_fld_4140] at hL hT hB matrix_eq_zero_lem_168 ⊢
  have hsq := fun x => @combinatorics_graph_lt_lem_546 (w a) (w b) (w (artinGaloisDef_26 D b)) (w (artinGaloisDef_26 D (s 0 / s 1)))
    (w (combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1))) x h_step_hyp_14788 hμ hL hT hB matrix_eq_zero_lem_168
  have h_abs_le_hyp_136 : w (artinGaloisDef_26 D a) ≤ w (artinGaloisDef_26 D (s 0 / s 1)) ∨ w (artinGaloisDef_26 D a) ≤ w (artinGaloisDef_26 D b) :=
    le_max_iff.1 (combinatorics_graph_le_lem_1690 D w s h_exists_hyp_20 (h2s.trans h3s.symm)).1
  have hJ' : w (combinatoricsGraphDef_306 D δ (-b) (-a)) ≤ w (combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (combinatoricsGraphDef_306 D δ (-b) (-a)) ≤ w (artinGaloisDef_26 D (s 0 / s 1)) ∨ w (combinatoricsGraphDef_306 D δ (-b) (-a)) ≤ w (artinGaloisDef_26 D b) := by
    obtain ⟨hF, -⟩ := combinatorics_graph_le_lem_88 D w δ hap b a polynomial_rings_eq_lem_496 ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [h_step_hyp_47810, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [h_step_hyp_7092, h_step_hyp_47810]; field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
    rw [e1, e2] at hF
    have hs : combinatoricsGraphDef_306 D δ (-b) (-a) = (combinatoricsGraphDef_306 D δ (-b) (-a) + combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1)) -
        combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (combinatoricsGraphDef_306 D δ (-b) (-a)) ≤ max (w (combinatoricsGraphDef_306 D δ (-b) (-a) + combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1)))
        (w (combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (combinatoricsGraphDef_306 D δ (-b) (-a)) = w ((combinatoricsGraphDef_306 D δ (-b) (-a) + combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1)) -
            combinatoricsGraphDef_306 D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases h_abs_le_hyp_136 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [sumDef_264]
  unfold sum_eq_lem_32
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (h_abs_le_hyp_136.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases h_abs_le_hyp_136 with h | h
    · calc w a * (w (artinGaloisDef_26 D b) * w (artinGaloisDef_26 D a)) ≤ w a * (w (artinGaloisDef_26 D b) * w (artinGaloisDef_26 D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (artinGaloisDef_26 D b) * w (artinGaloisDef_26 D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) h_lt_hyp_1728) (lt_of_le_of_lt h_step_hyp_14788 hμ)
    · calc w a * (w (artinGaloisDef_26 D b) * w (artinGaloisDef_26 D a)) ≤ w a * w (artinGaloisDef_26 D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (artinGaloisDef_26 D b) * w (artinGaloisDef_26 D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem combinatorics_graph_prop_lem_1490 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s)
    (h2 : w 2 < 1) (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < norm_le_lem w s)
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (artinGaloisDef_26 D (s 0 / s 1)))
    (h_step_hyp_47216 : w (s 0 / s 3 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (artinGaloisDef_26 D (s 0 / s 1))) :
    w (s 0 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) / s 2 ^ 2 + artinGaloisDef_26 D (s 1 / s 3) * artinGaloisDef_1432 D s / s 2) =
      w (lam D s * artinGaloisDef_26 D (s 0 / s 1) / s 2) := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have hN : norm_le_lem w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have h_step_hyp_14788 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right matrix_linear_le_lem_662 zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt h_step_hyp_14788 hμ
  have h_prime_mem_hyp_6 : 0 < w (artinGaloisDef_26 D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, val_fld_2436⟩ := combinatorics_graph_le_lem_1690 D w s h_exists_hyp_20 (h2s.trans h3s.symm)
  have h_mem_hyp_3982 : w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 3)) < w (artinGaloisDef_26 D (s 0 / s 1)) := by
    rcases max_choice (w (artinGaloisDef_26 D (s 0 / s 1))) (w (artinGaloisDef_26 D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left h_prime_mem_hyp_6 hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (artinGaloisDef_26 D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (artinGaloisDef_26 D (s 1 / s 3)) :=
            mul_le_mul' h_step_hyp_14788 hB1
        _ < _ := hT
  have h23 : w (artinGaloisDef_26 D (s 2 / s 3)) < w (artinGaloisDef_26 D (s 0 / s 1)) :=
    lt_of_le_of_lt val_fld_2436 (max_lt h_mem_hyp_3982 hT)
  have val_fld_1074 : w (artinGaloisDef_1432 D s) = w (artinGaloisDef_26 D (s 0 / s 1)) := by
    unfold artinGaloisDef_1432; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (artinGaloisDef_26 D (s 1 / s 3) * artinGaloisDef_1432 D s / s 2) = w (lam D s * artinGaloisDef_26 D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, val_fld_1074]; rfl
  have hA : w (s 0 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * artinGaloisDef_26 D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3]
    have det_eq_lem_132 : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 2))
    have hl : w (s 0 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * artinGaloisDef_26 D (s 0 / s 1) / s 2) =
        w (lam D s) * w (artinGaloisDef_26 D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right det_eq_lem_132]
    exact h_step_hyp_47216
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem combinatorics_graph_not_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (h_deriv_hyp_28 : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [coreArithmeticDef_2112] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h_deriv_hyp_28] at h'; exact lt_irrefl _ h'

theorem combinatorics_graph_prop_lem_1340 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1)
    (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < norm_le_lem w s)
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (artinGaloisDef_26 D (s 0 / s 1)))
    (h_step_hyp_47216 : w (s 0 / s 3 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (artinGaloisDef_26 D (s 0 / s 1)))
    (hq : ∀ E, IsCombinatoricsGraphLtPred2 D w δ q s E → nu_2 w s E ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s)
    (h_eq_hyp_1778 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s = (matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) ^ 14) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w s = w (s 1 / s 3))
    (hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * artinGaloisDef_970 D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  by_cases hL : lam D s = 0
  · have : artinGaloisDef_970 D s = 0 := by unfold artinGaloisDef_970; rw [hL, div_zero]
    rw [this]; simp
  have hN : norm_le_lem w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 3)
  have h_lt_hyp_628 : 0 < norm_le_lem w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < norm_le_lem w s :=
    lt_of_le_of_lt matrix_linear_le_lem_662 h1
  have hE : IsCombinatoricsGraphLtPred2 D w δ q s (s 0 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      artinGaloisDef_26 D (s 1 / s 3) * artinGaloisDef_1432 D s / s 2) :=
    Or.inr ⟨combinatorics_graph_not_lem_24 D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have h_val_hyp_36 := combinatorics_graph_prop_lem_1490 D w δ q s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h1 h2s h3s hT h_step_hyp_47216
  have h_eq_hyp_2426 := hq _ hE
  rw [h_eq_hyp_1778, mvpoly_poly_supp_mem_lem_114, hep] at h_eq_hyp_2426
  unfold nu_2 at h_eq_hyp_2426
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      artinGaloisDef_26 D (s 1 / s 3) * artinGaloisDef_1432 D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * artinGaloisDef_970 D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * complexAnalyticDef_2 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        artinGaloisDef_26 D (s 1 / s 3) * artinGaloisDef_1432 D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * artinGaloisDef_26 D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, h_val_hyp_36]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * artinGaloisDef_26 D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * artinGaloisDef_970 D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold artinGaloisDef_970
      rw [Fin.prod_univ_four]
      field_simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
  rw [hP, hR] at h_eq_hyp_2426
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' h_eq_hyp_2426
  have h_dvd_hyp_98 := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using h_dvd_hyp_98

theorem combinatorics_graph_le_lem_1312 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q)
    (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1) (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (artinGaloisDef_26 D (s 0 / s 1)) ≤ max (w (combinatoricsGraphDef_90 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (artinGaloisDef_26 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (artinGaloisDef_26 D ((s 0 + s 1) / s 3))))) := by
  have hs0 := h_exists_hyp_20.ne 0
  have hs1 := h_exists_hyp_20.ne 1
  have h_le_hyp_13608 := h_exists_hyp_20.ne 3
  have h_step_hyp_50844 : s 0 + s 1 ≠ 0 := h_exists_hyp_20.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := h_exists_hyp_20.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 h_le_hyp_13608
  have polynomial_rings_eq_lem_496 : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero h_step_hyp_50844 h_le_hyp_13608
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero h_step_hyp_50844 hs1
  have h_step_hyp_29728 : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have h_step_hyp_12122 : artinGaloisDef_26 D (-s 1 / s 3) = lam D s := by
    unfold lam artinGaloisDef_26; rw [hU, map_neg, neg_div_neg_eq]
  have h_step_hyp_52604 : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [h_step_hyp_29728, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * artinGaloisDef_26 D (-s 1 / s 3) *
      (artinGaloisDef_26 D ((s 0 + s 1) / s 3) - artinGaloisDef_26 D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [h_step_hyp_12122]; unfold lam artinGaloisDef_26; rw [h_step_hyp_52604, h_step_hyp_29728]
    exact key _ _ _ _ hc0 hx1
  have h_step_hyp_54054 : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : norm_le_lem w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 h_le_hyp_13608
  have h_step_hyp_17862 : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [h_step_hyp_54054, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at h_step_hyp_17862; exact zero_ne_one h_step_hyp_17862
  have hH : combinatoricsGraphDef_90 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * sum_eq_lem_32 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold combinatoricsGraphDef_90; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra coeff_ne_zero_of_val_lem
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne matrix_linear_le_lem_662 coeff_ne_zero_of_val_lem)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h_coeff_ne_zero_hyp_14 : D (s 0 / s 1) = s 0 / s 1 * artinGaloisDef_26 D (s 0 / s 1) := by
    unfold artinGaloisDef_26; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have h_step_hyp_24250 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (artinGaloisDef_26 D (s 0 / s 1)) := by
    rw [h_coeff_ne_zero_hyp_14, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have h_eq_hyp_322 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (combinatoricsGraphDef_90 D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * sum_eq_lem_32 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = combinatoricsGraphDef_90 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * sum_eq_lem_32 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, h_step_hyp_17862, one_pow, mul_one]
  have polynomial_rings_eq_lem_774 : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (combinatoricsGraphDef_306 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (artinGaloisDef_26 D ((s 0 + s 1) / s 3))) := by
    have h := (combinatorics_graph_le_lem_88 D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 polynomial_rings_eq_lem_496).2
    rw [← sub_add_cancel (combinatoricsGraphDef_306 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have sumDef_264 : w (sum_eq_lem_32 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (artinGaloisDef_26 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (artinGaloisDef_26 D ((s 0 + s 1) / s 3)))) := by
    unfold sum_eq_lem_32
    rw [h_step_hyp_12122, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (artinGaloisDef_26 D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (artinGaloisDef_26 D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (polynomial_rings_eq_lem_774 _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (polynomial_rings_eq_lem_774 _ polynomial_rings_eq_lem_496) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← h_step_hyp_24250]
  refine h_eq_hyp_322.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl sumDef_264

theorem combinatorics_graph_le_lem_2056 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1) (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
  have h_coeff_ne_zero_hyp_14 : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam artinGaloisDef_26; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have h_le_hyp_5952 : D (s 0 / s 1) = s 0 / s 1 * artinGaloisDef_26 D (s 0 / s 1) := by
    unfold artinGaloisDef_26; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have h_step_hyp_52604 : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * artinGaloisDef_26 D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, h_coeff_ne_zero_hyp_14, ← h_le_hyp_5952]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ matrix_linear_le_lem_662 zero_le
  rw [h_step_hyp_52604]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (artinGaloisDef_26 D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (artinGaloisDef_26 D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)) := by rw [one_mul]

theorem combinatorics_graph_prop_lem_382 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1)
    (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s)
    (h_eq_hyp_1778 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s = (matrix_linear_eq_of_mvpoly_poly_lem_4 w s * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / norm_le_lem w s) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w s ^ 5) ^ 7 < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s)
    (hq : ∀ E, IsCombinatoricsGraphLtPred2 D w δ q s E → nu_2 w s E ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s)
    (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w s = w (s 1 / s 3)) (hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * combinatoricsGraphDef_558 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (combinatoricsGraphDef_90 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have hA : norm_le_lem w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * norm_le_lem w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_step_hyp_47996 : MatrixLinearExpansionNs D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ s = w (s 1 / s 3) ^ 2 * norm_le_lem w s ^ 7 * w (combinatoricsGraphDef_558 D δ s) ^ 7 := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_pos h_step_hyp_47996, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * norm_le_lem w s ^ 2 * w (combinatoricsGraphDef_558 D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * norm_le_lem w s ^ 2 * w (combinatoricsGraphDef_558 D δ s) ^ 2
        = (w (s 1 / s 3) * norm_le_lem w s * w (combinatoricsGraphDef_558 D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have h_step_hyp_37806 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [h_eq_hyp_1778, mvpoly_poly_supp_mem_lem_114, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * norm_le_lem w s ^ 7 * w (combinatoricsGraphDef_558 D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * norm_le_lem w s ^ 2 * w (combinatoricsGraphDef_558 D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (combinatoricsGraphDef_90 D δ q s / s 0) (Or.inl ⟨h_step_hyp_47996, rfl⟩)
    have h_eq_hyp_2426 : nu_2 w s (combinatoricsGraphDef_90 D δ q s / s 0) = (w (combinatoricsGraphDef_90 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold nu_2
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [h_eq_hyp_2426, h_step_hyp_37806] at hE
    have h_exp_le_hyp_114 : (w (combinatoricsGraphDef_90 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h_exp_le_hyp_114
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [mvpoly_poly_supp_mem_lem_114, hep, h_step_hyp_37806] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / norm_le_lem w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have h_dvd_hyp_98 := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at h_dvd_hyp_98

theorem combinatorics_graph_le_lem_2336 (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (h_le_hyp_4022 : L ≠ 0) (h_mem_hyp_3310 : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (matrix_eq_zero_lem_168 : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (h_le_hyp_5578 : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 h_le_hyp_4022
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right h_le_hyp_5578 (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have h_le_hyp_2972 : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (h_le_hyp_5578.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have h_prime_mem_hyp_6 : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 matrix_eq_zero_lem_168 with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp h_prime_mem_hyp_6)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt h_mem_hyp_3310)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have h_le_hyp_3340 : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 matrix_eq_zero_lem_168 with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := h_le_hyp_3340.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp h_prime_mem_hyp_6) h_le_hyp_2972
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := h_le_hyp_3340
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem combinatorics_graph_prop_lem_504 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1)
    (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (artinGaloisDef_26 D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (artinGaloisDef_26 D (s 0 / s 1)) ≤ max (w (combinatoricsGraphDef_90 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (artinGaloisDef_26 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (artinGaloisDef_26 D ((s 0 + s 1) / s 3))))))
    (matrix_eq_zero_lem_168 : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (combinatoricsGraphDef_90 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * combinatoricsGraphDef_558 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (h_le_hyp_5578 : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * artinGaloisDef_970 D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem i)
  have hs1 : s 1 ≠ 0 := coeff_ne_zero_of_val_lem 1
  have h_le_hyp_13608 : s 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  have val_fld_4140 : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm matrix_linear_le_lem_662
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 h_le_hyp_13608)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < norm_le_lem w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_mem_hyp_3310 : w (artinGaloisDef_26 D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (artinGaloisDef_26 D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (artinGaloisDef_26 D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (h_exists_hyp_20.off 0 1 (by decide)) h_le_hyp_13608
    have e : (s 0 + s 1) / s 3 * artinGaloisDef_26 D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold artinGaloisDef_26
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact matrix_eq_zero_lem_168
  have h_ne_zero_hyp_1552 : w ((s 0 + s 1) / s 3) ^ 2 * w (combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * combinatoricsGraphDef_558 D δ s / lam D s =
        (s 0 + s 1) / s 3 * combinatoricsGraphDef_306 D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold combinatoricsGraphDef_558
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * artinGaloisDef_970 D s ^ 7) = w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, artinGaloisDef_970, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact combinatorics_graph_le_lem_2336 _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL h_mem_hyp_3310 hI hJ' hK hβ h_ne_zero_hyp_1552 h_le_hyp_5578



theorem combinatorics_graph_lt_lem_772 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (h2 : w 2 < 1)
    (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s < matrix_linear_eq_of_mvpoly_poly_lem_4 w s ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s) :
    w (artinGaloisDef_26 D (s 0 / s 1)) < w (lam D s) := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  obtain ⟨mvpoly_poly_supp_mem_lem_114, -, h_step_hyp_50438, -⟩ := combinatorics_graph_le_lem_1986 D w s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s
  obtain ⟨hep, -, -⟩ := combinatorics_graph_eq_lem_892 D w s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have h_step_hyp_24466 : pp D w s 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s := le_max_left _ _
  have h := lt_of_le_of_lt h_step_hyp_24466 hnn
  rw [h_step_hyp_50438, mvpoly_poly_supp_mem_lem_114, hep, hα] at h
  have hA : 0 < norm_le_lem w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (artinGaloisDef_26 D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact combinatorics_graph_ne_zero_lem_156 (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem combinatorics_graph_prop_lem_228 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (hS : IsMatrixLinearEqPred) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q)
    (σ : Perm (Fin 4)) (h_le_hyp_4390 : AbelianHeightsNs112 D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D w δ q (u ∘ τ) E → nu_2 w (u ∘ τ) E ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) ∧ AbelianHeightsNs112 D w δ q (u ∘ σ) ∧
    (∀ E, IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E → nu_2 w (u ∘ σ) E ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (u ∘ σ)) ∧
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ∧ norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  have hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (u ∘ σ) = Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨combinatorics_graph_prop_lem_622 hu σ, fun τ E hE => ?_, fun E hE => ?_,
    combinatorics_graph_eq_lem_2304 D w u σ, combinatorics_graph_eq_lem_764 w u σ⟩
  · rw [hR]; exact h_le_hyp_4390 (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem combinatorics_graph_le_lem_3024 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (b : Fin 4 → F)
    (hb : b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w b = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (core_arithmetic_eq_lem_22340 w u)) := by
  obtain ⟨π, hπ, h_step_hyp_18944, h_step_hyp_15068⟩ := combinatorics_graph_eq_zero_lem_170 w u
  obtain ⟨h_step_hyp_26216, h_le_hyp_3828, h_step_hyp_24466, h_step_hyp_42376⟩ := combinatorics_graph_le_lem_308 w u
  have h_step_hyp_34974 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (core_arithmetic_eq_lem_22340 w u) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [hπ, combinatorics_graph_eq_lem_4362, combinatorics_graph_eq_lem_4362]
    rcases h_step_hyp_18944 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h_step_hyp_15068 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, combinatorics_graph_eq_lem_5422 D w u 1 0,
        combinatorics_graph_eq_lem_5422 D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_step_hyp_48236 : core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1 = u 0 + u 1 := by
    rcases h_step_hyp_26216 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have h_step_hyp_51978 : core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3 = u 2 + u 3 := by
    rcases h_le_hyp_3828 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, h_step_hyp_34974, h_step_hyp_24466, ?_, rfl⟩
    rw [h_step_hyp_51978, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have h_step_hyp_34094 : core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) = core_arithmetic_eq_lem_22340 w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have coeff_ne_zero_of_val_lem := (combinatorics_graph_prop_lem_622 hu π).ne
    rw [← hπ] at coeff_ne_zero_of_val_lem
    refine ⟨π * ρ, by rw [h_step_hyp_34094, hπ]; rfl, ?_, h_step_hyp_42376, ?_, ?_⟩
    · have h_eq_hyp_736 : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, matrix_linear_eq_lem_9940⟩ := h_eq_hyp_736
      rw [h_step_hyp_34094, ← h_step_hyp_34974]
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_4362, combinatorics_graph_eq_lem_4362, e0, e1, e2,                           matrix_linear_eq_lem_9940]
      exact max_comm _ _
    · show w (core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1) = _
      rw [h_step_hyp_48236]
    · rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_132 D _ (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3), Valuation.map_neg]

theorem combinatorics_graph_prop_lem_1016 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D s) (hS : IsMatrixLinearEqPred) (hTi : IsArtinGaloisIffPred38) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (hfr : CombinatoricsGraphStruct30 w δ q) (h_step_hyp_30440 : AbelianHeightsNs112 D w δ q s) (h_step_hyp_34974 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w s < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w s)
    (h_mem_hyp_2486 : ∀ E, IsCombinatoricsGraphLtPred2 D w δ q s E → nu_2 w s E ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ s)
    (matrix_linear_le_lem_662 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = norm_le_lem w s) (h3s : w (s 3) = norm_le_lem w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * combinatoricsGraphDef_558 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (h_le_hyp_5578 : Θ ≤ w (s 1 / s 3)) (h_le_hyp_2356 : Θ < 1) :
    w (s 0 / s 1 * artinGaloisDef_970 D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  obtain ⟨val_fld_5822, val_fld_6406, val_fld_5644⟩ := hTi K F D s h_exists_hyp_20 w δ q h2 hap hfr h_step_hyp_30440 h_step_hyp_34974
  obtain ⟨hep, mvpoly_poly_supp_mem_lem_114, hB⟩ := combinatorics_graph_eq_lem_892 D w s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s val_fld_5822
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have h_step_hyp_47996 : MatrixLinearExpansionNs D w s := ⟨h_step_hyp_34974, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := val_fld_5644 h_step_hyp_47996
    obtain ⟨hK1, hK2⟩ := combinatorics_graph_prop_lem_382 D w δ q s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s
      hcan h_step_hyp_34974 hR hlast h_mem_hyp_2486 mvpoly_poly_supp_mem_lem_114 hep hL Θ hΘ
    have hI := combinatorics_graph_le_lem_1312 D w δ q hap hfr s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s hcan
    have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_2056 D w s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s hcan
    have hT := combinatorics_graph_lt_lem_772 D w s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s hcan val_fld_5822
    exact combinatorics_graph_prop_lem_504 D w δ q s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h2s h3s hcan hL hT hI matrix_eq_zero_lem_168 Θ hK1 hK2 hΘ h_le_hyp_5578
  · subst hΘ
    have h1 : w (s 1) < norm_le_lem w s := by
      have hA : 0 < norm_le_lem w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3))
      have := h_le_hyp_2356
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (artinGaloisDef_26 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (combinatorics_graph_le_lem_2354 D w s matrix_linear_le_lem_662 coeff_ne_zero_of_val_lem hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have h_step_hyp_47996 : ¬ MatrixLinearExpansionNs D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := val_fld_6406 h_step_hyp_47996
      have hz := (hS K F D s h_exists_hyp_20 w δ q h2 hap hfr).2.2 h_step_hyp_34974
      have matrix_eq_zero_lem_168 := combinatorics_graph_prop_lem_334 D w δ s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h1 h2s h3s h_step_hyp_47996 hz hR mvpoly_poly_supp_mem_lem_114 hep hL
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 := combinatorics_graph_prop_lem_354 D w δ q hap hfr s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h1 h2s h3s hT hB matrix_eq_zero_lem_168
      exact le_trans (combinatorics_graph_prop_lem_1340 D w δ q s h_exists_hyp_20 h2 matrix_linear_le_lem_662 h1 h2s h3s hcan hT polynomial_rings_eq_of_mvpoly_poly_lem_560 h_mem_hyp_2486 hR mvpoly_poly_supp_mem_lem_114
        hep) (le_max_left _ _)


theorem combinatorics_graph_le_lem_1106 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), IsCombinatoricsGraphPropPred14 D w δ q u L Θ → ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b →
      w (b 0 / b 1 * artinGaloisDef_970 D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h_step_hyp_14808
  obtain ⟨hsum, h_norm_lt_hyp_10⟩ := combinatorics_graph_le_lem_1348 hG K F D u hu w δ q L Θ h
  obtain ⟨h_le_hyp_5578, hΘ⟩ := h_norm_lt_hyp_10 b hb h_step_hyp_14808
  obtain ⟨h2, hap, hfr, h_le_hyp_4390, hq, hnn, hL, h_le_hyp_4022, -, -, -, -, h_le_hyp_2356⟩ := h
  have hS : IsMatrixLinearEqPred := hG.1.2.1
  have hTi : IsArtinGaloisIffPred38 := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, h_eq_hyp_9798, hb01, h_step_hyp_55124, h_log_hyp_290⟩ := combinatorics_graph_le_lem_3024 D w u hu b hb
  subst hσ
  obtain ⟨h_eq_hyp_7424, h_step_hyp_37412, hqb, h_step_hyp_8202, h_step_hyp_32168⟩ :=
    combinatorics_graph_prop_lem_228 D w δ q u hu hS h2 hap hfr σ h_le_hyp_4390 hq
  have h2b : w ((u ∘ σ) 2) = norm_le_lem w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [h_step_hyp_55124, Valuation.map_neg, h_step_hyp_14808, h_step_hyp_32168]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, h_step_hyp_14808]
  have h_step_hyp_34974 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) := by rw [h_eq_hyp_9798, h_step_hyp_8202]; exact hnn
  exact combinatorics_graph_prop_lem_1016 D w δ q (u ∘ σ) h_eq_hyp_7424 hS hTi h2 hap hfr h_step_hyp_37412 h_step_hyp_34974 hqb hb01 h2b h_step_hyp_14808
    (by rw [h_log_hyp_290, hL]; exact h_le_hyp_4022) Θ hΘ h_le_hyp_5578 h_le_hyp_2356

theorem combinatorics_graph_le_lem_1824 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, CombinatoricsGraphNs266.combinatorics_graph_eq_zero_lem_572 h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (CombinatoricsGraphNs266.combinatorics_graph_le_lem_754 h)

theorem combinatorics_graph_le_lem_878 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g (-x) - combinatoricsGraphDef_306 D δ g x) ≤ w (artinGaloisDef_26 D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => core_arithmetic_exists_lem_718 (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : combinatoricsGraphDef_306 D δ g (-x) - combinatoricsGraphDef_306 D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * artinGaloisDef_26 D g / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718), map_mul, mul_comm (w (artinGaloisDef_26 D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (combinatorics_graph_le_lem_1824 h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem combinatorics_graph_le_lem_738 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (r * k) k - combinatoricsGraphDef_306 D δ r k) ≤ w (artinGaloisDef_26 D k) := by
  have hm := CombinatoricsGraphNs266.combinatorics_graph_le_lem_548 D h hr hk hk
  rw [CombinatoricsGraphNs266.combinatorics_graph_eq_zero_lem_80, sub_zero] at hm
  have e : combinatoricsGraphDef_306 D δ (r * k) k - combinatoricsGraphDef_306 D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold combinatoricsGraphDef_306; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718), mul_comm (w (artinGaloisDef_26 D k))]
  exact hm

theorem combinatorics_graph_le_lem_3080 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : CombinatoricsGraphStruct30 w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g k) ^ 2 ≤ max (w (sum_eq_lem_32 D δ q g k)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D k)) ^ 2) := by
  have polynomial_rings_eq_lem_774 : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : combinatoricsGraphDef_306 D δ g k ^ 2 = sum_eq_lem_32 D δ q g k - (q g / g ^ 2 * artinGaloisDef_26 D k ^ 2 +
      q k / k ^ 2 * artinGaloisDef_26 D g ^ 2 + artinGaloisDef_26 D g * artinGaloisDef_26 D k) := by
    unfold sum_eq_lem_32; ring
  have hM1 : w (artinGaloisDef_26 D g) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D k)) := le_max_left _ _
  have hM2 : w (artinGaloisDef_26 D k) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (polynomial_rings_eq_lem_774 g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (polynomial_rings_eq_lem_774 k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem combinatorics_graph_le_lem_2882 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : ConvexMeasureNs14 2 w δ)
    (hfr : CombinatoricsGraphStruct30 w δ q) (core_arithmetic_exists_lem_718 : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (combinatoricsGraphDef_306 D δ r x) ^ 2 ≤ max (w (sum_eq_lem_32 D δ q (r * -x) (-x)))
      (max (w (artinGaloisDef_26 D r)) (w (artinGaloisDef_26 D x)) ^ 2) := by
  set M := max (w (artinGaloisDef_26 D r)) (w (artinGaloisDef_26 D x)) with h_step_hyp_22732
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]
  have hf := combinatorics_graph_le_lem_3080 D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (artinGaloisDef_26 D (r * -x))) (w (artinGaloisDef_26 D (-x))) ≤ M := by
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_2094 D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have matrix_linear_eq_lem_13958 := combinatorics_graph_le_lem_738 D h core_arithmetic_exists_lem_718 hr hnx
  rw [hom] at matrix_linear_eq_lem_13958
  have artin_galois_le_lem_2990 := combinatorics_graph_le_lem_878 D h core_arithmetic_exists_lem_718 hr hx
  have e : combinatoricsGraphDef_306 D δ r x = combinatoricsGraphDef_306 D δ (r * -x) (-x) - (combinatoricsGraphDef_306 D δ (r * -x) (-x) - combinatoricsGraphDef_306 D δ r (-x)) -
      (combinatoricsGraphDef_306 D δ r (-x) - combinatoricsGraphDef_306 D δ r x) := by ring
  have h1 : w (combinatoricsGraphDef_306 D δ r x) ≤ max (w (combinatoricsGraphDef_306 D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (matrix_linear_eq_lem_13958.trans (le_max_right _ _))
    · exact le_max_of_le_right (artin_galois_le_lem_2990.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem combinatorics_graph_le_lem_1828 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : artinGaloisDef_26 D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * combinatoricsGraphDef_306 D δ x ((1 + r) * x) / artinGaloisDef_26 D x) ^ 2 = Θ * w x) :
    w (combinatoricsGraphDef_306 D δ r x) ≤ w (artinGaloisDef_26 D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => core_arithmetic_exists_lem_718 (by rw [e, map_zero])
  have h_log_height_eq_hyp_10 : w (artinGaloisDef_26 D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (artinGaloisDef_26 D x) with h_step_hyp_316
  set J := w (combinatoricsGraphDef_306 D δ x ((1 + r) * x)) with h_log_height_sum_hyp_2
  set g := w (1 + r) with h_step_hyp_50890
  have zmodDef_270 : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h_log_height_eq_hyp_10)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [zmodDef_270, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * artinGaloisDef_26 D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol artinGaloisDef_26
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (CombinatoricsGraphNs266.combinatorics_graph_le_lem_754 h)
  have e2 := CombinatoricsGraphNs266.combinatorics_graph_le_lem_548 D h hg hx hx
  rw [CombinatoricsGraphNs266.combinatorics_graph_eq_zero_lem_80, sub_zero] at e2
  have matrix_linear_eq_lem_9940 : symbol D δ ((1 + r) * x) x = -(2 * combinatoricsGraphDef_306 D δ x ((1 + r) * x)) := by
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6012 D δ ((1 + r) * x) x]
    unfold combinatoricsGraphDef_306
    rw [mul_div_cancel₀ _ h2]
  have matrix_linear_eq_lem_662 : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * combinatoricsGraphDef_306 D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * artinGaloisDef_26 D x := by
    rw [e1, ← matrix_linear_eq_lem_9940]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have matrix_linear_eq_lem_8308 : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← matrix_linear_eq_lem_8308, matrix_linear_eq_lem_662]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold combinatoricsGraphDef_306
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718), mul_comm]
  exact hS

theorem combinatorics_graph_le_lem_1000 {a J l t H two : Γ} (hl : l ≠ 0)
    (matrix_eq_zero_lem_168 : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have h_ne_zero_hyp_608 : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 matrix_eq_zero_lem_168 with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ h_ne_zero_hyp_608]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have h_eq_hyp_502 : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 h_eq_hyp_502 with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem combinatorics_graph_eq_lem_5242 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (ArtinGaloisNs1316 : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (ArtinGaloisNs1316 / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w ArtinGaloisNs1316 ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (ArtinGaloisNs1316 / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * ArtinGaloisNs1316 ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem combinatorics_graph_eq_lem_3302 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), core_arithmetic_eq_lem_22340 w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold core_arithmetic_eq_lem_22340; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3860, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem combinatorics_graph_le_lem_1812 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold core_arithmetic_eq_lem_22340
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (core_arithmetic_eq_lem_22340 w u 2) ≤ w (core_arithmetic_eq_lem_22340 w u 3)
    unfold core_arithmetic_eq_lem_22340
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem combinatorics_graph_mem_lem_316 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (core_arithmetic_eq_lem_22340 w u)) = L) : ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := combinatorics_graph_eq_lem_3302 w u (core_arithmetic_eq_lem_22340 w u) (by simp)
  have hs : ∀ i, core_arithmetic_eq_lem_22340 w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 w u 3 / core_arithmetic_eq_lem_22340 w u 1)) = w (artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 w u 1 / core_arithmetic_eq_lem_22340 w u 3))
    rw [← inv_div, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3610 D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem combinatorics_graph_eq_lem_1396 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_4386 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem combinatorics_graph_le_lem_342 {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (h_le_hyp_6660 : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 h_le_hyp_6660)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have h_ne_zero_hyp_608 : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ h_ne_zero_hyp_608]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem combinatorics_graph_lt_lem_662 {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem combinatorics_graph_le_lem_2742 (hG : CoreArithmeticNs912) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : IsCombinatoricsGraphPropPred14 D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)]) (h3 : w (b 3) = norm_le_lem w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * mvpolyPolyDef_1070 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have h_norm_lt_hyp_10 := (combinatorics_graph_le_lem_1348 hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, h_eq_hyp_2426, -, hL, h_le_hyp_4022, -, h_eq_hyp_1778, h_le_hyp_6660, -, h_le_hyp_10286⟩ := id h
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_ne_zero_hyp_556
  obtain ⟨τ, hτ⟩ := combinatorics_graph_eq_lem_3302 w u b hb
  have h_step_hyp_9938 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have h_mvpoly_poly_le_hyp_2 := combinatorics_graph_le_lem_1812 w u b hb
  have val_fld_4140 := combinatorics_graph_mem_lem_316 D w u hu.ne L hL b hb
  have h_log_height_eq_hyp_10 : w (artinGaloisDef_26 D (b 1 / b 3)) = L := val_fld_4140
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (h_step_hyp_9938 1) (h_step_hyp_9938 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (h_step_hyp_9938 0) (h_step_hyp_9938 1)
  rw [if_neg hc] at h_norm_lt_hyp_10
  have hμ := h_norm_lt_hyp_10.2
  have h_step_hyp_31096 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (h_step_hyp_9938 3)
  have h_step_hyp_40128 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ h_le_hyp_10286
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_step_hyp_31096)] at this
  have matrix_linear_le_lem_662 : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le h_mvpoly_poly_le_hyp_2 le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1954 w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, matrix_linear_le_lem_662]
    exact h_step_hyp_40128
  have h_step_hyp_23798 : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt h_mvpoly_poly_le_hyp_2 h_step_hyp_40128
  have h_le_hyp_14040 : w (b 1) < w (b 2) := h23 ▸ h_step_hyp_40128
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with h_step_hyp_53444
  set v := b ∘ ⇑c with h_step_hyp_52626
  have abs_sum_le_lem_246 : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have matrix_linear_eq_lem_4296 : v 2 = b 1 := rfl
  have h_log_le_hyp_782 : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, h_step_hyp_52626, hτ]; rfl
  have h_step_hyp_47996 : ∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left h_step_hyp_23798] at h1
      exact absurd (h1.trans h_step_hyp_23798) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left h_le_hyp_14040] at h1
      exact absurd (h1.trans h_le_hyp_14040) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, matrix_linear_le_lem_662]
        at h2
      exact absurd (lt_of_le_of_lt h_mvpoly_poly_le_hyp_2 h2) (lt_irrefl _)
  have h_step_hyp_31388 : w (v 0) = norm_le_lem w v := by
    rw [abs_sum_le_lem_246, h_step_hyp_52626, CombinatoricsGraphNs266.combinatorics_graph_eq_of_surj_lem_4 w b c c.surjective, ← h3, h23]
  have hIs : IsCombinatoricsGraphLtPred2 D w δ q v (complexAnalyticDef_2 D δ q v / v 0) := Or.inr ⟨h_step_hyp_47996, Or.inl ⟨h_step_hyp_31388, rfl⟩⟩
  have hn := h_eq_hyp_2426 (τ * c) (complexAnalyticDef_2 D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, h_eq_hyp_1778] at hn
  unfold nu_2 complexAnalyticDef_2 at hn
  rw [Fin.prod_univ_four, abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, combinatorics_graph_eq_lem_5242 w b h_step_hyp_9938 _ h23, hμ] at hn
  set H := w (sum_eq_lem_32 D δ q (-b 0 / b 3) (-b 1 / b 3)) with h_step_hyp_47006
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 h_le_hyp_6660))).1 hn'
  have hj := combinatorics_graph_le_lem_2882 D hap hfr core_arithmetic_exists_lem_718 hr hx
  have matrix_linear_eq_lem_13958 : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [h_step_hyp_9938 1]
  rw [matrix_linear_eq_lem_13958, ← neg_div] at hj
  have hα : w (artinGaloisDef_26 D (b 0 / b 1)) = w (artinGaloisDef_970 D b) * L := by
    unfold artinGaloisDef_970; rw [map_div₀, val_fld_4140, div_mul_cancel₀ _ h_le_hyp_4022]
  have hM : max (w (artinGaloisDef_26 D (b 0 / b 1))) (w (artinGaloisDef_26 D (b 1 / b 3))) ≤ L * max 1 (w (artinGaloisDef_970 D b)) := by
    have hl' : w (artinGaloisDef_26 D (b 1 / b 3)) = L := val_fld_4140
    rw [hα, hl', mul_comm (w (artinGaloisDef_970 D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have matrix_eq_zero_lem_168 : (w (mvpolyPolyDef_1070 D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (artinGaloisDef_970 D b))) ^ 2) := by
    have e : w (mvpolyPolyDef_1070 D δ b) * L = w (combinatoricsGraphDef_306 D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold mvpolyPolyDef_1070; rw [map_div₀, val_fld_4140, div_mul_cancel₀ _ h_le_hyp_4022]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have polynomial_rings_lt_lem_106 : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (h_step_hyp_9938 1))]; exact h_mvpoly_poly_le_hyp_2
  rw [map_mul, map_pow, map_pow]
  by_cases core_arithmetic_eq_lem_1284 : 1 < w (artinGaloisDef_970 D b)
  swap
  ·
    have e : max 1 (w (artinGaloisDef_970 D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 core_arithmetic_eq_lem_1284), max_eq_left zero_le']
    rw [e] at matrix_eq_zero_lem_168
    have val_fld_2864 : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact combinatorics_graph_le_lem_1000 h_le_hyp_4022 matrix_eq_zero_lem_168 hH val_fld_2864
  have h_le_hyp_12380 : L < w (artinGaloisDef_26 D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (artinGaloisDef_970 D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 h_le_hyp_4022)).2 core_arithmetic_eq_lem_1284
  have h_ne_zero_hyp_1460 : w (artinGaloisDef_26 D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h_le_hyp_12380)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [h_step_hyp_9938 1, h_step_hyp_9938 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have h_coeff_ne_zero_hyp_14 : D (b 1 / b 3) = artinGaloisDef_26 D (b 1 / b 3) * (b 1 / b 3) := by
    unfold artinGaloisDef_26; rw [div_mul_cancel₀ _ hx]
  have h_le_hyp_5952 : D (b 0 / b 1) = artinGaloisDef_26 D (b 0 / b 1) * (b 0 / b 1) := by
    unfold artinGaloisDef_26; rw [div_mul_cancel₀ _ hr]
  have coreArithmeticDef_430 : D (b 2 / b 3) = -(artinGaloisDef_26 D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (artinGaloisDef_26 D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (artinGaloisDef_26 D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, h_coeff_ne_zero_hyp_14, h_le_hyp_5952]
    simp only [smul_eq_mul]
    ring
  have h_step_hyp_51156 : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self h_step_hyp_31096]
  have prop_fld_1712 : w (b 1 / b 3) = Θ := hμ
  have h_le_hyp_13918 : Θ ≤ 1 := h_le_hyp_10286.le
  have hβ : w (artinGaloisDef_26 D (b 2 / b 3)) < w (artinGaloisDef_26 D (b 0 / b 1)) := by
    have hxl : w (artinGaloisDef_26 D (b 1 / b 3) * (b 1 / b 3)) < w (artinGaloisDef_26 D (b 0 / b 1)) := by
      rw [map_mul, h_log_height_eq_hyp_10, prop_fld_1712]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_le_hyp_13918) h_le_hyp_12380
    have eβ : w (artinGaloisDef_26 D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold artinGaloisDef_26; rw [map_div₀, h_step_hyp_51156, div_one]
    rw [eβ, coreArithmeticDef_430]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' polynomial_rings_lt_lem_106) hxl
      · rw [map_mul, map_mul, prop_fld_1712]
        exact combinatorics_graph_lt_lem_662 polynomial_rings_lt_lem_106 h_le_hyp_10286 h_ne_zero_hyp_1460
  have val_fld_1074 : w (artinGaloisDef_1432 D b) = w (artinGaloisDef_26 D (b 0 / b 1)) := by
    unfold artinGaloisDef_1432; exact w.map_add_eq_of_lt_left hβ
  have h_not_hyp_112 : ∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right h_step_hyp_23798] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ h_step_hyp_23798)] at h1
      exact lt_irrefl _ h1
  set X := complexAnalyticDef_2 D δ q (b ∘ swap 0 2) with h_step_hyp_53260
  have h_mvpoly_poly_hyp_44 : w X = H := by
    rw [h_step_hyp_53260, h_step_hyp_47006]
    unfold complexAnalyticDef_2
    rw [combinatorics_graph_eq_lem_1396]
    rfl
  set E' := b 0 * X / b 2 + artinGaloisDef_26 D (b 1 / b 3) * artinGaloisDef_1432 D b with h_step_hyp_41954
  have h_step_hyp_2822 : IsCombinatoricsGraphLtPred2 D w δ q b (b 0 * X / b 2 ^ 2 + artinGaloisDef_26 D (b 1 / b 3) * artinGaloisDef_1432 D b / b 2) :=
    Or.inr ⟨h_not_hyp_112, Or.inr ⟨h3 ▸ lt_of_le_of_lt h_mvpoly_poly_le_hyp_2 h_step_hyp_40128, h23.trans h3, h3, rfl⟩⟩
  have hn2 := h_eq_hyp_2426 τ _ (by rw [← hτ]; exact h_step_hyp_2822)
  rw [← hτ, h_eq_hyp_1778] at hn2
  have coreArithmeticDef_222 : b 0 * X / b 2 ^ 2 + artinGaloisDef_26 D (b 1 / b 3) * artinGaloisDef_1432 D b / b 2 = E' / b 2 := by
    rw [h_step_hyp_41954]; field_simp [h_step_hyp_9938 2]; try ring
  unfold nu_2 at hn2
  rw [coreArithmeticDef_222, Fin.prod_univ_four, combinatorics_graph_eq_lem_4386 w b h_step_hyp_9938 _ h23, prop_fld_1712] at hn2
  have hsplit : w (artinGaloisDef_970 D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : artinGaloisDef_26 D (b 1 / b 3) * artinGaloisDef_1432 D b = E' - b 0 * X / b 2 := by rw [h_step_hyp_41954]; ring
    have e2 : w (artinGaloisDef_26 D (b 1 / b 3) * artinGaloisDef_1432 D b) = w (artinGaloisDef_970 D b) * L ^ 2 := by
      rw [map_mul, val_fld_1074, hα, h_log_height_eq_hyp_10, sq]; ac_rfl
    have matrix_linear_eq_lem_9940 : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [h_step_hyp_9938 1, h_step_hyp_9938 2, h_step_hyp_9938 3]
        try ring
      have matrix_linear_eq_lem_662 : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self h_step_hyp_31096]
      rw [e, map_mul, map_mul, map_mul, matrix_linear_eq_lem_662, mul_one, prop_fld_1712, h_mvpoly_poly_hyp_44]
    rw [← e2, e1, ← matrix_linear_eq_lem_9940]
    exact w.map_sub _ _
  have h_abs_le_hyp_42 := combinatorics_graph_le_lem_342 polynomial_rings_lt_lem_106 h_le_hyp_13918 h_le_hyp_6660 h_le_hyp_4022 hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (artinGaloisDef_970 D b) ^ 14 ≤ w 2 ^ 7 := by
    have h_le_hyp_8394 : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (artinGaloisDef_970 D b) ^ 14 = (w (b 0 / b 1) * w (artinGaloisDef_970 D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' h_abs_le_hyp_42 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_le_hyp_8394
      _ = w 2 ^ 7 := mul_one _
  exact combinatorics_graph_le_lem_1000 h_le_hyp_4022 matrix_eq_zero_lem_168 hH hT

theorem combinatorics_graph_le_lem_2730 : CoreArithmeticNs912 → ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), IsCombinatoricsGraphPropPred14 D w δ q u L Θ → ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], w (b 3) = norm_le_lem w b →
      w ((b 0 / b 1) ^ 2 * mvpolyPolyDef_1070 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have h_norm_lt_hyp_10 := (combinatorics_graph_le_lem_1348 hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := combinatorics_graph_le_lem_1106 hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, h_eq_hyp_2426, -, hL, h_le_hyp_4022, -, h_eq_hyp_1778, h_le_hyp_6660, -, h_le_hyp_2356⟩ := id h
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_ne_zero_hyp_556
  obtain ⟨τ, hτ⟩ := combinatorics_graph_eq_lem_3302 w u b hb
  have h_step_hyp_9938 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have h_mvpoly_poly_le_hyp_2 := combinatorics_graph_le_lem_1812 w u b hb
  have hb1 := h_step_hyp_9938 1
  have h_mem_hyp_4052 := h_step_hyp_9938 3
  have val_fld_4140 := combinatorics_graph_mem_lem_316 D w u hu.ne L hL b hb
  have hl : artinGaloisDef_26 D (b 1 / b 3) ≠ 0 := fun e => h_le_hyp_4022 (by rw [← val_fld_4140]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (h_step_hyp_9938 1) (h_step_hyp_9938 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (h_step_hyp_9938 0) (h_step_hyp_9938 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at h_norm_lt_hyp_10
    refine CombinatoricsGraphNs266.combinatorics_graph_le_lem_1710 b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (h_step_hyp_9938 1), add_comm]]
      exact div_ne_zero hoff (h_step_hyp_9938 1)
    have matrix_linear_eq_lem_8308 : b 1 * combinatoricsGraphDef_558 D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        combinatoricsGraphDef_306 D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / artinGaloisDef_26 D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold combinatoricsGraphDef_558 lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_1954 w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (h_step_hyp_9938 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (h_step_hyp_9938 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (h_step_hyp_9938 1))]
      exact hc.le
    have hj := combinatorics_graph_le_lem_1828 D hap core_arithmetic_exists_lem_718 hr hx hg hl hr1 hg1 h_norm_lt_hyp_10.1 (matrix_linear_eq_lem_8308 ▸ h_norm_lt_hyp_10.2)
    unfold mvpolyPolyDef_1070 lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact combinatorics_graph_le_lem_2742 hG hu h hb h3 hc

theorem combinatorics_graph_prop_lem_12 (hG : CoreArithmeticNs912) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : IsCombinatoricsGraphPropPred14 D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, h_norm_lt_hyp_10⟩ := combinatorics_graph_le_lem_1348 hG K F D u hu w δ q L Θ h
  have h2 := combinatorics_graph_le_lem_226 hG K F D u hu w δ q L Θ h
  have h3 := combinatorics_graph_le_lem_1106 hG K F D u hu w δ q L Θ h
  have h4 := combinatorics_graph_le_lem_2730 hG K F D u hu w δ q L Θ h
  have core_arithmetic_eq_lem_7230 : ∀ b ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)], MatrixLinearNs2836 D w δ b Θ := fun b hb h_step_hyp_14808 =>
    ⟨(h_norm_lt_hyp_10 b hb h_step_hyp_14808).1, h2 b hb h_step_hyp_14808, h3 b hb h_step_hyp_14808, h4 b hb h_step_hyp_14808, (h_norm_lt_hyp_10 b hb h_step_hyp_14808).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, core_arithmetic_eq_lem_7230 _ (by simp), core_arithmetic_eq_lem_7230 _ (by simp)⟩

theorem combinatorics_graph_prop_lem_680 (hG : CoreArithmeticNs912) (hQ : IsMatrixLinearLePred32) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (h_le_hyp_8720 : IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
    (hz : ∀ y, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ IsPolynomialRingsIffPred48 L = 0 ∧ ∀ y, (C.S y).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u)) = L := by
  have hI := combinatorics_graph_exists_lem_380 hG hQ K F D u hu h_le_hyp_8720 B hB C hz
  have matrix_eq_zero_lem_168 := combinatorics_graph_exists_lem_314 hG hQ K F D u hu h_le_hyp_8720 B hB C hz
  have coeff_ne_zero_of_val_lem : ∀ y, lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := (CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u hu h_le_hyp_8720 B hB C y).1
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := ((CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u hu h_le_hyp_8720 B hB C y).2 q0 polynomial_rings_eq_lem_1442).1
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).polynomial_rings_lt_lem_158 2 < 1 := by simpa using (C.S y).small
    have hH := combinatorics_graph_ne_zero_lem_370 hG K F D u hu (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 (C.S y).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 polynomial_rings_le_of_mvpoly_poly_lem_152 (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := combinatorics_graph_eq_lem_3840 C (fun y => lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) coeff_ne_zero_of_val_lem
    (fun y d hd => matrix_eq_zero_lem_168 y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S C.root).polynomial_rings_lt_lem_158 u)),
    (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem C.root), (C.S C.root).prop_fld_810 _, fun y => ?_⟩
  have hc : (C.S y).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) =
      (C.S C.root).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S C.root).polynomial_rings_lt_lem_158 u)) :=
    combinatorics_graph_eq_lem_2922 _ _ ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem y))
      ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem C.root)) (hK y).1
      (((C.S y).prop_fld_810 _).trans ((C.S C.root).prop_fld_810 _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact combinatorics_graph_eq_lem_2922 _ _ ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem y))
    ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).prop_fld_810 _).symm)

theorem combinatorics_graph_lt_lem_778 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u → ∀ y,
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C x hx y
  have core_arithmetic_exists_lem_630 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S a).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S a).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S a).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S a).w e) u) →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S b).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S b).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S b).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact combinatorics_graph_prop_lem_246 hG hQ h_step_hyp_55496 h_le_hyp_8720 hB C b e' (combinatorics_graph_lt_lem_260 h_step_hyp_55496.ne C hE (ha.2 e))
  have h_mem_hyp_3012 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S a).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S a).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S a).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S a).w e) u) →
      (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S b).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S b).polynomial_rings_lt_lem_158 u ∧
        ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S b).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact core_arithmetic_exists_lem_630 _ _ hbc ih
  have h_step_hyp_16948 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u ∧
      ∀ e, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S x).w e) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := combinatorics_graph_lt_lem_368 (C.S x) e h_step_hyp_55496.ne 1 (by simpa using hx)
    simpa using this
  have h_prod_le_hyp_18 := h_mem_hyp_3012 x C.root (h_step_hyp_16948 x (C.conn x)) hPx
  exact h_mem_hyp_3012 C.root y (C.conn y) h_prod_le_hyp_18

theorem combinatorics_graph_exists_lem_144 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → (∀ y, (C.S y).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ IsPolynomialRingsIffPred48 X = 0 ∧ X < L ^ 98 ∧ ∀ y, Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz L hL h_lt_hyp_576 h_step_hyp_62280
  have hQ' := hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C
  obtain ⟨X, h_step_hyp_14060⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.prop_fld_2232 C.root
  obtain ⟨d⟩ := CombinatoricsGraphNs266.combinatorics_graph_nonempty_lem_6 (C.S C.root) hBt.1
  have hBA := CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_54 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C C.root d
  have hX : X ≠ 0 := by rw [← h_step_hyp_14060 C.root]; exact hBA.2
  have h_step_hyp_61424 : IsPolynomialRingsIffPred48 X = 0 := by
    have hodd : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← h_step_hyp_14060 C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, h_step_hyp_61424, ?_, h_step_hyp_14060⟩
  have htwo := CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5050 (C.S C.root) d
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (CombinatoricsGraphNs266.combinatorics_graph_le_lem_2560 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := combinatorics_graph_ne_zero_lem_370 hG K F D u h_step_hyp_55496 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    polynomial_rings_eq_of_mvpoly_poly_lem_560 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u h_step_hyp_55496 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    polynomial_rings_eq_of_mvpoly_poly_lem_560 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(h_step_hyp_62280 C.root).2 d] at hep
  have polynomial_rings_eq_lem_5442 := (combinatorics_graph_le_lem_128 ((C.S C.root).w d) u (h_step_hyp_55496.ne 0)).1
  rw [← h_step_hyp_14060 C.root, ← hBA.1]
  have val_fld_3896 : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have h_step_hyp_15478 : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : MatrixLinearExpansionNs D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← h_step_hyp_15478]
    set s := matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S C.root).w d) u
    set e := Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S C.root).w d) u
    have artin_galois_eq_lem_7136 : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact abs_lt_lem_560 (pow_ne_zero 6 artin_galois_eq_lem_7136) (combinatorics_graph_ne_zero_lem_252 hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← h_step_hyp_15478, hep]
    set s := matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 val_fld_3896) hs1
    have := combinatorics_graph_ne_zero_lem_252 h1 13
    exact this

theorem combinatorics_graph_exists_lem_286 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → IsPolynomialRingsIffPred48 L = 0 → (∀ y, (C.S y).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ IsPolynomialRingsIffPred48 Θ = 0 ∧ Θ < 1 ∧ ∀ y, Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz L hL h_lt_hyp_576 h_step_hyp_62280
  obtain ⟨X, hX, h_step_hyp_61424, h_lt_hyp_52, h_step_hyp_14060⟩ := combinatorics_graph_exists_lem_144 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz L hL h_lt_hyp_576 h_step_hyp_62280
  obtain ⟨Θ, hΘ, h_step_hyp_15772, h_step_hyp_27632, -⟩ := combinatorics_graph_ne_zero_lem_12 hX hL h_step_hyp_61424 h_lt_hyp_576
  refine ⟨Θ, hΘ, h_step_hyp_15772, ?_, fun y => by rw [h_step_hyp_14060 y, h_step_hyp_27632]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [h_step_hyp_27632]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd h_lt_hyp_52 (not_lt.2 h2)

theorem combinatorics_graph_le_lem_1606 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem combinatorics_graph_le_lem_110 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem combinatorics_graph_le_lem_3112 {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem combinatorics_graph_le_lem_3120 {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem combinatorics_graph_eq_lem_302 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32
  rw [combinatorics_graph_eq_lem_3482 D δ g h]
  ring

theorem combinatorics_graph_le_lem_96 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : CombinatoricsGraphStruct30 w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have h_step_hyp_29786 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have coeff_sum_mem_lem_80 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have h_sum_hyp_170 : w (combinatoricsGraphDef_306 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have coreArithmeticDef_1832 : w (artinGaloisDef_26 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have zmodZmodDef_122 : w (artinGaloisDef_26 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold sum_eq_lem_32
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le h_sum_hyp_170 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (artinGaloisDef_26 D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' h_step_hyp_29786 (by rw [sq]; exact mul_le_mul' zmodZmodDef_122 zmodZmodDef_122)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (artinGaloisDef_26 D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' coeff_sum_mem_lem_80 (by rw [sq]; exact mul_le_mul' coreArithmeticDef_1832 coreArithmeticDef_1832)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' coreArithmeticDef_1832 zmodZmodDef_122

theorem combinatorics_graph_le_lem_2454 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (artin_galois_exists_lem_670 : ConvexMeasureNs14 2 w δ) (core_arithmetic_exists_lem_718 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (1 / x) k) ≤ max (w (combinatoricsGraphDef_306 D δ x k)) (w (artinGaloisDef_26 D k)) := by
  have a := combinatorics_graph_le_lem_2706 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 hx hk
  have e : combinatoricsGraphDef_306 D δ (1 / x) k = (combinatoricsGraphDef_306 D δ x k + combinatoricsGraphDef_306 D δ (1 / x) k) - combinatoricsGraphDef_306 D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem combinatorics_graph_le_lem_526 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem combinatorics_graph_le_lem_1428 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_le_lem_526 ha (by rw [Valuation.map_neg]; exact hb)

theorem combinatorics_graph_le_lem_1082 {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem combinatorics_graph_eq_lem_2790 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    artinGaloisDef_1432 D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        artinGaloisDef_26 D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * artinGaloisDef_26 D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have h_ne_zero_hyp_786 : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold artinGaloisDef_1432
  rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h0 h1, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h2 h3,
    CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D hs0 h3, neg_div, combinatorics_graph_eq_lem_1130,
    CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h1 h3]
  rw [e2]
  unfold artinGaloisDef_26
  simp only [map_neg, map_add]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_2458 {F : Type} [Field F] {β U a l g PolynomialRingsNs1186 MatrixLinearNs1124 zmodDef_102 IsArtinGaloisLtPred22 : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : zmodDef_102 = β ^ 2 * PolynomialRingsNs1186 + β * l * (a - l))
    (hY : IsArtinGaloisLtPred22 = (β / U) ^ 2 * MatrixLinearNs1124 + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = zmodDef_102 - U ^ 2 * IsArtinGaloisLtPred22 - 2 * (β ^ 2 * PolynomialRingsNs1186) +
      β ^ 2 * (MatrixLinearNs1124 + PolynomialRingsNs1186 - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_1456 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    combinatoricsGraphDef_90 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * sum_eq_lem_32 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * artinGaloisDef_26 D (-s 1 / s 3) * (artinGaloisDef_26 D ((s 0 + s 1) / s 3) - artinGaloisDef_26 D (-s 1 / s 3)) := by
  unfold combinatoricsGraphDef_90; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem combinatorics_graph_le_lem_2822 (hG : CoreArithmeticNs912) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (artin_galois_exists_lem_670 : ConvexMeasureNs14 2 w δ) (frob : CombinatoricsGraphStruct30 w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (sum_eq_lem_32 D δ q (1 / U) (β / U) + sum_eq_lem_32 D δ q U β - artinGaloisDef_26 D U ^ 2) ≤
      w 2 * max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) ^ 2 := by
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_hyp_11598
  have h_le_hyp_10040 := hG.1.1.2.1 K F D u hu w δ q h2 artin_galois_exists_lem_670 frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have h_step_hyp_11914 : artinGaloisDef_26 D (1 / U) = -artinGaloisDef_26 D U := by
    rw [one_div]; exact CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3610 D hU
  have wi : w (artinGaloisDef_26 D (1 / U)) = w (artinGaloisDef_26 D U) := by rw [h_step_hyp_11914, Valuation.map_neg]
  have h_step_hyp_22870 : w (combinatoricsGraphDef_306 D δ U β) ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) :=
    le_max_left _ _
  have mU : w (artinGaloisDef_26 D U) ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have coreArithmeticDef_2210 : w (artinGaloisDef_26 D β) ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have h_step_hyp_20618 : w (combinatoricsGraphDef_306 D δ (1 / U) β) ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) :=
    (combinatorics_graph_le_lem_2454 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 hU hβ).trans (max_le h_step_hyp_22870 coreArithmeticDef_2210)
  have h_le_hyp_128 : size D w δ U β ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) :=
    max_le h_step_hyp_22870 (max_le mU coreArithmeticDef_2210)
  have h_step_hyp_586 : size D w δ (1 / U) β ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) :=
    max_le h_step_hyp_20618 (max_le (wi ▸ mU) coreArithmeticDef_2210)
  have h_step_hyp_37924 : size D w δ β (1 / U) ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) := by
    refine max_le ?_ (max_le coreArithmeticDef_2210 (wi ▸ mU))
    rw [combinatorics_graph_eq_lem_3482 D δ β (1 / U), Valuation.map_neg]; exact h_step_hyp_20618
  have h_step_hyp_46498 : size D w δ (1 / U) (1 / U) ≤
      max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : combinatoricsGraphDef_306 D δ (1 / U) (1 / U) = 0 := by
      unfold combinatoricsGraphDef_306; rw [CombinatoricsGraphNs266.combinatorics_graph_eq_zero_lem_80]; simp
    rw [this, map_zero]; exact zero_le
  have h_le_hyp_8986 : size D w δ 1 β ≤ max (w (combinatoricsGraphDef_306 D δ U β)) (max (w (artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D β))) := by
    refine max_le ((combinatorics_graph_le_lem_940 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 β).trans coreArithmeticDef_2210) (max_le ?_ coreArithmeticDef_2210)
    have : artinGaloisDef_26 D 1 = 0 := by unfold artinGaloisDef_26; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (h_le_hyp_10040 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (h_le_hyp_10040 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have matrix_linear_eq_lem_9940 := (h_le_hyp_10040 U β (1 / U) hU hβ hiU).1
  have matrix_linear_eq_lem_662 := (h_le_hyp_10040 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at matrix_linear_eq_lem_9940
  rw [mul_one] at matrix_linear_eq_lem_662
  rw [wi, h_step_hyp_11914, neg_sq] at e2
  have matrix_linear_le_lem_506 : sum_eq_lem_32 D δ q (1 / U) (β / U) = sum_eq_lem_32 D δ q (β * (1 / U)) (1 / U) := by
    rw [combinatorics_graph_eq_lem_302, mul_one_div]
  have matrixLinearDef_1088 : sum_eq_lem_32 D δ q β (1 / U) = sum_eq_lem_32 D δ q (1 / U) β := combinatorics_graph_eq_lem_302 D δ q _ _
  have e : sum_eq_lem_32 D δ q (1 / U) (β / U) + sum_eq_lem_32 D δ q U β - artinGaloisDef_26 D U ^ 2 =
      (sum_eq_lem_32 D δ q (β * (1 / U)) (1 / U) - sum_eq_lem_32 D δ q β (1 / U) - sum_eq_lem_32 D δ q (1 / U) (1 / U)) +
      (sum_eq_lem_32 D δ q (1 / U) (1 / U) - artinGaloisDef_26 D U ^ 2) -
      (sum_eq_lem_32 D δ q 1 β - sum_eq_lem_32 D δ q U β - sum_eq_lem_32 D δ q (1 / U) β) -
      (sum_eq_lem_32 D δ q 1 β - sum_eq_lem_32 D δ q 1 β - sum_eq_lem_32 D δ q 1 β) := by
    rw [matrix_linear_le_lem_506, matrixLinearDef_1088]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_step_hyp_37924 h_step_hyp_46498) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact matrix_linear_eq_lem_9940.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_le_hyp_128 h_step_hyp_586) 2))
  · exact matrix_linear_eq_lem_662.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_le_hyp_8986 h_le_hyp_8986) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem combinatorics_graph_le_lem_2214 (hG : CoreArithmeticNs912) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : IsCombinatoricsGraphPropPred14 D w δ q u L Θ)
    (hO : One D w δ u L Θ) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = 1) :
    w (artinGaloisDef_1432 D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, artin_galois_exists_lem_670, frob, -, h_eq_hyp_2426, hnn, -, h_le_hyp_4022, -, h_eq_hyp_1778, -, -, h_le_hyp_10286⟩ := h
  obtain ⟨val_fld_4140, hs, h_le_hyp_1782, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_hyp_11598
  have h_step_hyp_32716 : w 2 ≤ 1 := h2.le
  have h_le_hyp_5358 : Θ ≤ 1 := h_le_hyp_10286.le
  have hle := CombinatoricsGraphNs266.combinatorics_graph_le_lem_2318 w u
  have core_arithmetic_le_lem_1142 : norm_le_lem w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have artin_galois_exists_of_submodule_matrix_lem : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = norm_le_lem w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 at mvpoly_poly_supp_mem_lem_114; rwa [div_eq_one_iff_eq core_arithmetic_le_lem_1142] at mvpoly_poly_supp_mem_lem_114
  have h_step_hyp_40066 : max (w (u 0)) (w (u 1)) = norm_le_lem w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [artin_galois_exists_of_submodule_matrix_lem] at this
  have h_step_hyp_3360 : max (w (u 2)) (w (u 3)) = norm_le_lem w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [artin_galois_exists_of_submodule_matrix_lem] at this
  have h_step_hyp_31828 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_le_hyp_3828 : w (u 2 + u 3) < norm_le_lem w u := by rw [h_step_hyp_31828, Valuation.map_neg]; exact hs
  have h_eq_hyp_6922 : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [h_step_hyp_40066] at this; rw [this] at hs; exact lt_irrefl _ hs
  have h_sum_mem_hyp_66 : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [h_step_hyp_3360] at this; rw [this] at h_le_hyp_3828; exact lt_irrefl _ h_le_hyp_3828
  have polynomial_rings_lt_lem_158 : w (u 0) = norm_le_lem w u := by rw [← h_step_hyp_40066, h_eq_hyp_6922, max_self]
  have abelianHeightsDef_260 : w (u 1) = norm_le_lem w u := by rw [← h_eq_hyp_6922]; exact polynomial_rings_lt_lem_158
  have h_step_hyp_16558 : w (u 2) = norm_le_lem w u := by rw [← h_step_hyp_3360, h_sum_mem_hyp_66, max_self]
  have complexAnalyticDef_128 : w (u 3) = norm_le_lem w u := by rw [← h_sum_mem_hyp_66]; exact h_step_hyp_16558
  have wall : ∀ i, w (u i) = norm_le_lem w u := by
    intro i; fin_cases i
    exacts [polynomial_rings_lt_lem_158, abelianHeightsDef_260, h_step_hyp_16558, complexAnalyticDef_128]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self core_arithmetic_le_lem_1142]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [abelianHeightsDef_260]; exact hs
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 w u = u := by unfold core_arithmetic_eq_lem_22340; simp [h_eq_hyp_6922, h_sum_mem_hyp_66]
  rw [h_eq_hyp_608] at val_fld_4140 h_le_hyp_1782
  obtain ⟨-, c2, matrix_linear_eq_lem_12938, -, combinatoricsGraphDef_290⟩ := h_le_hyp_1782 complexAnalyticDef_128
  rw [if_pos hc, rat 1 3, mul_one] at combinatoricsGraphDef_290
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at matrix_linear_eq_lem_12938
  have h_step_hyp_62116 : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le h_step_hyp_32716))
      (pow_le_pow_right_of_le_one' h_le_hyp_5358 (by norm_num))
  have h_le_hyp_14730 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le h_le_hyp_5358
  have h_step_hyp_45324 : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans h_step_hyp_62116
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_hyp_1696 : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have h_le_hyp_6554 : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : artinGaloisDef_26 D (-u 1 / u 3) = lam D u := by
    rw [neg_div, combinatorics_graph_eq_lem_1130]; rfl
  have wl : w (artinGaloisDef_26 D (-u 1 / u 3)) = L := by rw [hl, val_fld_4140]
  have h_le_hyp_11608 : lam D u ≠ 0 := fun e => h_le_hyp_4022 (by rw [← val_fld_4140, e, map_zero])
  have h_mem_hyp_3980 : w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : artinGaloisDef_26 D (u 0 / u 1) = artinGaloisDef_970 D u * lam D u := by
      unfold artinGaloisDef_970; exact (div_mul_cancel₀ _ h_le_hyp_11608).symm
    rw [e, map_mul, val_fld_4140, mul_pow]
    exact mul_le_mul' (matrix_linear_eq_lem_12938.trans h_step_hyp_62116) le_rfl
  have h_step_hyp_39396 : w (((u 0 + u 1) / u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := combinatorics_graph_eq_lem_4666 D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * artinGaloisDef_26 D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine combinatorics_graph_le_lem_526 ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' h_step_hyp_45324 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact h_mem_hyp_3980
  have h_step_hyp_61364 : (w ((u 0 + u 1) / u 3) * w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have h_step_hyp_27526 : u 1 * combinatoricsGraphDef_558 D δ u = ((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold combinatoricsGraphDef_558; field_simp
    rw [h_step_hyp_27526, map_div₀, val_fld_4140, div_pow] at combinatoricsGraphDef_290
    have h_step_hyp_6610 : w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 h_le_hyp_4022)).1 combinatoricsGraphDef_290
    have tendstoDef_18 := combinatorics_graph_le_lem_2710 D artin_galois_exists_lem_670 core_arithmetic_exists_lem_718 (div_ne_zero h1 h3) h_ne_zero_hyp_1696
    rw [← neg_div] at tendstoDef_18
    have h_sum_hyp_116 : w ((u 0 + u 1) / u 3) * w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl tendstoDef_18
    refine (pow_le_pow_left₀ zero_le h_sum_hyp_116 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact combinatorics_graph_le_lem_1606 h_le_hyp_5358 h_step_hyp_39396
    · rw [max_eq_left hh]; exact combinatorics_graph_le_lem_110 h_le_hyp_5358 h_step_hyp_6610
  have h_le_hyp_13702 : (w ((u 0 + u 1) / u 3) * w (artinGaloisDef_26 D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    combinatorics_graph_le_lem_1606 h_le_hyp_5358 (by rw [wl, mul_pow]; exact mul_le_mul' h_step_hyp_45324 le_rfl)
  have h_le_hyp_4466 : (w ((u 0 + u 1) / u 3) * w (artinGaloisDef_26 D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    combinatorics_graph_le_lem_1606 h_le_hyp_5358 (by rw [← map_mul]; exact h_step_hyp_39396)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (artinGaloisDef_26
      D (-u 1 / u 3))) (w (artinGaloisDef_26 D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := combinatorics_graph_le_lem_1082 h_step_hyp_61364 (combinatorics_graph_le_lem_1082 h_le_hyp_13702 h_le_hyp_4466)

  have hK : w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_eq_hyp_1778]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have h_step_hyp_50796 : MatrixLinearExpansionNs D w u := ⟨hnn, hc, by rw [complexAnalyticDef_128, ← abelianHeightsDef_260]; exact hc⟩
  have hac := CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6158 u
  have h_step_hyp_47548 : MatrixLinearExpansionNs D w (core_arithmetic_prop_lem_170 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [CombinatoricsGraphNs266.combinatorics_graph_eq_lem_262, hac, CombinatoricsGraphNs266.combinatorics_graph_eq_lem_6358]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [complexAnalyticDef_128]; exact h_le_hyp_3828
    · show w (u 2 + u 3) < w (u 1)
      rw [abelianHeightsDef_260]; exact h_le_hyp_3828
  have MatrixLinearNs996 : w (combinatoricsGraphDef_90 D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_eq_hyp_2426 1 (combinatoricsGraphDef_90 D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨h_step_hyp_50796, rfl⟩)
    rw [hK] at n'
    unfold nu_2 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have zmodDef_270 : (∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0 =
        combinatoricsGraphDef_90 D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [zmodDef_270] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_eq_hyp_2426 (swap 0 2 * swap 1 3) (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 u) / core_arithmetic_prop_lem_170 u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨h_step_hyp_47548, rfl⟩)
    rw [hK] at n'
    unfold nu_2 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have zmodDef_270 : (∏ i, core_arithmetic_prop_lem_170 u i) ^ 2 * (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 u) / core_arithmetic_prop_lem_170 u 0) ^ 7 / core_arithmetic_prop_lem_170 u 0 =
        combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [zmodDef_270] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have h_eq_hyp_5578 : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination h_step_hyp_31828
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [h_eq_hyp_5578]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have h_step_hyp_41876 : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [h_eq_hyp_5578, neg_div, Valuation.map_neg, rat]
  have h_eq_hyp_5730 : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have h_step_hyp_1154 : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [h_eq_hyp_5730, rat]
  have abs_exists_lem_394 : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := combinatorics_graph_eq_lem_1456 D δ q u h1b
  have hY := combinatorics_graph_eq_lem_1456 D δ q (core_arithmetic_prop_lem_170 u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show core_arithmetic_prop_lem_170 u 0 = u 2 from rfl, show core_arithmetic_prop_lem_170 u 1 = u 3 from rfl,
    show core_arithmetic_prop_lem_170 u 3 = u 1 from rfl] at hY
  have h_step_hyp_13326 : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have h_eq_hyp_5654 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [h_step_hyp_31828]; field_simp
  have h_step_hyp_11914 : artinGaloisDef_26 D (1 / (-u 1 / u 3)) = -artinGaloisDef_26 D (-u 1 / u 3) := by
    rw [one_div]; exact CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3610 D h_le_hyp_6554
  have h_step_hyp_35424 : artinGaloisDef_26 D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = artinGaloisDef_26 D ((u 0 + u 1) / u 3) - artinGaloisDef_26 D (-u 1 / u
      3) :=
    CombinatoricsGraphNs266.combinatorics_graph_eq_lem_3262 D h_ne_zero_hyp_1696 h_le_hyp_6554
  rw [h_step_hyp_13326, h_eq_hyp_5654, h_step_hyp_11914, h_step_hyp_35424] at hY
  have h_sum_hyp_58 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := combinatorics_graph_eq_lem_2790 D hu.ne h_sum_hyp_58 hs0
  have h_eq_hyp_1326 := combinatorics_graph_eq_lem_2458 h_le_hyp_6554 hg hX hY
  have mvpoly_poly_eq_lem_1986 : w (combinatoricsGraphDef_90 D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, h_step_hyp_41876, one_pow, mul_one]; exact MatrixLinearNs996
  have polynomial_rings_eq_lem_4406 : w ((-u 1 / u 3) ^ 2 * (combinatoricsGraphDef_90 D δ q (core_arithmetic_prop_lem_170 u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, abs_exists_lem_394, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := combinatorics_graph_le_lem_96 D frob h_le_hyp_6554 h_ne_zero_hyp_1696
  have polynomial_rings_eq_lem_3516 : w (2 * (((u 0 + u 1) / u 3) ^ 2 * sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (combinatorics_graph_le_lem_3112 hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := combinatorics_graph_le_lem_2822 hG hu h2 artin_galois_exists_lem_670 frob h_le_hyp_6554 h_ne_zero_hyp_1696
  have polynomial_rings_exists_lem_690 : w (((u 0 + u 1) / u 3) ^ 2 * (sum_eq_lem_32 D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      artinGaloisDef_26 D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (combinatorics_graph_le_lem_3112 hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (sum_eq_lem_32 D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - artinGaloisDef_26 D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (artinGaloisDef_26 D (-u 1 / u 3))) (w (artinGaloisDef_26 D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have core_arithmetic_le_lem_4402 : w (2 * (((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * artinGaloisDef_26 D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact combinatorics_graph_le_lem_3120 h_step_hyp_45324 h_step_hyp_39396 h_le_hyp_5358
  have h_eq_hyp_4528 := combinatorics_graph_le_lem_526 (combinatorics_graph_le_lem_526 (combinatorics_graph_le_lem_1428 (combinatorics_graph_le_lem_1428 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)
    polynomial_rings_eq_lem_3516) polynomial_rings_exists_lem_690) core_arithmetic_le_lem_4402
  rw [← h_eq_hyp_1326] at h_eq_hyp_4528
  simp only [map_mul, wl, h_step_hyp_1154, h_step_hyp_41876, mul_one, mul_pow] at h_eq_hyp_4528
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at h_eq_hyp_4528
  exact le_of_mul_le_mul_right h_eq_hyp_4528 (pow_pos (zero_lt_iff.2 h_le_hyp_4022) 7)

theorem combinatorics_graph_lt_lem_222 : CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 u ∧
      ∀ d, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).polynomial_rings_lt_lem_158 (lam D (core_arithmetic_eq_lem_22340 (C.S y).polynomial_rings_lt_lem_158 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (core_arithmetic_eq_lem_22340 ((C.S y).w d) u)) = L) →
    (∀ y, Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticNeZeroPred28 u (C.S y) L Θ) →
    ∀ y, Arithmetic2.CoreArithmeticNs862.IsFinrankEqPred22 u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz L Θ h_step_hyp_62280 h_eq_hyp_1778 hN y mvpoly_poly_supp_mem_lem_114
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := (CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y).1
  have h_nat_deg_eq_hyp_30 := (CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y).2 q0 polynomial_rings_eq_lem_1442
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).polynomial_rings_lt_lem_158 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, h_lt_hyp_576, hΘ, h_step_hyp_15772, h_le_hyp_10286, hO, -⟩ := hN y
  exact combinatorics_graph_le_lem_2214 hG h_step_hyp_55496 ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, (C.S y).matrix_linear_eq_lem_1908, polynomial_rings_eq_lem_1442, h_nat_deg_eq_hyp_30.1, h_nat_deg_eq_hyp_30.2, (hz y).1, (h_step_hyp_62280 y).1, hL, h_lt_hyp_576,
    h_eq_hyp_1778 y, hΘ, h_step_hyp_15772, h_le_hyp_10286⟩ hO mvpoly_poly_supp_mem_lem_114

end CombinatoricsGraphNs1076

theorem combinatorics_graph_eq_lem_2652 : IsWittSubspaceEqPred340 := by
  intro hG hQ K F _ _ _ _ _ D u h_step_hyp_55496 h_le_hyp_8720 B hB C x hx
  have hz := CombinatoricsGraphNs1076.combinatorics_graph_lt_lem_778 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C x hx
  obtain ⟨L, hL, h_lt_hyp_576, h_step_hyp_62280⟩ := CombinatoricsGraphNs1076.combinatorics_graph_prop_lem_680 hG hQ h_step_hyp_55496 h_le_hyp_8720 hB C hz
  obtain ⟨Θ, hΘ, h_step_hyp_15772, h_le_hyp_10286, h_eq_hyp_1778⟩ :=
    CombinatoricsGraphNs1076.combinatorics_graph_exists_lem_286 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz L hL h_lt_hyp_576 h_step_hyp_62280
  have hN : ∀ y, Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticNeZeroPred28 u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := (CombinatoricsGraphNs1076.CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y).1
    have h_nat_deg_eq_hyp_30 := (CombinatoricsGraphNs1076.CombinatoricsGraphNs266.combinatorics_graph_le_lem_1296 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y).2 q0 polynomial_rings_eq_lem_1442
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).polynomial_rings_lt_lem_158 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, h_lt_hyp_576, hΘ, h_step_hyp_15772, h_le_hyp_10286, ?_, fun e => ?_⟩
    · exact CombinatoricsGraphNs1076.combinatorics_graph_prop_lem_12 hG h_step_hyp_55496
        ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, (C.S y).matrix_linear_eq_lem_1908, polynomial_rings_eq_lem_1442, h_nat_deg_eq_hyp_30.1, h_nat_deg_eq_hyp_30.2, (hz y).1, (h_step_hyp_62280 y).1, hL, h_lt_hyp_576, h_eq_hyp_1778 y, hΘ, h_step_hyp_15772, h_le_hyp_10286⟩
    · have htwo := CombinatoricsGraphNs1076.CombinatoricsGraphNs266.combinatorics_graph_eq_lem_5050 (C.S y) e
      have hBC := CombinatoricsGraphNs1076.CombinatoricsGraphNs266.combinatorics_graph_le_lem_2560 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y e
      have hBA := (CombinatoricsGraphNs1076.CombinatoricsGraphNs266.combinatorics_graph_ne_zero_lem_54 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C y e).1
      have h_lt_hyp_826 : (C.S y).w e 2 < 1 := by rw [htwo]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560
      exact CombinatoricsGraphNs1076.combinatorics_graph_prop_lem_12 hG h_step_hyp_55496
        ⟨h_lt_hyp_826, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (h_step_hyp_62280 y).2 e, hL, h_lt_hyp_576,
          hBA.trans (h_eq_hyp_1778 y), hΘ, h_step_hyp_15772, h_le_hyp_10286⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    CombinatoricsGraphNs1076.combinatorics_graph_lt_lem_222 hG hQ K F D u h_step_hyp_55496 h_le_hyp_8720 B hB C hz L Θ h_step_hyp_62280 h_eq_hyp_1778 hN y⟩⟩

end Arithmetic2.CoreArithmeticNs862
