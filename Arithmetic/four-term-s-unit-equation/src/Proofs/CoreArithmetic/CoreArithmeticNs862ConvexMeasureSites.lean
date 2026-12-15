import Proofs.CoreArithmetic.CoreArithmeticNs862CoreArithmeticNs2588

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : CombinatoricsGraphNs340 D B T} {m : Fin 4} {w v : Valuation F Γ}
def ConvexMeasureSitesNs2 (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := ∀ i, i ≠ m → w (u i) = norm_le_lem w u
def CoreArithmeticNs3798 (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := w (u m) < norm_le_lem w u
def CoreArithmeticNs1252 (u : Fin 4 → F) (w : Valuation F Γ) : Prop := ∀ i, w (u i) = norm_le_lem w u
theorem combinatorics_graph_le_lem_174 (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem core_arithmetic_exists_lem_1122 (w : Valuation F Γ) (u : Fin 4 → F) : CoreArithmeticNs1252 u w ∨ ∃ m, CoreArithmeticNs3798 u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (combinatorics_graph_le_lem_174 w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem CoreArithmeticNs1252.IsAnalyticLtPred (h : CoreArithmeticNs1252 u w) (m : Fin 4) : ConvexMeasureSitesNs2 u m w := fun i _ => h i
theorem matrix_linear_iff_lem_1166 (w : Valuation F Γ) {x : F} (h : x ≠ 0) : 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem core_arithmetic_ne_lem_72 {i : Fin 4} (h : i ≠ 0) : coreArithmeticDef_26 m id i ≠ m := fun z => core_arithmetic_ne_lem_228 m i 0 h (z.trans (core_arithmetic_eq_lem_7190 m).symm)
theorem ConvexMeasureSitesNs2.absSumAbsDef (h : ConvexMeasureSitesNs2 u m w) (i : Fin 4) : w (absSumAbsDef (coreArithmeticDef_26 m u) i) = w (u (coreArithmeticDef_26 m id i)) / norm_le_lem w u := by
  rw [CoreArithmeticNs862.absSumAbsDef, map_div₀, Valuation.map_neg, core_arithmetic_ne_lem_212 u m i, core_arithmetic_ne_lem_212 u m 3, h _ (core_arithmetic_ne_lem_72 (i := 3) (by decide))]
theorem core_arithmetic_ne_zero_lem_544 (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) : 0 < norm_le_lem w u := (matrix_linear_iff_lem_1166 w (hu 0)).trans_le (combinatorics_graph_le_lem_174 w u 0)
theorem ConvexMeasureSitesNs2.sum_eq_lem_26 (h : ConvexMeasureSitesNs2 u m w) (hu : ∀ i, u i ≠ 0) {i : Fin 4} (hi : i ≠ 0) : w (CoreArithmeticNs862.absSumAbsDef (coreArithmeticDef_26 m u) i) = 1 := by
  rw [h.absSumAbsDef, h _ (core_arithmetic_ne_lem_72 hi), div_self (core_arithmetic_ne_zero_lem_544 hu w).ne']
theorem ConvexMeasureSitesNs2.matrixLinearDef_936 (h : ConvexMeasureSitesNs2 u m w) (hu : ∀ i, u i ≠ 0) :
    w (CoreArithmeticNs862.absSumAbsDef (coreArithmeticDef_26 m u) 0) ≤ 1 ∧ (w (CoreArithmeticNs862.absSumAbsDef (coreArithmeticDef_26 m u) 0) < 1 ↔ CoreArithmeticNs3798 u m w) := by
  rw [h.absSumAbsDef, core_arithmetic_eq_lem_7190, div_le_one₀ (core_arithmetic_ne_zero_lem_544 hu w), div_lt_one₀ (core_arithmetic_ne_zero_lem_544 hu w)]
  exact ⟨combinatorics_graph_le_lem_174 _ _ _, Iff.rfl⟩
theorem CoreArithmeticNs1252.matrixLinearDef_936 (h : CoreArithmeticNs1252 u w) (hu : ∀ i, u i ≠ 0) (m : Fin 4) : w (absSumAbsDef (coreArithmeticDef_26 m u) 0) = 1 :=
  le_antisymm ((h.IsAnalyticLtPred m).matrixLinearDef_936 hu).1 (le_of_not_gt fun z => (((h.IsAnalyticLtPred m).matrixLinearDef_936 hu).2.1 z).ne (h m))
theorem core_arithmetic_eq_lem_19032 (m i j : Fin 4) : mvpolyPolyIdealDef_138 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) i j = mvpolyPolyIdealDef_138 E u θ (coreArithmeticDef_26 m id i) (coreArithmeticDef_26 m id j) := by
  rw [mvpolyPolyIdealDef_138, mvpolyPolyIdealDef_138, coreArithmeticDef_730, coreArithmeticDef_730, core_arithmetic_ne_lem_212 u m i, core_arithmetic_ne_lem_212 u m j, core_arithmetic_ne_lem_212 θ m i, core_arithmetic_ne_lem_212 θ m j]
theorem core_arithmetic_eq_lem_21782 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {i : Fin 4} (h : S.w d (u i) = norm_le_lem (S.w d) u) : S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
  core_arithmetic_iff_lem_402.2 fun j => CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d (core_arithmetic_iff_lem_402.1 h j)
theorem ConvexMeasureSitesNs2.up {S : CoreArithmeticNs212 2 K F D} {d : S.Dir} (h : ConvexMeasureSitesNs2 u m (S.w d)) : ConvexMeasureSitesNs2 u m S.polynomial_rings_lt_lem_158 := fun i hi => core_arithmetic_eq_lem_21782 S d (h i hi)
theorem CoreArithmeticNs3798.deriv_norm_integral_le_lem_2 {S : CoreArithmeticNs212 2 K F D} (h : CoreArithmeticNs3798 u m S.polynomial_rings_lt_lem_158) (d : S.Dir) : CoreArithmeticNs3798 u m (S.w d) :=
  (combinatorics_graph_le_lem_174 _ _ _).lt_of_ne fun z => h.ne (core_arithmetic_eq_lem_21782 S d z)
theorem core_arithmetic_ne_zero_lem_778 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g : F} {Y : Γ} (hY : IsPolynomialRingsIffPred48 Y = 0) (h : ∀ d, S.w d g < Y) : S.polynomial_rings_lt_lem_158 g < Y :=
  (matrix_linear_mem_lem_1976 S d hY (h d).le).lt_of_ne fun z => by
    have n : g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((val_mem_lem S d (core_arithmetic_eq_zero_lem_1012 S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, artin_galois_le_of_val_lem (by simpa) (by simpa), S.size, S.prop_fld_810] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem statement_type_bridge {f : F} {Y : Γ} (h : Y < w f) : w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem core_arithmetic_eq_lem_512 (hu : ∀ i, u i ≠ 0) (h : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j : Fin 4}
    (hj : w (u j) = norm_le_lem w u) : v (u j) = norm_le_lem v u := core_arithmetic_iff_lem_402.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (matrix_linear_iff_lem_1166 w (hu j))]; exact core_arithmetic_iff_lem_402.1 hj i)
  rwa [map_div₀, div_le_one₀ (matrix_linear_iff_lem_1166 v (hu j))] at this

variable (C u) in
structure ArtinGaloisNs452 : Prop where
  ne : ∀ i, u i ≠ 0
  IsMvpolyPolyCoeffNeZeroPred : ∀ e i j, u i / u j ∈ WittSubspaceNs282 C e
  core_arithmetic_le_lem_4224 : ∀ e m, CoreArithmeticNs3798 u m (W C e) → ConvexMeasureSitesNs2 u m (W C e)
  mv : ∃ e : MatrixLinearRingNs4 C, ConvexMeasureNs1152 u (C.S e.1)
namespace ArtinGaloisNs452
variable (h : ArtinGaloisNs452 u C)
include h
theorem derivDef_6 (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.MatrixLinearNs2798 (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem subsetEqualIndicator {x : C.V} (a : ConvexMeasureNs1152 u (C.S x)) : CoreArithmeticNs1252 u (C.S x).polynomial_rings_lt_lem_158 := (core_arithmetic_exists_lem_1122 _ _).resolve_right fun ⟨m, b⟩ =>
  combinatorics_graph_not_lem_60 h.ne _ (fun d => h.core_arithmetic_le_lem_4224 ⟨x, d⟩ m (b.deriv_norm_integral_le_lem_2 d) _ (core_arithmetic_ne_lem_72 (i := 1) (by decide))) a
theorem top {e e' : MatrixLinearRingNs4 C} (he : C.Edge e e') {i : Fin 4} (a : W C e (u i) = norm_le_lem (W C e) u) :
    W C e' (u i) = norm_le_lem (W C e') u := core_arithmetic_iff_lem_402.2 fun j => (core_arithmetic_iff_lem_620 C he (h.ne i) (h.IsMvpolyPolyCoeffNeZeroPred e j i)).1 (core_arithmetic_iff_lem_402.1 a j)
theorem matrix_linear_mem_lem_908 {x : C.V} (nb : ¬ ConvexMeasureNs1152 u (C.S x)) {d : (C.S x).Dir} (a : CoreArithmeticNs3798 u m ((C.S x).w d)) : CoreArithmeticNs3798 u m (C.S x).polynomial_rings_lt_lem_158 :=
  (combinatorics_graph_le_lem_174 _ _ _).lt_of_ne fun z => a.ne (core_arithmetic_eq_lem_16134 h.ne _ nb z d)
theorem core_arithmetic_eq_lem_7108 (m : Fin 4) : MatrixLinearNs626 C (fun x => ConvexMeasureNs1152 u (C.S x)) fun e => CoreArithmeticNs3798 u m (W C e) :=
  ⟨fun _ _ he a => (combinatorics_graph_le_lem_174 _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.matrix_linear_mem_lem_908 nb a).deriv_norm_integral_le_lem_2 d', h.mv⟩
theorem core_arithmetic_eq_lem_738 : MatrixLinearNs626 C (fun x => ConvexMeasureNs1152 u (C.S x)) fun e => CoreArithmeticNs1252 u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => core_arithmetic_eq_lem_16134 h.ne _ nb (core_arithmetic_eq_lem_21782 _ d (a i)) d', h.mv⟩
theorem cont_eq_zero_lem {e : MatrixLinearRingNs4 C} {m' : Fin 4} (a : CoreArithmeticNs3798 u m (W C e)) (b : CoreArithmeticNs3798 u m' (W C e)) : m' = m :=
  by_contra fun z => b.ne (h.core_arithmetic_le_lem_4224 e m a m' z)
omit h in
theorem core_arithmetic_exists_lem_108 {x : C.V} (a : ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158) : CoreArithmeticNs1252 u (C.S x).polynomial_rings_lt_lem_158 ∨ CoreArithmeticNs3798 u m (C.S x).polynomial_rings_lt_lem_158 :=
  (core_arithmetic_exists_lem_1122 _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z) : k = m) ▸ b
theorem abs_exists_lem_108 (f : Fin 4 → F) (g : F) {Y : Γ} (IsPolynomialRingsExistsPred146 : Y ≠ 0) (hY : IsPolynomialRingsIffPred48 Y = 0) (hT : ∀ e m, f m ∈ WittSubspaceNs282 C e ∧ g ∈ WittSubspaceNs282 C e)
    (hC : ∀ x m, CoreArithmeticNs1252 u (C.S x).polynomial_rings_lt_lem_158 → Y < (C.S x).polynomial_rings_lt_lem_158 (f m) ∨ Y < (C.S x).polynomial_rings_lt_lem_158 g → (C.S x).polynomial_rings_lt_lem_158 (f m - g) < (C.S x).polynomial_rings_lt_lem_158 g)
    (hS : ∀ e m, CoreArithmeticNs3798 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e (f m)))
    (hU : ∀ e, CoreArithmeticNs1252 u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e g)) :
    ((∀ e m, CoreArithmeticNs3798 u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158 → (C.S x).polynomial_rings_lt_lem_158 (f m) ≤ Y) ∨
      ∀ e m, CoreArithmeticNs3798 u m (W C e) → f m ≠ 0 ∧ IsPolynomialRingsIffPred48 (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p : MatrixLinearRingNs4 C → F, (∀ e m, CoreArithmeticNs3798 u m (W C e) → p e = f m) ∧ ∀ e, CoreArithmeticNs1252 u (W C e) → p e = g :=
    ⟨fun e => if a : ∃ m, CoreArithmeticNs3798 u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.cont_eq_zero_lem a (Exists.choose_spec (⟨m, a⟩ : ∃ m, CoreArithmeticNs3798 u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key : ∀ e : MatrixLinearRingNs4 C, CoreArithmeticNs1252 u (C.S e.1).polynomial_rings_lt_lem_158 → Y < (C.S e.1).polynomial_rings_lt_lem_158 (p e) ∨ Y < (C.S e.1).polynomial_rings_lt_lem_158 g →
      (C.S e.1).polynomial_rings_lt_lem_158 (p e - g) < (C.S e.1).polynomial_rings_lt_lem_158 g := fun e a b => by
    rcases core_arithmetic_exists_lem_1122 (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact statement_type_bridge (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (core_arithmetic_eq_zero_lem_474 C p IsPolynomialRingsExistsPred146 hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases core_arithmetic_exists_lem_1122 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases core_arithmetic_exists_lem_1122 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.core_arithmetic_eq_lem_738.edge _ _ he c)).trans (p2 e c).symm, (p1 e' m ((h.core_arithmetic_eq_lem_7108 m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases core_arithmetic_exists_lem_1122 (C.S x).polynomial_rings_lt_lem_158 u with c | ⟨m, c⟩
    · have linear_recurrence_eq_lem_486 := key ⟨x, d⟩ c (Or.inl a)
      have linear_recurrence_eq_lem_500 := (C.S x).polynomial_rings_lt_lem_158.map_eq_of_sub_lt linear_recurrence_eq_lem_486
      have := (C.S x).polynomial_rings_lt_lem_158.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq linear_recurrence_eq_lem_500))) linear_recurrence_eq_lem_486
      rwa [sub_sub_sub_cancel_right, ← linear_recurrence_eq_lem_500] at this
    · rw [p1 ⟨x, d'⟩ m (c.deriv_norm_integral_le_lem_2 d'), ← p1 ⟨x, d⟩ m (c.deriv_norm_integral_le_lem_2 d)]; exact statement_type_bridge a
  · rcases core_arithmetic_exists_lem_1122 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.derivDef_6 x
    have linear_recurrence_eq_lem_476 := matrix_linear_mem_lem_1976 _ d hY (a ⟨x, d⟩)
    rcases core_arithmetic_exists_lem_108 b with c | c
    · refine le_of_not_gt fun z => ?_
      have linear_recurrence_eq_lem_486 := z.trans_eq ((C.S x).polynomial_rings_lt_lem_158.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact linear_recurrence_eq_lem_476.not_gt (linear_recurrence_eq_lem_486.trans_eq ((C.S x).polynomial_rings_lt_lem_158.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr linear_recurrence_eq_lem_486))).symm)
    · exact p1 ⟨x, d⟩ m (c.deriv_norm_integral_le_lem_2 d) ▸ linear_recurrence_eq_lem_476
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end ArtinGaloisNs452

end Arithmetic2.CoreArithmeticNs862
