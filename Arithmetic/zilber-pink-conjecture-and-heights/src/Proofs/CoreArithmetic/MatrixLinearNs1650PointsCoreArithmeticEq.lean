module

public import Proofs.TensorLiouville.MatrixLinearNs1650CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

theorem core_arithmetic_eq_lem_9680 : mvpoly_poly_eq_lem.Nonempty := ⟨0, by simp [mvpoly_poly_eq_lem]⟩

theorem core_arithmetic_prop_lem_244 {A : Type} [IntCast A] {q : CoreArithmeticNs2806 (ArtinGaloisNs1088 A) → Prop}
    (hq : ∀ x : CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ), x.ConvexMeasureSitesNs2 → q (x.map fun z l => (z l : A)))
    {x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))} (hx : x.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2) : (up A x).CoreArithmeticNs186 q := by
  induction x with
  | atom y => exact hq y hx
  | sup _ _ ihx ihy | inf _ _ ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

namespace PolynomialRingsPointsNs
variable {k : PolynomialRingsPointsNs}

theorem CoreArithmeticPointsNs2.core_arithmetic_lt_lem_244 (hk : k.CoreArithmeticPointsNs2) (l : Fin 7) : 0 < k.τ l := by
  fin_cases l <;> simp [PolynomialRingsPointsNs.τ, hk.val_fld_1590.1, one_half_pos.trans hk.TensorLiouvilleStruct34.1]

theorem CoreArithmeticPointsNs2.core_arithmetic_le_lem_5068 (hk : k.CoreArithmeticPointsNs2) : 0 < k.g₂ := hk.γ₂.1.trans_lt hk.γ₂.2

theorem core_arithmetic_lt_lem_584 {V : Type} {θ : ℝ} (hθ : 0 ≤ θ) : (CoreArithmeticNs2806.c coreArithmeticDef_1960 θ : CoreArithmeticNs2806 V).ConvexMeasureSitesNs2 := by
  refine ⟨fun l => ?_, ⟨6, by norm_num [coreArithmeticDef_1960]⟩, hθ⟩
  fin_cases l <;> simp [coreArithmeticDef_1960]

theorem CoreArithmeticPointsNs2.core_arithmetic_le_lem_3850 (hk : k.CoreArithmeticPointsNs2) {V : Type} : (k.h : ArtinGaloisJoinNs (CoreArithmeticNs2806 V)).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 :=
  core_arithmetic_lt_lem_584 hk.θ.le

theorem core_arithmetic_eq_lem_18692 {γ : ℝ} (hγ : 0 ≤ γ) : (o γ).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 :=
  ⟨Finset.singleton_nonempty 6, hγ⟩

theorem CoreArithmeticPointsNs2.core_arithmetic_le_lem_1480 (hk : k.CoreArithmeticPointsNs2) (v : Fin 3) (e : ℕ) : (k.a v e).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  have h5 : 0 ≤ 5 * k.θ := by linarith [hk.θ]
  simp only [PolynomialRingsPointsNs.a, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, List.mem_map]
  exact ⟨⟨core_arithmetic_eq_lem_9680, h5⟩, by rintro _ ⟨z, -, rfl⟩; exact ⟨core_arithmetic_eq_lem_9680, h5⟩⟩

theorem CoreArithmeticPointsNs2.core_arithmetic_le_lem_6504 (hk : k.CoreArithmeticPointsNs2) (v : Fin 3) : (k.d v).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  have h3 : 0 ≤ 3 * k.θ := by linarith [hk.θ]
  simp only [PolynomialRingsPointsNs.d, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, List.mem_map]
  exact ⟨⟨Finset.univ_nonempty, h3⟩,
    by rintro _ ⟨z, -, rfl⟩; exact ⟨Finset.univ_nonempty, h3⟩⟩

theorem core_arithmetic_le_lem_3166 {q : Fin 3 × ℕ} (hq : q ∈ k.types) : 0 < k.g q.2 :=
  (Finset.mem_filter.1 hq).2

theorem core_arithmetic_mem_lem_280 {v : Fin 3} {e : ℕ} (he : 1 ≤ e ∧ e ≤ k.r₀ ^ 2) (hg : 0 < k.g e) :
    (v, e) ∈ k.types :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 he⟩, hg⟩

theorem CoreArithmeticPointsNs2.core_arithmetic_lt_lem_498 (hk : k.CoreArithmeticPointsNs2) : k.k₁.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  rw [PolynomialRingsPointsNs.k₁, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem]
  refine ⟨⟨hk.core_arithmetic_le_lem_3850, fun l => ?_, ⟨1, ?_⟩, hk.γ₁⟩, ?_⟩
  · fin_cases l <;> simp [w₁, hk.val_fld_1590.2, hk.TensorLiouvilleStruct34.2]
  · simpa [w₁] using hk.TensorLiouvilleStruct34.1.le
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hk.core_arithmetic_le_lem_1480 _ _, core_arithmetic_eq_lem_18692 (by linarith [core_arithmetic_le_lem_3166 hq, hk.θ])⟩

theorem CoreArithmeticPointsNs2.core_arithmetic_lt_lem_396 (hk : k.CoreArithmeticPointsNs2) : k.k₂.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  rw [PolynomialRingsPointsNs.k₂, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem]
  refine ⟨⟨hk.core_arithmetic_le_lem_3850, fun l => ?_, ⟨1, ?_⟩, hk.γ₂.1⟩, ?_⟩
  · fin_cases l <;> simp [w₂, hk.val_fld_1590.2, hk.TensorLiouvilleStruct34.2]
  · simpa [w₂] using hk.TensorLiouvilleStruct34.1.le
  · simp only [List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨⟨hk.core_arithmetic_lt_lem_498, hk.core_arithmetic_le_lem_6504 v⟩, core_arithmetic_eq_lem_18692 (by linarith [hk.core_arithmetic_le_lem_5068, hk.θ])⟩

theorem CoreArithmeticPointsNs2.core_arithmetic_eq_lem_762 (hk : k.CoreArithmeticPointsNs2) (R : ConvexMeasureNs2052) {x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))}
    (hx : x.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2) : (up convexMeasureDef_58 x).CoreArithmeticNs186 fun y => y.ConvexMeasureSitesNs2 ∧ y.ConvexMeasureNs1540 R k.τ := by
  refine core_arithmetic_prop_lem_244 (fun y hy => ?_) hx
  cases y <;> exact ⟨hy, by first | exact tendsto_eq_lem_498 R hk.core_arithmetic_lt_lem_244 _ | trivial⟩

end PolynomialRingsPointsNs

section Points
variable (a b u u' : ℕ → ℕ) {l : Fin 7}

theorem core_arithmetic_lt_lem_406 (h4 : (l : ℕ) < 4) : z₁ a b l = schemesCurvesDef_654 a b u u' l := by
  fin_cases l <;> simp_all [z₁, schemesCurvesDef_654]

theorem core_arithmetic_lt_lem_830 (h4 : (l : ℕ) < 4) : z₂ a b l = artinGaloisDef_98 a b u l := by
  fin_cases l <;> simp_all [z₂, artinGaloisDef_98]

theorem zmod_lt_lem_46 (hl : l ∈ mvpoly_poly_eq_lem) (h4 : (l : ℕ) < 4) : artinGaloisDef_98 a b u l = z₁ a b l := by
  fin_cases l <;> simp_all [mvpoly_poly_eq_lem, artinGaloisDef_98, z₁]

end Points

theorem zmod_eq_lem_1076 (i m : ℕ) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))) :
    (up convexMeasureDef_58 x).map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i m)) = up (ZMod m) x := by
  induction x with
  | atom y => cases y <;> rfl
  | sup x y hx hy => exact congrArg₂ ArtinGaloisJoinNs.sup hx hy
  | inf x y hx hy => exact congrArg₂ ArtinGaloisJoinNs.inf hx hy

section MatrixLinearNs726
variable (i m : ℕ) (a b : ℕ → ℕ)

theorem zmod_lt_lem_48 : tensor_liouville_le_lem_2 i m (z₂ a b) = ![(a i : ZMod m), b i, a i, b i, 0, 0, 0] := by
  funext l; fin_cases l <;> simp [tensor_liouville_le_lem_2, z₂]

theorem zmod_eq_lem_686 (u u' : ℕ → ℕ) :
    tensor_liouville_le_lem_2 i m (schemesCurvesDef_654 a b u u') = ![(a i : ZMod m), b i, 0, 0, u i, u' i, u i] := by
  funext l; fin_cases l <;> simp [tensor_liouville_le_lem_2, schemesCurvesDef_654]

theorem zmod_eq_lem_480 (u : ℕ → ℕ) :
    tensor_liouville_le_lem_2 i m (artinGaloisDef_98 a b u) = ![(a i : ZMod m), b i, a i, b i, 0, 0, u i] := by
  funext l; fin_cases l <;> simp [tensor_liouville_le_lem_2, artinGaloisDef_98]

variable {a b} {c : ℕ → ℕ}

theorem zmod_eq_lem_250 (hc : a i + b i = c i) {v : Fin 3} {e : ℕ} {u u' : ℕ → ℕ}
    (core_arithmetic_eq_lem_15176 : ![a, b, c] v i = u i ^ e * u' i) :
    tensor_liouville_le_lem_2 i m (schemesCurvesDef_654 a b u u') = sig v e ![![(b i : ZMod m), a i, b i] v, u i, u' i] := by
  have hc' : (a i : ZMod m) + b i = c i := by rw [← Nat.cast_add, hc]
  have hv' : ((![a, b, c] v i : ℕ) : ZMod m) = (u i : ZMod m) ^ e * u' i := by
    rw [core_arithmetic_eq_lem_15176]; push_cast; ring
  rw [zmod_eq_lem_686]
  funext l
  fin_cases v <;> fin_cases l <;> simp [sig] at hv' ⊢ <;>
    first | linear_combination hv' | linear_combination hc' + hv'

theorem zmod_eq_lem_1036 (hc : a i + b i = c i) (v : Fin 3) :
    tensor_liouville_le_lem_2 i m (artinGaloisDef_98 a b (![a, b, c] v)) = coreArithmeticDef_2004 v ![(a i : ZMod m), b i] := by
  rw [zmod_eq_lem_480]
  funext l
  fin_cases v <;> fin_cases l <;> simp [coreArithmeticDef_2004, ← hc]

end MatrixLinearNs726

end PlacedTensorLiouville.MatrixLinearNs1650
