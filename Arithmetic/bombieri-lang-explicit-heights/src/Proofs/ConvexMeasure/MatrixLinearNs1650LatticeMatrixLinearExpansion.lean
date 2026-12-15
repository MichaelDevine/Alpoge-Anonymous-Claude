module

public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExists
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasureEq
public import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

section Lattice
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def MatrixLinearExpansionNs (x y : FilteredRingGrading L) (c : ℝ) : Prop := (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def ConvexMeasureLatticeNs (L : Type*) [CoreArithmeticExtendNs4 L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (ConvexMeasureLatticeNs L) (FilteredRingGrading L) where
  smul e x := FilteredRingGrading.convex_measure_prop_lem_10 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem ConvexMeasureLatticeNs.convex_measure_eq_lem_7182 (e : ConvexMeasureLatticeNs L) (x : FilteredRingGrading L) (a : ℝ) : (e • x).step a = e.1 (x.step a) := rfl
theorem ConvexMeasureLatticeNs.convex_measure_eq_lem_5054 (e : ConvexMeasureLatticeNs L) (x y : FilteredRingGrading L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  FilteredRingGrading.abs_mem_lem_208 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem ConvexMeasureLatticeNs.convex_measure_le_lem_1476 (e : ConvexMeasureLatticeNs L) (x y : FilteredRingGrading L) : tensorLiouvilleDef_126 (e • x) (e • y) = tensorLiouvilleDef_126 x y :=
  FilteredRingGrading.convex_measure_eq_lem_206 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem ConvexMeasureLatticeNs.convex_measure_eq_lem_4344 (e : ConvexMeasureLatticeNs L) (S : L) : e • FilteredRingGrading.propIndicator S = FilteredRingGrading.propIndicator (e.1 S) :=
  FilteredRingGrading.convex_measure_eq_lem_568 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem ConvexMeasureLatticeNs.polynomial_rings_prop_lem_2038 (e : ConvexMeasureLatticeNs L) {x x' y : FilteredRingGrading L} (h : FilteredRingGrading.WittSubspacePointsNs4 x x' y) :
    FilteredRingGrading.WittSubspacePointsNs4 (e • x) (e • x') (e • y) := fun a => by
  have abs_le_lem_984 := h a
  rwa [FilteredRingGrading.ConvexMeasureShiftNs2, ← convex_measure_le_lem_1476 e, ← convex_measure_le_lem_1476 e (FilteredRingGrading.propIndicator _) x', convex_measure_eq_lem_4344] at abs_le_lem_984

theorem convex_measure_le_of_mono_lem_6 {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : FilteredRingGrading L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [FilteredRingGrading.convex_measure_prop_lem_1492, FilteredRingGrading.convex_measure_prop_lem_1492]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := lt_sub_iff_add_lt.1 hb
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

namespace MatrixLinearExpansionNs
variable {x y z x' y' : FilteredRingGrading L} {c c' : ℝ}
theorem core_arithmetic_eq_lem_114 (x : FilteredRingGrading L) (hc : 0 ≤ c) : MatrixLinearExpansionNs x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs y x c := ⟨h.2, h.1⟩
theorem trans (h : MatrixLinearExpansionNs x y c) (h' : MatrixLinearExpansionNs y z c') : MatrixLinearExpansionNs x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : MatrixLinearExpansionNs x y c) (hc : c ≤ c') : MatrixLinearExpansionNs x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : ConvexMeasureLatticeNs L) (h : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : MatrixLinearExpansionNs x y c) (h' : MatrixLinearExpansionNs x' y' c') : MatrixLinearExpansionNs (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨convex_measure_le_of_mono_lem_6 monotone_id (fun _ => rfl) h.1 h'.1, convex_measure_le_of_mono_lem_6 monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem witt_subspace_prop_lem_2 {z' : FilteredRingGrading L} (hz : FilteredRingGrading.ConvexMeasureShiftNs z z') (hx : FilteredRingGrading.WittSubspacePointsNs4 z z' x) (hy : FilteredRingGrading.WittSubspacePointsNs4 z z' y)
    (h : MatrixLinearExpansionNs (x ⊞₂ z) (y ⊞₂ z) c) : MatrixLinearExpansionNs x y c := by
  have sum := h.box (core_arithmetic_eq_lem_114 z' le_rfl)
  rwa [hz.convex_measure_eq_lem_4070 hx, hz.convex_measure_eq_lem_4070 hy, add_zero] at sum
end MatrixLinearExpansionNs

def CoreArithmeticNs1194 (p : ℕ) {ι : Type} (x y : ℕ → ι → FilteredRingGrading L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, MatrixLinearExpansionNs (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace CoreArithmeticNs1194
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → FilteredRingGrading L}
theorem core_arithmetic_eq_lem_114 (x : ℕ → ι → FilteredRingGrading L) : CoreArithmeticNs1194 p x x :=
  ⟨0, .of_forall fun D i => MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (x D i) (zero_div _).ge⟩
theorem core_arithmetic_eq_lem_216 (h : ∀ D i, x D i = y D i) : CoreArithmeticNs1194 p x y := by
  obtain rfl : x = y := funext₂ h
  exact core_arithmetic_eq_lem_114 x
theorem symm (h : CoreArithmeticNs1194 p x y) : CoreArithmeticNs1194 p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
theorem trans (h : CoreArithmeticNs1194 p x y) (h' : CoreArithmeticNs1194 p y z) : CoreArithmeticNs1194 p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
theorem smul (e : ℕ → ι → ConvexMeasureLatticeNs L) (h : CoreArithmeticNs1194 p x y) : CoreArithmeticNs1194 p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
theorem box (h : CoreArithmeticNs1194 p x y) (h' : CoreArithmeticNs1194 p x' y') :
    CoreArithmeticNs1194 p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
theorem comp (h : CoreArithmeticNs1194 p x y) (f : ℕ → ι' → ι) : CoreArithmeticNs1194 p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem convex_measure_prop_lem_1706 {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, CoreArithmeticNs1194 p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : CoreArithmeticNs1194 p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem witt_subspace_prop_lem_2 {z z' : FilteredRingGrading L} (hz : FilteredRingGrading.ConvexMeasureShiftNs z z') (hx : ∀ D i, FilteredRingGrading.WittSubspacePointsNs4 z z' (x D i))
    (hy : ∀ D i, FilteredRingGrading.WittSubspacePointsNs4 z z' (y D i)) (h : CoreArithmeticNs1194 p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : CoreArithmeticNs1194 p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).witt_subspace_prop_lem_2 hz (hx D i) (hy D i)
end CoreArithmeticNs1194
end Lattice

variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K}

abbrev TensorLiouvilleTellNs (M : ConvexMeasureNs826.{0} K) := M.toCoreArithmeticNs170.matrixLinearDef_1282

def HasHasseSchmidtDerivationKernel (φ : TensorLiouvilleTellNs M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).matrixLinearDef_58 φ ≤ y.step (a - c)

def convexMeasureDef_274 : (TensorLiouvilleTellNs M)ˣ →* ConvexMeasureLatticeNs (M.Sub Unit) where
  toFun u := ⟨{ toFun := CoreArithmeticNs170.Sub.matrixLinearDef_58 u.1, invFun := CoreArithmeticNs170.Sub.matrixLinearDef_58 u⁻¹.1
                left_inv := CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_13470 u, right_inv := CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_490 u
                map_rel_iff' := fun {a b} => ⟨fun h => (CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_13470 u a).ge.trans
                  ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 u⁻¹.1 h).trans (CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_13470 u b).le), CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _⟩ },
    convex_measure_prop_lem_414 u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128 u.1 v.1)))
theorem convex_measure_eq_lem_5926 (u : (TensorLiouvilleTellNs M)ˣ) (x : M.F) (a : ℝ) : (convexMeasureDef_274 u • x).step a = (x.step a).matrixLinearDef_58 u.1 := rfl

section ConvexMeasureNs1594
variable {G : Type} [Group G] (b : ConvexMeasureNs826.ConvexMeasureNs1594 G M)
theorem convex_measure_eq_lem_838 (g : G) (S : M.Sub Unit) : (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def convexMeasureDef_806 : G →* ConvexMeasureLatticeNs (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := convex_measure_eq_lem_838 b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.convex_measure_eq_lem_6806 g).val_iff_lem }, b.matrixLinearDef_900 g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end ConvexMeasureNs1594

def convexMeasureDef_478 (Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) : TensorLiouvilleTellNs M →ₐ[K] TensorLiouvilleTellNs M' := Φ.matrix_linear_eq_lem_5664.choose
theorem convex_measure_eq_lem_1286 (Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (φ : TensorLiouvilleTellNs M) (S : M.Sub Unit) :
    Φ.app Unit (S.matrixLinearDef_58 φ) = (Φ.app Unit S).matrixLinearDef_58 (convexMeasureDef_478 Φ φ) := Φ.matrix_linear_eq_lem_5664.choose_spec.2.1 φ Unit S
abbrev artin_galois_eq_lem_1890 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (x : M.F) : M'.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 Φ (h Unit) x
theorem convex_measure_eq_lem_3580 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (x : M.F) (a : ℝ) :
    (artin_galois_eq_lem_1890 h x).step a = Φ.app Unit (x.step a) := rfl
theorem convex_measure_eq_lem_1438 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (u : (TensorLiouvilleTellNs M)ˣ) (x : M.F) :
    artin_galois_eq_lem_1890 h (convexMeasureDef_274 u • x) = convexMeasureDef_274 (Units.map (convexMeasureDef_478 Φ).toMonoidHom u) • artin_galois_eq_lem_1890 h x :=
  FilteredRingGrading.ext (funext fun a => convex_measure_eq_lem_1286 Φ u.1 (x.step a))
theorem convex_measure_iff_lem_46 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) {x y : M.F} {c : ℝ} :
    MatrixLinearExpansionNs (artin_galois_eq_lem_1890 h x) (artin_galois_eq_lem_1890 h y) c ↔ MatrixLinearExpansionNs x y c :=
  and_congr (forall_congr' fun _ => h.val_iff_lem) (forall_congr' fun _ => h.val_iff_lem)
theorem convex_measure_iff_lem_90 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) {φ : TensorLiouvilleTellNs M} {x y : M.F} {c : ℝ} :
    HasHasseSchmidtDerivationKernel (convexMeasureDef_478 Φ φ) (artin_galois_eq_lem_1890 h x) (artin_galois_eq_lem_1890 h y) c ↔ HasHasseSchmidtDerivationKernel φ x y c :=
  forall_congr' fun a => by rw [convex_measure_eq_lem_3580, convex_measure_eq_lem_3580, ← convex_measure_eq_lem_1286, h.val_iff_lem]
theorem convex_measure_eq_lem_4934 {G : Type} [Group G] (b : ConvexMeasureNs826.ConvexMeasureNs1594 G M) (g : G) (u : (TensorLiouvilleTellNs M)ˣ) :
    convexMeasureDef_806 b g * convexMeasureDef_274 u = convexMeasureDef_274 (Units.map (convexMeasureDef_478 (b.hom g)).toMonoidHom u) * convexMeasureDef_806 b g :=
  Subtype.ext (OrderIso.ext (funext (convex_measure_eq_lem_1286 (b.hom g) u.1)))

namespace HasHasseSchmidtDerivationKernel
variable {φ ψ : TensorLiouvilleTellNs M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : HasHasseSchmidtDerivationKernel φ x y c) (hc : c ≤ c') : HasHasseSchmidtDerivationKernel φ x y c' := fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
theorem convex_measure_eq_lem_3702 (h : ∀ a, Stab φ (x.step a)) : HasHasseSchmidtDerivationKernel φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
theorem mul (h : HasHasseSchmidtDerivationKernel φ y z c) (h' : HasHasseSchmidtDerivationKernel ψ x y c') : HasHasseSchmidtDerivationKernel (φ * ψ) x z (c + c') := fun a => by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, add_comm, ← sub_sub]
  exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ (h' a)).trans (h _)
theorem mvpoly_poly_eq_lem_20 : HasHasseSchmidtDerivationKernel 0 x y c := fun _ => (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668 _).trans_le bot_le
theorem add (h : HasHasseSchmidtDerivationKernel φ x y c) (h' : HasHasseSchmidtDerivationKernel ψ x y c) : HasHasseSchmidtDerivationKernel (φ + ψ) x y c :=
  fun a => (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : HasHasseSchmidtDerivationKernel φ x y c) : HasHasseSchmidtDerivationKernel (a • φ) x y c :=
  fun t => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 a φ _).trans (h t)
theorem box (h : HasHasseSchmidtDerivationKernel φ x y c) (h' : HasHasseSchmidtDerivationKernel φ x' y' c') : HasHasseSchmidtDerivationKernel φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  convex_measure_le_of_mono_lem_6 (L := M.Sub Unit) (fun _ _ => CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ) (ConvexMeasureNs826.core_arithmetic_eq_lem_25566 φ) h h'
theorem convex_measure_eq_lem_3440 (h : HasHasseSchmidtDerivationKernel φ y z c) (h' : MatrixLinearExpansionNs x y c') : HasHasseSchmidtDerivationKernel φ x z (c + c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ (h'.1 a)).trans (h _)
theorem convex_measure_iff_lem_144 (h : HasHasseSchmidtDerivationKernel φ x y c) (h' : MatrixLinearExpansionNs y z c') : HasHasseSchmidtDerivationKernel φ x z (c + c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
theorem convex_measure_iff_lem_344 (u : (TensorLiouvilleTellNs M)ˣ) : HasHasseSchmidtDerivationKernel φ (convexMeasureDef_274 u • x) y c ↔ HasHasseSchmidtDerivationKernel (φ * u.1) x y c :=
  forall_congr' fun a => by rw [convex_measure_eq_lem_5926, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
theorem convex_measure_iff_lem_48 (u : (TensorLiouvilleTellNs M)ˣ) : HasHasseSchmidtDerivationKernel φ x (convexMeasureDef_274 u • y) c ↔ HasHasseSchmidtDerivationKernel (u⁻¹.1 * φ) x y c :=
  forall_congr' fun a => by
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
    exact (convexMeasureDef_274 u).1.symm_apply_le.symm
theorem conj (h : HasHasseSchmidtDerivationKernel φ x y c) {u : (TensorLiouvilleTellNs M)ˣ} (hu : Commute φ u.1) :
    HasHasseSchmidtDerivationKernel φ (convexMeasureDef_274 u • x) (convexMeasureDef_274 u • y) c := by
  rwa [convex_measure_iff_lem_344, convex_measure_iff_lem_48, hu.eq, Units.inv_mul_cancel_left]
theorem witt_subspace_prop_lem_2 {z' : M.F} (hz : FilteredRingGrading.ConvexMeasureShiftNs z z') (hx : FilteredRingGrading.WittSubspacePointsNs4 z z' x) (hy : FilteredRingGrading.WittSubspacePointsNs4 z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : HasHasseSchmidtDerivationKernel φ (x ⊞₂ z) (y ⊞₂ z) c) : HasHasseSchmidtDerivationKernel φ x y c := by
  have sum := h.box (convex_measure_eq_lem_3702 hφ)
  rwa [hz.convex_measure_eq_lem_4070 hx, hz.convex_measure_eq_lem_4070 hy, add_zero] at sum
end HasHasseSchmidtDerivationKernel
theorem convex_measure_iff_lem_54 {u : (TensorLiouvilleTellNs M)ˣ} {x y : M.F} {c : ℝ} :
    MatrixLinearExpansionNs (convexMeasureDef_274 u • x) y c ↔ HasHasseSchmidtDerivationKernel u.1 x y c ∧ HasHasseSchmidtDerivationKernel u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (convexMeasureDef_274 u).1.symm_apply_le.symm)

end PlacedTensorLiouville.MatrixLinearNs1650
