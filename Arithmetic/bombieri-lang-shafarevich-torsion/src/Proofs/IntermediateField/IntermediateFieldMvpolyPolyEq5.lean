import Proofs.NumberField.NumberFieldMvpolyMatrixDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom4
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
theorem eventually_eq_lem_18 {X : Type} {a : Germ auxDef_11078 X} {f : ℕ → X} (h : a = f) : ∀ᶠ n in auxDef_11078, aux_sym_5381 a n = f n := h ▸ eventually_eq_lem_13 f
theorem eventually_eq_of_finset_card_lem {X : Type} [Nonempty X] {T : ℕ → Finset X} {e : ℕ} (h : ∀ᶠ n in auxDef_11078, (T n).card = e) :
    {x : Germ auxDef_11078 X | ∀ᶠ n in auxDef_11078, aux_sym_5381 x n ∈ T n}.ncard = e := by
  obtain ⟨g, hg⟩ := (h.mono fun n h => show ∃ g : Fin e → X, g.Injective ∧ ∀ x, x ∈ T n ↔ ∃ i, x = g i from
    ⟨fun i => ((T n).equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun x => ⟨fun m => ⟨(T n).equivFinOfCardEq h ⟨x, m⟩, by simp⟩, fun ⟨_, y⟩ => y ▸ Subtype.property _⟩⟩).choice
  have : {x : Germ auxDef_11078 X | ∀ᶠ n in auxDef_11078, aux_sym_5381 x n ∈ T n} = Set.range fun i => ((fun n => g n i : ℕ → X) : Germ auxDef_11078 X) := by
    ext x
    refine (eventually_congr (hg.mono fun n a => a.2 _)).trans (Ultrafilter.eventually_exists_iff.trans
      (exists_congr fun i => ?_))
    exact ⟨fun a => ((aux_eq_lem_6385 x).symm.trans (Germ.coe_eq.2 a)).symm, fun a => eventually_eq_lem_18 a.symm⟩
  rw [this, Set.ncard_range_of_injective fun i j k => ((Germ.coe_eq.1 k).and hg).exists.elim fun n a => a.2.1 a.1]
  simp
theorem aux_lem_428 {x y : Fin 3 → Q} : (∃ c : Q, x = c • y) ↔ ∀ᶠ n in auxDef_11078, ∃ c : aux_sym_7787, aux_sym_317 n x = c • aux_sym_317 n y := by
  refine ⟨fun ⟨c, e⟩ => (eventually_all.2 fun i => eventually_eq_lem_26 c (y i)).mono fun n h => ⟨aux_sym_5381 c n, e ▸ funext h⟩, fun h => ?_⟩
  obtain ⟨c, h⟩ := h.choice
  refine ⟨(c : Germ auxDef_11078 aux_sym_7787), funext fun i => eventually_iff_lem_19.2 ?_⟩
  filter_upwards [h, eventually_eq_lem_26 (c : Germ auxDef_11078 aux_sym_7787) (y i), eventually_eq_lem_13 c] with n a b d
  exact (congrFun a i).trans (b.trans (congrArg (· * _) d)).symm
theorem aux_sym_4188 {κ : Type} [Field κ] {A B : aux_sym_7951 κ 2} {d : ℕ} (a : A.IsHomogeneous d) (b : B.IsHomogeneous d) : aux_sym_53 A B ∈ aux_sym_7579 κ := by
  have x0 : algebraMap (aux_sym_7951 κ 2) (aux_sym_2504 κ) (X 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  have k : ∀ A : aux_sym_7951 κ 2, A.IsHomogeneous d → ∃ y ∈ aux_sym_7579 κ, algebraMap _ (aux_sym_2504 κ) A = algebraMap (aux_sym_7951 κ 2) _ (X 0) ^ d * y :=
    fun A h => ⟨aeval (fun i => aux_sym_53 (X i) (X 0)) A, Algebra.adjoin_le (S := (aux_sym_7579 κ).toSubalgebra) (Set.range_subset_iff.2
      fun i => IntermediateField.subset_adjoin _ _ ⟨(i, 0), rfl⟩) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨A, rfl⟩),
      (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom κ _ (aux_sym_2504 κ))) A).trans ((congrArg (aeval · A)
        (funext fun i => (mul_div_cancel₀ _ x0).symm)).trans (AuxNs.aeval_eq_lem_68 h _ _))⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := k A a
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := k B b
  rw [aux_sym_53, y2, aux_sym_619, mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  exact div_mem aux_sym_2778 aux_sym_7014
theorem aux_sym_153 {κ W : Type} [Field κ] [Field W] (Θ : aux_sym_7951 κ 2 →+* W) (h : ∀ A d, A.IsHomogeneous d → Θ A = 0 → A = 0) :
    ∃ θ : aux_sym_2504 κ →+* RatFunc W, ∀ A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ (aux_sym_53 A B) = RatFunc.C (Θ A / Θ B) := by
  obtain ⟨g, g1, g2⟩ : ∃ g : aux_sym_7951 κ 2 →+* RatFunc W, Function.Injective g ∧ ∀ A d, A.IsHomogeneous d →
      g A = RatFunc.C (Θ A) * RatFunc.X ^ d := by
    refine ⟨(algebraMap _ _).comp ((Polynomial.mapRingHom Θ).comp AuxNs.aux_sym_6580.toRingHom), (IsFractionRing.injective _ _).comp
      ((injective_iff_map_eq_zero _).2 fun A z => ?_), fun A d a => by simp [AuxNs.poly_eq_lem_87 a]⟩
    rw [← sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous _ _) (by
      simpa [AuxNs.coeff_eq_of_mvpoly_lem_22] using congrArg (·.coeff d) z)
  refine ⟨IsFractionRing.lift g1, fun A B d a b => ?_⟩
  rw [aux_sym_53, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, g2 A d a, g2 B d b,
    mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), map_div₀]
theorem aux_eq_lem_2884 {κ : Type} [Field κ] (c : κ) : algebraMap κ (aux_sym_2504 κ) c = aux_sym_53 (C c) 1 := by rw [aux_sym_53, map_one, div_one]; rfl

end aux_sym_10004.AuxNs3998.U
