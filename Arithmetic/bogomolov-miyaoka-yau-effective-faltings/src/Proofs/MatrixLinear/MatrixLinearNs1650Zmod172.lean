module

public import Proofs.MatrixLinear.MatrixLinearNs1650CoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432

@[expose] public section

open Filter Finsupp
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

def zmodDef_172 (G : CoreArithmeticNs3798 p m) : CoreArithmeticNs3798 p m :=
  G.map (core_arithmetic_eq_lem_22754 p m (2 * · + 1) - core_arithmetic_eq_lem_22754 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • core_arithmetic_eq_lem_22754 p m (2 * ·))

theorem matrix_linear_eq_lem_12114 : zmodDef_172 (⊥ : CoreArithmeticNs3798 p m) = ⊥ := by simp [zmodDef_172]

theorem submodule_zmod_eq_lem_2 (G G' : CoreArithmeticNs3798 p m) : zmodDef_172 (G ⊔ G') = zmodDef_172 G ⊔ zmodDef_172 G' := by
  simp only [zmodDef_172, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def zmodDef_404 (y : IsSubmoduleIffPred42 p m) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  (Finsupp.lapply 0).smulRight (core_arithmetic_eq_lem_22754 p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (core_arithmetic_eq_lem_22754 p m (2 * ·) y)

theorem matrix_linear_eq_lem_5866 (y v : IsSubmoduleIffPred42 p m) : zmodDef_404 y v = v 0 • core_arithmetic_eq_lem_22754 p m (2 * · + 1) y + v 1 • core_arithmetic_eq_lem_22754 p m (2 * ·) y := rfl

theorem submodule_eq_lem_368 (y : IsSubmoduleIffPred42 p m) : (absDef_232 0 0 1 (-1)).map (zmodDef_404 y) = zmodDef_172 (coreArithmeticDef_62 y) := by
  simp only [absDef_232, zmodDef_172, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [matrix_linear_eq_lem_5866, sub_eq_add_neg]
  · simp [matrix_linear_eq_lem_5866, Nat.cast_smul_eq_nsmul]

theorem prime_abs_dvd_lem (y : IsSubmoduleIffPred42 p m) : MatrixLinearNs1280 (zmodDef_404 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [matrix_linear_eq_lem_5866] using
      matrix_linear_le_lem_2134 (matrix_linear_iff_lem_594 ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [matrix_linear_eq_lem_5866] using
      matrix_linear_le_lem_2134 (matrix_linear_iff_lem_594 ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [matrix_linear_eq_lem_5866]

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

namespace MatrixLinearNs850.ConvexMeasureNs1716

theorem matrix_linear_eq_lem_5360 {G : CoreArithmeticNs3798 p m} (hG : G.FG) : X.ConvexMeasureNs1716 (fun l => (l % 2 : ℕ)) (zmodDef_172 G) := by
  have base : X.ConvexMeasureNs1716 (Finsupp.single (0 : ℕ) (1 : ℤ)) (absDef_232 0 0 1 (-1)) :=
    matrix_linear_eq_lem_11466 ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.core_arithmetic_eq_lem_12982 (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [matrix_linear_eq_lem_12114] using IsWittSubspaceLePred2
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, submodule_zmod_eq_lem_2]
    exact (submodule_eq_lem_368 y ▸ base.map (prime_abs_dvd_lem y)).abs_eq_lem_14 ih

theorem matrix_linear_eq_lem_10784 {w : ℕ → ℤ} {G : CoreArithmeticNs3798 p m} (h : X.ConvexMeasureNs1716 w G) : X.ConvexMeasureNs1716 (fun l => w (l / 2)) (zmodDef_172 G) := by
  have g₀ : MatrixLinearNs1280 (core_arithmetic_eq_lem_22754 p m (2 * ·)) w fun l => w (l / 2) := matrix_linear_eq_lem_7008 fun l => congrArg w (by omega)
  have g₁ : MatrixLinearNs1280 (core_arithmetic_eq_lem_22754 p m (2 * · + 1)) w fun l => w (l / 2) := matrix_linear_eq_lem_7008 fun l => congrArg w (by omega)
  exact (h.map (g₁.core_arithmetic_prop_lem_12 g₀)).abs_eq_lem_14 (h.map (g₀.smul _))

theorem matrix_linear_eq_lem_192 {G : CoreArithmeticNs3798 p m} (h : X.ConvexMeasureNs1716 Nat.cast G) :
    X.ConvexMeasureNs1716 Nat.cast (G.map (core_arithmetic_eq_lem_22754 p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.matrix_linear_eq_lem_10784.add (matrix_linear_eq_lem_5360 h.1)).map (w' := Nat.cast)
    (matrix_linear_eq_lem_7008 (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : core_arithmetic_eq_lem_22754 p m (fun l => l / 2 + l % 2) ∘ₗ core_arithmetic_eq_lem_22754 p m (2 * ·) = LinearMap.id := matrix_linear_le_lem_248 fun l => by omega
  have e₁ : core_arithmetic_eq_lem_22754 p m (fun l => l / 2 + l % 2) ∘ₗ core_arithmetic_eq_lem_22754 p m (2 * · + 1) = core_arithmetic_eq_lem_22754 p m (· + 1) := by
    rw [matrix_linear_eq_lem_7016]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [zmodDef_172, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end MatrixLinearNs850.ConvexMeasureNs1716
end PlacedTensorLiouville.MatrixLinearNs1650
