module

public import Proofs.MatrixLinear.MatrixLinearNs1650CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432Part2

@[expose] public section

open Filter Finsupp
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

def zmodDef_172 (G : CoreArithmeticNs3798 p m) : CoreArithmeticNs3798 p m :=
  G.map (core_arithmetic_eq_lem_22754 p m (2 * · + 1) - core_arithmetic_eq_lem_22754 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • core_arithmetic_eq_lem_22754 p m (2 * ·))

theorem submodule_zmod_eq_lem_2 (G G' : CoreArithmeticNs3798 p m) : zmodDef_172 (G ⊔ G') = zmodDef_172 G ⊔ zmodDef_172 G' := by
  simp only [zmodDef_172, Submodule.map_sup, sup_sup_sup_comm]

private theorem matrix_linear_mem_lem_1546 {r : ℕ → ℕ} {S : Set ℕ} (h : ∀ l, r l ∈ S) (y : IsSubmoduleIffPred42 p m) :
    core_arithmetic_eq_lem_22754 p m r y ∈ IsSuppIffPred8 p m S :=
  supp_iff_lem_20.2 fun _ hl => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hl (hk ▸ h k)

def zmodDef_404 (y : IsSubmoduleIffPred42 p m) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  (Finsupp.lapply 0).smulRight (core_arithmetic_eq_lem_22754 p m (2 * · + 1) y) +
    (Finsupp.lapply 1).smulRight (core_arithmetic_eq_lem_22754 p m (2 * ·) y)

theorem matrix_linear_eq_lem_5866 (y v : IsSubmoduleIffPred42 p m) :
    zmodDef_404 y v = v 0 • core_arithmetic_eq_lem_22754 p m (2 * · + 1) y + v 1 • core_arithmetic_eq_lem_22754 p m (2 * ·) y := rfl

theorem submodule_eq_lem_368 (y : IsSubmoduleIffPred42 p m) : (absDef_232 0 0 1 (-1)).map (zmodDef_404 y) = zmodDef_172 (coreArithmeticDef_62 y) := by
  simp only [absDef_232, zmodDef_172, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [matrix_linear_eq_lem_5866, Finsupp.single_apply, sub_eq_add_neg]

theorem prime_abs_dvd_lem (y : IsSubmoduleIffPred42 p m) :
    MatrixLinearNs1280 (zmodDef_404 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  rintro (_ | _ | l) <;> simp [matrix_linear_eq_lem_5866, Finsupp.single_apply] <;>
    exact matrix_linear_mem_lem_1546 (fun _ => by simp <;> omega) _

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

namespace MatrixLinearNs850.ConvexMeasureNs1716

theorem matrix_linear_eq_lem_5360 {G : CoreArithmeticNs3798 p m} (hG : G.FG) : X.ConvexMeasureNs1716 (fun l => (l % 2 : ℕ)) (zmodDef_172 G) := by
  induction G, hG using Submodule.fg_induction with
  | singleton y =>
    have := (ConvexMeasureNs1716.matrix_linear_eq_lem_11466 (B := absDef_232 0 0 1 (-1))
      ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.core_arithmetic_eq_lem_12982 (Nat.zero_le m) zero_ne_one isUnit_one.neg)).map (prime_abs_dvd_lem y)
    rwa [submodule_eq_lem_368] at this
  | sup _ _ _ _ h h' => rw [submodule_zmod_eq_lem_2]; exact h.abs_eq_lem_14 h'

theorem matrix_linear_eq_lem_10784 {w : ℕ → ℤ} {G : CoreArithmeticNs3798 p m} (h : X.ConvexMeasureNs1716 w G) :
    X.ConvexMeasureNs1716 (fun l => w (l / 2)) (zmodDef_172 G) := by
  unfold zmodDef_172
  have g : ∀ r : ℕ → ℕ, (∀ l, r l / 2 = l) → MatrixLinearNs1280 (core_arithmetic_eq_lem_22754 p m r) w fun l => w (l / 2) :=
    fun r hr => matrix_linear_eq_lem_7008 fun l => congrArg w (hr l)
  exact (h.map ((g _ fun _ => by omega).core_arithmetic_prop_lem_12 (g _ fun _ => by omega))).abs_eq_lem_14
    (h.map ((g _ fun _ => by omega).smul _))

theorem matrix_linear_eq_lem_192 {G : CoreArithmeticNs3798 p m} (h : X.ConvexMeasureNs1716 Nat.cast G) :
    X.ConvexMeasureNs1716 Nat.cast
      (G.map (core_arithmetic_eq_lem_22754 p m (· + 1) - LinearMap.id) ⊔
        G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have := ((matrix_linear_eq_lem_5360 (X := X) h.1).add (matrix_linear_eq_lem_10784 h)).map
    (matrix_linear_eq_lem_7008 (w' := Nat.cast) (r := fun l => l / 2 + l % 2) fun _ => by
      simp only [Pi.add_apply]; omega)
  have e : core_arithmetic_eq_lem_22754 p m (fun l => l / 2 + l % 2) ∘ₗ core_arithmetic_eq_lem_22754 p m (2 * ·) = LinearMap.id :=
    matrix_linear_le_lem_248 fun l => by omega
  have e' : core_arithmetic_eq_lem_22754 p m (fun l => l / 2 + l % 2) ∘ₗ core_arithmetic_eq_lem_22754 p m (2 * · + 1) = core_arithmetic_eq_lem_22754 p m (· + 1) := by
    rw [matrix_linear_eq_lem_7016]; congr 1; funext l; simp only [Function.comp_apply]; omega
  rwa [zmodDef_172, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e, e'] at this
end MatrixLinearNs850.ConvexMeasureNs1716
end PlacedTensorLiouville.MatrixLinearNs1650
