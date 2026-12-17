module

public import Proofs.Submodule.SubmoduleLinearMapZmod4
public import Proofs.Measure.MeasureZmodPrime17

@[expose] public section

open Filter Finsupp
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

def auxDef_5822 (G : aux_sym_10453 p m) : aux_sym_10453 p m :=
  G.map (aux_sym_9758 p m (2 * · + 1) - aux_sym_9758 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • aux_sym_9758 p m (2 * ·))

theorem aux_eq_lem_14318 : auxDef_5822 (⊥ : aux_sym_10453 p m) = ⊥ := by simp [auxDef_5822]

theorem aux_eq_lem_2771 (G G' : aux_sym_10453 p m) : auxDef_5822 (G ⊔ G') = auxDef_5822 G ⊔ auxDef_5822 G' := by
  simp only [auxDef_5822, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def auxDef_14113 (y : aux_sym_7019 p m) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
  (Finsupp.lapply 0).smulRight (aux_sym_9758 p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (aux_sym_9758 p m (2 * ·) y)

theorem aux_sym_4772 (y v : aux_sym_7019 p m) : auxDef_14113 y v = v 0 • aux_sym_9758 p m (2 * · + 1) y + v 1 • aux_sym_9758 p m (2 * ·) y := rfl

theorem aux_eq_lem_12979 (y : aux_sym_7019 p m) : (aux_sym_4184 0 0 1 (-1)).map (auxDef_14113 y) = auxDef_5822 (aux_sym_251 y) := by
  simp only [aux_sym_4184, auxDef_5822, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [aux_sym_4772, sub_eq_add_neg]
  · simp [aux_sym_4772, Nat.cast_smul_eq_nsmul]

theorem finsupp_lem_50 (y : aux_sym_7019 p m) : AuxNs3239 (auxDef_14113 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [aux_sym_4772] using
      aux_le_lem_9174 (aux_le_lem_4807 ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [aux_sym_4772] using
      aux_le_lem_9174 (aux_le_lem_4807 ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [aux_sym_4772]

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

namespace AuxNs2134.AuxNs5377

theorem aux_lem_12763 {G : aux_sym_10453 p m} (hG : G.FG) : X.AuxNs5377 (fun l => (l % 2 : ℕ)) (auxDef_5822 G) := by
  have base : X.AuxNs5377 (Finsupp.single (0 : ℕ) (1 : ℤ)) (aux_sym_4184 0 0 1 (-1)) :=
    aux_lem_27173 ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.finsupp_lem_37 (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [aux_eq_lem_14318] using aux_decl_417
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, aux_eq_lem_2771]
    exact (aux_eq_lem_12979 y ▸ base.map (finsupp_lem_50 y)).aux_decl_213 ih

theorem aux_lem_25453 {w : ℕ → ℤ} {G : aux_sym_10453 p m} (h : X.AuxNs5377 w G) : X.AuxNs5377 (fun l => w (l / 2)) (auxDef_5822 G) := by
  have g₀ : AuxNs3239 (aux_sym_9758 p m (2 * ·)) w fun l => w (l / 2) := aux_lem_16358 fun l => congrArg w (by omega)
  have g₁ : AuxNs3239 (aux_sym_9758 p m (2 * · + 1)) w fun l => w (l / 2) := aux_lem_16358 fun l => congrArg w (by omega)
  exact (h.map (g₁.aux_sym_60 g₀)).aux_decl_213 (h.map (g₀.smul _))

theorem aux_sym_302 {G : aux_sym_10453 p m} (h : X.AuxNs5377 Nat.cast G) :
    X.AuxNs5377 Nat.cast (G.map (aux_sym_9758 p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.aux_lem_25453.add (aux_lem_12763 h.1)).map (w' := Nat.cast)
    (aux_lem_16358 (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : aux_sym_9758 p m (fun l => l / 2 + l % 2) ∘ₗ aux_sym_9758 p m (2 * ·) = LinearMap.id := linear_map_eq_lem_10 fun l => by omega
  have e₁ : aux_sym_9758 p m (fun l => l / 2 + l % 2) ∘ₗ aux_sym_9758 p m (2 * · + 1) = aux_sym_9758 p m (· + 1) := by
    rw [aux_eq_lem_8163]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [auxDef_5822, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end AuxNs2134.AuxNs5377
end aux_sym_4249.AuxNs4096
