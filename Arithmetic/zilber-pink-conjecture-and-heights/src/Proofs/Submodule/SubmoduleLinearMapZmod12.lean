module

public import Proofs.Submodule.SubmoduleLinearMapZmod13
public import Proofs.Measure.MeasureZmodPrime81

@[expose] public section

open Filter Finsupp
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

def auxDef_5822 (G : aux_sym_10453 p m) : aux_sym_10453 p m :=
  G.map (aux_sym_9758 p m (2 * · + 1) - aux_sym_9758 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • aux_sym_9758 p m (2 * ·))

theorem aux_eq_lem_2771 (G G' : aux_sym_10453 p m) : auxDef_5822 (G ⊔ G') = auxDef_5822 G ⊔ auxDef_5822 G' := by
  simp only [auxDef_5822, Submodule.map_sup, sup_sup_sup_comm]

private theorem aux_mem_lem_1530 {r : ℕ → ℕ} {S : Set ℕ} (h : ∀ l, r l ∈ S) (y : aux_sym_7019 p m) :
    aux_sym_9758 p m r y ∈ finsuppDef_45 p m S :=
  aux_iff_lem_612.2 fun _ hl => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hl (hk ▸ h k)

def auxDef_14113 (y : aux_sym_7019 p m) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
  (Finsupp.lapply 0).smulRight (aux_sym_9758 p m (2 * · + 1) y) +
    (Finsupp.lapply 1).smulRight (aux_sym_9758 p m (2 * ·) y)

theorem aux_sym_4772 (y v : aux_sym_7019 p m) :
    auxDef_14113 y v = v 0 • aux_sym_9758 p m (2 * · + 1) y + v 1 • aux_sym_9758 p m (2 * ·) y := rfl

theorem aux_eq_lem_12979 (y : aux_sym_7019 p m) : (aux_sym_4184 0 0 1 (-1)).map (auxDef_14113 y) = auxDef_5822 (aux_sym_251 y) := by
  simp only [aux_sym_4184, auxDef_5822, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [aux_sym_4772, Finsupp.single_apply, sub_eq_add_neg]

theorem finsupp_lem_50 (y : aux_sym_7019 p m) :
    AuxNs3239 (auxDef_14113 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  rintro (_ | _ | l) <;> simp [aux_sym_4772, Finsupp.single_apply] <;>
    exact aux_mem_lem_1530 (fun _ => by simp <;> omega) _

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

namespace AuxNs2134.AuxNs5377

theorem aux_lem_12763 {G : aux_sym_10453 p m} (hG : G.FG) : X.AuxNs5377 (fun l => (l % 2 : ℕ)) (auxDef_5822 G) := by
  induction G, hG using Submodule.fg_induction with
  | singleton y =>
    have := (AuxNs5377.aux_lem_27173 (B := aux_sym_4184 0 0 1 (-1))
      ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.finsupp_lem_37 (Nat.zero_le m) zero_ne_one isUnit_one.neg)).map (finsupp_lem_50 y)
    rwa [aux_eq_lem_12979] at this
  | sup _ _ _ _ h h' => rw [aux_eq_lem_2771]; exact h.aux_decl_213 h'

theorem aux_lem_25453 {w : ℕ → ℤ} {G : aux_sym_10453 p m} (h : X.AuxNs5377 w G) :
    X.AuxNs5377 (fun l => w (l / 2)) (auxDef_5822 G) := by
  unfold auxDef_5822
  have g : ∀ r : ℕ → ℕ, (∀ l, r l / 2 = l) → AuxNs3239 (aux_sym_9758 p m r) w fun l => w (l / 2) :=
    fun r hr => aux_lem_16358 fun l => congrArg w (hr l)
  exact (h.map ((g _ fun _ => by omega).aux_sym_60 (g _ fun _ => by omega))).aux_decl_213
    (h.map ((g _ fun _ => by omega).smul _))

theorem aux_sym_302 {G : aux_sym_10453 p m} (h : X.AuxNs5377 Nat.cast G) :
    X.AuxNs5377 Nat.cast
      (G.map (aux_sym_9758 p m (· + 1) - LinearMap.id) ⊔
        G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have := ((aux_lem_12763 (X := X) h.1).add (aux_lem_25453 h)).map
    (aux_lem_16358 (w' := Nat.cast) (r := fun l => l / 2 + l % 2) fun _ => by
      simp only [Pi.add_apply]; omega)
  have e : aux_sym_9758 p m (fun l => l / 2 + l % 2) ∘ₗ aux_sym_9758 p m (2 * ·) = LinearMap.id :=
    linear_map_eq_lem_10 fun l => by omega
  have e' : aux_sym_9758 p m (fun l => l / 2 + l % 2) ∘ₗ aux_sym_9758 p m (2 * · + 1) = aux_sym_9758 p m (· + 1) := by
    rw [aux_eq_lem_8163]; congr 1; funext l; simp only [Function.comp_apply]; omega
  rwa [auxDef_5822, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e, e'] at this
end AuxNs2134.AuxNs5377
end aux_sym_4249.AuxNs4096
