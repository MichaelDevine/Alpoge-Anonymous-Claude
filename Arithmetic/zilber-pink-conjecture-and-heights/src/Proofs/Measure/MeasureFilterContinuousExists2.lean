module
public import Proofs.Measure.MeasureFilterEnnrealNonempty7
public import Proofs.Measure.MeasureFilterEnnrealNonempty8
public import Proofs.Measure.MeasureMatrixTendstoLe7
public import Proofs.Measure.MeasurePrimeFilterNonempty2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem AuxNs3899.continuous_exists_lem {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T) (hm : M.aux_sym_127 = 1) :
    ∃ fld_2693 : M.F → T.X, Continuous fld_2693 ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β))) (fld_2693 y).pt.1 := by
  exact T.continuous_exists_lem (𝔏 := M.Sub Unit) hm b.aux_sym_2528 (fun S => (b.pure S).1) fun S => (b.pure S).2

def AuxNs3899.aux_sym_195 {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T) (hm : M.aux_sym_127 = 1) : aux_sym_9762 (M.Sub Unit) where
  T := T
  aux_sym_1852 := hm
  aux_sym_2528 := b.aux_sym_2528
  pure S := (b.pure S).1
  aux_sym_3865 S := (b.pure S).2
  B := Set.univ
  aux_sym_571 := haveI : Nonempty T.X := ⟨(b.continuous_exists_lem hm).choose 0⟩; AuxNs2133.aux_decl
  fld_2693 := (b.continuous_exists_lem hm).choose
  aux_sym_7501 _ := trivial
  continuous_fld := (b.continuous_exists_lem hm).choose_spec.1
  fld_791 := (b.continuous_exists_lem hm).choose_spec.2

theorem aux_sym_142.aux_nonempty_lem_70 (Z : aux_sym_142) : Nonempty aux_sym_279 := by
  let D : ∀ ℓ : Nat.Primes, Z.aux_sym_141 ℓ := fun ℓ => (Z.aux_sym_4632 ℓ.2).some
  let R : ∀ P : Nat.Primes, AuxNs353 Z.auxDef_8100 (D P).aux_sym_6286 (aux_sym_7243 P) :=
    fun P => (aux_sym_142.aux_sym_141.aux_lem_27838 P (D P)).some
  have hm : Z.M.aux_sym_127 = 1 := Z.auxDef_8100.mass
  exact ⟨{ Z.auxDef_8100 with
    prod := Z.prod
    dense := fun ι _ S ε hε => by
      have h : S ∈ Z.M.aux_sym_995 (aux_decl_694 aux_sym_1917.AuxNs392 Z.F) ι := (Z.gen ι).symm ▸ Set.mem_univ S
      exact h ε hε
    pl := fun ℓ => (D ℓ).aux_sym_6286.aux_sym_195 hm
    fld_550 := fun _ => rfl
    aux_sym_3447 := fun ℓ => aux_sym_142.aux_sym_141.aux_lem_13515 ℓ.2 (D ℓ)
    aux_sym_2528 := fun ℓ => (D ℓ).aux_sym_6286.aux_sym_2528
    fld_2772 := fun _ _ => rfl
    fld_288 := fun ℓ _ _ S => (D ℓ).aux_sym_6286.pure S
    fld_2377 := fun ℓ _ _ _ _ => (D ℓ).aux_sym_6286.aux_sym_6126
    aux_sym_4424 := fun ℓ _ _ _ _ => (D ℓ).aux_sym_6286.comap
    aux_sym_6195 := fun ℓ _ _ _ _ => (D ℓ).aux_sym_6286.map
    aux_sym_2198 := fun ℓ => (D ℓ).act
    fld_1185 := fun ℓ g ι _ S => aux_sym_142.aux_sym_141.aux_sym_8677 ℓ.2 (D ℓ) g S
    fld_1892 := Z.matrix_log_le_lem_5 D
    res := fun P => (R P).res
    red := fun P => (R P).red
    aux_sym_9838 := fun P => (R P).aux_sym_9838
    aux_sym_4630 := fun P => (R P).aux_sym_4630
    aux_sym_510 := fun P => (R P).aux_sym_510
    aux_sym_1430 := fun P => (R P).aux_sym_1430
    aux_sym_8319 := fun P => (R P).aux_sym_8319 }⟩

theorem aux_nonempty_lem_94 (m : AuxNs400) : Nonempty aux_sym_279 :=
  let ⟨n⟩ := m.prodDef_67.aux_lem_12075
  let ⟨p⟩ := n.aux_nonempty_lem_51
  let ⟨z⟩ := p.aux_nonempty_lem_100
  z.aux_nonempty_lem_70

end aux_sym_4249
