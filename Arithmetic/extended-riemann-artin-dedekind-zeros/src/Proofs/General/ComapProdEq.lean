module

public import Proofs.Measure.MeasureFilterContinuousExists2
import Proofs.Measure.MeasureMatrixPrimeEq3

@[expose] public section

noncomputable section
namespace aux_sym_4249

theorem aux_sym_142.aux_eq_lem_13336 (Z : aux_sym_142) : ∃ A : aux_sym_279, ∀ ℓ : Nat.Primes, ∀ U ∈ A.aux_decl_72, ∀ U' ∈ A.aux_decl_72,
    A.aux_sym_2528 ℓ (U ⊔ U') = A.aux_sym_2528 ℓ U ⊔ A.aux_sym_2528 ℓ U' := by
  have D : ∀ ℓ : Nat.Primes, Z.aux_sym_141 ℓ := fun ℓ => (Z.aux_sym_4632 ℓ.2).some
  have r : ∀ P : Nat.Primes, AuxNs353 Z.auxDef_8100 (D P).aux_sym_6286 (aux_sym_7243 P) :=
    fun P => ((D P).aux_lem_27838 P).some
  refine ⟨{
    toAuxStruct53 := Z.auxDef_8100
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).aux_sym_6286.aux_sym_195 Z.rep.mass
    fld_550 := fun _ => rfl
    aux_sym_3447 := fun ℓ => (D ℓ).aux_lem_13515 ℓ.2
    aux_sym_2528 := fun ℓ => (D ℓ).aux_sym_6286.aux_sym_2528
    fld_2772 := fun _ _ => rfl
    fld_288 := fun ℓ => (D ℓ).aux_sym_6286.pure
    fld_2377 := fun ℓ => (D ℓ).aux_sym_6286.aux_sym_6126
    aux_sym_4424 := fun ℓ => (D ℓ).aux_sym_6286.comap
    aux_sym_6195 := fun ℓ => (D ℓ).aux_sym_6286.map
    aux_sym_2198 := fun ℓ => (D ℓ).act
    fld_1185 := fun ℓ g _ _ S => (D ℓ).aux_sym_8677 ℓ.2 g S
    fld_1892 := Z.matrix_log_le_lem_5 D
    res := fun P => (r P).res
    red := fun P => (r P).red
    aux_sym_9838 := fun P => (r P).aux_sym_9838
    aux_sym_4630 := fun P => (r P).aux_sym_4630
    aux_sym_510 := fun P => (r P).aux_sym_510
    aux_sym_1430 := fun P => (r P).aux_sym_1430
    aux_sym_8319 := fun P => (r P).aux_sym_8319 }, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact aux_sym_142.aux_sym_141.aux_lem_32992 ℓ.2 (D ℓ) hx hx' a a'

end aux_sym_4249
