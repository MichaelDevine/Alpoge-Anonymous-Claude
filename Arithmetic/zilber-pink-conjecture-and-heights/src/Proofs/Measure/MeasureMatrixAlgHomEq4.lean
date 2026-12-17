module

public import Proofs.Measure.MeasureFilterContinuousExists2
public import Proofs.IntermediateField.IntermediateFieldMatrixFinrankEq3
import Proofs.Measure.MeasureMatrixPrimeEq3
import Proofs.Measure.MeasureMatrixFilter12
import Proofs.Measure.MeasureMatrixZmod21

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

section h_step_5123
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem alg_hom_eq_of_matrix_lem_15 {ι κ : Type} (t : Matrix κ ι ℤ) : (aux_sym_9362 K t).map (algebraMap K K') = aux_sym_9362 K' t := by
  ext k i
  simp

namespace aux_sym_3844.BaseChange
variable {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N) {ι : Type} [Fintype ι]

private def aux_sym_61 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem aux_eq_lem_16469 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [ennreal_eq_lem_27, AuxStruct315.rel, aux_eq_lem_4150, ← InfHomClass.map_inf, B.fld_2093]
end aux_sym_3844.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem AuxStruct53.aux_lem_28839 (A : AuxStruct53 K) {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange A.M N)
    {b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.AuxNs293 N (B.aux_sym_61 Unit) b where
  aux_sym_6360 := B.fld_2093 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.fld_2093 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id


end h_step_5123

theorem AuxNs353.matrix_eq_of_zmod_prime_lem (P : Nat.Primes) [Fact P.1.Prime] {A : AuxStruct53 ℚ} {T : aux_sym_223} {b : AuxNs3899 A.M T}
    (r : AuxNs353 A b (ZMod P.1)) : ∃ r' : AuxNs353 A b (aux_sym_7243 P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (aux_sym_7243 P)) (S : A.M.Sub κ),
      aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.aux_exists_lem_199 (K' := aux_sym_7243 P)
  obtain ⟨a, ha⟩ := B.aux_lem_23046 ⟨r.res.act, r.res.fld_1840⟩
  refine ⟨{ res := (r.res.aux_lem_28839 B fun g => ha g Unit).aux_decl_200
            red := (B.aux_sym_61 _).comp r.red
            aux_sym_9838 := fun S => (B.fld_2093 _ _).trans (r.aux_sym_9838 S)
            aux_sym_4630 := fun x c hx => congrArg (B.app Unit) (r.aux_sym_4630 x c hx)
            aux_sym_510 := fun g ι _ S => (congrArg (B.app ι) (r.aux_sym_510 g ι S)).trans (ha g ι _).symm
            aux_sym_1430 := fun S S' => (congrArg (B.app _) (r.aux_sym_1430 S S')).trans (B.aux_eq_lem_1614 _ _)
            aux_sym_8319 := fun t S => ?_ }, fun t S => B.eq_of_matrix_zmod_lem_36 P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.aux_sym_8319 t S
  have e := B.aux_sym_2216 (aux_sym_9362 (ZMod P.1) t) (r.red S)
  rw [alg_hom_eq_of_matrix_lem_15] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.aux_eq_lem_16469 _ _).trans_le rel)⟩

theorem aux_sym_142.matrix_eq_lem_281 (Z : aux_sym_142) : ∃ A : aux_sym_279,
    (∀ ℓ : Nat.Primes, ∀ U ∈ A.aux_decl_72, ∀ U' ∈ A.aux_decl_72, A.aux_sym_2528 ℓ (U ⊔ U') = A.aux_sym_2528 ℓ U ⊔ A.aux_sym_2528 ℓ U') ∧
    ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (aux_sym_7243 P)) (S : A.M.Sub κ),
      aux_sym_3844.aux_sym_6360 ((A.red P S).map (t.map (· ^ (P : ℕ)))) = aux_sym_3844.aux_sym_6360 ((A.red P S).map t) := by
  have D : ∀ ℓ : Nat.Primes, Z.aux_sym_141 ℓ := fun ℓ => (Z.aux_sym_4632 ℓ.2).some
  have ex : ∀ P : Nat.Primes, ∃ r' : AuxNs353 Z.auxDef_8100 (D P).aux_sym_6286 (aux_sym_7243 P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (aux_sym_7243 P)) (S : Z.auxDef_8100.M.Sub κ),
      aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map t) :=
    fun P => haveI : Fact P.1.Prime := ⟨P.2⟩; AuxNs353.matrix_eq_of_zmod_prime_lem P (D P).zmod_nonempty_lem.some
  choose r hr using ex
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
    aux_sym_8319 := fun P => (r P).aux_sym_8319 }, ?_, fun P _ _ _ _ t S => hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact aux_sym_142.aux_sym_141.aux_lem_32992 ℓ.2 (D ℓ) hx hx' a a'

end aux_sym_4249
