module
public import Proofs.Matrix.MatrixIdealRingHomDefs

@[expose] public section

noncomputable section
open scoped ENNReal
namespace aux_sym_9833.Field.aux_sym_5890
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem aux_eq_lem_7926 {K : Type} [CommRing K] {N : aux_sym_3844.{0} K} {ρ : Type} [Fintype ρ] {A C : N.Sub ρ}
    (h : A ≤ C) (hl : aux_sym_3844.aux_sym_6360 A = aux_sym_3844.aux_sym_6360 C) : A = C := by
  rcases h.lt_or_eq with hlt | heq
  · exact absurd hl (aux_sym_3844.aux_sym_4351 hlt).ne
  · exact heq

theorem aux_eq_lem_6236 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply aux_eq_lem_7926 le_top
  rw [Z.aux_sym_9838, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, B.aux_sym_1852, Z.fld_2877]

theorem aux_eq_lem_6033 : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply aux_eq_lem_7926 bot_le
  rw [Z.aux_sym_9838, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398]

theorem le_of_matrix_lem_131 (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.aux_sym_254 (toF t)) ≤ (Z.red S).aux_sym_254 (t.map ι) := by
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_7]
  exact (Z.aux_sym_8319 t _).trans (Z.red.monotone (AuxStruct26.Sub.iff_of_matrix_lem_7.2 le_rfl))

theorem aux_eq_lem_7621 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (aux_sym_10033.aux_sym_3244 U) = aux_sym_10033.aux_sym_3244 fun j => Z.red (U j) := by
  classical
  have hle : Z.red (aux_sym_10033.aux_sym_3244 U) ≤ aux_sym_10033.aux_sym_3244 fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let e : Matrix Unit J O := fun _ i => if i = j then 1 else 0
    have hF : (fun (_ : Unit) (i : J) => if i = j then (1 : 𝔽) else 0) = toF e := by
      funext a i
      show (if i = j then (1 : 𝔽) else 0) = algebraMap O 𝔽 (if i = j then 1 else 0)
      split_ifs <;> simp
    have hK : (fun (_ : Unit) (i : J) => if i = j then (1 : aux_sym_7243 P) else 0) = e.map ι := by
      funext a i
      show (if i = j then (1 : aux_sym_7243 P) else 0) = ι (if i = j then 1 else 0)
      split_ifs <;> simp
    have h1 : aux_sym_10033.aux_sym_3244 U ≤ (U j).aux_sym_254 (toF e) := by
      rw [← hF]
      exact iInf_le (fun j' => (U j').aux_sym_254 fun (_ : Unit) (i : J) => if i = j' then (1 : 𝔽) else 0) j
    rw [hK]
    exact (Z.red.monotone h1).trans (le_of_matrix_lem_131 Z e (U j))
  apply aux_eq_lem_7926 hle
  rw [Z.aux_sym_9838, aux_sym_10033.sum_eq_lem_866, aux_sym_10033.sum_eq_lem_866]
  exact Finset.sum_congr rfl fun j _ => (Z.aux_sym_9838 (U j)).symm

end aux_sym_9833.Field.aux_sym_5890
