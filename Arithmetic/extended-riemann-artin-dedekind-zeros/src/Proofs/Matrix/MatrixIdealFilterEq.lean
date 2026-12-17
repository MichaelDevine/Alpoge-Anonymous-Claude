module
public import Proofs.Measure.MeasureIntegrableFilterMono
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Measure.MeasureFilterNnrealDefs2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem aux_eq_lem_7181 {ι : Type} (f : κ → ι) : aux_sym_10991 O f = toAuxStruct4 (aux_sym_10991 ℤ f) := by
  ext k i
  simp [aux_sym_10991, toAuxStruct4, Matrix.map_apply, apply_ite]

theorem aux_lem_12122 (U : B.aux_sym_9743.toAuxStruct26.Sub Unit) : B.iso κ (U.pow κ) = (B.iso Unit U).pow κ := by
  rw [AuxStruct26.Sub.aux_lem_486, AuxStruct26.Sub.aux_lem_486, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, aux_eq_lem_7181, B.matrix_fld_19]

section AuxNs1824

variable {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ)

theorem le_of_matrix_lem_30 {Λ : B.T.Sub Unit} (t : Matrix κ' κ O) : B.iso κ' (((B.iso κ).symm (Λ.pow κ)).map t) ≤ Λ.pow κ' := by
  obtain ⟨U, rfl⟩ := (B.iso Unit).surjective Λ
  rw [← aux_lem_12122 B (κ := κ), ← aux_lem_12122 B (κ := κ'), OrderIso.symm_apply_apply, OrderIso.le_iff_le]
  exact AuxStruct26.Sub.le_of_matrix_lem_94 t U

theorem aux_mono_lem_4 : Monotone fun S : M.Sub κ => auxDef_10758 h (B.aux_sym_2528 S) := fun S S' hle =>
  aux_le_lem_1005 h (B.fld_288 S).1.1 (B.fld_288 S').1.1 (B.aux_sym_2528.monotone hle)

def auxDef_6661 : M.Sub κ →o B.T.Sub κ := ⟨fun S => auxDef_10758 h (B.aux_sym_2528 S), aux_mono_lem_4 B h⟩

theorem aux_eq_lem_8467 (S : M.Sub κ) :
    (B.T.aux_sym_4025 Λ h).AuxNs94 (auxDef_6661 B h S) ∧ (B.T.aux_sym_4025 Λ h).aux_sym_332 (auxDef_6661 B h S) = aux_sym_3844.aux_sym_6360 S := by
  obtain ⟨h1, h2⟩ := aux_eq_lem_14824 h (B.fld_288 S).1
  exact ⟨h1, h2.trans (B.fld_288 S).2⟩

theorem aux_eq_lem_4792 (S : M.Sub κ) (S' : M.Sub κ') :
    auxDef_6661 B h (S.aux_sym_6126 S' : M.Sub (κ ⊕ κ')) = (auxDef_6661 B h S).aux_sym_6126 (auxDef_6661 B h S') := by
  show auxDef_10758 h (B.aux_sym_2528 (S.aux_sym_6126 S')) = (auxDef_10758 h (B.aux_sym_2528 S)).aux_sym_6126 (auxDef_10758 h (B.aux_sym_2528 S'))
  rw [B.fld_2377]
  exact aux_eq_lem_16164 h (B.fld_288 S).1 (B.fld_288 S').1

theorem eq_of_matrix_lem_78 (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    auxDef_6661 B h (S ⊓ S'.aux_sym_254 (toF t)) = auxDef_6661 B h S ⊓ B.iso κ (((B.iso κ').symm (auxDef_6661 B h S')).aux_sym_254 t) := by
  show auxDef_10758 h (B.aux_sym_2528 (S ⊓ S'.aux_sym_254 (toF t))) =
    auxDef_10758 h (B.aux_sym_2528 S) ⊓ B.iso κ (((B.iso κ').symm (auxDef_10758 h (B.aux_sym_2528 S'))).aux_sym_254 t)
  have hC := (B.fld_288 S).1.1
  have hC' := (B.fld_288 S').1.1
  have aux_sym_5150 : Λ.pow κ ≤ B.iso κ (((B.iso κ').symm (Λ.pow κ')).aux_sym_254 t) := by
    rw [← OrderIso.symm_apply_le, ← AuxStruct26.Sub.iff_of_matrix_lem_7, OrderIso.le_symm_apply]
    exact le_of_matrix_lem_30 B t
  simp only [auxDef_10758]
  rw [B.aux_sym_4424, B.matrix_fld_3 _ t _ hC _ hC']
  simp only [InfHomClass.map_inf, AuxStruct26.Sub.eq_of_matrix_lem_9]
  apply le_antisymm
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans aux_sym_5150) (inf_le_right.trans inf_le_right))
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem le_of_matrix_lem_105 (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (auxDef_6661 B h S)).map t) ≤ auxDef_6661 B h (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (auxDef_10758 h (B.aux_sym_2528 S))).map t) ≤ auxDef_10758 h (B.aux_sym_2528 (S.map (toF t)))
  have hC := (B.fld_288 S).1.1
  refine le_inf ?_ ?_
  · refine le_trans ((B.iso κ').monotone (AuxStruct26.Sub.aux_lem_91 t ((B.iso κ).symm.monotone inf_le_left))) ?_
    exact le_of_matrix_lem_30 B t
  · refine le_trans ((B.iso κ').monotone (AuxStruct26.Sub.aux_lem_91 t ((B.iso κ).symm.monotone inf_le_right))) ?_
    rw [← B.aux_sym_7005 _ t _ hC]
    exact (B.T.aux_sym_4375 _ (B.matrix_fld_21 t _ hC) (B.fld_288 _).1.1).mpr (B.aux_sym_6195 t S)

end AuxNs1824

def _root_.aux_sym_9833.Field.AuxNs281.aux_sym_4025 (B : AuxNs281 𝔽 O M P 𝔓) (Λ : B.T.Sub Unit) (h : AuxNs311 B.T Λ) :
    AuxNs281 𝔽 O M P 𝔓 :=
  { B with
    T := B.T.aux_sym_4025 Λ h
    matrix_fld_23 := fun t => le_of_matrix_lem_30 B t
    aux_sym_2528 := auxDef_6661 B h
    fld_288 := aux_eq_lem_8467 B h
    fld_2377 := aux_eq_lem_4792 B h
    aux_sym_4424 := eq_of_matrix_lem_78 B h
    aux_sym_6195 := le_of_matrix_lem_105 B h }

section Comp

variable (φ : M.toAuxStruct26.Hom M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ)

theorem aux_mono_lem_94 : Monotone fun S : M.Sub κ => B.aux_sym_2528 (φ.app κ S) := fun _ _ hle =>
  B.aux_sym_2528.monotone (OrderHomClass.mono (φ.app κ) hle)

def aux_sym_495 : M.Sub κ →o B.T.Sub κ := ⟨fun S => B.aux_sym_2528 (φ.app κ S), aux_mono_lem_94 B φ⟩

include hφ in
theorem aux_eq_lem_13168 (S : M.Sub κ) : B.T.AuxNs94 (aux_sym_495 B φ S) ∧ B.T.aux_sym_332 (aux_sym_495 B φ S) = aux_sym_3844.aux_sym_6360 S :=
  ⟨(B.fld_288 _).1, (B.fld_288 _).2.trans (hφ κ S)⟩

theorem aux_eq_lem_4246 (S : M.Sub κ) (S' : M.Sub κ') :
    aux_sym_495 B φ (S.aux_sym_6126 S' : M.Sub (κ ⊕ κ')) = (aux_sym_495 B φ S).aux_sym_6126 (aux_sym_495 B φ S') := by
  show B.aux_sym_2528 (φ.app _ (S.aux_sym_6126 S')) = (B.aux_sym_2528 (φ.app κ S)).aux_sym_6126 (B.aux_sym_2528 (φ.app κ' S'))
  rw [AuxStruct26.Hom.aux_eq_lem_1614]
  exact B.fld_2377 _ _

theorem eq_of_matrix_lem_749 (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    aux_sym_495 B φ (S ⊓ S'.aux_sym_254 (toF t)) = aux_sym_495 B φ S ⊓ B.iso κ (((B.iso κ').symm (aux_sym_495 B φ S')).aux_sym_254 t) := by
  show B.aux_sym_2528 (φ.app κ (S ⊓ S'.aux_sym_254 (toF t))) =
    B.aux_sym_2528 (φ.app κ S) ⊓ B.iso κ (((B.iso κ').symm (B.aux_sym_2528 (φ.app κ' S'))).aux_sym_254 t)
  rw [InfHomClass.map_inf, φ.matrix_fld_24]
  exact B.aux_sym_4424 t _ _

theorem le_of_matrix_lem_187 (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (aux_sym_495 B φ S)).map t) ≤ aux_sym_495 B φ (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (B.aux_sym_2528 (φ.app κ S))).map t) ≤ B.aux_sym_2528 (φ.app κ' (S.map (toF t)))
  rw [φ.aux_sym_2216]
  exact B.aux_sym_6195 t _

end Comp

def _root_.aux_sym_9833.Field.AuxNs281.comp (B : AuxNs281 𝔽 O M P 𝔓) (φ : M.toAuxStruct26.Hom M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ) :
    AuxNs281 𝔽 O M P 𝔓 :=
  { B with
    aux_sym_2528 := aux_sym_495 B φ
    fld_288 := aux_eq_lem_13168 B φ hφ
    fld_2377 := aux_eq_lem_4246 B φ
    aux_sym_4424 := eq_of_matrix_lem_749 B φ
    aux_sym_6195 := le_of_matrix_lem_187 B φ }

variable (φ : M.toAuxStruct26.Hom M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ)

theorem aux_eq_lem_7737 (y : M.F) (hy : (Set.range y.step).Finite) :
    (B.comp φ hφ).aux_sym_195.fld_2693 y = B.aux_sym_195.fld_2693 (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y) := by
  have hs : (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y).step = φ.app Unit ∘ y.step :=
    funext fun a => aux_sym_3844.aux_eq_lem_13902 _ _ y a
  have hy' : (Set.range (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y).step).Finite := by
    rw [hs, Set.range_comp]
    exact hy.image _
  have h1 := (B.comp φ hφ).aux_sym_195.fld_791 y hy
  have h2 := B.aux_sym_195.fld_791 _ hy'
  simp only [hs, Function.comp_apply] at h2
  exact AuxNs423.ext (Subtype.ext (h1.unique h2))

theorem aux_eq_lem_4356 (y : M.F) :
    (B.comp φ hφ).aux_sym_195.fld_2693 y = B.aux_sym_195.fld_2693 (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y) := by
  have := Continuous.ext_on aux_sym_6440.aux_lem_30340 (B.comp φ hφ).aux_sym_195.continuous_fld
    (B.aux_sym_195.continuous_fld.comp (aux_sym_1256.aux_lem_22905 φ (fun A => hφ Unit A)).continuous)
    (fun y hy => aux_eq_lem_7737 B φ hφ y hy)
  exact congrFun this y

theorem aux_eq_lem_10262 (y : M.F) :
    aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y.aux_sym_2728 = (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y).aux_sym_2728 := by
  apply aux_sym_6440.aux_eq_lem_550 dense_univ
  intro a _
  simp [aux_sym_6440.aux_sym_2728, aux_sym_1256.aux_eq_lem_761]

theorem aux_eq_lem_428 (y : M.F) : (B.comp φ hφ).aux_sym_195.aux_sym_344 y = B.aux_sym_195.aux_sym_344 (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y) := by
  show (B.comp φ hφ).aux_sym_195.fld_2693 y.aux_sym_2728 = B.aux_sym_195.fld_2693 (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y).aux_sym_2728
  rw [aux_eq_lem_4356, aux_eq_lem_10262]

theorem aux_eq_lem_12015 (y : M.F) (n : B.T.toAuxStruct262.X) :
    (B.comp φ hφ).aux_sym_195.b y n = B.aux_sym_195.b (aux_sym_3844.aux_decl_926 φ (fun A => hφ Unit A) y) n := by
  simp only [aux_sym_9762.b, aux_eq_lem_428, aux_sym_3844.aux_sym_10195]
  rfl

end aux_sym_10207.AuxNs1824
