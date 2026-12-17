module
public import Proofs.Matrix.MatrixSubmoduleIdealEq3

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_9833.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]


namespace MatrixIdealNs2

variable {B : AuxNs281 𝔽 O M P 𝔓}

def comapDef_12 (l : AuxNs3803 B) : MatrixAlgHomNs2.Lift B.T O where
  M := l.N
  above := l.above
  range := l.range
  aux_sym_6360 := l.aux_sym_6360
  map t X := by
    have h := l.map (toAuxStruct4 t) X
    have h2 : B.aux_decl_385 (toAuxStruct4 t) (l.above X) = (l.above X).map t := by
      unfold AuxNs281.aux_decl_385; rw [B.iso_map, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h
  comap t X := by
    have h := l.comap (toAuxStruct4 t) X
    have h2 : B.aux_sym_1175 (toAuxStruct4 t) (l.above X) = (l.above X).aux_sym_254 t := by
      unfold AuxNs281.aux_sym_1175; rw [B.matrix_fld_19, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h

theorem aux_eq_lem_13780 (l : AuxNs3803 B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    ∃ X : l.N.Sub κ, l.above X = B.T.aux_sym_3054 1 (B.aux_sym_2528 S) := by
  have hp := (B.fld_288 S).1
  exact (l.range _).2 ⟨MatrixAlgHomNs2.aux_mem_lem_1058 hp.1, le_sup_right, MatrixAlgHomNs2.aux_lem_28334 hp.2.1⟩

def aux_decl_342 (l : AuxNs3803 B) {κ : Type} [Fintype κ] (S : M.Sub κ) : l.N.Sub κ :=
  Classical.choose (aux_eq_lem_13780 l S)

theorem aux_eq_lem_14005 (l : AuxNs3803 B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    l.above (aux_decl_342 l S) = B.T.aux_sym_3054 1 (B.aux_sym_2528 S) :=
  Classical.choose_spec (aux_eq_lem_13780 l S)

theorem aux_eq_lem_7908 (l : AuxNs3803 B) {κ : Type} [Fintype κ] {S : M.Sub κ} {X : l.N.Sub κ}
    (h : l.above X = B.T.aux_sym_3054 1 (B.aux_sym_2528 S)) : aux_decl_342 l S = X :=
  l.above.injective ((aux_eq_lem_14005 l S).trans h.symm)

theorem aux_mono_lem_113 (l : AuxNs3803 B) {κ : Type} [Fintype κ] : Monotone (aux_decl_342 l (κ := κ)) := by
  intro S S' h
  rw [← l.above.le_iff_le, aux_eq_lem_14005, aux_eq_lem_14005]
  exact sup_le_sup_right (B.aux_sym_2528.monotone h) _

theorem aux_eq_lem_2697 {κ : Type} [Fintype κ] (A : B.T.Sub κ) : B.T.aux_sym_332 (B.T.aux_sym_3054 1 A) = B.T.aux_sym_332 A := by
  unfold aux_sym_223.aux_sym_332 aux_sym_223.aux_sym_3054
  rw [AuxStruct318.aux_eq_lem_15046]

theorem ennreal_eq_lem_31 {R' : Type} [CommRing R'] {N : aux_sym_3844.{0} R'} {κ : Type} [Fintype κ] (X Y : N.Sub κ) :
    N.rel X Y = ENNReal.ofReal (aux_sym_3844.aux_sym_6360 (X ⊔ Y) - aux_sym_3844.aux_sym_6360 Y) := by
  rw [aux_sym_3844.ennreal_eq_lem_27, AuxStruct315.aux_eq_lem_12754, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]

theorem aux_eq_lem_8042 (l : AuxNs3803 B) {κ : Type} [Fintype κ] (X Y : l.N.Sub κ) :
    l.N.rel X Y = B.T.rel (l.above X) (l.above Y) := by
  have hs : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := (comapDef_12 l).aux_eq_lem_13751 X Y
  have hY : MatrixAlgHomNs2.low B.T κ ≤ l.above Y := (comapDef_12 l).aux_sym_7602 Y
  have h_step_21165 : l.above X ≤ B.T.o.pow κ := (comapDef_12 l).aux_le_lem_7226 X
  have h_step_52802 : l.above Y ≤ B.T.o.pow κ := (comapDef_12 l).aux_le_lem_7226 Y
  have hXY : l.above Y ≤ l.above X ⊔ l.above Y := le_sup_right
  have aux_sym_1264 := B.T.rel_add hY hXY
  have hne1 : B.T.rel (l.above X ⊔ l.above Y) (l.above Y) ≠ ⊤ :=
    ne_top_of_le_ne_top (MatrixAlgHomNs2.aux_ne_lem_113 (sup_le h_step_21165 h_step_52802))
      (AuxStruct318.aux_le_lem_9646 _ _ hY)
  have hne2 : B.T.rel (l.above Y) (MatrixAlgHomNs2.low B.T κ) ≠ ⊤ :=
    MatrixAlgHomNs2.aux_ne_lem_113 h_step_52802
  rw [ennreal_eq_lem_31, l.aux_sym_6360, l.aux_sym_6360, hs]
  unfold aux_sym_223.aux_sym_332
  change ENNReal.ofReal ((B.T.rel (l.above X ⊔ l.above Y) (MatrixAlgHomNs2.low B.T κ)).toReal -
    (B.T.rel (l.above Y) (MatrixAlgHomNs2.low B.T κ)).toReal) = _
  rw [aux_sym_1264, ENNReal.toReal_add hne1 hne2, add_sub_cancel_right, ENNReal.ofReal_toReal hne1, AuxStruct318.aux_eq_lem_15046]

theorem aux_eq_lem_13280 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {N₁ : aux_sym_3844.{0} R₁} {N₂ : aux_sym_3844.{0} R₂}
    {κ : Type} [Fintype κ] (f : N₁.Sub κ → N₂.Sub κ) (hs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (hl : ∀ X, aux_sym_3844.aux_sym_6360 (f X) = aux_sym_3844.aux_sym_6360 X) (X Y : N₁.Sub κ) : N₂.rel (f X) (f Y) = N₁.rel X Y := by
  rw [ennreal_eq_lem_31, ennreal_eq_lem_31, ← hs, hl, hl]

theorem of_ring_hom_lem_31 (hP : ((P : ℕ) : O) ∈ 𝔓) [𝔓.IsMaximal] (ι' : O ⧸ 𝔓 →+* aux_sym_7243 P) :
    @Algebra.IsAlgebraic (O ⧸ 𝔓) (aux_sym_7243 P) _ _ ι'.toAlgebra := by
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Algebra (O ⧸ 𝔓) (aux_sym_7243 P) := ι'.toAlgebra
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : CharP (O ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hP)
  letI := ZMod.algebra (O ⧸ 𝔓) P
  haveI : IsScalarTower (ZMod P) (O ⧸ 𝔓) (aux_sym_7243 P) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod P) (L := O ⧸ 𝔓) (A := aux_sym_7243 P)

theorem aux_eq_lem_10095 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] {N₁ : aux_sym_3844.{0} R₁}
    {N₂ : aux_sym_3844.{0} R₂} (e : aux_sym_3844.AuxNs1824 N₁ N₂) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : N₁.Sub κ)
    (Y : N₁.Sub κ') : e.app _ (X.aux_sym_6126 Y) = (e.app κ X).aux_sym_6126 (e.app κ' Y) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, AuxStruct26.Sub.aux_eq_lem_12568, OrderIso.map_inf, e.matrix_fld_24, e.matrix_fld_24]
  congr 2 <;> ext i j <;> simp [aux_sym_10991]

end MatrixIdealNs2

theorem aux_lem_9818 (B : AuxNs281 𝔽 O M P 𝔓) (ι : O →+* aux_sym_7243 P) (aux_sym_5181 : RingHom.ker ι = 𝔓) [𝔓.IsMaximal]
    (a : B.T.AuxStruct247 Γ) (aux_sym_2996 : aux_sym_3844.AuxStruct247 Γ M)
    (h_step_36098 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), a.app g (B.aux_sym_2528 S) = B.aux_sym_2528 ((aux_sym_2996.hom g).app κ S))
    (aux_sym_9255 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.aux_decl_385 t S) = B.aux_decl_385 t (a.app g S)) :
    ∃ (R : aux_sym_3844.{0} (aux_sym_7243 P)) (Z : aux_sym_5890 B ι R) (aux_sym_6895 : aux_sym_3844.AuxStruct247 Γ R),
      ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), Z.red ((aux_sym_2996.hom g).app κ S) = (aux_sym_6895.hom g).app κ (Z.red S) := by
  classical
  obtain ⟨l⟩ := aux_nonempty_lem_58 B
  obtain ⟨N', ⟨e⟩⟩ := exists_of_matrix_lem_2 (𝔓 := 𝔓) l.N l.aux_decl_178
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hmem : ∀ a ∈ 𝔓, ι a = 0 := fun a ha => by rw [← RingHom.mem_ker, aux_sym_5181]; exact ha
  let ι' : O ⧸ 𝔓 →+* aux_sym_7243 P := Ideal.Quotient.lift 𝔓 ι hmem
  letI : Algebra (O ⧸ 𝔓) (aux_sym_7243 P) := ι'.toAlgebra
  have hP : ((P : ℕ) : O) ∈ 𝔓 := aux_sym_5181 ▸ aux_sym_9833.Field.ring_hom_mem_lem_6 ι
  haveI : Algebra.IsAlgebraic (O ⧸ 𝔓) (aux_sym_7243 P) := MatrixIdealNs2.of_ring_hom_lem_31 hP ι'
  obtain ⟨R, ⟨aux_sym_10091⟩⟩ := aux_sym_3844.aux_exists_lem_199 (K := O ⧸ 𝔓) (K' := aux_sym_7243 P) N'
  obtain ⟨aux_sym_5446, haN⟩ := l.aux_lem_23046 a aux_sym_9255
  obtain ⟨h_step_2399, h_step_48180⟩ := aux_eq_lem_16127 e aux_sym_5446
  obtain ⟨aux_sym_6895, h_step_19706⟩ := aux_sym_10091.aux_lem_23046 h_step_2399
  have hcomp : ∀ {κ κ' : Type} (t : Matrix κ' κ O),
      (t.map (algebraMap O (O ⧸ 𝔓))).map (algebraMap (O ⧸ 𝔓) (aux_sym_7243 P)) = t.map ι := by
    intro κ κ' t
    rw [Matrix.map_map]
    congr 1
  have h_step_52927 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A C : B.T.Sub κ),
      B.aux_decl_385 t (A ⊔ C) = B.aux_decl_385 t A ⊔ B.aux_decl_385 t C := by
    intro κ κ' _ _ t A C
    unfold AuxNs281.aux_decl_385
    rw [OrderIso.map_sup, AuxStruct26.Sub.of_matrix_lem_4, OrderIso.map_sup]
  have h_step_35567 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      B.aux_decl_385 t (MatrixAlgHomNs2.low B.T κ) ≤ MatrixAlgHomNs2.low B.T κ' := by
    intro κ κ' _ _ t
    have h := l.map t ⊥
    have hb : ∀ {μ : Type} [Fintype μ], l.above (⊥ : l.N.Sub μ) = MatrixAlgHomNs2.low B.T μ :=
      fun {μ} _ => (MatrixIdealNs2.comapDef_12 l).aux_eq_lem_9106
    rw [AuxStruct26.Sub.eq_of_matrix_lem_14, hb, hb] at h
    exact h ▸ le_sup_left
  have h_step_51849 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      l.above ((MatrixIdealNs2.aux_decl_342 l S).map t) = B.aux_decl_385 t (B.aux_sym_2528 S) ⊔ MatrixAlgHomNs2.low B.T κ' := by
    intro κ κ' _ _ t S
    rw [l.map, MatrixIdealNs2.aux_eq_lem_14005]
    change B.aux_decl_385 t (B.aux_sym_2528 S ⊔ MatrixAlgHomNs2.low B.T κ) ⊔ _ = _
    rw [h_step_52927, sup_assoc, sup_eq_right.2 (h_step_35567 t)]
  have h_step_18960 : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), aux_sym_3844.aux_sym_6360 (aux_sym_10091.app κ (e.app κ X)) = aux_sym_3844.aux_sym_6360 X :=
    fun X => by rw [aux_sym_10091.fld_2093, e.fld_2093]
  have hR : R.aux_sym_127 = 1 := by
    have h1 : aux_sym_10091.app Unit (e.app Unit (⊤ : l.N.Sub Unit)) = ⊤ := by
      rw [OrderIso.map_top]; exact (aux_sym_10091.app Unit).map_top'
    have h2 := h_step_18960 (⊤ : l.N.Sub Unit)
    rw [h1] at h2
    unfold aux_sym_3844.aux_sym_127
    rw [h2]
    exact l.aux_sym_127
  let red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toAuxStruct26.Sub κ := fun {κ} _ =>
    ⟨fun S => aux_sym_10091.app κ (e.app κ (MatrixIdealNs2.aux_decl_342 l S)),
      fun S S' h => OrderHomClass.mono (aux_sym_10091.app κ) ((e.app κ).monotone (MatrixIdealNs2.aux_mono_lem_113 l h))⟩
  have h_step_23599 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), red S = aux_sym_10091.app κ (e.app κ (MatrixIdealNs2.aux_decl_342 l S)) :=
    fun _ => rfl
  have h_step_27046 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      (red S).map (t.map ι) = aux_sym_10091.app κ' (e.app κ' ((MatrixIdealNs2.aux_decl_342 l S).map t)) := by
    intro κ κ' _ _ t S
    rw [e.aux_sym_2216, aux_sym_10091.aux_sym_2216, hcomp, h_step_23599]
  have h_step_30405 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), aux_sym_3844.aux_sym_6360 (M := R) (red S) = aux_sym_3844.aux_sym_6360 S := by
    intro κ _ S
    rw [h_step_23599, h_step_18960, l.aux_sym_6360, MatrixIdealNs2.aux_eq_lem_14005, MatrixIdealNs2.aux_eq_lem_2697, (B.fld_288 S).2]
  refine ⟨R,
    { ker := aux_sym_5181
      fld_2877 := hR
      red := red
      aux_sym_9838 := h_step_30405
      aux_sym_8649 := ?_
      aux_sym_1430 := ?_
      aux_sym_8319 := ?_
      matrix_fld_20 := ?_
      matrix_fld_26 := ?_ }, aux_sym_6895, ?_⟩
  · by_contra h
    have hlt := aux_sym_3844.aux_sym_4351 (M := R) (lt_of_le_of_ne le_top h)
    rw [h_step_30405] at hlt
    have h1 : aux_sym_3844.aux_sym_6360 (⊤ : M.Sub Unit) = 1 := B.aux_sym_1852
    have h2 : aux_sym_3844.aux_sym_6360 (⊤ : R.Sub Unit) = 1 := hR
    linarith
  · intro κ κ' _ _ S S'
    rw [h_step_23599, h_step_23599, h_step_23599, ← aux_sym_10091.aux_eq_lem_1614, ← MatrixIdealNs2.aux_eq_lem_10095]
    congr 2
    apply MatrixIdealNs2.aux_eq_lem_7908
    have ho : l.above (AuxStruct26.Sub.aux_sym_6126 (MatrixIdealNs2.aux_decl_342 l S) (MatrixIdealNs2.aux_decl_342 l S')) =
        (l.above (MatrixIdealNs2.aux_decl_342 l S)).aux_sym_6126 (l.above (MatrixIdealNs2.aux_decl_342 l S')) :=
      (MatrixIdealNs2.comapDef_12 l).aux_eq_lem_1281 _ _
    have hw : B.T.aux_sym_3054 1 ((B.aux_sym_2528 S).aux_sym_6126 (B.aux_sym_2528 S')) =
        (B.T.aux_sym_3054 1 (B.aux_sym_2528 S)).aux_sym_6126 (B.T.aux_sym_3054 1 (B.aux_sym_2528 S')) := by
      show _ ⊔ MatrixAlgHomNs2.low B.T (κ ⊕ κ') = (_ ⊔ MatrixAlgHomNs2.low B.T κ).aux_sym_6126 (_ ⊔ MatrixAlgHomNs2.low B.T κ')
      rw [MatrixAlgHomNs2.aux_eq_lem_8350, AuxStruct26.Sub.aux_eq_lem_4716]
    rw [ho, MatrixIdealNs2.aux_eq_lem_14005, MatrixIdealNs2.aux_eq_lem_14005,
      ← hw, B.fld_2377]
  · intro κ κ' _ _ t S
    rw [h_step_27046, h_step_23599]
    refine OrderHomClass.mono (aux_sym_10091.app κ') ((e.app κ').monotone ?_)
    rw [← l.above.le_iff_le, h_step_51849, MatrixIdealNs2.aux_eq_lem_14005]
    exact sup_le_sup_right (B.aux_sym_6195 t S) _
  · intro κ κ' _ _ t S
    rw [h_step_27046, h_step_23599]
    rw [MatrixIdealNs2.aux_eq_lem_13280 (fun X => aux_sym_10091.app κ' (e.app κ' X))
      (fun X Y => by rw [OrderIso.map_sup]; exact (aux_sym_10091.app κ').map_sup' _ _) h_step_18960, MatrixIdealNs2.aux_eq_lem_8042, h_step_51849, MatrixIdealNs2.aux_eq_lem_14005]
    exact AuxStruct318.aux_le_lem_7067 _ _ _ _
  · intro κ κ' _ _ t S
    rw [h_step_27046, h_step_18960, l.aux_sym_6360, h_step_51849]
    exact MatrixIdealNs2.aux_eq_lem_2697 _
  · intro g κ _ S
    change aux_sym_10091.app κ (e.app κ (MatrixIdealNs2.aux_decl_342 l ((aux_sym_2996.hom g).app κ S))) =
      (aux_sym_6895.hom g).app κ (aux_sym_10091.app κ (e.app κ (MatrixIdealNs2.aux_decl_342 l S)))
    have hx : MatrixIdealNs2.aux_decl_342 l ((aux_sym_2996.hom g).app κ S) = (aux_sym_5446.hom g).app κ (MatrixIdealNs2.aux_decl_342 l S) := by
      apply MatrixIdealNs2.aux_eq_lem_7908
      rw [haN, MatrixIdealNs2.aux_eq_lem_14005]
      change a.app g (B.aux_sym_2528 S ⊔ MatrixAlgHomNs2.low B.T κ) = B.aux_sym_2528 _ ⊔ MatrixAlgHomNs2.low B.T κ
      rw [a.sup g _ (B.fld_288 S).1.1 _ MatrixAlgHomNs2.aux_mem_lem_1745, h_step_36098, a.aux_eq_lem_2090]
    rw [hx, h_step_48180, h_step_19706]

end aux_sym_10207.AuxNs1824
