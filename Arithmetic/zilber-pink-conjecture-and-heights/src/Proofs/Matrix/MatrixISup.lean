module
public import Proofs.Submodule.SubmoduleLinearMapAlgHom7
public import Proofs.Polynomial.PolyFinsetCoeffEqZero3

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {O : M.Sub Unit}

namespace AuxStruct56
variable (G : AuxStruct56 M) (h : ∀ i, Stab (G.π i) O)

def aux_decl_310 : AuxStruct56 (aux_sym_10033.aux_sym_273 ⊤ O le_top) where
  π i := algHomDef_176 O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  aux_sym_8686 i j hij := by rw [← map_mul, ← map_zero (algHomDef_176 O)]; exact congrArg _ (Subtype.ext (G.aux_sym_8686 i j hij))
  total := by simp only [aux_eq_lem_3774, ← i_sup_eq_lem_12, G.total, aux_eq_lem_12557]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [aux_eq_lem_3774]; exact aux_le_lem_2337 _) (sq_nonneg _)

theorem aux_eq_lem_8248 (i : ℤ) : (G.aux_decl_310 h).π i = algHomDef_176 O ⟨G.π i, h i⟩ := rfl

theorem aux_eq_lem_3153 (i : ℤ) : (G.aux_decl_310 h).aux_decl_218 i = aux_sym_81 ⊤ O le_top Unit (G.aux_decl_218 i) := by
  show ⨆ l ≥ i, aux_decl_375 (algHomDef_176 O ⟨G.π l, h l⟩) = aux_sym_81 ⊤ O le_top Unit (⨆ l ≥ i, aux_decl_375 (G.π l))
  simp only [aux_eq_lem_3774, i_sup_eq_lem_12]

theorem aux_eq_lem_14640 (i : ℤ) : (G.aux_decl_310 h).aux_sym_117 i = aux_sym_81 ⊤ O le_top Unit (G.aux_sym_117 i) := by
  show ⨆ l < i, aux_decl_375 (algHomDef_176 O ⟨G.π l, h l⟩) = aux_sym_81 ⊤ O le_top Unit (⨆ l < i, aux_decl_375 (G.π l))
  simp only [aux_eq_lem_3774, i_sup_eq_lem_12]

theorem aux_eq_lem_9224 (φ : ℤ → K) (hφ : Stab (G.aux_sym_262 φ) O) : algHomDef_176 O ⟨G.aux_sym_262 φ, hφ⟩ = (G.aux_decl_310 h).aux_sym_262 φ :=
  (G.aux_decl_310 h).aux_eq_lem_1357 fun i => by
    rw [aux_eq_lem_16435, aux_eq_lem_8248, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (G.aux_eq_lem_16435 φ i))

theorem aux_lem_8652 {n : ℕ} (h₁ : G.aux_decl_218 n ≤ O) (h₂ : G.aux_sym_117 (-n) ≤ O) : (G.aux_decl_310 h).AuxNs1071 n := fun i hi => by
  rw [aux_eq_lem_8248]
  exact aux_eq_zero_lem_970 (hi.elim (fun hl => (G.aux_le_lem_8084 hl).trans h₂) fun hg => (G.aux_le_lem_8385 hg).trans h₁)
end AuxStruct56

namespace AuxStruct330
variable {S : AuxStruct330 M} {T : M.Sub Unit}

theorem AuxNs99.aux_lem_17413 (h : S.AuxNs99 T) (α : K) : Stab (S.u α) T :=
  S.aux_lem_11450.aux_sym_472 h.1 (fun l => (h.2 l).1) α

theorem AuxNs99.aux_lem_6788 (h : S.AuxNs99 T) (β : K) : Stab (S.v β) T :=
  S.aux_decl_608.aux_sym_472 h.1 (fun l => (h.2 l).2) β

def aux_decl_310 (S : AuxStruct330 M) (h : S.AuxNs99 O) : AuxStruct330 (aux_sym_10033.aux_sym_273 ⊤ O le_top) where
  toAuxStruct56 := S.toAuxStruct56.aux_decl_310 h.1
  U l := algHomDef_176 O ⟨S.U l, (h.2 l).1⟩
  V l := algHomDef_176 O ⟨S.V l, (h.2 l).2⟩
  u α := algHomDef_176 O ⟨S.u α, h.aux_lem_17413 α⟩
  v β := algHomDef_176 O ⟨S.v β, h.aux_lem_6788 β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  aux_sym_10124 := (congrArg _ (Subtype.ext S.aux_sym_10124)).trans (map_one _)
  aux_sym_6619 i l := by
    simp only [AuxStruct56.aux_eq_lem_8248, ← map_mul]
    exact congrArg _ (Subtype.ext (S.aux_sym_6619 i l))
  fld_1276 i l := by
    simp only [AuxStruct56.aux_eq_lem_8248, ← map_mul]
    exact congrArg _ (Subtype.ext (S.fld_1276 i l))
  fld_1121 α i l := by
    simp only [AuxStruct56.aux_eq_lem_8248, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.fld_1121 α i l))
  aux_sym_8579 α i j hij := by
    simp only [AuxStruct56.aux_eq_lem_8248, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.aux_sym_8579 α i j hij))).trans (map_zero _)
  fld_2204 β i l := by
    simp only [AuxStruct56.aux_eq_lem_8248, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.fld_2204 β i l))
  fld_998 β i j hij := by
    simp only [AuxStruct56.aux_eq_lem_8248, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.fld_998 β i j hij))).trans (map_zero _)
  aux_sym_4792 α β := (congrArg _ (Subtype.ext (S.aux_sym_4792 α β))).trans (map_mul _ _ _)
  fld_991 α β := (congrArg _ (Subtype.ext (S.fld_991 α β))).trans (map_mul _ _ _)
  join i := by
    rw [AuxStruct56.aux_eq_lem_3153, AuxStruct56.aux_eq_lem_14640, aux_eq_lem_9868, aux_eq_lem_9868]
    exact congrArg _ (S.join i)

theorem AuxNs99.aux_decl_310 (h : S.AuxNs99 O) (hT : S.AuxNs99 T) : (S.aux_decl_310 h).AuxNs99 (aux_sym_81 ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.aux_sym_2528 (f := ⟨S.π i, h.1 i⟩) (hT.1 i),
    fun l => ⟨Stab.aux_sym_2528 (f := ⟨S.U l, (h.2 l).1⟩) (hT.2 l).1, Stab.aux_sym_2528 (f := ⟨S.V l, (h.2 l).2⟩) (hT.2 l).2⟩⟩
end AuxStruct330

namespace AuxNs2888
variable (S : AuxNs2888 M) (h : S.AuxNs99 O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def auxDef_13389 : SpecialLinearGroup (Fin 2) K →* subalgebraDef_32 O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (subalgebraDef_32 O) hρ

def aux_decl_310 : AuxNs2888 (aux_sym_10033.aux_sym_273 ⊤ O le_top) where
  toAuxStruct330 := S.toAuxStruct330.aux_decl_310 h
  ρ := ((algHomDef_176 O).toRingHom.toMonoidHom.comp (S.auxDef_13389 hρ)).toHomUnits
  aux_sym_8972 α := congrArg (algHomDef_176 O) (Subtype.ext (S.aux_sym_8972 α))
  aux_sym_6488 β := congrArg (algHomDef_176 O) (Subtype.ext (S.aux_sym_6488 β))
  fld_561 t := (congrArg (algHomDef_176 O) (Subtype.ext (S.fld_561 t))).trans
    (S.toAuxStruct56.aux_eq_lem_9224 h.1 _ (S.fld_561 t ▸ hρ (auxDef_11672 t)))

theorem aux_eq_lem_4856 (s : OnePoint K) : (S.aux_decl_310 h hρ).aux_sym_1808 s = aux_decl_647 ⊤ O le_top (S.aux_sym_1808 s) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  show (aux_decl_795 _ _).step a = aux_sym_81 ⊤ O le_top Unit ((aux_decl_795 _ _).step a)
  rw [aux_eq_lem_7525, aux_eq_lem_7525, AuxStruct56.aux_eq_lem_7741, AuxStruct56.aux_eq_lem_7741]
  show Sub.linearMapDef_4 (algHomDef_176 O (S.auxDef_13389 hρ (auxDef_7944 s))) ((S.toAuxStruct56.aux_decl_310 h.1).aux_decl_218 _) = _
  rw [AuxStruct56.aux_eq_lem_3153, aux_eq_lem_9868]
  rfl
end AuxNs2888
end aux_sym_4249.aux_sym_1256
