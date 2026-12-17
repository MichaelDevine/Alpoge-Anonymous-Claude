module

public import Proofs.Measure.MeasureFilterEnnrealEq11
import Proofs.Matrix.MatrixEnnrealOptionEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R]
def aux_sym_995 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, AuxStruct26.AuxNs457 𝒰 ι B ∧ AuxStruct315.aux_decl_247 A B < ε}

private theorem aux_sym_2215 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) :
    AuxStruct26.AuxNs1105 (M := M.toAuxStruct26) fun ι _ => M.aux_sym_995 𝒰 ι :=
  aux_lem_20279 (AuxStruct26.aux_lem_30905 𝒰)

theorem aux_mem_lem_1972 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : MatrixSubmoduleComapStruct R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.aux_sym_995 𝒰 ι} :=
  (aux_sym_2215 M 𝒰).aux_lem_21384
def auxDef_9487 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : AuxStruct26.{u} R :=
  AuxStruct26.aux_decl_157 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.aux_sym_995 𝒰 ι})
    (aux_mem_lem_1972 M 𝒰)
theorem aux_lem_14917 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) :
    MatrixEnnrealNnrealStruct (auxDef_9487 M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  aux_lem_20702 (aux_sym_2215 M 𝒰)
theorem aux_lem_32449 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : AuxStruct279
    (AuxStruct318.aux_decl_157 (auxDef_9487 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
      (aux_lem_14917 M 𝒰)) :=
  aux_lem_4779 (aux_sym_2215 M 𝒰) fun _ _ => (AuxStruct315.aux_eq_lem_13020 _).subset
def gen (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : aux_sym_3844.{u} R := aux_sym_3844.aux_decl_157
  (AuxStruct318.aux_decl_157 (auxDef_9487 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
    (aux_lem_14917 M 𝒰))
  (aux_lem_32449 M 𝒰)
def auxDef_11972 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toAuxStruct26.Hom M.toAuxStruct26 where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  aux_sym_2216 _ _ := rfl
  matrix_fld_24 _ _ := rfl
section Gen
variable {M : aux_sym_3844.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_lem_20558 : AuxNs2400 (M.auxDef_11972 𝒰) := aux_lem_7596 fun _ _ _ _ => rfl
theorem aux_sym_7752 {A : M.Sub ι} (h : AuxStruct26.AuxNs457 𝒰 ι A) : A ∈ M.aux_sym_995 𝒰 ι :=
  AuxStruct315.aux_subset_lem_206 _ h
theorem aux_sym_2990 : Set.range ((M.auxDef_11972 𝒰).app ι) = M.aux_sym_995 𝒰 ι := (aux_sym_2215 M 𝒰).aux_eq_lem_222
private theorem aux_eq_lem_7492 :
    ∀ U ∈ 𝒰, ∃ V ∈ (M.auxDef_11972 𝒰).app Unit ⁻¹' 𝒰, (M.auxDef_11972 𝒰).app Unit V = U := fun _ hU =>
  let ⟨V, hV⟩ := aux_sym_2990.symm.subset (aux_sym_7752 (.gen hU))
  ⟨V, show _ ∈ 𝒰 from hV ▸ hU, hV⟩
theorem aux_eq_lem_15176 : (M.gen 𝒰).aux_sym_995 ((M.auxDef_11972 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ := by
  refine Set.eq_univ_of_forall fun A ε hε => ?_
  obtain ⟨B, hB, hd⟩ := aux_sym_2990.subset ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := (M.auxDef_11972 𝒰).aux_lem_5379 aux_eq_lem_7492 hB
  exact ⟨B', hB', by rwa [← aux_lem_20558.aux_decl_247]⟩
theorem aux_sym_995.aux_decl_184 : AuxStruct315.aux_decl_224 (M.aux_sym_995 𝒰 ι) ⊆ M.aux_sym_995 𝒰 ι := (AuxStruct315.aux_eq_lem_13020 _).subset

theorem aux_sym_995.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.aux_sym_995 𝒱 Unit) : M.aux_sym_995 𝒰 ι ⊆ M.aux_sym_995 𝒱 ι :=
  fun _ hA => aux_sym_995.aux_decl_184 fun ε hε =>
    let ⟨B, hB, hd⟩ := hA ε hε; ⟨B, (aux_sym_2215 M 𝒱).aux_lem_21610 h hB, hd⟩
theorem aux_sym_995.aux_sym_387 {N : aux_sym_3844.{u} R} {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : AuxNs2400 φ)
    {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.aux_sym_995 𝒱 Unit) {A : M.Sub ι}
    (hA : A ∈ M.aux_sym_995 𝒰 ι) : φ.app ι A ∈ N.aux_sym_995 𝒱 ι := by
  refine aux_sym_995.aux_decl_184 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hA ε hε
  exact ⟨_, (aux_sym_2215 N 𝒱).aux_lem_21610 (Set.image_subset_iff.2 h)
    (φ.aux_sym_133 (𝒱 := φ.app Unit '' 𝒰) (fun U hU => .gen ⟨U, hU, rfl⟩) hB), by rwa [hφ.aux_decl_247]⟩
theorem aux_sym_995.aux_eq_lem_6709 {N : aux_sym_3844.{u} R} {φ ψ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : AuxNs2400 φ) (hψ : AuxNs2400 ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.aux_sym_995 𝒰 ι) :
    φ.app ι A = ψ.app ι A := by
  refine AuxStruct315.aux_eq_lem_553 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have := AuxStruct315.aux_le_lem_7107 (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.aux_decl_247, φ.aux_eq_lem_9532 h hB, hψ.aux_decl_247, AuxStruct315.aux_eq_lem_10867 B A] at this
  linarith
theorem aux_eq_lem_15461 :
    Set.range (aux_decl_926 (M.auxDef_11972 𝒰) (aux_lem_20558 Unit)) = {y | ∀ a, y.step a ∈ M.aux_sym_995 𝒰 Unit} := by
  have hk : AuxNs2400 (M.auxDef_11972 𝒰) := aux_lem_20558
  ext y
  refine ⟨by rintro ⟨x, rfl⟩ a; exact aux_sym_2990.subset ⟨_, rfl⟩, fun hy => ?_⟩
  let s : ℝ → (M.gen 𝒰).Sub Unit := fun a =>
    ⟨(y.step a).1, (AuxStruct26.AuxNs1105.aux_iff_lem_47 (C := fun ι _ => M.aux_sym_995 𝒰 ι) (y.step a)).2 (hy a)⟩
  have aux_sym_6589 : ∀ a, val (s a) = val (y.step a) := fun a => by
    rw [aux_eq_lem_4150, aux_eq_lem_4150, ← hk Unit (s a)]; rfl
  refine ⟨aux_sym_6440.aux_decl_157 s
    { anti := fun a b hab => hk.aux_sym_85.1 (y.anti hab)
      left := fun a => hk.aux_injective_lem_2 (by simp only [hk.i_inf_eq_lem_2]; exact y.left a)
      top := hk.aux_injective_lem_2 (by rw [hk.i_sup_eq_lem_71, AuxStruct26.Hom.aux_eq_lem_15408]; exact y.top)
      bot := hk.aux_injective_lem_2 (by rw [hk.i_inf_eq_lem_2, AuxStruct26.Hom.aux_sym_7875]; exact y.bot)
      integrable_fld := by simpa only [aux_sym_6589] using y.integrable_fld
      integrable_fld_2 := by simpa only [aux_sym_6589, aux_sym_10508, hk.aux_sym_127] using y.integrable_fld_2 }, rfl⟩
theorem AuxStruct247.aux_lem_7490 {G : Type} [Group G] (a : AuxStruct247 G M)
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.aux_sym_995 𝒰 Unit) :
    ∃ b : AuxStruct247 G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.auxDef_11972 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.auxDef_11972 𝒰).app ι A) := by
  have hk : AuxNs2400 (M.auxDef_11972 𝒰) := aux_lem_20558
  let φ : G → (M.gen 𝒰).toAuxStruct26.Hom (M.gen 𝒰).toAuxStruct26 := fun g =>
    (aux_sym_2215 M 𝒰).lift ((a.hom g).comp (M.auxDef_11972 𝒰)) fun ι _ A =>
      aux_sym_995.aux_sym_387 (a.aux_lem_29522 g) (h g) (aux_sym_2990.subset ⟨A, rfl⟩)
  have hφ : ∀ g ι [Fintype ι] A,
      (M.auxDef_11972 𝒰).app ι ((φ g).app ι A) = (a.hom g).app ι ((M.auxDef_11972 𝒰).app ι A) :=
    fun _ _ _ _ => rfl
  exact ⟨⟨⟨φ, fun ι _ A => hk.aux_injective_lem_2 (by rw [hφ, a.one]),
    fun g g' ι _ A => hk.aux_injective_lem_2 (by rw [hφ, a.mul, hφ, hφ])⟩,
    fun g ι _ A => by rw [← hk ι ((φ g).app ι A), hφ, a.aux_sym_6360, hk]⟩, hφ⟩
end Gen
theorem aux_lem_83 {T : Type} (M N : aux_sym_3844.{u} R) (U : Option T → M.Sub Unit)
    (V : Option T → N.Sub Unit) (hU : U none = ⊤) (hV : V none = ⊤)
    (hgen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (U (a i))) =
      aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toAuxStruct26.Hom N.toAuxStruct26, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A :=
  aux_eq_lem_14672 hU hV h hgen
theorem aux_eq_lem_6935 {M N : aux_sym_3844.{u} R} {𝒰 : Set (M.Sub Unit)}
    (hgen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 𝒰 ι = Set.univ)
    {φ ψ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : AuxNs2400 φ) (hψ : AuxNs2400 ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) : φ = ψ :=
  AuxStruct26.Hom.ext fun ι _ A => aux_sym_995.aux_eq_lem_6709 hφ hψ h (by rw [hgen]; exact Set.mem_univ A)
theorem aux_lem_23046 {T G : Type} [Group G] [MulAction G T] (M : aux_sym_3844.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) ((a i).elim ⊤ U)) =
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : AuxStruct247 G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have h_step_41060 : ∀ (ι : Type) [Fintype ι],
      M.aux_sym_995 (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.univ_subset_iff.1 <| hgen ι ▸
      aux_sym_995.mono (by rintro _ ⟨j, rfl⟩; exact aux_sym_7752 (.gen ⟨some j, rfl⟩))
  choose φ h_step_25830 h_step_18507 using fun g : G =>
    aux_lem_83 M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j)) rfl rfl h_step_41060
      (h g)
  have hU : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => h_step_25830 g (some j)
  have e1 : φ 1 = AuxStruct26.Hom.aux_decl_6 M.toAuxStruct26 := aux_eq_lem_6935 hgen (h_step_18507 1) (AuxNs2400.aux_decl_6 M)
    (by rintro _ ⟨j, rfl⟩; rw [hU, one_smul, AuxStruct26.Hom.aux_sym_300])
  have em : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    aux_eq_lem_6935 hgen (h_step_18507 _) (AuxNs2400.comp (h_step_18507 g') (h_step_18507 g))
      (by rintro _ ⟨j, rfl⟩; rw [hU, AuxStruct26.Hom.aux_sym_88, hU, hU, mul_smul])
  exact ⟨⟨⟨φ, fun ι _ A => by rw [e1, AuxStruct26.Hom.aux_sym_300], fun g g' ι _ A => by
    rw [em, AuxStruct26.Hom.aux_sym_88]⟩, h_step_18507⟩, hU⟩
end aux_sym_3844

end aux_sym_4249
