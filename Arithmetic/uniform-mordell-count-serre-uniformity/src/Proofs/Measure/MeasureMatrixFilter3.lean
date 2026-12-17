module

public import Proofs.Measure.MeasureFilterEnnrealEq6
import Proofs.Matrix.MatrixSubmoduleEnnrealEq4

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
theorem aux_mem_lem_1972 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : MatrixSubmoduleComapStruct R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.aux_sym_995 𝒰 ι} :=
  (aux_lem_20279 (AuxStruct26.aux_lem_30905 𝒰)).aux_lem_21384
def auxDef_9487 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : AuxStruct26.{u} R :=
  AuxStruct26.aux_decl_157 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.aux_sym_995 𝒰 ι}) (aux_mem_lem_1972 M 𝒰)
theorem aux_lem_14917 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) :
    MatrixEnnrealNnrealStruct (auxDef_9487 M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  aux_lem_20702 (aux_lem_20279 (AuxStruct26.aux_lem_30905 𝒰))
theorem aux_lem_32449 (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : AuxStruct279
    (AuxStruct318.aux_decl_157 (auxDef_9487 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (aux_lem_14917 M 𝒰)) :=
  aux_lem_4779 (aux_lem_20279 (AuxStruct26.aux_lem_30905 𝒰)) fun _ _ => (AuxStruct315.aux_eq_lem_13020 _).le
def gen (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) : aux_sym_3844.{u} R := aux_sym_3844.aux_decl_157
  (AuxStruct318.aux_decl_157 (auxDef_9487 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (aux_lem_14917 M 𝒰))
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
theorem aux_lem_20558 : AuxNs2400 (M.auxDef_11972 𝒰) := fun _ _ _ => rfl
theorem aux_sym_7752 {A : M.Sub ι} (h : AuxStruct26.AuxNs457 𝒰 ι A) : A ∈ M.aux_sym_995 𝒰 ι := AuxStruct315.aux_subset_lem_206 _ h
theorem aux_sym_2990 : Set.range ((M.auxDef_11972 𝒰).app ι) = M.aux_sym_995 𝒰 ι :=
  (aux_lem_20279 (AuxStruct26.aux_lem_30905 𝒰)).aux_eq_lem_222
private theorem aux_eq_lem_7492 : ∀ U ∈ 𝒰, ∃ V ∈ (M.auxDef_11972 𝒰).app Unit ⁻¹' 𝒰, (M.auxDef_11972 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := aux_sym_2990.ge (aux_sym_7752 (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem aux_eq_lem_15176 : (M.gen 𝒰).aux_sym_995 ((M.auxDef_11972 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := aux_sym_2990.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.auxDef_11972 𝒰).aux_lem_5379 aux_eq_lem_7492 hB
    exact ⟨B', hB', by rwa [aux_lem_20558.aux_decl_247] at d⟩
theorem aux_sym_995.aux_decl_184 : AuxStruct315.aux_decl_224 (M.aux_sym_995 𝒰 ι) ⊆ M.aux_sym_995 𝒰 ι := (AuxStruct315.aux_eq_lem_13020 _).le
theorem aux_sym_995.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.aux_sym_995 𝒱 Unit) : M.aux_sym_995 𝒰 ι ⊆ M.aux_sym_995 𝒱 ι := fun _ hA =>
  aux_sym_995.aux_decl_184 fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (aux_lem_20279 (AuxStruct26.aux_lem_30905 𝒱)).aux_lem_21610 h hB, d⟩
theorem aux_sym_995.aux_sym_387 {N : aux_sym_3844.{u} R} {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : AuxNs2400 φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.aux_sym_995 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.aux_sym_995 𝒰 ι) : φ.app ι A ∈ N.aux_sym_995 𝒱 ι :=
  aux_sym_995.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.aux_sym_133 (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.aux_decl_247 A B).trans_lt d⟩
theorem aux_sym_995.aux_eq_lem_6709 {N : aux_sym_3844.{u} R} {φ ψ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : AuxNs2400 φ) (hψ : AuxNs2400 ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.aux_sym_995 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine AuxStruct315.aux_eq_lem_553 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have aux_sym_9805 := AuxStruct315.aux_le_lem_7107 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.aux_decl_247, φ.aux_eq_lem_9532 h hB, hψ.aux_decl_247, AuxStruct315.aux_eq_lem_10867 B] at aux_sym_9805
  linarith
theorem aux_eq_lem_15461 :
    Set.range (aux_decl_926 (M.auxDef_11972 𝒰) (aux_lem_20558 Unit)) = {y | ∀ a, y.step a ∈ M.aux_sym_995 𝒰 Unit} := by
  rw [← aux_sym_2990]
  exact aux_sym_6440.aux_eq_lem_11077 _ (aux_lem_20558 Unit) (M.auxDef_11972 𝒰).aux_eq_lem_15408 (M.auxDef_11972 𝒰).aux_eq_lem_2067
theorem AuxStruct247.aux_lem_7490 {G : Type} [Group G] (a : AuxStruct247 G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.aux_sym_995 𝒰 Unit) :
    ∃ b : AuxStruct247 G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.auxDef_11972 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.auxDef_11972 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toAuxStruct26.Hom (M.gen 𝒰).toAuxStruct26 := fun g =>
    (aux_lem_20279 (AuxStruct26.aux_lem_30905 𝒰)).lift ((a.hom g).comp (M.auxDef_11972 𝒰)) fun _ _ A =>
      aux_sym_995.aux_sym_387 (a.aux_lem_29522 g) (h g) (aux_sym_2990.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.auxDef_11972 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.auxDef_11972 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => aux_lem_20558.aux_injective_lem_2 ?_, fun g g' ι _ A => aux_lem_20558.aux_injective_lem_2 ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← aux_lem_20558, hb, a.aux_sym_6360, aux_lem_20558]
end Gen
theorem aux_lem_83 {T : Type} (M N : aux_sym_3844.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (U (a i))) =
      aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toAuxStruct26.Hom N.toAuxStruct26, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A :=
  aux_eq_lem_14672 hU hV h hgen
theorem aux_eq_lem_6935 {M N : aux_sym_3844.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 𝒰 ι = Set.univ)
    {φ ψ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : AuxNs2400 φ) (hψ : AuxNs2400 ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := AuxStruct26.Hom.ext fun ι _ _ => aux_sym_995.aux_eq_lem_6709 hφ hψ h (by rw [hgen]; trivial)
theorem aux_lem_23046 {T G : Type} [Group G] [MulAction G T] (M : aux_sym_3844.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) ((a i).elim ⊤ U)) =
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : AuxStruct247 G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (aux_sym_995.mono (Set.range_subset_iff.2 fun j =>
      aux_sym_7752 (.gen ⟨some j, rfl⟩))))
  choose φ hφ aux_sym_10934 using fun g : G => aux_lem_83 M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = AuxStruct26.Hom.aux_decl_6 _ := aux_eq_lem_6935 hgen (aux_sym_10934 1) (AuxNs2400.aux_decl_6 M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, AuxStruct26.Hom.aux_sym_300])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    aux_eq_lem_6935 hgen (aux_sym_10934 _) (AuxNs2400.comp (aux_sym_10934 g') (aux_sym_10934 g))
      (Set.forall_mem_range.2 fun j => by rw [AuxStruct26.Hom.aux_sym_88, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, AuxStruct26.Hom.aux_sym_300], fun _ _ _ _ _ => by rw [mul, AuxStruct26.Hom.aux_sym_88]⟩, aux_sym_10934⟩, app⟩
end aux_sym_3844

end aux_sym_4249
