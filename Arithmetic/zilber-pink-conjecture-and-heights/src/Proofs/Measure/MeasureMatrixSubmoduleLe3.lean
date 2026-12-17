module

public import Proofs.Measure.MeasurableMeasureTendstoEq4
public import Proofs.Measure.MeasureMatrixFilter15
public import Proofs.General.AuxModule21
public import Proofs.Measure.MeasurableMeasureIntegrable148

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.aux_le_lem_3456 (f : M.subalgebraDef_25) {A B : M.Sub ι} (h : A ≤ B) : A.linearMapDef_4 f ≤ B.linearMapDef_4 f :=
  Submodule.map_mono (f := LinearMap.compLeft f.1 ι) h

def Sub.AuxNs99 (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem eq_of_matrix_lem_516 (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    aux_sym_47 M.W t (fun i => f (x i)) = fun k => f (aux_sym_47 M.W t x k) := by
  funext k
  simp [aux_sym_9294, map_sum, map_smul]

theorem AuxNs457.aux_sym_940 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.AuxNs99 f)
    {S : M.Sub ι} (hS : AuxNs457 𝒰 ι S) : S.AuxNs99 f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot ι => simp_all [Sub.AuxNs99, Submodule.mem_bot, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, eq_of_matrix_lem_516 f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [eq_of_matrix_lem_516] using hB _ hx

theorem Sub.aux_iff_lem_975 {e : M.subalgebraDef_25} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.linearMapDef_4 e ⊤) ⊔ (S ⊓ Sub.linearMapDef_4 (1 - e) ⊤) ↔ S.AuxNs99 e.1 := by
  rw [← aux_iff_lem_872 he S]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ => hy ▸ h x hx⟩
end AuxStruct26

namespace aux_sym_3844
open aux_sym_10020 AuxStruct26
variable {R : Type} [CommRing R] {M N : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]

theorem aux_eq_lem_2721 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    aux_sym_6360 (S.linearMapDef_4 f : M.Sub Unit) = aux_sym_6360 S := by
  have hk : AuxStruct26.Sub.linearMapComapDef_2 f (⊥ : M.Sub Unit) = ⊥ := by
    ext x
    simp [AuxStruct26.Sub.aux_iff_lem_262, funext_iff, map_eq_zero_iff _ hf, Submodule.mem_bot]
  rw [aux_eq_lem_3533 f S, hk, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

private theorem aux_iff_lem_1142 {f : M.toAuxStruct26.subalgebraDef_25} {φ : M.toAuxStruct26.Hom M.toAuxStruct26} (hφ : AuxNs2400 φ)
    (happ : ∀ A : M.Sub Unit, φ.app Unit A = A.linearMapDef_4 f) (y : M.F) :
    aux_decl_926 φ (hφ Unit) y = y ↔ ∀ a, (y.step a).AuxNs99 f.1 := by
  constructor
  · intro hy a x hx
    rw [← hy, aux_eq_lem_13902, happ]
    exact ⟨x, hx, rfl⟩
  · refine fun H => aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => ?_
    rw [aux_eq_lem_13902, happ]
    exact eq_of_le_of_not_lt (fun _ ⟨x, hx, hy⟩ => hy ▸ H a x hx) fun hlt =>
      (aux_sym_4351 hlt).ne (happ _ ▸ hφ Unit _)

private theorem linear_map_lem_12 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Bijective f.1) :
    M.toAuxStruct26.AuxNs4933 (LinearEquiv.ofBijective f.1 hf).symm.toLinearMap := by
  refine ⟨((AuxStruct26.aux_sym_38 f).aux_sym_254 (aux_sym_10991 R Sum.swap)).1, ((AuxStruct26.aux_sym_38 f).aux_sym_254 (aux_sym_10991 R Sum.swap)).2,
    fun x => ?_⟩
  change aux_sym_47 M.W (aux_sym_10991 R Sum.swap) x ∈ (AuxStruct26.aux_sym_38 f).1 ↔ _
  rw [AuxStruct26.aux_iff_lem_50, aux_eq_lem_8387]
  simp [LinearEquiv.eq_symm_apply, eq_comm]

private def linearMapDef_24 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Bijective f.1) : M.toAuxStruct26.subalgebraDef_25ˣ where
  val := f
  inv := ⟨_, linear_map_lem_12 hf⟩
  val_inv := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).apply_symm_apply)
  inv_val := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).symm_apply_apply)

theorem aux_iff_lem_1623 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧ ∀ y, φ y = y ↔ ∀ a, (y.step a).AuxNs99 f.1 := by
  obtain ⟨φ, hφ, happ⟩ := aux_sym_3844.aux_eq_lem_6104 (linearMapDef_24 hf)
  exact ⟨aux_decl_926 φ (hφ Unit), aux_lem_16599 _ _, aux_iff_lem_1142 hφ (happ Unit)⟩

private theorem aux_lem_2783 {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} {φ : M.toAuxStruct26.Hom N.toAuxStruct26}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : AuxNs457 𝒰 ι S) : AuxNs457 𝒱 ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact AuxNs457.gen (h _ hU)
  | bot κ => exact map_bot (φ.app κ) ▸ AuxNs457.bot κ
  | inf _ _ hA hB => simpa only [InfHomClass.map_inf] using AuxNs457.inf hA hB
  | sup _ _ hA hB => simpa only [SupHomClass.map_sup] using AuxNs457.sup hA hB
  | map t _ hA => exact φ.aux_sym_2216 t _ ▸ AuxNs457.map t hA
  | comap t _ hB => exact φ.matrix_fld_24 t _ ▸ AuxNs457.comap t hB

private theorem aux_eq_lem_9911 {𝒰 : Set (M.Sub Unit)} {φ : M.toAuxStruct26.Hom M.toAuxStruct26}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U)
    {S : M.Sub ι} (hS : AuxNs457 𝒰 ι S) : φ.app ι S = S := by
  induction hS with
  | gen hU => exact h _ hU
  | bot κ => exact (φ.app κ).map_bot'
  | inf _ _ hA hB => simp [hA, hB]
  | sup _ _ hA hB => simp [hA, hB]
  | map t _ hA => exact (φ.aux_sym_2216 t _).trans (congrArg _ hA)
  | comap t _ hB => exact (φ.matrix_fld_24 t _).trans (congrArg _ hB)

section aux_sym_995
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem aux_mem_lem_2453 {S : M.Sub ι} (h : AuxNs457 𝒰 ι S) : S ∈ M.aux_sym_995 𝒰 ι := aux_sym_7752 h

theorem aux_mem_lem_40 {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.aux_sym_995 𝒰 ι, AuxStruct315.aux_decl_247 S T < ε) : S ∈ M.aux_sym_995 𝒰 ι :=
  aux_sym_995.aux_decl_184 h

theorem aux_lem_29683 (h : 𝒰 ⊆ 𝒰') : M.aux_sym_995 𝒰 ι ⊆ M.aux_sym_995 𝒰' ι :=
  aux_sym_995.mono fun _ hU => aux_sym_7752 (AuxNs457.gen (h hU))

variable {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : ∀ S : M.Sub ι, aux_sym_6360 (M := N) (φ.app ι S) = aux_sym_6360 S)
include hφ

theorem aux_le_lem_668 (S T : M.Sub ι) :
    AuxStruct315.aux_decl_247 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ AuxStruct315.aux_decl_247 S T := by
  simp only [AuxStruct315.aux_decl_247, aux_eq_lem_4150, ← map_sup (φ.app ι), ← map_inf (φ.app ι), hφ, le_refl]

theorem aux_mem_lem_587 (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.aux_sym_995 𝒰 ι) :
    φ.app ι S ∈ N.aux_sym_995 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, aux_lem_2783 h hB, (aux_le_lem_668 hφ S B).trans_lt hd⟩
end aux_sym_995

theorem aux_eq_lem_11019 {𝒰 : Set (M.Sub Unit)} {φ : M.toAuxStruct26.Hom M.toAuxStruct26}
    (hφ : ∀ S : M.Sub ι, aux_sym_6360 (φ.app ι S) = aux_sym_6360 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.aux_sym_995 𝒰 ι) : φ.app ι S = S := by
  refine AuxStruct315.aux_eq_lem_553
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  have h1 := aux_eq_lem_9911 h hB ▸ aux_le_lem_668 hφ S B
  linarith [AuxStruct315.aux_le_lem_7107 (φ.app ι S) B S, AuxStruct315.aux_eq_lem_10867 B S]

private theorem aux_eq_lem_5898 {A B S : M.Sub ι}
    (h : ∀ ε > 0, ∃ T : M.Sub ι, T = (T ⊓ A) ⊔ (T ⊓ B) ∧ AuxStruct315.aux_decl_247 S T < ε) :
    S = (S ⊓ A) ⊔ (S ⊓ B) := by
  refine AuxStruct315.aux_eq_lem_553
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨T, hT, hd⟩ := h (ε / 3) (by positivity)
  have k := hT.symm ▸ AuxStruct315.aux_le_lem_4938 (S ⊓ A) (T ⊓ A) (S ⊓ B) (T ⊓ B)
  linarith [AuxStruct315.aux_le_lem_7355 (S ⊓ A ⊓ (S ⊓ B)) (T ⊓ A ⊓ (T ⊓ B)), AuxStruct315.aux_le_lem_9678 S T A,
    AuxStruct315.aux_le_lem_9678 S T B, AuxStruct315.aux_le_lem_7107 S T ((S ⊓ A) ⊔ (S ⊓ B)),
    AuxStruct315.aux_eq_lem_10867 T ((S ⊓ A) ⊔ (S ⊓ B))]

section AuxNs5301
variable {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (hm : x.aux_sym_181 = 0)
include h hm

theorem aux_iff_lem_1821 : ∃ E : Set M.toAuxStruct26.subalgebraDef_25, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 x x' S ↔ ∀ e ∈ E, S.AuxNs99 e.1 := by
  refine ⟨Set.range fun p : {a // x.aux_decl_3 {a} = 0} => (aux_lem_251 h p.1 p.2).choose,
    Set.forall_mem_range.2 fun p => (aux_lem_251 h p.1 p.2).choose_spec.1, fun S => ?_⟩
  rw [aux_sym_6701 h hm S, Set.forall_mem_range, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨he, h1, h2⟩ := (aux_lem_251 h a ha).choose_spec
  rw [← AuxStruct26.Sub.aux_iff_lem_975 he, h1, h2]

theorem aux_lem_3654 {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, aux_sym_6440.AuxNs6352 x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.aux_sym_995 𝒰 Unit) : aux_sym_6440.AuxNs6352 x x' S := by
  rw [aux_sym_6701 h hm]
  intro a ha
  refine aux_eq_lem_5898 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hS ε hε
  have hk := aux_lem_1533 h h𝒰 hB
  rw [aux_eq_lem_9034, aux_eq_lem_9034] at hk
  exact ⟨B, (aux_sym_6701 h hm B).1 hk a ha, hd⟩
end AuxNs5301

private theorem aux_eq_lem_13501 {K : Type} [Field K] {M : aux_sym_3844.{u} K} {e : M.toAuxStruct26.subalgebraDef_25}
    (he : e * e = e) {a b : K} (h : a + b + a * b = 0) : (1 + a • e) * (1 + b • e) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
  linear_combination (norm := module) h • e

private def auxDef_10243 {K : Type} [Field K] {M : aux_sym_3844.{u} K} (e : M.toAuxStruct26.subalgebraDef_25) (he : e * e = e)
    {α : K} (h₀ : α ≠ 0) : M.toAuxStruct26.subalgebraDef_25ˣ where
  val := 1 + (α - 1) • e
  inv := 1 + (α⁻¹ - 1) • e
  val_inv := aux_eq_lem_13501 he (by field_simp; ring)
  inv_val := aux_eq_lem_13501 he (by field_simp; ring)

private theorem aux_iff_lem_1843 {K : Type} [Field K] {M : aux_sym_3844.{u} K} {e : M.toAuxStruct26.subalgebraDef_25}
    (he : e * e = e) {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) (S : M.Sub Unit) :
    S.AuxNs99 (auxDef_10243 e he h₀).1.1 ↔ S.AuxNs99 e.1 := by
  refine forall₂_congr fun x hx => Iff.trans ?_
    ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁)))
  convert Iff.rfl using 2
  ext
  simp [auxDef_10243]

theorem aux_lem_17418 {K : Type} [Field K] {M : aux_sym_3844.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hn : n.aux_sym_181 = 0) (hm : aux_sym_6440.aux_sym_9799 m m')
    (km : aux_sym_6440.AuxNs5301 n n' m) (h_step_49676 : aux_sym_6440.AuxNs5301 n n' m')
    (aux_sym_10871 : aux_sym_6440.AuxNs5301 n n' y) : aux_sym_6440.AuxNs5301 n n' (AuxNs355.proj {z | aux_sym_5591 m m' z} y) := by
  obtain ⟨E, hE, h_step_19626⟩ := aux_iff_lem_1821 h hn
  have hK := aux_lem_3139 hm
  refine fun a => (h_step_19626 _).2 fun e he => ?_
  obtain ⟨φ, hφ, happ⟩ := aux_sym_3844.aux_eq_lem_6104 (auxDef_10243 e (hE e he) h₀)
  have fix : ∀ z : M.F, aux_sym_6440.AuxNs5301 n n' z → aux_decl_926 φ (hφ Unit) z = z := fun z hz =>
    (aux_iff_lem_1142 hφ (happ Unit) z).2 fun b =>
      (aux_iff_lem_1843 (hE e he) h₀ h₁ _).2 ((h_step_19626 _).1 (hz b) e he)
  have aux_sym_6675 : aux_decl_926 φ (hφ Unit) (AuxNs355.proj {z | aux_sym_5591 m m' z} y) ∈ {z | aux_sym_5591 m m' z} := by
    show aux_sym_6129 _ m + aux_sym_6129 _ m' = 0
    rw [← fix m km, ← fix m' h_step_49676, aux_eq_lem_15852, aux_eq_lem_15852, fix m km, fix m' h_step_49676]
    exact AuxNs355.aux_sym_5184 hK y
  have d := fix y aux_sym_10871 ▸ (aux_lem_16599 φ (hφ Unit)).dist_eq y (AuxNs355.proj {z | aux_sym_5591 m m' z} y)
  exact (aux_iff_lem_1843 (hE e he) h₀ h₁ _).1 <|
    ((aux_iff_lem_1142 hφ (happ Unit)) _).1 (AuxNs355.eq_of_dist_lem hK aux_sym_6675 d.le) a
end aux_sym_3844

end aux_sym_4249
