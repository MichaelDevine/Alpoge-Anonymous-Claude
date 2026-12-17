module

public import Proofs.Measure.MeasurableMeasureLinearMapEq
public import Proofs.Measure.MeasureMatrixFilter3
public import Proofs.General.AuxModule21
public import Proofs.Measure.MeasurableMeasureIntegrable43

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.aux_le_lem_3456 (f : M.subalgebraDef_25) {A B : M.Sub ι} (h : A ≤ B) : A.linearMapDef_4 f ≤ B.linearMapDef_4 f :=
  Submodule.map_mono h

def Sub.AuxNs99 (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem eq_of_matrix_lem_516 (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    aux_sym_47 M.W t (fun i => f (x i)) = fun k => f (aux_sym_47 M.W t x k) := by
  funext k
  simp [aux_sym_9294]

theorem AuxNs457.aux_sym_940 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.AuxNs99 f) {S : M.Sub ι}
    (hS : AuxNs457 𝒰 ι S) : S.AuxNs99 f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.aux_sym_334.1 hx, Sub.aux_sym_334]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.aux_iff_lem_4.1 hx
    exact Sub.aux_iff_lem_4.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, eq_of_matrix_lem_516 f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.iff_of_matrix_lem, eq_of_matrix_lem_516]
    exact a _ hx

theorem Sub.aux_iff_lem_975 {e : M.subalgebraDef_25} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.linearMapDef_4 e ⊤) ⊔ (S ⊓ Sub.linearMapDef_4 (1 - e) ⊤) ↔ S.AuxNs99 e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.aux_iff_lem_4.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.aux_iff_lem_4.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end AuxStruct26

namespace aux_sym_3844
open aux_sym_10020 AuxStruct26
variable {R : Type} [CommRing R] {M N : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]

theorem aux_eq_lem_2721 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    aux_sym_6360 (S.linearMapDef_4 f : M.Sub Unit) = aux_sym_6360 S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.aux_sym_254 (aux_sym_10991 R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.aux_iff_lem_777
  have left : G.map (aux_sym_10991 R Sum.inl) = S := Sub.ext fun y => Sub.aux_iff_lem_1537.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (aux_sym_10991 R Sum.inr) = S.linearMapDef_4 f := Sub.ext fun y => Sub.aux_iff_lem_1537.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have h_step_9095 : G ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.aux_sym_334.1 (Sub.aux_iff_lem_777.1 hx.2)) ())
  have h_step_34416 : G ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.aux_sym_334.1 (Sub.aux_iff_lem_777.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := eq_of_matrix_lem_354 (aux_sym_10991 R Sum.inl) G
  have h₂ := eq_of_matrix_lem_354 (aux_sym_10991 R Sum.inr) G
  rw [left, h_step_9095] at h₁
  rw [right, h_step_34416] at h₂
  linarith

theorem aux_iff_lem_1623 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).AuxNs99 f.1 := by
  have top : Sub.linearMapDef_4 f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.linearMapDef_4 f (A ⊓ B) = A.linearMapDef_4 f ⊓ B.linearMapDef_4 f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.linearMapDef_4 f, fun _ _ => Sub.aux_le_lem_3456 f⟩
  refine ⟨aux_sym_6440.aux_decl_211 F (aux_eq_lem_2721 hf.1) top, Isometry.of_dist_eq (aux_sym_6440.dist_eq_lem_38 F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine aux_sym_6440.ext (funext fun a => aux_eq_lem_8229 ?_ (aux_eq_lem_2721 hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section aux_sym_995
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem aux_mem_lem_2453 {S : M.Sub ι} (h : AuxNs457 𝒰 ι S) : S ∈ M.aux_sym_995 𝒰 ι := fun ε hε => ⟨S, h, by rwa [AuxStruct315.aux_sym_5233]⟩

theorem aux_mem_lem_40 {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.aux_sym_995 𝒰 ι, AuxStruct315.aux_decl_247 S T < ε) : S ∈ M.aux_sym_995 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [AuxStruct315.aux_le_lem_7107 S T B]⟩

theorem aux_lem_29683 (h : 𝒰 ⊆ 𝒰') : M.aux_sym_995 𝒰 ι ⊆ M.aux_sym_995 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : ∀ S : M.Sub ι, aux_sym_6360 (M := N) (φ.app ι S) = aux_sym_6360 S)
include hφ

theorem aux_le_lem_668 (S T : M.Sub ι) : AuxStruct315.aux_decl_247 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ AuxStruct315.aux_decl_247 S T :=
  AuxStruct315.aux_le_lem_4863 (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem aux_mem_lem_587 (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.aux_sym_995 𝒰 ι) : φ.app ι S ∈ N.aux_sym_995 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.aux_sym_133 (fun U hU => .gen (h U hU)) hB.1, (aux_le_lem_668 hφ S B).trans_lt hB.2⟩
end aux_sym_995

theorem aux_eq_lem_11019 {𝒰 : Set (M.Sub Unit)} {φ : M.toAuxStruct26.Hom M.toAuxStruct26} (hφ : ∀ S : M.Sub ι, aux_sym_6360 (φ.app ι S) = aux_sym_6360 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.aux_sym_995 𝒰 ι) : φ.app ι S = S := by
  refine AuxStruct315.aux_eq_lem_553 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.aux_eq_lem_9532 (ψ := Hom.aux_decl_6 _) h hB
  have h₁ := aux_le_lem_668 hφ S B
  have h₂ := AuxStruct315.aux_le_lem_7107 (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [AuxStruct315.aux_eq_lem_10867 B S] at h₂
  linarith

section AuxNs5301
variable {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (hm : x.aux_sym_181 = 0)
include h hm

theorem aux_iff_lem_1821 : ∃ E : Set M.toAuxStruct26.subalgebraDef_25, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 x x' S ↔ ∀ e ∈ E, S.AuxNs99 e.1 := by
  choose e he h₁ h₂ using aux_lem_251 h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [aux_sym_6701 h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.aux_iff_lem_975 (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.aux_iff_lem_975 (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem aux_lem_3654 {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, aux_sym_6440.AuxNs6352 x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.aux_sym_995 𝒰 Unit) : aux_sym_6440.AuxNs6352 x x' S := by
  obtain ⟨E, -, hE⟩ := aux_iff_lem_1821 h hm
  refine (aux_lem_2706 x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨aux_sym_6440.aux_sym_294 B, (hE B).2 fun e he => hB.aux_sym_940 fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← aux_sym_6440.dist_eq_lem_60] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end AuxNs5301

theorem aux_lem_17418 {K : Type} [Field K] {M : aux_sym_3844.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : aux_sym_6440.aux_sym_9799 n n') (hn : n.aux_sym_181 = 0) (hm : aux_sym_6440.aux_sym_9799 m m') (km : aux_sym_6440.AuxNs5301 n n' m) (h_step_49676 : aux_sym_6440.AuxNs5301 n n' m')
    (aux_sym_10871 : aux_sym_6440.AuxNs5301 n n' y) : aux_sym_6440.AuxNs5301 n n' (AuxNs355.proj {z | aux_sym_5591 m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := aux_iff_lem_1821 h hn
  refine fun a => (hE _).2 fun e he => ?_
  have aux_sym_2758 : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.toAuxStruct26.subalgebraDef_25 := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, aux_sym_2758] <;> match_scalars <;> field_simp <;> ring
  have aux_sym_940 : ∀ S : M.Sub Unit, S.AuxNs99 f.1 ↔ S.AuxNs99 e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := aux_iff_lem_1623 bij
  have aux_sym_4773 : ∀ z, aux_sym_6440.AuxNs5301 n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (aux_sym_940 _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := aux_sym_4773 0 ((h.aux_sym_6701 0).2 (aux_lem_28813 n n'))
  have cc := aux_lem_3139 hm
  have hp : aux_sym_5591 m m' (AuxNs355.proj {z | aux_sym_5591 m m' z} y) := AuxNs355.aux_sym_5184 cc y
  refine (aux_sym_940 _).1 ((fix _).1 (AuxNs355.eq_of_dist_lem cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, aux_sym_5591, ← aux_sym_4773 m km, ← aux_sym_4773 m' h_step_49676, aux_eq_lem_12199 iso zero, aux_eq_lem_12199 iso zero, aux_sym_4773 m km,
      aux_sym_4773 m' h_step_49676]
  · nth_rw 1 [← aux_sym_4773 y aux_sym_10871]
    exact (iso.dist_eq _ _).le
end aux_sym_3844

end aux_sym_4249
