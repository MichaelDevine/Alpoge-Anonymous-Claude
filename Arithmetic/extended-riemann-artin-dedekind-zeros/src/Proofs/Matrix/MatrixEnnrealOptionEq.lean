module

public import Proofs.Matrix.MatrixTendstoNhdsDefs5

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R]

theorem Sub.eq_of_matrix_lem_223 {M : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.aux_sym_254 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.aux_sym_254 k ⊥ ⊓ Sub.aux_sym_254 p ⊥ :=
  Sub.ext fun x => by
    simp [aux_sym_7577, funext_iff, Sum.forall, and_comm]

theorem aux_lem_5438 (M N : AuxStruct26.{u} R) : ∃ (P : AuxStruct26.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → AuxStruct26.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := aux_eq_lem_1444 (N := F) true
  obtain ⟨ψ, hψ⟩ := aux_eq_lem_1444 (N := F) false
  exact ⟨AuxStruct26.aux_decl_151 F, φ, ψ, fun A B =>
    ⟨submoduleLinearMapComapDef_3 fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end AuxStruct26

namespace aux_sym_3844
open AuxStruct26
variable {R : Type} [CommRing R] {M N : aux_sym_3844.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem of_matrix_lem_175 (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    aux_sym_6360 ((S ⊓ Sub.aux_sym_254 k ⊥).map p : M.Sub ι) =
      aux_sym_6360 (S.map (Matrix.fromRows p k) : M.Sub _) - aux_sym_6360 (S.map k : M.Sub κ) := by
  have h1 := eq_of_matrix_lem_354 (Matrix.fromRows p k) S
  rw [Sub.eq_of_matrix_lem_223, ← inf_assoc] at h1
  linarith [eq_of_matrix_lem_354 k S, eq_of_matrix_lem_354 p (S ⊓ Sub.aux_sym_254 k ⊥)]

theorem i_sup_eq_of_matrix_lem_3 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.aux_decl_151 U).map t = (⨆ i, Sub.aux_sym_139 (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [matrix_i_sup_lem (fun k i => t k ((), i)) U]
  congr 1

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤)
  (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    aux_sym_6360 (M := M) (⨆ i, Sub.aux_sym_139 (fun k => t k i) (U (a i))) =
      aux_sym_6360 (M := N) (⨆ i, Sub.aux_sym_139 (fun k => t k i) (V (a i))))
include hU hV h

theorem eq_of_option_lem_92 {P : AuxStruct26.{u} R} (φ : P.Hom M.toAuxStruct26) (ψ : P.Hom N.toAuxStruct26) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : AuxNs457 (Set.range W) ι A) : aux_sym_6360 (M := N) (ψ.app ι A) = aux_sym_6360 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.aux_lem_415
  have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
    rcases hW' j with ⟨o, ho⟩ | ho
    · exact ⟨o, ho ▸ hφ o, ho ▸ hψ o⟩
    · exact ⟨none, by rw [ho, Hom.aux_eq_lem_15408, hU], by rw [ho, Hom.aux_eq_lem_15408, hV]⟩
  choose a ha using ex
  have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
      aux_sym_6360 (M := N) ((Sub.aux_decl_151 fun j => V (a j)).map t) =
        aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun j => U (a j)).map t) := fun t => by
    rw [i_sup_eq_of_matrix_lem_3, i_sup_eq_of_matrix_lem_3, h a fun k i => t k ((), i)]
  simp only [Hom.aux_sym_2216, Hom.aux_eq_lem_2067, Hom.matrix_fld_24, Hom.aux_sym_7875, Hom.aux_eq_lem_11568, ha]
  rw [of_matrix_lem_175, of_matrix_lem_175, key, key]

theorem aux_eq_lem_14672 (hgen : ∀ (ι : Type) [Fintype ι],
      AuxStruct315.aux_decl_224 (L := M.Sub ι) {A | AuxNs457 (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toAuxStruct26.Hom N.toAuxStruct26, (∀ j, χ.app Unit (U j) = V j) ∧ AuxNs2400 χ := by
  obtain ⟨P, φ, ψ, hP⟩ := AuxStruct26.aux_lem_5438 M.toAuxStruct26 N.toAuxStruct26
  choose W hW using fun j => hP (U j) (V j)
  have hC := aux_lem_30905 (M := P) (Set.range W)
  have hlg := fun (ι : Type) [Fintype ι] (A : hC.aux_sym_376.Sub ι) => eq_of_option_lem_92 hU hV h φ ψ
    (fun j => (hW j).1) (fun j => (hW j).2) (hC.aux_eq_lem_222.subset ⟨A, rfl⟩)
  have hd : AuxStruct26.Hom.AuxNs235 (N := M.toAuxStruct328.toAuxStruct318) (φ.comp hC.aux_sym_362) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      Hom.aux_lem_5379 φ (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ : A₀ ∈ Set.range (hC.aux_sym_362.app ι) := hC.aux_eq_lem_222.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.aux_sym_88, hA, ennreal_eq_lem_27, ennreal_eq_lem_27,
      ← ENNReal.ofReal_add (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _), ← AuxStruct315.aux_eq_lem_3486,
      AuxStruct315.aux_eq_lem_10867]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨h_step_20672, h_step_46616⟩, -⟩ := hd.aux_sym_383 (P := N.toAuxStruct328) (ψ.comp hC.aux_sym_362) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, ennreal_eq_lem_27, AuxStruct315.rel, Hom.aux_sym_88, ← Hom.aux_eq_lem_2067,
        aux_eq_lem_4150, hlg]
  refine ⟨χ, fun j => ?_, aux_lem_7596 fun ι _ A B => by rw [h_step_46616, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ : W j ∈ Set.range (hC.aux_sym_362.app Unit) :=
    hC.aux_eq_lem_222.symm.subset (AuxNs457.gen ⟨j, rfl⟩)
  simpa only [Hom.aux_sym_88, hA, hW] using h_step_20672 Unit A
end Tagged
end aux_sym_3844

end aux_sym_4249
