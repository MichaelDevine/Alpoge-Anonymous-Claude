module

public import Proofs.Matrix.MatrixTendstoNhdsDefs2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R]

theorem Sub.eq_of_matrix_lem_223 {M : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.aux_sym_254 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.aux_sym_254 k ⊥ ⊓ Sub.aux_sym_254 p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.iff_of_matrix_lem, Sub.aux_eq_lem_65, Submodule.mem_bot, aux_sym_7577,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem aux_lem_5438 (M N : AuxStruct26.{u} R) : ∃ (P : AuxStruct26.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := aux_eq_lem_1444 (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := aux_eq_lem_1444 (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨submoduleLinearMapComapDef_3 (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end AuxStruct26

namespace aux_sym_3844
open AuxStruct26
variable {R : Type} [CommRing R] {M N : aux_sym_3844.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem of_matrix_lem_175 (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    aux_sym_6360 ((S ⊓ Sub.aux_sym_254 k ⊥).map p : M.Sub ι) =
      aux_sym_6360 (S.map (Matrix.fromRows p k) : M.Sub _) - aux_sym_6360 (S.map k : M.Sub κ) := by
  have h₁ := eq_of_matrix_lem_354 k S
  have h₂ := eq_of_matrix_lem_354 (Matrix.fromRows p k) S
  have h₃ := eq_of_matrix_lem_354 p (S ⊓ Sub.aux_sym_254 k ⊥)
  rw [Sub.eq_of_matrix_lem_223, ← inf_assoc] at h₂
  linarith

theorem i_sup_eq_of_matrix_lem_3 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.aux_decl_151 U).map t = (⨆ i, Sub.aux_sym_139 (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (matrix_i_sup_lem (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    aux_sym_6360 (M := M) (⨆ i, Sub.aux_sym_139 (fun k => t k i) (U (a i))) = aux_sym_6360 (M := N) (⨆ i, Sub.aux_sym_139 (fun k => t k i) (V (a i))))
include hU hV h

theorem eq_of_option_lem_92 {P : AuxStruct26.{u} R} (φ : P.Hom M.toAuxStruct26) (ψ : P.Hom N.toAuxStruct26) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : AuxNs457 (Set.range W) ι A) : aux_sym_6360 (M := N) (ψ.app ι A) = aux_sym_6360 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.aux_lem_415
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.aux_eq_lem_15408, hU], by rw [e, ψ.aux_eq_lem_15408, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.aux_sym_2216, Hom.aux_eq_lem_2067, Hom.matrix_fld_24, Hom.aux_sym_7875, Hom.aux_eq_lem_11568, ha, ha', of_matrix_lem_175,
    i_sup_eq_of_matrix_lem_3]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem aux_eq_lem_14672 (hgen : ∀ (ι : Type) [Fintype ι],
      AuxStruct315.aux_decl_224 (L := M.Sub ι) {A | AuxNs457 (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toAuxStruct26.Hom N.toAuxStruct26, (∀ j, χ.app Unit (U j) = V j) ∧ AuxNs2400 χ := by
  obtain ⟨P, φ, ψ, pair⟩ := aux_lem_5438 M.toAuxStruct26 N.toAuxStruct26
  choose W hφ hψ using fun j => pair (U j) (V j)
  have aux_sym_4681 := aux_lem_30905 (Set.range W)
  have word : ∀ ι [Fintype ι] A, AuxNs457 (Set.range W) ι (aux_sym_4681.aux_sym_362.app ι A) := fun ι _ A =>
    aux_sym_4681.aux_eq_lem_222.le ⟨A, rfl⟩
  have dense : Hom.AuxNs235 (N := M.toAuxStruct318) (φ.comp aux_sym_4681.aux_sym_362) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, h_step_25730⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.aux_lem_5379 (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := aux_sym_4681.aux_eq_lem_222.ge hA'
    refine ⟨A'', lt_trans ?_ h_step_25730⟩
    rw [ennreal_eq_lem_27, ennreal_eq_lem_27, ← ENNReal.ofReal_add (AuxStruct315.aux_le_lem_9282 ..) (AuxStruct315.aux_le_lem_9282 ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← AuxStruct315.aux_eq_lem_3486, AuxStruct315.aux_eq_lem_10867]
    exact d
  have aux_sym_1626 : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp aux_sym_4681.aux_sym_362).app ι A) ((ψ.comp aux_sym_4681.aux_sym_362).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp aux_sym_4681.aux_sym_362).app ι A) ((φ.comp aux_sym_4681.aux_sym_362).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, ennreal_eq_lem_27, ennreal_eq_lem_27, AuxStruct315.rel, AuxStruct315.rel, ← Hom.aux_eq_lem_2067,
      ← Hom.aux_eq_lem_2067]
    simp only [aux_eq_lem_4150, Hom.aux_sym_88, eq_of_option_lem_92 hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.AuxNs235.aux_sym_383 (N := M.toAuxStruct328) (P := N.toAuxStruct328) dense (ψ.comp aux_sym_4681.aux_sym_362) 1 aux_sym_1626
  refine ⟨χ, fun j => ?_, aux_lem_7596 fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := aux_sym_4681.aux_eq_lem_222.ge (AuxNs457.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.aux_sym_88, Hom.aux_sym_88, hA, hφ, hψ] at this
end Tagged
end aux_sym_3844

end aux_sym_4249
