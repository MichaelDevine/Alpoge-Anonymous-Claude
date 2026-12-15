import Proofs.ArtinGalois.InterMono

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace CoreArithmeticNs202

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {x : K}

theorem trans (hx : CoreArithmeticValuesNs Ω x) (C : Sub Ω x) : Transcendental Ω C.y :=
  (transcendental_algebraMap_iff (algebraMap C.F K).injective).1 (by rw [C.hy]; exact hx.trans)

theorem fin (k : ArtinGaloisNs206) (hx : CoreArithmeticValuesNs Ω x) (C : Sub Ω x) : FiniteDimensional Ω⟮C.y⟯ C.F :=
  (k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_748 Ω C.F C.y fun c hc => trans hx C (hc ▸ isAlgebraic_algebraMap c)).1

theorem artinGaloisDef_40 (k : ArtinGaloisNs206) (hx : CoreArithmeticValuesNs Ω x) (T : Finset K) : ∃ N : CoreArithmeticNs172 Ω x, MatrixLinearNs232 Ω N.1 ∧ ∀ a ∈ T, a ∈ N.1 := by
  obtain ⟨N, -, h, -⟩ := (k.artin_galois_eq_lem_4804 hx).level CoreArithmeticNs172.IsWittSubspaceLePred2 T
  exact ⟨N, ((k.artin_galois_eq_lem_4804 hx).card_le_lem_860 N).1, h⟩

theorem complex_analytic_eq_lem_98 (k : ArtinGaloisNs206) (hx : CoreArithmeticValuesNs Ω x) (C : Sub Ω x) : ∃ T : Finset K, ∀ N : CoreArithmeticNs172 Ω x, (∀ a ∈ T, a ∈ N.1) →
    ∀ a, algebraMap C.F K a ∈ N.1 := by
  obtain ⟨T, hT⟩ := (fin k hx C).fg_top
  refine ⟨T.image (algebraMap C.F K), fun N h a => ?_⟩
  have ha : a ∈ Submodule.span Ω⟮C.y⟯ (T : Set C.F) := hT ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h _ (Finset.mem_image_of_mem _ ha)
  | zero => simp
  | add a a' _ _ h1 h2 => exact map_add (algebraMap C.F K) a a' ▸ add_mem h1 h2
  | smul c a _ h1 =>
    have h2 : algebraMap C.F K c ∈ Ω⟮x⟯ := by
      have := IntermediateField.adjoin_map Ω {C.y} (IsScalarTower.toAlgHom Ω C.F K)
      rw [Set.image_singleton, IsScalarTower.coe_toAlgHom', C.hy] at this
      exact this.le ⟨c, c.2, rfl⟩
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.1.algebraMap_mem ⟨_, h2⟩) h1

def core_arithmetic_prop_lem_12 (N : CoreArithmeticNs172 Ω x) (h : MatrixLinearNs232 Ω N.1) : Sub Ω x :=
  @Sub.mk Ω K _ _ _ x N.1 _ _ _ (.of_algebraMap_eq fun _ => rfl) h ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl

def IsTensorLiouvilleEqPred10 (N : CoreArithmeticNs172 Ω x) (h : MatrixLinearNs232 Ω N.1) (C : Sub Ω x) (hC : ∀ a, algebraMap C.F K a ∈ N.1) :
    C.F →ₐ[Ω] (core_arithmetic_prop_lem_12 N h).F :=
  { (algebraMap C.F K).codRestrict N.1 hC with
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply Ω C.F K c).symm }

end CoreArithmeticNs202

theorem artin_galois_eq_lem_2726 : IsArtinGaloisEqPred354 := by
  intro k Ω K _ _ _ x hx
  refine ⟨?_, fun C => ⟨CoreArithmeticNs202.trans hx C, ?_⟩, fun C₁ C₂ T => ?_⟩
  · obtain ⟨N, h, -⟩ := CoreArithmeticNs202.artinGaloisDef_40 k hx ∅
    exact ⟨CoreArithmeticNs202.core_arithmetic_prop_lem_12 N h⟩
  · have := CoreArithmeticNs202.fin k hx C
    exact finrank_pos
  obtain ⟨T₁, h₁⟩ := CoreArithmeticNs202.complex_analytic_eq_lem_98 k hx C₁
  obtain ⟨T₂, h₂⟩ := CoreArithmeticNs202.complex_analytic_eq_lem_98 k hx C₂
  obtain ⟨N, h, hN⟩ := CoreArithmeticNs202.artinGaloisDef_40 k hx (T ∪ (T₁ ∪ T₂))
  exact ⟨CoreArithmeticNs202.core_arithmetic_prop_lem_12 N h, CoreArithmeticNs202.IsTensorLiouvilleEqPred10 N h C₁ (h₁ N fun a ha => hN a (by simp [ha])),
    CoreArithmeticNs202.IsTensorLiouvilleEqPred10 N h C₂ (h₂ N fun a ha => hN a (by simp [ha])), fun a ha => ⟨⟨a, hN a (by simp [ha])⟩, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

end Arithmetic2.Parshin.Inter
