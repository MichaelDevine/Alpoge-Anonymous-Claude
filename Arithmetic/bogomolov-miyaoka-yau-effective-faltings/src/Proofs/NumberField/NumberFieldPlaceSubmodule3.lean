import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

namespace AuxNs913

variable {F : Type} [Field F] [NumberField F]

abbrev AuxStruct4 (l : FinitePlace F) : Subalgebra (𝓞 F) F :=
  Localization.subalgebra.ofField F l.maximalIdeal.asIdeal.primeCompl
    l.maximalIdeal.asIdeal.primeCompl_le_nonZeroDivisors

theorem aux_lem_507 (l : FinitePlace F) (a : AuxStruct4 l) : l (a : F) ≤ 1 := by
  obtain ⟨b, s, hs, h⟩ := a.2
  rw [h, map_mul, map_inv₀, ← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    (FinitePlace.norm_eq_one_iff_notMem F _ s).2 hs, inv_one, mul_one]
  exact FinitePlace.norm_le_one F _ b

instance aux_sym_7164 (l : FinitePlace F) : IsDiscreteValuationRing (AuxStruct4 l) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F)
    l.maximalIdeal.ne_bot (AuxStruct4 l)

end AuxNs913

theorem AuxNs913 : auxDef_10192 := by
  intro F _ _ _ v l hA ι _ x hx
  obtain ⟨hna, t, ht, aux_sym_6589⟩ := hA
  have hO : ∀ a : AuxNs913.AuxStruct4 l, v (up (a : F)) ≤ 1 := fun a => by
    rw [aux_sym_6589]; exact Real.rpow_le_one (by positivity) (AuxNs913.aux_lem_507 l a) ht.le
  have : Module.IsTorsionFree (AuxNs913.AuxStruct4 l) aux_sym_7787 := .trans_faithfulSMul (AuxNs913.AuxStruct4 l) F aux_sym_7787
  let M : Submodule (AuxNs913.AuxStruct4 l) aux_sym_7787 := Submodule.span (AuxNs913.AuxStruct4 l) (Set.range x)
  have : Module.Finite (AuxNs913.AuxStruct4 l) M := Module.Finite.span_of_finite _ (Set.finite_range x)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := AuxNs913.AuxStruct4 l) (M := M)
  have aux_sym_2955 : ∀ (a : AuxNs913.AuxStruct4 l) (y : aux_sym_7787), a • y = up (a : F) * y := fun a y => by
    rw [Algebra.smul_def]; rfl
  have hM : ∀ y ∈ M, v y ≤ 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add a b _ _ ha hb => exact (hna a b).trans (max_le ha hb)
    | smul a y _ hy =>
      rw [aux_sym_2955, map_mul]
      exact (mul_le_mul (hO a) hy (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨n, fun j => (b j : aux_sym_7787),
    fun j i => (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j : F), ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (AuxNs913.AuxStruct4 l) (fun j => (b j : aux_sym_7787)) :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (AuxNs913.AuxStruct4 l) F).1 h1
  · exact fun j => ⟨hM _ (b j).2, fun i => AuxNs913.aux_lem_507 l _⟩
  · intro i
    have h := congrArg (fun y : M => (y : aux_sym_7787))
      (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_sym_2955, mul_comm]

end aux_sym_5167.AuxNs6225.AuxNs9
