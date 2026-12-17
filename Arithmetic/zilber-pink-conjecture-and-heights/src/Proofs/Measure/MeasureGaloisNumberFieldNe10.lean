module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField324
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs194
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_ne_lem_190 (w : AuxNs1686 L) {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : auxDef_4947, aux_decl_574 g (X x) = w.auxDef_6287 1 (X x) (fun o => (u : 𝓞 L) * w.algHomDef_175 1 (X y) o) ∧
      aux_decl_574 g⁻¹ (X x) = w.auxDef_6287 1 (X x) (fun o => (-u : 𝓞 L) * w.algHomDef_175 1 (X y) o) ∧
      ∀ γ, γ ≠ x → aux_decl_574 g (X γ) = X γ ∧ aux_decl_574 g⁻¹ (X γ) = X γ := by
  let Z : aux_sym_1797 → (∀ γ : {γ // γ ≠ x}, aux_sym_8728 w.D (aux_sym_4014 γ)) := fun o γ => X γ o
  have hsplit : AuxNs2909 (aux_sym_352 (X x) Z) := aux_lem_17925 hX (Equiv.piSplitAt x fun γ => aux_sym_8728 w.D (aux_sym_4014 γ))
  obtain ⟨h_step_27892, -, hind⟩ := aux_sym_3104.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, aux_sym_8728 w.D (aux_sym_4014 γ)) → aux_sym_8728 w.D (aux_sym_4014 x) ≃ aux_sym_8728 w.D (aux_sym_4014 x) := fun z =>
    Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 x) ((u : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := aux_lem_23983 h_step_27892 hind e
  have hinv : ∀ o, (g⁻¹ : auxDef_4947).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 x) ((u : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [aux_decl_574, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [aux_decl_574, Function.comp, Z] using this
    show X x ((g⁻¹ : auxDef_4947).1.symm o) = X x o + zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 x) ((-u : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← aux_eq_lem_477, ← aux_eq_lem_477, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : auxDef_4947).1.symm o) = X γ o
    rw [hinv]
    simpa [aux_decl_574, Function.comp, Z] using this.symm

theorem aux_sym_9272 {w : AuxNs1686 L} {sc : AuxStruct286} {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ}
    [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
    (X X' : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : ∀ γ, AuxNs2909 (X γ)) (g : auxDef_4947) (hg : ∀ γ, aux_decl_574 g (X γ) = X' γ) :
    g • Λ.aux_sym_283 X = Λ.aux_sym_283 X' := by
  show g • aux_sym_4518 Finset.univ (fun γ => Λ.part γ (X γ)) = aux_sym_4518 Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [eq_of_finset_lem_52]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem eq_of_nnreal_lem_334 (w : AuxNs1686 L) (p : aux_sym_360 L) {κ : Type} [Fintype κ] {h_step_29415 : κ → ℕ} [∀ α, NeZero (h_step_29415 α)]
    (aux_sym_2741 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (h_step_29415 α)) (hXs : ∀ α, AuxNs2909 (aux_sym_2741 α)) (t : κ → ℝ≥0) (g : auxDef_4947) :
    g • aux_sym_4646 w.W (fun α => auxDef_7175 p (aux_sym_2741 α)) t = aux_sym_4646 w.W (fun α => auxDef_7175 p (aux_decl_574 g (aux_sym_2741 α))) t := by
  unfold aux_sym_4646
  rw [eq_of_finset_lem_52]
  congr 1
  funext α
  have hloc : Loc (auxDef_7175 p (aux_sym_2741 α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) z)) (hI h)⟩
  rw [smul_comm, aux_sym_7913 g hloc]
  rfl

theorem card_le_lem_227 (w : AuxNs1686 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {Y : aux_sym_1797 → aux_sym_8728 w.D q'} (hXY : AuxNs2909 (aux_sym_352 X Y)) (u : ℤ) :
    aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 X (fun o => (u : 𝓞 L) * w.algHomDef_175 1 Y o)) o ≠ w.algHomDef_175 1 X o + (u : 𝓞 L) * w.algHomDef_175 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : AuxNs2909 X := (aux_sym_3104.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (Y o)) :=
    (aux_sym_3104.1 hXY).2.2.mono (aux_lem_22342 X) (fun a b h => by simp only [h])
  have hB : ∀ o, finsetDef_86 (w.aux_decl_33 1) ((u : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, aux_eq_lem_9834, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (card_le_lem_85 (w.aux_decl_33 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem aux_le_lem_7473 (w : AuxNs1686 L) (p : aux_sym_360 L) (f : aux_sym_1797 → aux_sym_7243 p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ aux_sym_1974 p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → aux_sym_7243 p.1.P :=
    fun v => ∑ j, ZMod.castHom (dvd_refl _) (aux_sym_7243 p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j => ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  calc (Set.range f).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ (Set.univ : Set (w.D → ZMod (p.1.P : ℕ))).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = aux_sym_1974 p ^ Fintype.card w.D := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs194
