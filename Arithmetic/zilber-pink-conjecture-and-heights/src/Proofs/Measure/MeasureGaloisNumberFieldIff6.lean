module
public import Proofs.Measure.MeasureGaloisNumberField261
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasureMatrixAlgHom2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs122
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)

theorem iff_of_alg_hom_subgroup_lem_3 (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup auxDef_4947} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : AuxNs966 w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (h_step_5611 : ∀ i, D.aux_sym_9587 i = !![1, -T.aux_sym_118 (w.auxDef_10354 β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.AuxStruct101 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.aux_sym_120 P n (w.auxDef_10354 β b) : ℤ) : ZMod P) ∉ N'') :
    D.aux_sym_8606 P ↔ auxDef_8977 (AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G) (AuxStruct27.zmodPrimeDef_18 (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.aux_sym_5458 := hIn hP
  have hι : ∀ x, w.auxDef_1775 P x = w.ι P hSp x := fun x => by simp [AuxNs1686.auxDef_1775, hSp]
  set κ : aux_sym_7243 P := (((T.aux_sym_10288 P n).val : ℕ) : aux_sym_7243 P) with hκ
  have h_step_18868 : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.zmod_eq_lem_241 hIn hP hn).1
    have hcop : Nat.Coprime (T.aux_sym_10288 P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.aux_sym_10288 P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (aux_sym_7243 P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.aux_sym_120 P n (w.auxDef_10354 β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (aux_sym_7243 P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P) c : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective (mul_right_injective₀ h_step_18868 (OnePoint.coe_injective h))
  have aux_sym_10268 : D.aux_sym_118 P = e ∘ f := by
    funext i
    simp only [AuxNs966.aux_sym_118, h_step_5611 i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.aux_eq_lem_2407 hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (aux_sym_7932 (P : ℕ)) := fun c => aux_sym_138 (K := aux_sym_7932 (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((aux_sym_138 (K := aux_sym_7932 (P : ℕ)) (P : ℕ)).injective h)
  have hd : AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G ∘ y = r ∘ f := rfl
  unfold AuxNs966.aux_sym_8606 auxDef_8977
  rw [aux_sym_10268, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ AuxStruct27.zmodPrimeDef_18 (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs122
