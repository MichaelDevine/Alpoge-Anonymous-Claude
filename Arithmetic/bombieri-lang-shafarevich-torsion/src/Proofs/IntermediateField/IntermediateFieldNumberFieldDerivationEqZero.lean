import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation9
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe
set_option autoImplicit false

namespace AuxNs5267.AuxStruct4
open aux_sym_10583 AuxNs IntermediateField Filter ENNReal

noncomputable section

theorem eq_zero_of_derivation_lem_27 {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L) {a : L} (ha : IsAlgebraic ℚ a) :
    d a = 0 := by
  have hi := ha.isIntegral
  have h := d.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero] at h
  have hs : (minpoly ℚ a).Separable := (minpoly.irreducible hi).separable
  exact (smul_eq_zero.1 h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a))

def derivationAlgHomDef_29 {L : Type} [Field L] [CharZero L] [Algebra aux_sym_7787 L]
    (hq : ∀ c : aux_sym_7787, IsAlgebraic ℚ (algebraMap aux_sym_7787 L c)) (d : Derivation ℚ L L) : Derivation aux_sym_7787 L L :=
  Derivation.mk' ⟨⟨d, fun x y => d.map_add x y⟩, fun c x => by
    show d (c • x) = c • d x
    rw [Algebra.smul_def, d.leibniz, eq_zero_of_derivation_lem_27 d (hq c), smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]⟩
    fun a b => d.leibniz a b

theorem subfield_iff_lem_2 (σ : AuxStruct286) : ∃ R : Subfield σ.Q, ∀ a, a ∈ R ↔ aux_sym_9152 a := by
  refine ⟨{ carrier := {a | aux_sym_9152 a}
            mul_mem' := fun {a b} (ha : aux_sym_9152 a) (hb : aux_sym_9152 b) => show aux_sym_9152 (a * b) by
              filter_upwards [ha, hb, σ.aux_lem_18978 a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p * q, by rw [h, hp, hq, Rat.cast_mul]⟩
            one_mem' := show aux_sym_9152 (1 : σ.Q) by
              filter_upwards [σ.aux_lem_21447] with i h
              exact ⟨1, by rw [h, Rat.cast_one]⟩
            add_mem' := fun {a b} (ha : aux_sym_9152 a) (hb : aux_sym_9152 b) => show aux_sym_9152 (a + b) by
              filter_upwards [ha, hb, σ.aux_lem_10383 a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p + q, by rw [h, hp, hq, Rat.cast_add]⟩
            zero_mem' := show aux_sym_9152 (0 : σ.Q) by
              filter_upwards [σ.aux_lem_22072] with i h
              exact ⟨0, by rw [h, Rat.cast_zero]⟩
            neg_mem' := fun {a} (ha : aux_sym_9152 a) => show aux_sym_9152 (-a) by
              filter_upwards [ha, σ.eventually_eq_lem_4 (f := -σ.rep a) (by rw [Germ.coe_neg, AuxStruct286.aux_eq_lem_15725])] with i ⟨p, hp⟩ h
              exact ⟨-p, by rw [h, Pi.neg_apply, hp, Rat.cast_neg]⟩
            inv_mem' := fun a (ha : aux_sym_9152 a) => show aux_sym_9152 a⁻¹ by
              filter_upwards [ha, σ.aux_lem_8840 a] with i ⟨p, hp⟩ h
              exact ⟨p⁻¹, by rw [h, hp, Rat.cast_inv]⟩ }, fun _ => Iff.rfl⟩

theorem aux_lem_32107 : aux_sym_8538 := by
  intro σ T hT L _ _ _ e n D y U hc hy hU
  letI : Algebra aux_sym_7787 L := (IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] L).toRingHom.toAlgebra
  have hq : ∀ c : aux_sym_7787, IsAlgebraic ℚ (algebraMap aux_sym_7787 L c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] L)
  let D' : Fin n → Derivation aux_sym_7787 L L := fun a => derivationAlgHomDef_29 hq (D a)
  let u' : U → Fin n → L := fun β => β.1
  have hy' : ∀ a b, D' a (y b) = if a = b then 1 else 0 := hc.dual
  have hu : ∀ β, auxDef_7729 D' (u' β) ≠ 0 := fun β => (hU β.1 β.2).1
  have alg : ∀ β i, IsAlgebraic (adjoin aux_sym_7787 (Set.range y)) (u' β i) := fun β i => by
    have h1 := hc.tb.isAlgebraic_field.isAlgebraic (u' β i)
    have hle : (adjoin ℚ (Set.range y)).toSubalgebra ≤ ((adjoin aux_sym_7787 (Set.range y)).restrictScalars ℚ).toSubalgebra :=
      fun x hx => (adjoin_le_iff.2 (subset_adjoin aux_sym_7787 (Set.range y)) :
        adjoin ℚ (Set.range y) ≤ (adjoin aux_sym_7787 (Set.range y)).restrictScalars ℚ) hx
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  obtain ⟨R, hR⟩ := subfield_iff_lem_2 σ
  let z : aux_sym_5167.V.AuxStruct13 L σ.Q := ⟨⊤, e.comp (Subring.subtype ⊤)⟩
  have aux_sym_529 : ∀ g : L, z.val g = e g := fun g => dif_pos trivial
  have hp2 : ∀ s, σ.aux_sym_9676 ![1, e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)] ≠ ⊤ := by
    rintro (b | p)
    · exact (hT _ (hy b)).2
    · exact (hT _ ((hU p.1.1 p.1.2).2 p.2)).2
  have hp1 : ∀ o, e (optionDef_146 y u' o) ∈ R := by
    rintro (_ | b | p)
    · show e 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact (hR _).2 (hT _ (hy b)).1
    · exact (hR _).2 (hT _ ((hU p.1.1 p.1.2).2 p.2)).1
  have aux_sym_446 : Subfield.closure (Set.range (optionDef_146 y u')) ≤ R.comap e :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => hp1 o)
  let K0 : aux_sym_349 := aux_sym_349.gen (fun _ : Fin 0 => (0 : aux_sym_7787))
  have aux_sym_4786 : aux_sym_10004.AuxNs5212 σ (fun _ => K0) := fun C => by
    have := σ.le_of_eventually_lem (f := fun _ : σ.I => (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) *
        (1 + Real.log |(NumberField.discr K0.F : ℝ)|)) (g := fun _ => 0) (p := 1) (q := 0)
      (C := (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr K0.F : ℝ)|))
      zero_le_one le_rfl (.of_forall fun _ => le_of_eq (by ring))
    rw [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
    exact this
  have aux_sym_8036 : σ.aux_sym_9676 (fun o => z.val (optionDef_146 y u' o)) ≠ ⊤ := by
    have e1 : (fun o => z.val (optionDef_146 y u' o)) =
        fun o : Option _ => o.elim 1 (fun s => e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)) := by
      funext o
      rw [aux_sym_529]
      rcases o with _ | s
      · exact map_one e
      · rfl
    rw [e1]
    exact σ.option_ne_lem _ hp2
  have key : σ.eventuallyEnnrealNnrealDef (fun β : U => z.val (auxDef_7729 D' (u' β))) (fun β i => z.val (u' β i)) 0 :=
    σ.of_ennreal_nnreal_lem_2 aux_sym_8036 fun ε hε => by
      obtain ⟨G, hG, h⟩ := aux_sym_10004.aux_sym_10866.subfield_eventually_mem_of_derivation_lem aux_sym_10004.aux_sym_10866.aux_lem_1955 D' y hy' u' hu alg ε hε
      exact h σ z (fun _ => K0) aux_sym_4786 (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
        have h_step_52882 : e g ∈ R := aux_sym_446 (hG g hg)
        rw [aux_sym_529]
        exact ((hR _).1 h_step_52882).mono fun i ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem K0.F q)
  have aux_sym_4295 : σ.eventuallyEnnrealNnrealDef (fun β : U => e (auxDef_7729 D' (u' β))) (fun β i => e (u' β i)) 0 := by
    simpa only [aux_sym_529] using key
  exact aux_sym_4295

end

end AuxNs5267.AuxStruct4
