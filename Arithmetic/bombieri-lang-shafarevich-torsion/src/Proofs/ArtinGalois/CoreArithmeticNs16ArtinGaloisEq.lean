import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisNs2378
import Proofs.MatrixLinear.ArtinGaloisNs3144MvpolyPolySupp
set_option autoImplicit false

namespace MatrixLinearNs2160.CoreArithmeticNs16
open ArtinGaloisNs3042 PolynomialRingsNs IntermediateField Filter ENNReal

noncomputable section

theorem artin_galois_eq_zero_lem_190 {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L) {a : L} (ha : IsAlgebraic ℚ a) :
    d a = 0 := by
  have hi := ha.isIntegral
  have h := d.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero] at h
  have hs : (minpoly ℚ a).Separable := (minpoly.irreducible hi).separable
  exact (smul_eq_zero.1 h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a))

def artinGaloisDef_1292 {L : Type} [Field L] [CharZero L] [Algebra ArtinGaloisStruct462 L]
    (hq : ∀ c : ArtinGaloisStruct462, IsAlgebraic ℚ (algebraMap ArtinGaloisStruct462 L c)) (d : Derivation ℚ L L) : Derivation ArtinGaloisStruct462 L L :=
  Derivation.mk' ⟨⟨d, fun x y => d.map_add x y⟩, fun c x => by
    show d (c • x) = c • d x
    rw [Algebra.smul_def, d.leibniz, artin_galois_eq_zero_lem_190 d (hq c), smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]⟩
    fun a b => d.leibniz a b

theorem artin_galois_iff_lem_630 (σ : CoreArithmeticNs3364) : ∃ R : Subfield σ.Q, ∀ a, a ∈ R ↔ ArtinGaloisNs2632 a := by
  refine ⟨{ carrier := {a | ArtinGaloisNs2632 a}
            mul_mem' := fun {a b} (ha : ArtinGaloisNs2632 a) (hb : ArtinGaloisNs2632 b) => show ArtinGaloisNs2632 (a * b) by
              filter_upwards [ha, hb, σ.combinatorics_graph_eventually_lem_20 a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p * q, by rw [h, hp, hq, Rat.cast_mul]⟩
            one_mem' := show ArtinGaloisNs2632 (1 : σ.Q) by
              filter_upwards [σ.artin_galois_eventually_lem_120] with i h
              exact ⟨1, by rw [h, Rat.cast_one]⟩
            add_mem' := fun {a b} (ha : ArtinGaloisNs2632 a) (hb : ArtinGaloisNs2632 b) => show ArtinGaloisNs2632 (a + b) by
              filter_upwards [ha, hb, σ.artin_galois_eventually_lem_68 a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p + q, by rw [h, hp, hq, Rat.cast_add]⟩
            zero_mem' := show ArtinGaloisNs2632 (0 : σ.Q) by
              filter_upwards [σ.combinatorics_graph_eventually_lem_28] with i h
              exact ⟨0, by rw [h, Rat.cast_zero]⟩
            neg_mem' := fun {a} (ha : ArtinGaloisNs2632 a) => show ArtinGaloisNs2632 (-a) by
              filter_upwards [ha, σ.combinatorics_graph_iff_lem_24 (f := -σ.rep a) (by rw [Germ.coe_neg, CoreArithmeticNs3364.artin_galois_eventually_lem_144])] with i ⟨p, hp⟩ h
              exact ⟨-p, by rw [h, Pi.neg_apply, hp, Rat.cast_neg]⟩
            inv_mem' := fun a (ha : ArtinGaloisNs2632 a) => show ArtinGaloisNs2632 a⁻¹ by
              filter_upwards [ha, σ.artin_galois_eventually_lem_58 a] with i ⟨p, hp⟩ h
              exact ⟨p⁻¹, by rw [h, hp, Rat.cast_inv]⟩ }, fun _ => Iff.rfl⟩

theorem artin_galois_eq_lem_10146 : IsMatrixLinearNeZeroPred50 := by
  intro σ T hT L _ _ _ e n D y U hc hy hU
  letI : Algebra ArtinGaloisStruct462 L := (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] L).toRingHom.toAlgebra
  have hq : ∀ c : ArtinGaloisStruct462, IsAlgebraic ℚ (algebraMap ArtinGaloisStruct462 L c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] L)
  let D' : Fin n → Derivation ArtinGaloisStruct462 L L := fun a => artinGaloisDef_1292 hq (D a)
  let u' : U → Fin n → L := fun β => β.1
  have hy' : ∀ a b, D' a (y b) = if a = b then 1 else 0 := hc.dual
  have hu : ∀ β, IsInfPlaceFinPlaceExistsPred4 D' (u' β) ≠ 0 := fun β => (hU β.1 β.2).1
  have alg : ∀ β i, IsAlgebraic (adjoin ArtinGaloisStruct462 (Set.range y)) (u' β i) := fun β i => by
    have h1 := hc.tb.isAlgebraic_field.isAlgebraic (u' β i)
    have hle : (adjoin ℚ (Set.range y)).toSubalgebra ≤ ((adjoin ArtinGaloisStruct462 (Set.range y)).restrictScalars ℚ).toSubalgebra :=
      fun x hx => (adjoin_le_iff.2 (subset_adjoin ArtinGaloisStruct462 (Set.range y)) :
        adjoin ℚ (Set.range y) ≤ (adjoin ArtinGaloisStruct462 (Set.range y)).restrictScalars ℚ) hx
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  obtain ⟨R, hR⟩ := artin_galois_iff_lem_630 σ
  let z : Arithmetic2.V.CoreArithmeticNs62 L σ.Q := ⟨⊤, e.comp (Subring.subtype ⊤)⟩
  have artinGaloisDef_98 : ∀ g : L, z.val g = e g := fun g => dif_pos trivial
  have hp2 : ∀ s, σ.artinGaloisDef_1432 ![1, e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)] ≠ ⊤ := by
    rintro (b | p)
    · exact (hT _ (hy b)).2
    · exact (hT _ ((hU p.1.1 p.1.2).2 p.2)).2
  have hp1 : ∀ o, e (IsMatrixLinearExistsPred634 y u' o) ∈ R := by
    rintro (_ | b | p)
    · show e 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact (hR _).2 (hT _ (hy b)).1
    · exact (hR _).2 (hT _ ((hU p.1.1 p.1.2).2 p.2)).1
  have polynomial_rings_eq_lem_148 : Subfield.closure (Set.range (IsMatrixLinearExistsPred634 y u')) ≤ R.comap e :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => hp1 o)
  let K0 : WittSubspaceNs70 := WittSubspaceNs70.gen (fun _ : Fin 0 => (0 : ArtinGaloisStruct462))
  have val_fld_2864 : ArtinGaloisNs2890.ArtinGaloisNs2378 σ (fun _ => K0) := fun C => by
    have := σ.artin_galois_le_lem_10 (f := fun _ : σ.I => (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) *
        (1 + Real.log |(NumberField.discr K0.F : ℝ)|)) (g := fun _ => 0) (p := 1) (q := 0)
      (C := (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr K0.F : ℝ)|))
      zero_le_one le_rfl (.of_forall fun _ => le_of_eq (by ring))
    rw [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
    exact this
  have coeff_ne_zero_of_val_lem : σ.artinGaloisDef_1432 (fun o => z.val (IsMatrixLinearExistsPred634 y u' o)) ≠ ⊤ := by
    have e1 : (fun o => z.val (IsMatrixLinearExistsPred634 y u' o)) =
        fun o : Option _ => o.elim 1 (fun s => e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)) := by
      funext o
      rw [artinGaloisDef_98]
      rcases o with _ | s
      · exact map_one e
      · rfl
    rw [e1]
    exact σ.artin_galois_ne_lem_26 _ hp2
  have key : σ.IsArtinGaloisEventuallyPred4 (fun β : U => z.val (IsInfPlaceFinPlaceExistsPred4 D' (u' β))) (fun β i => z.val (u' β i)) 0 :=
    σ.artin_galois_prop_lem_912 coeff_ne_zero_of_val_lem fun ε hε => by
      obtain ⟨G, hG, h⟩ := ArtinGaloisNs2890.ArtinGaloisNs3144.artin_galois_mem_lem_976 ArtinGaloisNs2890.ArtinGaloisNs3144.matrix_linear_eq_lem_776 D' y hy' u' hu alg ε hε
      exact h σ z (fun _ => K0) val_fld_2864 (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
        have h_eq_hyp_9244 : e g ∈ R := polynomial_rings_eq_lem_148 (hG g hg)
        rw [artinGaloisDef_98]
        exact ((hR _).1 h_eq_hyp_9244).mono fun i ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem K0.F q)
  have core_arithmetic_eq_of_matrix_lem_356 : σ.IsArtinGaloisEventuallyPred4 (fun β : U => e (IsInfPlaceFinPlaceExistsPred4 D' (u' β))) (fun β i => e (u' β i)) 0 := by
    simpa only [artinGaloisDef_98] using key
  exact core_arithmetic_eq_of_matrix_lem_356

end

end MatrixLinearNs2160.CoreArithmeticNs16
