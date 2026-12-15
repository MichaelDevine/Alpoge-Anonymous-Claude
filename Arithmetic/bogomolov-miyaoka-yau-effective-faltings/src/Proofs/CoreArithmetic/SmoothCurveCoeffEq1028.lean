import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

section h_step_hyp_11492
open scoped LaurentSeries
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem coeff_eq_lem_1028 {x y : k⸨X⸩} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have h1 := HahnSeries.coeff_mul_order_add_order x y
    rwa [← h, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, show x.order = 0 by omega,
      show y.order = 0 by omega] at h1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [HahnSeries.coeff_eq_zero_of_lt_order (HahnSeries.order_mul hx0 hy0 ▸ h)]
  rcases show 0 < x.order ∨ 0 < y.order by omega with h | h <;>
    simp [HahnSeries.coeff_eq_zero_of_lt_order h]

theorem core_arithmetic_eq_lem_2778 (j : K →ₐ[k] k⸨X⸩) {f h : K} (hf : f ≠ 0) (hh : h ≠ 0) :
    (j (f * h)).order = (j f).order + (j h).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 hf) ((map_ne_zero j).2 hh)]

theorem abs_eq_lem_662 (j : K →ₐ[k] k⸨X⸩) (f : K) : (j f⁻¹).order = -(j f).order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · have := core_arithmetic_eq_lem_2778 j hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega

theorem coeff_abs_iff_lem_2 (x : k⸨X⸩) : 0 ≤ x.order ↔ ∀ i < 0, x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

theorem core_arithmetic_iff_lem_172 (j : K →ₐ[k] k⸨X⸩) :
    ∃ P : ValuationSubring K, ∀ y, y ∈ P ↔ 0 ≤ (j y).order := by
  refine ⟨⟨{ carrier := {y | 0 ≤ (j y).order}
             mul_mem' := fun {a b} ha hb => ?_
             one_mem' := by simp
             add_mem' := fun {a b} ha hb => ?_
             zero_mem' := by simp
             neg_mem' := fun {a} ha => by simpa using ha }, fun x => ?_⟩, fun _ => Iff.rfl⟩
  · obtain rfl | h := eq_or_ne a 0
    · simp
    obtain rfl | h' := eq_or_ne b 0
    · simp
    exact (add_nonneg ha hb).trans_eq (core_arithmetic_eq_lem_2778 j h h').symm
  · simp only [Set.mem_ofPred_eq, coeff_abs_iff_lem_2] at ha hb ⊢
    intro i hi
    simp [ha i hi, hb i hi]
  · change 0 ≤ (j x).order ∨ 0 ≤ (j x⁻¹).order
    rw [abs_eq_lem_662]
    omega


theorem core_arithmetic_prop_lem_3386 {R S E : Type} [CommRing R] [CommRing S] [Field E] [Algebra R E]
    [Algebra S E] {A : Subalgebra R E} {B : Subalgebra S E} (h : ∀ x, x ∈ A → x ∈ B) {f : E}
    (hf : IsIntegral A f) : IsIntegral B f :=
  IsIntegral.map_of_comp_eq (S := E) (T := B) (U := E)
    { toFun := fun x => ⟨x.1, h _ x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl } (RingHom.id E) (RingHom.ext fun _ => rfl) hf

theorem coeff_le_lem_10 {F E : Type} [Field F] [Field E] [Algebra F E] (O : ValuationSubring F)
    (j : E →ₐ[F] F⸨X⸩) {ψ : E} (hψ : 0 < (j ψ).order) {b : E}
    (hb : IsIntegral (Algebra.adjoin O {ψ}) b) : 0 ≤ (j b).order ∧ (j b).coeff 0 ∈ O := by
  obtain ⟨P, hP⟩ := core_arithmetic_iff_lem_172 j
  let ev : P →+* F :=
    { toFun := fun y => (j y).coeff 0
      map_one' := by simp
      map_mul' := fun a b => by simpa using coeff_eq_lem_1028 ((hP _).1 a.2) ((hP _).1 b.2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let S : Subring E := (O.toSubring.comap ev).map P.subtype
  have hS : ∀ x, x ∈ Algebra.adjoin O {ψ} → x ∈ S := by
    intro x hx
    rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure] at hx
    refine (Subring.closure_le.2 ?_) hx
    rintro x (⟨c, rfl⟩ | hx)
    · have hc : algebraMap O E c ∈ P := (hP _).2 (by
        rw [show algebraMap O E c = algebraMap F E c from rfl, j.commutes,
          Genus.matrix_linear_le_lem_1900]
        exact HahnSeries.order_C.ge)
      refine Subring.mem_map.2 ⟨⟨_, hc⟩, ?_, rfl⟩
      show (j (algebraMap F E c)).coeff 0 ∈ O
      rw [j.commutes, Genus.matrix_linear_le_lem_1900, HahnSeries.coeff_single_same]
      exact c.2
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine Subring.mem_map.2 ⟨⟨_, (hP _).2 hψ.le⟩, ?_, rfl⟩
      show (j x).coeff 0 ∈ O
      rw [HahnSeries.coeff_eq_zero_of_lt_order hψ]
      exact O.zero_mem
  have hSP : ∀ x, x ∈ S → x ∈ P := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  let e : Algebra.adjoin O {ψ} →+* P :=
    { toFun := fun x => ⟨x.1, hSP _ (hS _ x.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h_le_hyp_8214 : b ∈ P := by
    have h1 : IsIntegral P b :=
      IsIntegral.map_of_comp_eq e (RingHom.id E) (RingHom.ext fun _ => rfl) hb
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
    exact hy ▸ y.2
  have matrix_linear_eq_lem_6442 : ∀ x, ev (e x) ∈ O := by
    intro x
    obtain ⟨y, hy, hyx⟩ := hS _ x.2
    have : e x = y := Subtype.ext hyx.symm
    rw [this]
    exact hy
  let e2 : Algebra.adjoin O {ψ} →+* O := (ev.comp e).codRestrict O matrix_linear_eq_lem_6442
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hb
  have key : Polynomial.eval₂ (algebraMap O F) (ev ⟨b, h_le_hyp_8214⟩) (p.map e2) = 0 := by
    rw [Polynomial.eval₂_map,
      show (algebraMap O F).comp e2 = ev.comp e from RingHom.ext fun _ => rfl,
      ← Polynomial.hom_eval₂]
    have h0 : Polynomial.eval₂ e ⟨b, h_le_hyp_8214⟩ p = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ p e P.subtype ⟨b, h_le_hyp_8214⟩
      rw [show P.subtype.comp e = algebraMap (Algebra.adjoin O {ψ}) E from RingHom.ext fun _ => rfl]
        at this
      exact this.trans hp
    rw [h0, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨_, matrix_linear_eq_lem_7668.map e2, key⟩
  refine ⟨(hP _).1 h_le_hyp_8214, ?_⟩
  rw [show (j b).coeff 0 = ev ⟨b, h_le_hyp_8214⟩ from rfl, ← hy]
  exact y.2

end h_step_hyp_11492
theorem core_arithmetic_eq_lem_4110 : IsCoreArithmeticEqPred2330 := by
  intro hB hS F K _ _ _ _ g w O j hO hg ht V φ hφ
  obtain ⟨⟨κ, L, _, _, _, ρ, hV, hρ, hc, hL, h_step_hyp_8498, IsPolyCoeffNatDegLePred6⟩, hoff, h_step_hyp_30152⟩ := hφ
  let D : MilnorWood.Field.MatrixLinearNs112 F K g :=
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ,
      mem := fun a => ⟨hO a, hV a⟩, combinatorics_graph_eq_lem_462 := hρ, constants := hc, genus := ⟨hg, hL⟩,
      regular := ⟨h_step_hyp_8498, IsPolyCoeffNatDegLePred6⟩ }
  obtain ⟨-, -, zmodDef_48, hint⟩ := hB.regular F K g D
  have h_eq_hyp_890 := (hint φ.1 (Set.mem_insert _ _)).2
  obtain ⟨-, -, polynomial_rings_eq_lem_148⟩ := hS F K g j hg ht φ.1 (-(j φ.1).order).toNat hoff (by omega) (by omega)
  have h_step_hyp_50286 : (Algebra.adjoin O {φ.1}).toSubring =
      (Algebra.adjoin O.toSubring {φ.1}).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Algebra.adjoin_eq_ring_closure]
    rfl
  have h1 : ∀ f, f ∈ convex_measure_eq_lem_122 O φ.1 ↔ Field.IsArtinGaloisExistsPred56 j f ∧ f ∈ V := by
    intro f
    have e1 : IsIntegral (Algebra.adjoin O {φ.1}) f ↔
        IsIntegral (Algebra.adjoin O.toSubring {φ.1}) f :=
      ⟨core_arithmetic_prop_lem_3386 fun x hx => by
          rw [← Subalgebra.mem_toSubring, ← h_step_hyp_50286]; exact hx,
        core_arithmetic_prop_lem_3386 fun x hx => by
          rw [← Subalgebra.mem_toSubring, h_step_hyp_50286]; exact hx⟩
    rw [show f ∈ convex_measure_eq_lem_122 O φ.1 ↔ IsIntegral (Algebra.adjoin O {φ.1}) f from Iff.rfl, e1]
    exact (h_eq_hyp_890 f).trans ⟨fun h => ⟨(polynomial_rings_eq_lem_148 f).1 h.2, h.1⟩, fun h => ⟨h.2, (polynomial_rings_eq_lem_148 f).2 h.1⟩⟩
  have h3 : ∀ f ∈ convex_measure_eq_lem_122 F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ convex_measure_eq_lem_122 O φ.1 := by
    intro f hf
    have hfo : Field.IsArtinGaloisExistsPred56 j f := (polynomial_rings_eq_lem_148 f).1 hf
    by_cases h_cont_hyp_40 : f ∈ V
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact (h1 f).2 ⟨hfo, h_cont_hyp_40⟩⟩
    obtain ⟨a, ha⟩ := zmodDef_48 f
    have hv1 : 1 < V.valuation f := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]
      exact h_cont_hyp_40
    have h_subset_hyp_164 : algebraMap F K a ∉ V := by
      rw [← ValuationSubring.valuation_le_one_iff, not_le]
      exact ha ▸ hv1
    have hwa : 1 < w a := by
      rw [← not_le]
      exact fun h => h_subset_hyp_164 ((hV a).2 h)
    have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at hwa
    have h_mem_hyp_1278 : a⁻¹ ∈ O := by
      rw [hO, map_inv₀]
      exact inv_le_one_of_one_le₀ hwa.le
    refine ⟨⟨a⁻¹, h_mem_hyp_1278⟩, fun h => inv_ne_zero ha0 (congrArg Subtype.val h), (h1 _).2 ⟨?_, ?_⟩⟩
    · intro P hPc h_step_hyp_38010
      rw [Algebra.smul_def]
      exact mul_mem (hPc _) (hfo P hPc h_step_hyp_38010)
    · rw [Algebra.smul_def, ← ValuationSubring.valuation_le_one_iff, map_mul]
      show V.valuation (algebraMap F K a⁻¹) * V.valuation f ≤ 1
      rw [map_inv₀ (algebraMap F K), Valuation.map_inv, ← ha,
        inv_mul_cancel₀ (zero_lt_one.trans hv1).ne']
  refine ⟨h1, ?_, h3, ?_⟩
  · apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      exact (polynomial_rings_eq_lem_148 x).2 ((h1 x).1 hx).1
    · intro f hf
      obtain ⟨a, ha0, haf⟩ := h3 f hf
      have h_ne_zero_hyp_982 : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
      have hf' : f = (a : F)⁻¹ • (a • f) := by
        rw [show a • f = (a : F) • f from rfl, smul_smul, inv_mul_cancel₀ h_ne_zero_hyp_982, one_smul]
      rw [hf']
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin haf) _
  · have hψ : 0 < (j φ.1⁻¹).order := by
      rw [abs_eq_lem_662]
      omega
    refine ⟨{ toFun := fun b => ⟨(j b.1).coeff 0, (coeff_le_lem_10 O j hψ b.2).2⟩
              map_one' := Subtype.ext (by show (j 1).coeff 0 = 1; simp)
              map_mul' := fun a b => Subtype.ext (by
                show (j (a.1 * b.1)).coeff 0 = (j a.1).coeff 0 * (j b.1).coeff 0
                rw [map_mul]
                exact coeff_eq_lem_1028 (coeff_le_lem_10 O j hψ a.2).1
                  (coeff_le_lem_10 O j hψ b.2).1)
              map_zero' := Subtype.ext (by show (j 0).coeff 0 = 0; simp)
              map_add' := fun a b => Subtype.ext (by
                show (j (a.1 + b.1)).coeff 0 = (j a.1).coeff 0 + (j b.1).coeff 0
                simp)
              commutes' := fun c => Subtype.ext (by
                show (j (algebraMap F K c)).coeff 0 = c
                rw [j.commutes, Genus.matrix_linear_le_lem_1900, HahnSeries.coeff_single_same]) },
      fun b => ⟨(coeff_le_lem_10 O j hψ b.2).1, rfl⟩⟩

end Arithmetic2.SmoothCurve
