import Proofs.LinearRecurrence.SchemesCurvesNs116MatrixLinearEq
import Proofs.CoreArithmetic.BinaryPolynomialCoreArithmeticEq
import Proofs.MatrixLinear.WMatrixSumEq
import Proofs.LinearRecurrence.WittSubspaceNs1172MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.SchemesCurvesNs116
open Matrix PureShimura.L PureShimura.LT.A.K PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
open Algebra (adjoin)
open W (MatrixLinearNs2734 artin_galois_le_lem_2234 G)
open PolynomialRingsNs606.R (submodule_le_lem_38 submodule_le_lem_132 matrix_linear_mem_lem_540)

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {S H Z : CoreArithmeticNs3798 n ℂ} {a b z : IsPolynomialRingsEqPred490 n ℂ}
include matrix_eq_zero_lem_168
theorem snd (s : MatrixLinearNs2734 L S) : ∀ x ∈ S, (∀ y ∈ S, absSumDef_12 L x y = 0) → x = 0 := fun x m h =>
  have := s.matrix_linear_mem_lem_2370
  congrArg Subtype.val (polynomial_rings_dvd_of_mvpoly_poly_lem (F := ℂ) (L := artin_galois_le_lem_2234 s.1) (M := G L ℂ) (x := ⟨x, m⟩)
    (fun _ k => Subtype.ext (matrix_linear_eq_zero_lem_210 matrix_eq_zero_lem_168 (mulVec_injective (funext fun v => (k v).trans (zero_mulVec v).symm)))) fun y =>
    (LieModule.traceForm_apply_apply ..).trans ((congrArg (LinearMap.trace ℂ (IsPolynomialRingsEqPred490 n ℂ)) (LinearMap.ext fun v =>
      mulVec_mulVec v (ad L ℂ x) (ad L ℂ y.1))).trans ((trace_toLin'_eq _).trans ((matrix_linear_eq_lem_12614 x y.1).symm.trans (h _ y.2)))))
variable (d : PolynomialRingsNs64 (ad L ℂ a)) (matrix_eq_lem_2602 : a ∈ H) (IsMatrixLinearLePred76 : ∀ b ∈ H, (spectrum ℂ (ad L ℂ b)).ncard ≤ (spectrum ℂ (ad L ℂ a)).ncard)
include d matrix_eq_lem_2602 IsMatrixLinearLePred76
theorem artin_galois_exists_of_prod_lem (s : MatrixLinearNs2734 L S) (l : S ≤ H) (h : Lie.Sub L H) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : b ∈ S) (k : ad L ℂ a *ᵥ b = 0) :
    ad L ℂ b ∈ adjoin ℂ {ad L ℂ a} := by
  obtain ⟨t, ⟨-, t1⟩, t2, matrix_linear_le_lem_2088⟩ := linear_recurrence_exists_lem_106 matrix_eq_zero_lem_168 (I := ⊤) (fun _ _ _ => trivial) d le_top matrix_eq_lem_2602 IsMatrixLinearLePred76 (h a matrix_eq_lem_2602) b (Submodule.mem_sup_left (l m)) k
  replace t1 : ad L ℂ t ∈ adjoin ℂ {ad L ℂ a} := t1
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_22 (z := b - t) s.1 (snd matrix_eq_zero_lem_168 s) fun w q => by
    rw [matrix_linear_eq_lem_7996, sub_mulVec]; exact sub_mem (s.1 b m w q) (artin_galois_exists_of_submodule_lem t1 N w q)
  obtain rfl := snd matrix_eq_zero_lem_168 s u u1 fun w q => by
    have := (core_arithmetic_eq_lem_20322 w q).1
    rwa [map_sub, LinearMap.sub_apply, linear_recurrence_eq_lem_432, matrix_linear_le_lem_2088 w (Submodule.mem_sup_left (l q)), zero_sub, neg_eq_zero] at this
  rw [sub_zero] at core_arithmetic_eq_lem_20322
  rwa [sub_eq_zero.1 (linear_recurrence_eq_zero_lem_42 matrix_eq_zero_lem_168 (x := b - t) fun y => ?_)]
  obtain ⟨v, v1, v2⟩ := s.matrix_linear_exists_lem_988 (P := ⊤) (Q := LinearMap.ker (absSumDef_12 L (b - t))) le_top (fun x q w _ => neg_eq_zero.1 (by
    rw [← matrix_linear_eq_lem_1504, linear_recurrence_eq_zero_lem_76 (core_arithmetic_eq_lem_20322 x q).2, map_zero, LinearMap.zero_apply])) (m := y) trivial
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at v2
  refine v2.trans (matrix_linear_eq_lem_4540 (W := ArtinGaloisNs2926 L S) d (fun y q => submodule_iff_lem_104.2 fun x r => ?_) (by
    rw [mulVec_sub, k, linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 t1 (matrix_linear_eq_zero_lem_986 a)), sub_self]) (fun y q r => (linear_recurrence_eq_lem_432 _ _).trans (linear_recurrence_eq_zero_lem_96 (linear_recurrence_eq_zero_lem_76 (by
      rw [matrix_linear_eq_lem_7996, sub_mulVec, submodule_iff_lem_104.1 q b m, linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 t1 r, sub_self])) t2)) v (submodule_iff_lem_104.2 v1))
  have := submodule_iff_lem_104.1 q _ (N x r)
  rwa [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, submodule_iff_lem_104.1 q x r, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec] at this
theorem IsAbsPropPred2 (c : ∀ x ∈ Z, ad L ℂ a *ᵥ x = 0 ∧ ∀ y ∈ Z, ad L ℂ x *ᵥ y = 0) (m : z ∈ Z) (mvpoly_poly_tot_deg_le_lem_236 : PolynomialRingsNs64 (ad L ℂ z))
    (h : ∀ (w w' : IsPolynomialRingsEqPred490 n ℂ) (ω ω' : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ), w ≠ 0 → w' ≠ 0 → (∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w) →
      (∀ x ∈ Z, ad L ℂ x *ᵥ w' = ω' x • w') → (∀ x ∈ Z ⊓ H, ω x = ω' x) → ω z = ω' z) : ad L ℂ z ∈ adjoin ℂ {ad L ℂ a} := by
  have t : ∀ (μ ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ∃ w, ∃ ω : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ, w ≠ 0 ∧
      ad L ℂ a *ᵥ w = μ • w ∧ ω z = ν ∧ ∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w := fun μ ν v o p q => by
    obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, polynomial_rings_lt_lem_158, complexAnalyticDef_128⟩ := cont_eq_of_mvpoly_poly_lem_28 (𝒜 := ad L ℂ '' Z) (by rintro _ ⟨x, r, rfl⟩ _ ⟨y, s, rfl⟩; exact linear_recurrence_eq_zero_lem_24 ((c x r).2 y s))
      ((ad L ℂ a).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ μ) ⊓ (ad L ℂ z).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ ν))
      ((Submodule.ne_bot_iff _).2 ⟨v, ⟨p, q⟩, o⟩) (by
        rintro _ ⟨x, r, rfl⟩ y ⟨s, s'⟩
        exact ⟨(val_mem_lem_58 (linear_recurrence_eq_zero_lem_24 (c x r).1) y).trans ((congrArg _ s).trans (mulVec_smul ..)),
          (val_mem_lem_58 (linear_recurrence_eq_zero_lem_24 ((c z m).2 x r)) y).trans ((congrArg _ s').trans (mulVec_smul ..))⟩)
    obtain ⟨i, complexAnalyticDef_66⟩ := Function.ne_iff.1 polynomial_rings_lt_lem_158
    have e : ∀ x (μ : ℂ), ad L ℂ x *ᵥ w = μ • w → ((w i)⁻¹ • LinearMap.proj i ∘ₗ (MatrixLinearNs2220 L).flip w) x = μ := fun x μ r =>
      (congrArg ((w i)⁻¹ * · i) r).trans ((congrArg ((w i)⁻¹ * ·) (mul_comm μ (w i))).trans (inv_mul_cancel_left₀ complexAnalyticDef_66 μ))
    exact ⟨w, _, polynomial_rings_lt_lem_158, abelianHeightsDef_260, e z ν complexAnalyticDef_38, fun x r => (complexAnalyticDef_128 _ ⟨x, r, rfl⟩).elim fun μ s => (e x μ s).symm ▸ s⟩
  have : ∀ μ : ℂ, ∃ ν' : ℂ, ∀ (ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ν = ν' := fun μ => by
    by_cases k : ∃ (ν : ℂ) (v : _), v ≠ 0 ∧ ad L ℂ a *ᵥ v = μ • v ∧ ad L ℂ z *ᵥ v = ν • v
    swap
    · exact ⟨0, fun ν v o p q => (k ⟨ν, v, o, p, q⟩).elim⟩
    obtain ⟨ν', v', o', p', q'⟩ := k
    refine ⟨ν', fun ν v o p q => ?_⟩
    obtain ⟨w, ω, polynomial_rings_lt_lem_158, abelianHeightsDef_260, rfl, complexAnalyticDef_38⟩ := t μ ν v o p q
    obtain ⟨w', ω', h_le_hyp_8910, h_step_hyp_36454, rfl, h_le_hyp_10930⟩ := t μ ν' v' o' p' q'
    refine h w w' ω ω' polynomial_rings_lt_lem_158 h_le_hyp_8910 complexAnalyticDef_38 h_le_hyp_10930 fun x r => ?_
    obtain ⟨s, ⟨-, s1⟩, s2⟩ := matrix_linear_prop_of_matrix_lem matrix_eq_zero_lem_168 (I := ⊤) (fun _ _ _ => trivial) d le_top matrix_eq_lem_2602 IsMatrixLinearLePred76 r.2 (c x r.1).1
    obtain ⟨ψ, f⟩ := linear_recurrence_exists_lem_110 (show ad L ℂ s ∈ adjoin ℂ {ad L ℂ a} from s1)
    have e : ∀ w (ν : ℂ), w ≠ 0 → ad L ℂ a *ᵥ w = μ • w → ad L ℂ x *ᵥ w = ν • w → ν = ψ μ := fun w ν o p q => by
      have : ad L ℂ (x - s) *ᵥ w = (ν - ψ μ) • w := by rw [matrix_linear_eq_lem_7996, sub_mulVec, q, f μ w p, sub_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 (this.symm.trans (linear_recurrence_eq_zero_lem_10 s2 this))).resolve_right o)
    exact (e w _ polynomial_rings_lt_lem_158 abelianHeightsDef_260 (complexAnalyticDef_38 x r.1)).trans (e w' _ h_le_hyp_8910 h_step_hyp_36454 (h_le_hyp_10930 x r.1)).symm
  choose ψ f using this
  obtain ⟨M, p, q⟩ := linear_recurrence_exists_lem_100 (ad L ℂ a) ψ
  rwa [sub_eq_zero.1 (linear_recurrence_eq_zero_lem_92 (M := ad L ℂ z - M) d mvpoly_poly_tot_deg_le_lem_236 (linear_recurrence_eq_zero_lem_24 (c z m).1).symm fun μ ν v r s => ?_)]
  obtain rfl | o := eq_or_ne v 0
  · exact mulVec_zero _
  · rw [sub_mulVec, s, q μ v r, f μ ν v o r s, sub_self]
end
theorem matrix_linear_exists_of_submodule_ncard_lem {D : PolynomialRingsNs280} {y} {V 𝔰 : CoreArithmeticNs3798 D.n ℂ} {a c} (hu : ComplexAnalyticNs174 y V) (artin_galois_le_lem_2234 : Lie.Sub D.L V) (e : 𝔰 = core_arithmetic_le_lem (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) ⊓ (V ⊔ core_arithmetic_le_lem (submoduleDef_176 y)))
    (k : LinearRecurrenceNs62 D.L 𝔰) (l : 𝔰 ≤ V) (m : D.submoduleDef_14 y = submoduleDef_176 y ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) (z : core_arithmetic_le_lem (submoduleDef_176 y) ≤ Submodule.span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)})
    (matrix_eq_lem_2602 : a ∈ V) (d : PolynomialRingsNs64 (ad D.L ℂ a)) (IsMatrixLinearLePred76 : ∀ b ∈ V, (spectrum ℂ (ad D.L ℂ b)).ncard ≤ (spectrum ℂ (ad D.L ℂ a)).ncard) :
    ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, ConvexMeasureCellNs6 D.L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ core_arithmetic_le_lem (submoduleDef_176 y), ad D.L ℂ s ∈ adjoin ℂ {ad D.L ℂ a} := by
  have c : ∀ x ∈ core_arithmetic_le_lem (D.submoduleDef_14 y), ∀ w ∈ core_arithmetic_le_lem (submoduleDef_176 y), ad D.L ℂ x *ᵥ w = 0 := fun x p w q => (submodule_le_lem_38 (S := ⊥)).2
    (fun _ r => (congrArg _ ((Submodule.mem_bot ℚ).1 r)).trans (map_zero _)) (matrix_linear_mem_lem_540 (V := D.submoduleDef_14 y) (W := submoduleDef_176 y) (W' := ⊥) (fun x p w q => matrix_linear_iff_lem_1120.1 q.2 x p) x p w q)
  have matrixLinearDef_1552 : core_arithmetic_le_lem (submoduleDef_176 y) ≤ core_arithmetic_le_lem (D.submoduleDef_14 y) := submodule_le_lem_38.2 fun _ r => submodule_le_lem_132 r.1
  obtain ⟨w, abelianHeightsDef_260, s, s1, rfl⟩ := Submodule.mem_sup.1 ((submodule_le_lem_38 (S := core_arithmetic_le_lem (submoduleDef_176 y) ⊔ core_arithmetic_le_lem (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)))).2 (fun x p => by
    obtain ⟨w, abelianHeightsDef_260, s, s1, rfl⟩ := Submodule.mem_sup.1 (m.le p)
    exact map_add (LT.matrixLinearDef_828 D.n) w s ▸ Submodule.add_mem_sup (submodule_le_lem_132 abelianHeightsDef_260) (submodule_le_lem_132 s1)) (hu.1 matrix_eq_lem_2602))
  have s2 : s ∈ 𝔰 := e.ge ⟨s1, add_sub_cancel_left w s ▸ sub_mem (Submodule.mem_sup_left matrix_eq_lem_2602) (Submodule.mem_sup_right abelianHeightsDef_260)⟩
  have r : ∀ x ∈ 𝔰, ad D.L ℂ (w + s) *ᵥ x = ad D.L ℂ s *ᵥ x := fun x p => by
    rw [matrix_linear_eq_lem_7480, add_mulVec, linear_recurrence_eq_zero_lem_76 (c x (hu.1 (l p)) w abelianHeightsDef_260), zero_add]
  refine ⟨𝔰 ⊓ LinearMap.ker (ad D.L ℂ (w + s)).mulVecLin, inf_le_left, fun x p q => ⟨p, (r x p).trans (linear_recurrence_eq_zero_lem_76 (q s ⟨s2,
    (r s s2).trans (matrix_linear_eq_zero_lem_986 s)⟩))⟩, fun _ p => sup_le (c := (adjoin ℂ {ad D.L ℂ (w + s)}).toSubmodule.comap (matrixDef_478 D.L ℂ)) (fun b p =>
      artin_galois_exists_of_prod_lem D.mem d matrix_eq_lem_2602 IsMatrixLinearLePred76 (W.abs_lt_lem_292 k) l artin_galois_le_lem_2234 (fun x q => (r x q).symm ▸ k.1 s s2 x q) p.1 p.2) (z.trans (Submodule.span_le.2 fun b p =>
        IsAbsPropPred2 D.mem d matrix_eq_lem_2602 IsMatrixLinearLePred76 (fun x q => ⟨c _ (hu.1 matrix_eq_lem_2602) x q, c x (matrixLinearDef_1552 q)⟩) p.1 (linear_recurrence_exists_of_separable_lem (separable_eq_of_matrix_prod_lem p.2)) fun v v' ω ω' o o' f f' g => ?_)) p⟩
  have := hu.2 2 ![1, -1] ![v, v'] ![ω, ω'] (Fin.forall_fin_two.2 ⟨⟨o, f⟩, o', f'⟩) (fun x q => by
    obtain ⟨u, u1, t, t1, rfl⟩ := Submodule.mem_sup.1 q.2
    simp [-map_add, g _ ⟨q.1, add_mem u1 (l (e.ge ⟨t1, add_sub_cancel_left u t ▸ sub_mem (Submodule.mem_sup_right q.1)
      (Submodule.mem_sup_left u1)⟩))⟩]) b p.1
  simpa [add_neg_eq_zero] using this

end PureShimura.BinaryPolynomial.SchemesCurvesNs116
