import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.CoreArithmetic.MatrixLinearNs1292MatrixCardExists
import Proofs.LinearRecurrence.LinearRecurrenceNs146ComplexAnalyticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2802
open PureShimura Matrix PureShimura.LT PureShimura.LT.A PureShimura.L Complex Submodule PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 PureShimura.MatrixLinearNs832.LinearRecurrenceNs146
variable {F G : Sc} {R : ℕ} {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 U : MatrixLinearNs1520 D.n}

theorem submodule_eq_zero_lem_10 (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) : D.cen 𝔱 = 𝔱 := Submodule.ext fun x => by
  rw [a x, PolynomialRingsNs280.cen]
  simp only [mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [matrix_eq_lem_1910, neg_eq_zero]

theorem matrix_eq_zero_lem_4 : coeff_deg_sum_mem_lem (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem matrix_linear_prop_lem_860 (x y : IsPolynomialRingsEqPred490 D.n ℚ) : coeff_deg_sum_mem_lem (x + y) = coeff_deg_sum_mem_lem x + coeff_deg_sum_mem_lem y := funext fun _ => Rat.cast_add _ _
theorem convex_measure_eq_zero_lem_20 (t : ℚ) (x : IsPolynomialRingsEqPred490 D.n ℚ) : coeff_deg_sum_mem_lem (t • x) = (t : ℂ) • coeff_deg_sum_mem_lem x := funext fun _ => Rat.cast_mul _ _
theorem abs_le_lem_906 (h : WittSubspaceNs628 R U) : core_arithmetic_le_lem U ≤ span ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 R x} := submodule_le_lem_38.2 fun u m => by
  replace m := h m
  induction m using span_induction with
  | mem x p => exact subset_span ⟨matrix_linear_iff_lem_1016.2 p.1, fun i => coeff_ne_zero_lem_18 (Rat.castHom ℂ) (p.2 i)⟩
  | zero => rw [matrix_eq_zero_lem_4]; exact zero_mem _
  | add x y _ _ p q => rw [matrix_linear_prop_lem_860]; exact add_mem p q
  | smul t x _ p => rw [convex_measure_eq_zero_lem_20]; exact smul_mem _ _ p

theorem artin_galois_exists_lem_44 {V : MatrixLinearNs1520 D.n} (h : U ≤ V) : core_arithmetic_le_lem U ≤ core_arithmetic_le_lem V := submodule_le_lem_38.2 fun _ m => matrix_linear_iff_lem_1016.2 (h m)

theorem poly_eq_lem_2 (r : IsCoreArithmeticExistsPred420 F) (sl : PolynomialRingsNs1906 R D.L) (b : CoreArithmeticNs3762.ContainsSpecialLinear D c 𝔱) (matrixLinearDef_1370 : WittSubspaceNs628 R 𝔱) {x : IsPolynomialRingsEqPred490 D.n ℂ} (n : x ∉ core_arithmetic_le_lem 𝔱)
    (e : ∀ h ∈ core_arithmetic_le_lem 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ x = l • x) : ∃ s : ℂ, s ≠ 0 ∧ LinearRecurrenceNs128 (F R) (s • x) := by
  choose! l hl using e
  exact (r D R 𝔱 c (fun t => l (coeff_deg_sum_mem_lem t)) x ⊤ sl b.1 (submodule_eq_zero_lem_10 b.2.1) matrixLinearDef_1370 n fun t m =>
    ⟨hl _ (matrix_linear_iff_lem_1016.2 m), IntermediateField.mem_top⟩).2.imp fun s p => ⟨p.1, p.2.1⟩

theorem core_arithmetic_prop_lem_3652 (g : ArtinGaloisNs3068 F G) (r : IsCoreArithmeticExistsPred420 F) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) (b : ArtinGaloisNs1806 R D c 𝔱) :
    (∀ U, CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U → WittSubspaceNs628 (G R) U) ∧ {U | CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U}.encard ≤ G R := by
  classical
  obtain ⟨sd, b, st, -⟩ := b
  have sl : PolynomialRingsNs1906 R D.L := ⟨sd.1, sd.2.1⟩
  have h := b.1
  have a := b.2.1
  obtain ⟨I, _, β, χ, e, s⟩ := IsFinrankHasSumSumExistsPred h a
  have y := artin_galois_iff_lem_40.2 h.2.2
  have core_arithmetic_ne_zero_lem_632 : ∀ U, CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U → ∀ y ∈ core_arithmetic_le_lem U, ∀ j, β.repr y j ≠ 0 → β j ∉ core_arithmetic_le_lem 𝔱 → β j ∈ core_arithmetic_le_lem U := fun U u y m j d n =>
    IsCoreArithmeticExistsPred22 β (fun k f => ((s j).resolve_left n k f).elim fun t g => ⟨_, _, e t, g, fun _ => linear_recurrence_eq_zero_lem_28
      (fun r r' w w' => matrix_eq_lem_2240 (L := D.L) r w ▸ matrix_linear_iff_lem_1016.2 (u.2.1 r r' w w')) t.2⟩) m d
  refine ⟨fun U u => ?_, ?_⟩
  · obtain ⟨V, v0, v1⟩ : ∃ V : MatrixLinearNs1520 D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ V) ∧
        ∀ W : MatrixLinearNs1520 D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W) → V ≤ W :=
      ⟨sInf {W | ∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W}, fun t p x q => mem_sInf.2 fun W w => w t p x q, fun W w => sInf_le w⟩
    have mvpoly_poly_ideal_mem_lem_34 := u.1.1.2.1
    have val_iff_lem_340 := v1 U u.2.1
    have v2 : ∀ {t x}, t ∈ core_arithmetic_le_lem 𝔱 → x ∈ core_arithmetic_le_lem U → B D.L t x ∈ core_arithmetic_le_lem V :=
      linear_recurrence_eq_zero_lem_28 fun r r' w w' => matrix_eq_lem_2240 (L := D.L) r w ▸ matrix_linear_iff_lem_1016.2 (v0 r r' w w')
    have IsMvpolyPolyCoeffNeZeroPred : ∀ y ∈ core_arithmetic_le_lem U, ∀ j, β.repr y j ≠ 0 → β j ∉ core_arithmetic_le_lem 𝔱 → β j ∈ core_arithmetic_le_lem V := fun y m j d n => by
      by_contra z
      refine n (artin_galois_mem_lem_1238 a fun t p => ?_)
      have k := v2 (matrix_linear_iff_lem_1016.2 p) (core_arithmetic_ne_zero_lem_632 U u y m j d n)
      have k' := e ⟨_, matrix_linear_iff_lem_1016.2 p⟩ j
      rw [k'] at k ⊢
      rw [of_not_not fun o => z ((smul_mem_iff _ o).1 k), zero_smul]
    have s1 : WittSubspaceNs628 (F (F R)) V := (matrixLinearDef_1370 D _ V V (sl.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g.1 R))).1 (submodule_le_lem_38.2 (v1
      { carrier := {x | coeff_deg_sum_mem_lem x ∈ span ℂ {x ∈ core_arithmetic_le_lem V | LinearRecurrenceNs128 (F R) x}}
        zero_mem' := by rw [Set.mem_setOf_eq, matrix_eq_zero_lem_4]; exact zero_mem _
        add_mem' := fun p q => by rw [Set.mem_setOf_eq, matrix_linear_prop_lem_860]; exact add_mem p q
        smul_mem' := fun t _ p => by rw [Set.mem_setOf_eq, convex_measure_eq_zero_lem_20]; exact smul_mem _ _ p }
      fun t p x q => show coeff_deg_sum_mem_lem (ad D.L ℚ t *ᵥ x) ∈ span ℂ {x ∈ core_arithmetic_le_lem V | LinearRecurrenceNs128 (F R) x} from coeff_mem_of_mvpoly_poly_lem β fun j d => by
        have n : β j ∉ core_arithmetic_le_lem 𝔱 := fun z => d (by
          rw [matrix_eq_lem_2240, co β (e ⟨_, matrix_linear_iff_lem_1016.2 p⟩), (smul_eq_zero.1 ((e ⟨_, matrix_linear_iff_lem_1016.2 p⟩ j).symm.trans
            (artin_galois_eq_zero_lem_244 a (matrix_linear_iff_lem_1016.2 p) z))).resolve_right (β.ne_zero j), zero_mul])
        obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := poly_eq_lem_2 r sl b st n fun t m => ⟨_, e ⟨t, m⟩ j⟩
        exact (smul_mem_iff _ linear_recurrence_eq_lem_476).1 (subset_span ⟨smul_mem _ _ (IsMvpolyPolyCoeffNeZeroPred _ (matrix_linear_iff_lem_1016.2 (u.2.1 t p x q)) j d n), linear_recurrence_eq_lem_486⟩)))
    have s2 := ((matrixLinearDef_1370 D _ V V (sl.mono (up g.1 R 0 2))).2.2.2 s1).2.2.1
    have du : D.deriv_sum_eq_of_coeff_lem V ≤ U := span_le.2 (by rintro _ ⟨x, p, x', q, rfl⟩; exact mvpoly_poly_ideal_mem_lem_34 x (val_iff_lem_340 p) x' (val_iff_lem_340 q))
    have core_arithmetic_le_lem_4728 : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V ⊔ D.deriv_sum_eq_of_coeff_lem V := fun x p v q => by
      obtain ⟨w, w', t, t', rfl⟩ := mem_sup.1 ((matrix_linear_iff_lem_1016 (U := V ⊔ 𝔱)).1 (coeff_mem_of_mvpoly_poly_lem β fun j d => (em (β j ∈ core_arithmetic_le_lem 𝔱)).elim
        (artin_galois_exists_lem_44 le_sup_right ·) fun n => artin_galois_exists_lem_44 le_sup_left (IsMvpolyPolyCoeffNeZeroPred _ (matrix_linear_iff_lem_1016.2 p) j d n)))
      rw [matrix_linear_eq_lem_7480, add_mulVec]
      exact add_mem (mem_sup_right (subset_span ⟨w, w', v, q, rfl⟩)) (mem_sup_left (v0 t t' v (val_iff_lem_340 q)))
    have core_arithmetic_le_lem_2850 : U ≤ V ⊔ D.deriv_sum_eq_of_coeff_lem V := u.1.2 _ (fun x p => sup_le (c := (V ⊔ D.deriv_sum_eq_of_coeff_lem V).comap (ad D.L ℚ x).mulVecLin)
      (core_arithmetic_le_lem_4728 x (sup_le val_iff_lem_340 du p)) (span_le.2 (by
        rintro _ ⟨v, q, w, q', rfl⟩
        show ad D.L ℚ x *ᵥ ad D.L ℚ v *ᵥ w ∈ V ⊔ D.deriv_sum_eq_of_coeff_lem V
        rw [matrix_linear_eq_lem_128, matrix_eq_lem_1910 v]
        exact add_mem (core_arithmetic_le_lem_4728 _ (mvpoly_poly_ideal_mem_lem_34 x (sup_le val_iff_lem_340 du p) v (val_iff_lem_340 q)) w q') (neg_mem (core_arithmetic_le_lem_4728 _ (mvpoly_poly_ideal_mem_lem_34 x (sup_le val_iff_lem_340 du p) w (val_iff_lem_340 q')) v q)))))
      fun w p => by
        rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 h.1 p.2, ← artin_galois_iff_lem_40, inj_eq_lem_266]
        exact artin_galois_exists_lem_44 le_sup_left (v2 y (artin_galois_iff_lem_40.2 (matrix_linear_mem_of_submodule_lem_232 u.1.1.2.2 w p.1)))
    exact core_arithmetic_le_lem_2850.trans (sup_le (le_trans s1 (span_mono fun x p => ⟨val_iff_lem_340 p.1, p.2.mono (g.mvpoly_poly_tot_deg_ne_zero_lem R 2)⟩))
      (le_trans s2 (span_mono fun x p => ⟨du p.1, p.2.mono (g.mvpoly_poly_tot_deg_ne_zero_lem R 3)⟩)))
  · have k : ∀ U U', CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U → CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U' → {j | β j ∈ core_arithmetic_le_lem U} = {j | β j ∈ core_arithmetic_le_lem U'} → U ≤ U' :=
      fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => by
        rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 h.1 b.2, ← artin_galois_iff_lem_40, inj_eq_lem_266]
        refine mem_comap.1 (coeff_mem_of_mvpoly_poly_lem β fun j d => mem_comap.2 ((em (β j ∈ core_arithmetic_le_lem 𝔱)).elim (fun z => artin_galois_eq_zero_lem_244 a y z ▸ zero_mem _) fun z => ?_))
        exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (core_arithmetic_ne_zero_lem_632 U u _ (artin_galois_iff_lem_40.2 (matrix_linear_mem_of_submodule_lem_232 u.1.1.2.2 w b.1)) j d z))
    refine (Set.encard_le_encard_of_injOn (f := fun U => {j | β j ∈ core_arithmetic_le_lem U}) (Set.mapsTo_univ _ _) fun U u U' u' q =>
      (k U U' u u' q).antisymm (k U' U u' u q.symm)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, ← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
    exact Nat.cast_le.2 ((PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (Nat.le_add_left _ _) (sl.2.1.trans (Nat.le_add_right _ _))).trans
      ((artin_galois_le_lem_2222 (k := 1) g.1 sl.1).trans (g.mvpoly_poly_tot_deg_ne_zero_lem R 1)))

theorem artin_galois_eq_lem_5466 (g : ArtinGaloisNs3068 F G) (r : IsCoreArithmeticExistsPred420 F) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) : IsNcardAbsLePred14 G := by
  refine ⟨fun D c 𝔱 R b => ⟨(core_arithmetic_prop_lem_3652 g r matrixLinearDef_1370 b).1, ENat.toNat_le_of_le_coe (core_arithmetic_prop_lem_3652 g r matrixLinearDef_1370 b).2, ?_⟩,
    fun D c 𝔱 R b => (core_arithmetic_prop_lem_3652 g r matrixLinearDef_1370 b).2⟩
  obtain ⟨sd, b, st, -⟩ := b
  obtain ⟨-, -, β, -, e⟩ := matrix_linear_iff_lem_120 D c 𝔱 b
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := exists_fun_fin_finrank_span_eq ℂ {z : IsPolynomialRingsEqPred490 D.n ℂ | LinearRecurrenceNs128 (G R) z ∧
    (∀ h ∈ core_arithmetic_le_lem 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : CoreArithmeticNs1920 D.n ℂ, MatrixLinearNs2814 D.L g → (∀ h ∈ core_arithmetic_le_lem 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : IsPolynomialRingsEqPred490 D.n ℂ | _} = H at f f1 f2 linear_recurrence_eq_lem_228
  have t : ⊤ ≤ span ℂ H := fun y _ => coeff_mem_of_mvpoly_poly_lem β fun j _ => (em (β j ∈ core_arithmetic_le_lem 𝔱)).elim (fun z => span_mono (fun x p => hG.le
    ⟨p.2.mono (g.mvpoly_poly_tot_deg_ne_zero_lem R 0), fun t m => ⟨0, (artin_galois_eq_zero_lem_244 b.2.1 m p.1).trans (zero_smul _ _).symm⟩,
      fun g _ m => ⟨1, (m _ p.1).trans (one_smul _ _).symm⟩⟩) (abs_le_lem_906 st z)) fun z => by
    obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := poly_eq_lem_2 r ⟨sd.1, sd.2.1⟩ b st z (e j).1
    exact (smul_mem_iff _ linear_recurrence_eq_lem_476).1 (subset_span (hG.le ⟨linear_recurrence_eq_lem_486.mono (g.mvpoly_poly_tot_deg_ne_zero_lem R 1), fun t m => ((e j).1 t m).imp fun l o => by
      rw [mulVec_smul, o, smul_comm], fun g g1 g2 => ((e j).2 g g1 g2).imp fun l o => by rw [mulVec_smul, o, smul_comm]⟩))
  subst hG
  refine ⟨(Module.Basis.mk linear_recurrence_eq_lem_228 (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2802
