import Proofs.MatrixLinear.ArtinGaloisNs3056CoreArithmetic224
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.MatrixLinear.LTMatrixLinear828
import Proofs.ArtinGalois.LinearRecurrenceNs164PolynomialRingsNs1928

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.LinearRecurrenceNs146
open Matrix PureShimura.LT PureShimura.LT.A PureShimura.L Complex Submodule PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear)

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (β : Module.Basis I ℂ V) {f : V →ₗ[ℂ] V} {χ : I → ℂ} {y : V} {j : I}
theorem co (h : ∀ k, f (β k) = χ k • β k) (y : V) (k : I) : β.repr (f y) k = χ k * β.repr y k := by
  classical
  exact LinearMap.congr_fun (β.ext (f₁ := β.coord k ∘ₗ f) (f₂ := χ k • β.coord k) fun i => by
    by_cases d : i = k <;> simp [h, d]) y
theorem complex_analytic_eq_lem_226 (h : ∀ k, f (β k) = χ k • β k) {l : ℂ} (e : f y = l • y) (d : β.repr y j ≠ 0) : χ j = l :=
  mul_right_cancel₀ d (by rw [← co β h, e]; simp)
theorem IsCoreArithmeticExistsPred22 {N : Submodule ℂ V} (h : ∀ k, k ≠ j → ∃ (f : V →ₗ[ℂ] V) (χ : I → ℂ), (∀ k, f (β k) = χ k • β k) ∧ χ j ≠ χ k ∧ ∀ y ∈ N, f y ∈ N)
    (m : y ∈ N) (d : β.repr y j ≠ 0) : β j ∈ N := by
  classical
  obtain ⟨y, m, d, e⟩ : ∃ y ∈ N, β.repr y j ≠ 0 ∧ ∀ k ∈ Finset.univ.erase j, k ≠ j → β.repr y k = 0 := by
    induction Finset.univ.erase j using Finset.induction with
    | empty => exact ⟨y, m, d, nofun⟩
    | insert i s _ ih =>
      obtain ⟨y, m, d, e⟩ := ih
      obtain rfl | z := eq_or_ne i j
      · exact ⟨y, m, d, (Finset.forall_mem_insert _ _ _).2 ⟨fun a => (a rfl).elim, e⟩⟩
      obtain ⟨f, χ, a, b, c⟩ := h i z
      have t : ∀ k, β.repr (f y - χ i • y) k = (χ k - χ i) * β.repr y k := fun k => by simp [co β a, sub_mul]
      exact ⟨_, sub_mem (c y m) (smul_mem _ (χ i) m), t j ▸ mul_ne_zero (sub_ne_zero.2 b) d, (Finset.forall_mem_insert _ _ _).2
        ⟨fun _ => by rw [t, sub_self, zero_mul], fun k u w => by rw [t, e k u w, mul_zero]⟩⟩
  rw [← β.sum_repr y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ z => by
    rw [e k (by simp [z]) z, zero_smul]] at m
  exact (smul_mem_iff _ d).1 m
end
variable {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℂ}
section
variable (h : D.ConvexMeasureNs1540 𝔱 c) (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0)
include a
theorem artin_galois_eq_zero_lem_244 {y} (u : x ∈ core_arithmetic_le_lem 𝔱) (w : y ∈ core_arithmetic_le_lem 𝔱) : B D.L x y = 0 := linear_recurrence_eq_zero_lem_28 (V := ⊥) (fun u d w e => by
  rw [← matrix_eq_lem_2240, (a u).1 d w e]; exact funext fun _ => Rat.cast_zero) u w
theorem artin_galois_mem_lem_1238 (k : ∀ t ∈ 𝔱, B D.L (A.coeff_deg_sum_mem_lem t) x = 0) : x ∈ core_arithmetic_le_lem 𝔱 := convex_measure_iff_lem_52.2 fun φ => (a _).2 fun t u => by
  rw [matrix_eq_lem_1910, ← matrix_linear_eq_lem_12494, ← matrix_linear_eq_lem_13454, show ad D.L ℂ (matrixLinearDef_828 _ t) *ᵥ x = 0 from k t u, neg_eq_zero]; exact funext fun _ => φ.map_zero
include h
open LieAlgebra in
theorem IsFinrankHasSumSumExistsPred : ∃ (I : Type) (_ : Fintype I) (β : Module.Basis I ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) (χ : core_arithmetic_le_lem 𝔱 → I → ℂ), (∀ t k, B D.L t.1 (β k) = χ t k • β k) ∧
    ∀ j, β j ∈ core_arithmetic_le_lem 𝔱 ∨ ∀ k, k ≠ j → ∃ t, χ t j ≠ χ t k := by
  classical
  letI := primeDef_224 D.L ℂ
  letI := la D.L ℂ
  have := matrix_linear_eq_lem_12496 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := { core_arithmetic_le_lem 𝔱 with lie_mem' := fun u w => (congrArg (· ∈ core_arithmetic_le_lem 𝔱) (artin_galois_eq_zero_lem_244 a u w)).mpr (zero_mem _) }
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (artin_galois_eq_zero_lem_244 a x.2 y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => artin_galois_mem_lem_1238 a fun t u =>
    (mvpolyPolySumDef_28 (l := 0) (t := matrix_linear_prop_of_prime_lem_26 t) (connectedComponentIn_subset _ _ h.1) (inj_ne_zero_lem_10 ((inj_eq_lem_266 _ _).trans ((artin_galois_eq_zero_lem_244 a (artin_galois_iff_lem_40.2 h.2.2)
      (matrix_linear_iff_lem_1016.2 u)).trans (funext fun _ => rfl))))).2 (artin_galois_eq_zero_lem_244 a (matrix_linear_iff_lem_1016.2 u) ((H.mem_normalizer_iff' y).1 m _ (matrix_linear_iff_lem_1016.2 u))))
    H.le_normalizer⟩
  have : IsAddTorsionFree (IsPolynomialRingsEqPred490 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, β, w, hw⟩ := MatrixLinearStruct62 b
  refine ⟨I, inferInstance, β, fun t k => ∑ i, w k i * b.baseSupp i t, hw.norm_le_of_matrix_abs_lem_2, fun j => (em (w j = 0)).imp (hw.tor j) fun z k d => ?_⟩
  obtain ⟨i, e⟩ := Function.ne_iff.1 fun e => d (hw.inj j k e z).symm
  obtain ⟨t, u⟩ := matrix_linear_eq_lem_384 b (Pi.single i 1)
  exact ⟨t, by simpa [u, Pi.single_apply] using e⟩
end
theorem matrix_linear_iff_lem_120 : matrixMatrixDef_282 := fun D c 𝔱 ⟨h, a, _⟩ => by
  obtain ⟨I, _, β, χ, e, s⟩ := IsFinrankHasSumSumExistsPred h a
  have m : D.submoduleDef_14 c ≤ 𝔱 := sInf_le h.2
  have y := artin_galois_iff_lem_40.2 h.2.2
  refine ⟨⟨h.1, span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (a u).1 (m d) w (m f))⟩, ?_, ?_⟩
  · suffices k : ∀ U U', IsFinrankEqZeroPred c 𝔱 U → IsFinrankEqZeroPred c 𝔱 U' → {j | β j ∈ core_arithmetic_le_lem U} = {j | β j ∈ core_arithmetic_le_lem U'} → U ≤ U' from
      Set.Finite.of_finite_image (f := fun U => {j | β j ∈ core_arithmetic_le_lem U}) (Set.toFinite _) fun U u U' u' q =>
        (k U U' u u' q).antisymm (k U' U u' u q.symm)
    refine fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => ?_
    rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 h.1 b.2, ← artin_galois_iff_lem_40, inj_eq_lem_266]
    refine mem_comap.1 (coeff_mem_of_mvpoly_poly_lem β fun j d => mem_comap.2 ((s j).elim (fun z => artin_galois_eq_zero_lem_244 a y z ▸ zero_mem _) fun z => ?_))
    exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (IsCoreArithmeticExistsPred22 β (fun k f => (z k f).elim fun t g => ⟨_, _, e t, g, fun _ => linear_recurrence_eq_zero_lem_28
      (fun r r' w w' => matrix_eq_lem_2240 (L := D.L) r w ▸ matrix_linear_iff_lem_1016.2 (u.2.1 r r' w w')) t.2⟩) (artin_galois_iff_lem_40.2 (matrix_linear_mem_of_submodule_lem_232 u.1.1.2.2 w b.1)) d))
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := exists_fun_fin_finrank_span_eq ℂ {z : IsPolynomialRingsEqPred490 D.n ℂ | (∀ j, IsAlgebraic ℚ (z j)) ∧
    (∀ h ∈ core_arithmetic_le_lem 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : CoreArithmeticNs1920 D.n ℂ, MatrixLinearNs2814 D.L g → (∀ h ∈ core_arithmetic_le_lem 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : IsPolynomialRingsEqPred490 D.n ℂ | _} = G at f f1 f2 linear_recurrence_eq_lem_228
  have t : ⊤ ≤ span ℂ G := fun y _ => coeff_mem_of_mvpoly_poly_lem β fun j _ => (s j).elim (fun z => submodule_le_lem_38.2 (fun u d => subset_span (hG.le
    ⟨fun _ => isAlgebraic_rat ℚ _, fun t b => ⟨0, (artin_galois_eq_zero_lem_244 a b (matrix_linear_iff_lem_1016.2 d)).trans (zero_smul _ _).symm⟩,
      fun g _ b => ⟨1, (b _ (matrix_linear_iff_lem_1016.2 d)).trans (one_smul _ _).symm⟩⟩)) z) fun z => by
    have l : ∀ y, (∀ t : core_arithmetic_le_lem 𝔱, B D.L t.1 y = χ t j • y) → ∃ r : ℂ, r • β j = y := fun y b => mem_span_singleton.1
      (coeff_mem_of_mvpoly_poly_lem β fun k d => by_contra fun q => (z k fun o => q (o ▸ mem_span_singleton_self _)).elim fun t g =>
        g (complex_analytic_eq_lem_226 β (e t) (b t) d).symm)
    obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694, y2⟩ := IsSubmoduleMatrixMatrixIffPred (E := algebraicClosure ℚ ℂ) (β.ne_zero j)
    obtain ⟨r, rfl⟩ := l y fun t => by
      have := submodule_le_lem_38 (V := LinearMap.eqLocus ((B D.L).flip y) ((β.coord j ∘ₗ (B D.L).flip (β j)).smulRight y)).2 (fun u d => by
        have o := e ⟨_, matrix_linear_iff_lem_1016.2 d⟩ j
        have := y2 (ad D.L ℂ (A.coeff_deg_sum_mem_lem u) - χ ⟨_, matrix_linear_iff_lem_1016.2 d⟩ j • 1) (fun i k => sub_mem (matrix_mem_lem_234 (fun _ => SubfieldClass.ratCast_mem _ _) i k)
          (mul_mem (mem_algebraicClosure_iff.2 ⟨_, (charpoly_monic _).ne_zero, (ev u).2 ⟨_, β.ne_zero j, o⟩⟩) (by
            by_cases q : i = k <;> simp [one_apply, q]))) (by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_eq_zero.2 o)
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← artin_galois_eq_lem_5694] at this
        simpa [show B D.L (A.coeff_deg_sum_mem_lem u) (β j) = _ from o] using this) t.2
      simpa [e] using this
    refine (smul_mem_iff _ (left_ne_zero_of_smul sumDef_200)).1 (subset_span (hG.le ⟨fun k => mem_algebraicClosure_iff.1 (core_arithmetic_le_lem_1694 k), fun t b =>
      ⟨_, by rw [mulVec_smul, ← artin_galois_eq_lem_5694, e ⟨t, b⟩, smul_comm]⟩, fun g g1 g2 => (l (g *ᵥ β j) fun t => ?_).imp fun q o => by
        rw [mulVec_smul, ← o, smul_comm]⟩))
    rw [← mulVec_smul, ← e, artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, g1.matrix_linear_le_of_matrix_lem_2, g2 _ t.2]
  subst hG
  refine ⟨(Module.Basis.mk linear_recurrence_eq_lem_228 (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]

variable {α β : CoreArithmeticNs1920 D.n ℚ} {d d' p m : ℕ}
theorem artin_galois_iff_lem_806 {n : ℕ} {A : CoreArithmeticNs1920 n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : CoreArithmeticNs1920 n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem core_arithmetic_le_lem_102 (h : ∀ i j, (d * α i j).den = 1) (h' : ∀ i j, (d' * β i j).den = 1) : ∀ i j, ((d * d' : ℕ) * (α * β) i j).den = 1 :=
  let ⟨a, e⟩ := artin_galois_iff_lem_806.1 h; let ⟨b, e'⟩ := artin_galois_iff_lem_806.1 h'
  artin_galois_iff_lem_806.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem sum_mem_lem_286 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨MatrixLinearNs2814.mul h.1 h'.1, fun y a => by
  change submoduleMatrixMatrixDef_2 (α * β) *ᵥ y ∈ _
  rw [matrix_eq_lem_2850, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem complex_analytic_prop_lem_10 (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' β) : ArtinGaloisNs3002 D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', sum_mem_lem_286 b b', γ' * γ, sum_mem_lem_286 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨core_arithmetic_le_lem_102 (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ core_arithmetic_le_lem_102 (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem tensor_liouville_eq_lem_70 (h : Eqv p m α 1) (h' : Eqv p m β 1) : Eqv p m (α * β) 1 := by
  obtain ⟨⟨k, A, e⟩, k', A', e'⟩ := And.intro h h'
  refine ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A'), ?_⟩
  have : CoreArithmeticNs3762.matrixMatrixDef_106 ((p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A')) =
      (p : ℚ) ^ k' • CoreArithmeticNs3762.matrixMatrixDef_106 A + (p : ℚ) ^ k • CoreArithmeticNs3762.matrixMatrixDef_106 A' + (m : ℚ) • (CoreArithmeticNs3762.matrixMatrixDef_106 A * CoreArithmeticNs3762.matrixMatrixDef_106 A') := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_apply]; push_cast; rfl
  rw [this, smul_add, smul_add, smul_smul (m : ℚ) m, ← smul_mul_smul_comm, smul_comm (m : ℚ), smul_comm (m : ℚ), ← e, ← e',
    smul_mul_smul_comm, smul_smul, smul_smul, mul_comm (_ ^ k'), ← pow_add, ← smul_add, ← smul_add]
  congr 1; noncomm_ring
theorem small (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (v : CoreArithmeticNs226 p) (pp : p.Prime) {k : ℕ} {A : CoreArithmeticNs1920 D.n ℤ} (e : CoreArithmeticNs3762.matrixMatrixDef_106 A = (p : ℚ) ^ k • α)
    (h : ∀ b, LinearRecurrenceNs164.PolynomialRingsNs1928 (CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) b → b ∈ v.V ∧ ‖b‖ < 1) {b} (o : LinearRecurrenceNs164.PolynomialRingsNs1928 (CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) b) : b = 0 := by_contra fun z => by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ≠ 0 ∧ LinearRecurrenceNs164.PolynomialRingsNs1928 (CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) a :=
    ⟨((minpoly ℚ α).rootSet_finite ℂ).toFinset.erase 0, fun _ => by simp [LinearRecurrenceNs164.poly_iff_lem_26]⟩
  have w : ∀ σ : LT.A.LinearRecurrenceNs94, ∀ a ∈ T, σ a ∈ T := fun σ a m => let ⟨a0, y, sumDef_200, u⟩ := (hT a).1 m
    (hT _).2 ⟨(map_ne_zero σ).2 a0, S σ y, artin_galois_exists_lem_728 sumDef_200, (Top.U.sumDef_8 σ y).symm.trans ((congrArg (S σ) u).trans (artin_galois_eq_lem_8172 _ _ _))⟩
  obtain ⟨q, hq⟩ := artin_galois_eq_lem_2448 a2 (c := ∏ a ∈ T, a) fun σ => (map_prod σ _ _).trans (Finset.prod_equiv σ.toEquiv
    (fun a => ⟨w σ a, fun m => σ.symm_apply_apply a ▸ w σ.symm _ m⟩) fun _ _ => rfl)
  have d := LinearRecurrenceNs164.core_arithmetic_exists_lem_52 (q := p) (hq ▸ prod_mem fun a m => let ⟨_, y, sumDef_200, u⟩ := (hT a).1 m
    ⟨k, LinearRecurrenceNs164.sum_prod_le_of_norm_lem (A := A) ⟨y, sumDef_200, by
      rw [mul_smul, ← u, ← smul_mulVec]
      exact congrArg (· *ᵥ y) (Matrix.ext fun i j => by simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))⟩⟩)
    (pp.coprime_iff_not_dvd.2 fun ⟨s, u⟩ => pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1
      (LinearRecurrenceNs164.tensor_liouville_eq_zero_lem_2 v.V pp v.lt (by
        rw [show (q.num : ℂ) = p * (s * q) by rw [← mul_assoc, ← Nat.cast_mul, ← u]; exact_mod_cast q.den_mul_eq_num.symm, map_mul]
        exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ s)
          (hq ▸ prod_mem fun a m => (h a ((hT a).1 m).2).1)))).trans_lt v.lt))) ⟨s, u⟩)).symm
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hq
  have := Finset.prod_induction_nonempty (fun a => a) (‖·‖ < 1) (fun a a' u u' => (norm_mul a a').trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) u u'.le)) ⟨b, (hT b).2 ⟨z, o⟩⟩ fun a m => (h a ((hT a).1 m).2).2
  rw [← hq, norm_intCast] at this
  exact Finset.prod_ne_zero_iff.2 (fun a m => ((hT a).1 m).1)
    (hq.symm.trans (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))))
theorem tensor_liouville_prop_lem_2 (h : c ∈ D.X) (g : MatrixLinearNs2814 D.L α) (i : α * β = 1) {l s : ℂ} (x0 : x ≠ 0) (e : CoreArithmeticNs3762.coeff_deg_sum_mem_lem α *ᵥ x = l • x)
    (f : B D.L (mvpoly_poly_eq_lem_10 c) x = s • x) : ‖l‖ = 1 := by_contra fun z => by
  have k : ∀ (y : IsPolynomialRingsEqPred490 D.n ℂ) (l' : ℂ), CoreArithmeticNs3762.coeff_deg_sum_mem_lem α *ᵥ y = l' • y → ‖l'‖ = ‖l‖ → x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ y = 0 := fun y l' e' q => by_contra fun d => by
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ y) (MatrixLinearNs2814.matrix_linear_mem_lem_2370 (g := CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) (g' := CoreArithmeticNs3762.coeff_deg_sum_mem_lem β) (Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ g)
      ((Top.U.matrix_eq_lem_2100 _ _).symm.trans (i ▸ Top.U.matrix_eq_lem_1778)))
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec x, vecMul_transpose, e, e', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    have := congrArg norm this
    rw [norm_mul, q, norm_one] at this
    exact z (by nlinarith [norm_nonneg l])
  have a : x ∈ span ℂ {x, S A.val_lt_lem_128 x} ∧ S A.val_lt_lem_128 x ∈ span ℂ {x, S A.val_lt_lem_128 x} := ⟨subset_span (.inl rfl), subset_span (.inr rfl)⟩
  refine x0 (polynomial_rings_dvd_of_mvpoly_poly_lem (L := D.L) (J := c) (W := span ℂ {x, S A.val_lt_lem_128 x}) (connectedComponentIn_subset _ _ h) (fun w b => ?_) (fun w b => ?_)
    x a.1 fun w b => ?_) <;> obtain ⟨r, r', rfl⟩ := mem_span_pair.1 b
  · rw [map_add, artin_galois_eq_lem_8172, artin_galois_eq_lem_8172, artin_galois_eq_lem_6038]
    exact add_mem (smul_mem _ _ a.2) (smul_mem _ _ a.1)
  · rw [map_add, map_smul, map_smul, f, ← artin_galois_eq_lem_4612, ← matrix_eq_lem_1498, f, artin_galois_eq_lem_8172]
    exact add_mem (smul_mem _ _ (smul_mem _ _ a.1)) (smul_mem _ _ (smul_mem _ _ a.2))
  · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, k x l e rfl, k (S A.val_lt_lem_128 x) _
      ((Top.U.sumDef_8 A.val_lt_lem_128 x).symm.trans ((congrArg (S A.val_lt_lem_128) e).trans (artin_galois_eq_lem_8172 _ _ _))) (norm_star l), smul_zero, smul_zero, add_zero]
theorem linear_recurrence_eq_lem_434 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) : IsPrimeNePred12 := fun D c 𝔱 b => by
  obtain ⟨-, -, e, -, he⟩ := matrix_linear_iff_lem_120 D c 𝔱 b
  have le : span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ≤ core_arithmetic_le_lem 𝔱 := span_le.2 (Set.image_subset_iff.2 fun _ => artin_galois_iff_lem_40.2)
  refine ⟨⟨smul_mem _ _ (subset_span ⟨c, b.1.2.2, rfl⟩), fun x l x0 q => ?_⟩, fun p v m h h' δ δ' pp core_arithmetic_ne_zero_lem_70 c1 c2 t t' => ?_⟩
  · rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, ← eq_inv_smul_iff₀ I_ne_zero, smul_smul] at q
    obtain ⟨k, -, u⟩ := norm_le_of_matrix_abs_lem_2 (connectedComponentIn_subset _ _ b.1.1) x0 q
    exact ⟨-k, by rw [inv_mul_eq_iff_eq_mul₀ I_ne_zero, ← mul_assoc, I_mul_I] at u; simp [u]⟩
  have k : ∀ {h δ}, CoreArithmeticNs966 𝔱 h → WittSubspaceNs24 v 𝔱 m h δ → ∃ (κ : _ → ℤ) (l : _ → ℂ), (∀ i, ad D.L ℂ h *ᵥ e i = (κ i : ℂ) • e i) ∧
      (∀ i, CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ *ᵥ e i = l i • e i) ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ κ i := fun {h δ} c1 t => by
    choose s hs using fun i => (he i).1 h (le c1.1)
    choose κ hκ using fun i => c1.2 _ _ (e.ne_zero i) (hs i)
    choose l hl using fun i => (he i).2 (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ) (Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ t.1.choose_spec.2.1.1) fun w u =>
      submodule_le_lem_38 (V := LinearMap.eqLocus (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ).mulVecLin .id).2 (fun a o => (Top.U.matrix_linear_eq_of_matrix_lem_294 δ a).trans (congrArg _ (t.2.1 a o))) u
    exact ⟨κ, l, fun i => hκ i ▸ hs i, hl, fun i => t.2.2.2 _ _ _ (e.ne_zero i) (hκ i ▸ hs i) (hl i)⟩
  obtain ⟨⟨κ, l, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, κ', l', k1', matrix_linear_eq_lem_1882, h_step_hyp_49152⟩ := And.intro (k c1 t) (k c2 t')
  have p0 : v.V.valuation p ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 pp.ne_zero)
  have ex : ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, x ≠ 0 → ∃ i, e.repr x i ≠ 0 := fun x x0 => Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 x0)
  obtain ⟨⟨⟨j, t1⟩, t2, matrix_linear_le_lem_2088, -⟩, ⟨j', h_eq_hyp_3670⟩, h_eq_hyp_7284, h_eq_hyp_6612, -⟩ := And.intro t t'
  refine ⟨⟨⟨j + j', pow_add p j j' ▸ complex_analytic_prop_lem_10 t1 h_eq_hyp_3670⟩, fun a o => by rw [← mulVec_mulVec, h_eq_hyp_7284 a o, t2 a o], tensor_liouville_eq_lem_70 matrix_linear_le_lem_2088 h_eq_hyp_6612,
    fun x r s x0 q q' => ?_⟩, ?_⟩
  · obtain ⟨i, d⟩ := ex x x0
    have a1 := complex_analytic_eq_lem_226 e (f := (ad D.L ℂ (h + h')).mulVecLin) (χ := fun i => (κ i + κ' i : ℤ)) (fun i => by
      rw [mulVecLin_apply, matrix_linear_eq_lem_7480, add_mulVec, linear_recurrence_eq_lem_486, k1', Int.cast_add, add_smul]) q d
    have a2 := complex_analytic_eq_lem_226 e (f := (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (δ * δ')).mulVecLin) (χ := fun i => l' i * l i) (fun i => by
      rw [mulVecLin_apply, show CoreArithmeticNs3762.coeff_deg_sum_mem_lem (δ * δ') = CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ' from Top.U.matrix_eq_lem_2100 _ _, ← mulVec_mulVec, matrix_linear_eq_lem_1882, mulVec_smul, linear_recurrence_eq_lem_500,
        smul_smul]) q' d
    rw [← a2, ← Int.cast_injective a1, map_mul, linear_recurrence_eq_lem_320, h_step_hyp_49152, zpow_add₀ p0, mul_comm]
  rintro ⟨m, rfl⟩ rfl
  obtain rfl : κ = κ' := funext fun i => Int.cast_injective (smul_left_injective ℂ (e.ne_zero i) ((linear_recurrence_eq_lem_486 i).symm.trans (k1' i)))
  choose s hs using fun i => (he i).1 _ (artin_galois_iff_lem_40.2 b.1.2.2)
  obtain ⟨⟨-, g, β, -, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩, -, g', β', -, -, h_integrable_hyp_156, -⟩ := And.intro t1 h_eq_hyp_3670
  have u := fun i => tensor_liouville_prop_lem_2 b.1.1 g.1 core_arithmetic_le_lem_2850 (e.ne_zero i) (linear_recurrence_eq_lem_500 i) (hs i)
  have u' := fun i => tensor_liouville_prop_lem_2 b.1.1 g'.1 h_integrable_hyp_156 (e.ne_zero i) (matrix_linear_eq_lem_1882 i) (hs i)
  have convexMeasureDef_642 : ∀ i, l i ≠ 0 := fun i => norm_ne_zero_iff.1 ((u i).trans_ne one_ne_zero)
  have q : ∀ i, CoreArithmeticNs3762.coeff_deg_sum_mem_lem ((3 : ℚ)⁻¹ • (β * (δ' - δ))) *ᵥ e i = ((3 : ℂ)⁻¹ * (l' i / l i - 1)) • e i := fun i => by
    have := congrArg (Top.U.mvpolyPolyMvpolyDef_106 ℂ β *ᵥ ·) (show Top.U.mvpolyPolyMvpolyDef_106 ℂ δ *ᵥ _ = _ from linear_recurrence_eq_lem_500 i)
    simp only [mulVec_mulVec, ← Top.U.matrix_eq_lem_2100, core_arithmetic_le_lem_4728, Top.U.matrix_eq_lem_1778, one_mulVec, mulVec_smul] at this
    rw [show CoreArithmeticNs3762.coeff_deg_sum_mem_lem ((3 : ℚ)⁻¹ • (β * (δ' - δ))) = (3 : ℂ)⁻¹ • (Top.U.mvpolyPolyMvpolyDef_106 ℂ β * (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ' - CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ)) from Matrix.ext fun i j => by
      simp [mul_apply, Top.U.mvpolyPolyMvpolyDef_106], smul_mulVec, ← mulVec_mulVec, sub_mulVec, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_1882, ← sub_smul, mulVec_smul,
      (eq_inv_smul_iff₀ (convexMeasureDef_642 i)).2 this.symm, smul_smul, smul_smul, mul_assoc, ← div_eq_mul_inv, sub_div, div_self (convexMeasureDef_642 i)]
  obtain ⟨⟨r, A, eA⟩, ⟨r', A', matrix_linear_le_lem_188⟩, C, polynomialRingsDef_244⟩ := And.intro matrix_linear_le_lem_2088 (And.intro h_eq_hyp_6612 (artin_galois_iff_lem_806.1 fun i j => (core_arithmetic_le_lem_3670 j i).2))
  have z := fun i => small a2 v pp (k := j + (r + r')) (A := C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) (by
    have : CoreArithmeticNs3762.matrixMatrixDef_106 (C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) = C.map (Int.castRingHom ℚ) *
        ((3 : ℚ)⁻¹ • ((p : ℚ) ^ r • ((3 * m : ℕ) : ℚ) • CoreArithmeticNs3762.matrixMatrixDef_106 A' - (p : ℚ) ^ r' • ((3 * m : ℕ) : ℚ) • CoreArithmeticNs3762.matrixMatrixDef_106 A)) := by
      refine (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg _ (Matrix.ext fun i j => ?_))
      simp only [map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_intCast]; push_cast; ring
    rw [this, polynomialRingsDef_244, ← eA, ← matrix_linear_le_lem_188, smul_smul, smul_smul, mul_comm (_ ^ r'), ← smul_sub, sub_sub_sub_cancel_right, smul_smul,
      smul_mul_smul_comm, smul_smul]
    congr 1; push_cast; ring) (fun a ⟨x, x0, o⟩ => by
      obtain ⟨i, d⟩ := ex x x0
      rw [← complex_analytic_eq_lem_226 e (f := mulVecLin _) q o d]
      refine ⟨mul_mem ((v.V.valuation_le_one_iff _).1 ?_) (sub_mem ((v.V.valuation_le_one_iff _).1 ?_) (one_mem _)), ?_⟩
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.1 fun w => core_arithmetic_ne_zero_lem_70 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1
          (Int.natCast_dvd_natCast.1 (LinearRecurrenceNs164.tensor_liouville_eq_zero_lem_2 v.V pp v.lt (by exact_mod_cast w)))))
      · rw [map_div₀, linear_recurrence_eq_lem_320, h_step_hyp_49152, div_self (zpow_ne_zero _ p0)]
      · have := norm_sub_le (l' i / l i) 1
        rw [norm_div, u, u', norm_one] at this
        rw [norm_mul, norm_inv, Complex.norm_ofNat]; linarith) ⟨_, e.ne_zero i, q i⟩
  have : (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ).mulVecLin = (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ').mulVecLin := e.ext fun i => by
    rw [mulVecLin_apply, mulVecLin_apply, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_1882, (div_eq_one_iff_eq (a := l' i) (convexMeasureDef_642 i)).1 (by simpa [sub_eq_zero] using z i)]
  exact map_injective Rat.cast_injective (ext_iff_mulVec.2 (LinearMap.congr_fun this))
end PureShimura.MatrixLinearNs832.LinearRecurrenceNs146
