import Proofs.MatrixLinear.UGaloisMem4
import Proofs.ArtinGalois.ALinearRecurrenceNs94
import Proofs.MatrixLinear.LTPrime224

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix LieAlgebra LieModule LieSubalgebra PureShimura.LT PureShimura.LT.A PureShimura.Lie

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {r : ℕ}
theorem matrix_linear_exists_of_matrix_det_lem {A : Matrix (Fin r) (Fin r) ℤ} (dA : A.det ≠ 0) (two : ∀ i, A i i = 2) {e f : Fin r → 𝔤} (e0 : ∀ i, e i ≠ 0)
    (he : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i) (hf : ∀ i j, ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i)
    (coreArithmeticDef_570 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) (g : lieSpan ℂ 𝔤 (Set.range e ∪ Set.range f) = ⊤) :
    ∃ (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H), b.A = A ∧ b.e = e ∧ b.f = f := by
  have li : LinearIndependent ℂ fun i => ⁅e i, f i⁆ := Fintype.linearIndependent_iff.2 fun c h => congrFun
    (eq_zero_of_mulVec_eq_zero (M := A.map (Int.cast : ℤ → ℂ)) (by rw [← Int.cast_det]; exact Int.cast_ne_zero.2 dA)
      (funext fun i => (smul_eq_zero.1 (show (∑ j, (A i j : ℂ) * c j) • e i = 0 by
        have := congrArg (fun x => ⁅x, e i⁆) h
        simp only [sum_lie, smul_lie, he, zero_lie, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul] at this
        simpa only [mul_comm] using this)).resolve_right (e0 i)))
  refine ⟨_, ⟨A, fun i => ⁅e i, f i⁆, e, f, rfl, g, li, nondegenerate_of_det_ne_zero dA, fun i => ⟨li.ne_zero i, rfl, ?_, ?_⟩,
    fun i j => ?_, he, hf, coreArithmeticDef_570⟩, rfl, rfl, rfl⟩
  · rw [he, two, two_smul, two_smul]
  · rw [hf, two, neg_smul, two_smul, two_smul]
  · rw [leibniz_lie, he, hf]; simp
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
theorem ideal_submodule_eq_lem_14 (K : LieIdeal ℂ 𝔤) : IsKilling ℂ K := ⟨eq_bot_iff.2 fun x a => Subtype.ext
  ((LieSubmodule.mem_bot _).1 (K.isCompl_killingCompl.inf_eq_bot.le ⟨x.2, (LieIdeal.mem_killingCompl ℂ _ _).2 fun y b => by
    have := (LieIdeal.mem_killingCompl ℂ _ _).1 a ⟨y, b⟩ trivial
    rwa [LieIdeal.killingForm_eq] at this⟩))⟩
theorem matrix_linear_eq_of_ideal_lem_10 (K : LieIdeal ℂ 𝔤) : ∃ p : 𝔤 →ₗ[ℂ] 𝔤, (∀ x, p x ∈ K ∧ x - p x ∈ K.killingCompl ℂ 𝔤) ∧ (∀ x ∈ K, p x = x) ∧
    ∀ x y : 𝔤, p ⁅x, y⁆ = ⁅x, p y⁆ := by
  have c := LieSubmodule.isCompl_toSubmodule.2 K.isCompl_killingCompl
  have a : ∀ x ∈ K, Submodule.projection _ _ c x = x := fun x h => Submodule.projection_apply_left c ⟨x, h⟩
  have b : ∀ x, Submodule.projection _ _ c x ∈ K ∧ x - Submodule.projection _ _ c x ∈ K.killingCompl ℂ 𝔤 := fun x =>
    ⟨Submodule.projection_apply_mem c x, (Submodule.projection_apply_eq_zero_iff c).1 (by
      rw [map_sub, a _ (Submodule.projection_apply_mem c x), sub_self])⟩
  refine ⟨_, b, a, fun x y => ?_⟩
  rw [← a _ (K.lie_mem (b y).1), ← sub_eq_zero, ← map_sub, ← lie_sub]
  exact (Submodule.projection_apply_eq_zero_iff c).2 (LieSubmodule.lie_mem _ (b y).2)
theorem matrix_linear_prop_lem_1374 {H : LieSubalgebra ℂ 𝔤} (b : Basis (Fin r) H) (abelianHeightsDef_526 : 0 < r) (two : ∀ i, b.A i i = 2)
    (con : ∀ S : Set (Fin r), S.Nonempty → (∀ i ∈ S, ∀ j, b.A i j ≠ 0 → j ∈ S) → S = Set.univ) : IsSimple ℂ 𝔤 := by
  have h : ∀ (K : LieIdeal ℂ 𝔤) i, b.e i ∈ K → b.h i ∈ K := fun K i a => (b.sl2 i).lie_e_f ▸ lie_mem_left ℂ 𝔤 K _ _ a
  have z : ∀ (K : LieIdeal ℂ 𝔤) (c : ℤ) x, c ≠ 0 → c • x ∈ K → x ∈ K := fun K c x a m =>
    (K.toSubmodule.smul_mem_iff (Int.cast_ne_zero (α := ℂ).2 a)).1 (by rwa [Int.cast_smul_eq_zsmul])
  have t : ∀ K : LieIdeal ℂ 𝔤, (∀ i, b.e i ∈ K) → K = ⊤ := fun K a => eq_top_iff.2 fun x _ =>
    lieSpan_le (K := K.toLieSubalgebra).2 (Set.union_subset (Set.range_subset_iff.2 a) (Set.range_subset_iff.2 fun i =>
      z K (-b.A i i) _ (by rw [two]; decide) (b.lie_h_f i i ▸ lie_mem_left ℂ 𝔤 K _ _ (h K i (a i)))))
      (b.span_ef.ge trivial)
  refine ⟨fun K => or_iff_not_imp_right.2 fun k => ?_, fun a => (b.sl2 ⟨0, abelianHeightsDef_526⟩).h_ne_zero
    ((b.sl2 _).lie_e_f.symm.trans (trivial_lie_zero _ _ _ _))⟩
  have s := con {i | b.e i ∉ K} (not_forall.1 (mt (t K) k)) fun i a j d m =>
    a (z K _ _ d (b.lie_h_e i j ▸ lie_mem_left ℂ 𝔤 K _ _ (h K j m)))
  obtain ⟨p, p1, -, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_eq_of_ideal_lem_10 K
  refine eq_bot_of_isCompl_top (t _ (fun i => ?_) ▸ K.isCompl_killingCompl)
  obtain ⟨c, e⟩ := matrix_linear_eq_lem_10484 b (i := i) (y := p (b.e i)) fun x => by
    rw [← core_arithmetic_ne_zero_lem_70, ← map_smul, b.baseSupp_apply_smul_e]; rfl
  have c0 : c = 0 := by_contra fun c0 => (s.ge trivial : b.e i ∉ K) ((K.toSubmodule.smul_mem_iff c0).1 (e ▸ (p1 _).1))
  simpa [← e, c0] using (p1 (b.e i)).2
end

variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} {E : CoreArithmeticNs2402} {A : Matrix (Fin r) (Fin r) ℤ} (P : MatrixLinearNs946 L J E A ⊤) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
theorem submodule_eq_lem_112 (x : IsPolynomialRingsEqPred490 n ℂ) : x ∈ core_arithmetic_le_lem ⊤ := PureShimura.L.convex_measure_iff_lem_52.2 fun _ => trivial
theorem det_ne_zero_lem_140 (h : CombinatoricsGraphAlgNs A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  have := p.det_pos
  rw [det_mul, z, zero_mul] at this
  exact this.false
include P matrix_eq_zero_lem_168
theorem polynomialRingsDef_2 : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (_ : IsKilling ℂ 𝔤)
    (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H) (j : 𝔤 →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (p : CoreArithmeticNs1920 n ℂ), b.A = A ∧ Function.Injective j ∧
    (∀ x y, j ⁅x, y⁆ = B L (j x) (j y)) ∧ (∀ i, j (b.e i) = P.e i ∧ j (b.f i) = P.f i) ∧ LinearMap.range j = CoreArithmeticNs2152 L P.e P.f ∧
    (∀ x, p *ᵥ x ∈ CoreArithmeticNs2152 L P.e P.f ∧ p * PureShimura.ad L ℂ x = PureShimura.ad L ℂ x * p) ∧ ∀ x ∈ CoreArithmeticNs2152 L P.e P.f, p *ᵥ x = x := by
  letI := primeDef_224 L ℂ
  letI := la L ℂ
  have := matrix_linear_eq_lem_12496 L ℂ matrix_eq_zero_lem_168
  let K : LieIdeal ℂ (IsPolynomialRingsEqPred490 n ℂ) := { CoreArithmeticNs2152 L P.e P.f with lie_mem := fun h => polyIdealPrimeDef P (submodule_eq_lem_112 _) h }
  have := ideal_submodule_eq_lem_14 K
  have t := det_eq_lem_342 P
  obtain ⟨H, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_of_matrix_det_lem (𝔤 := K) (det_ne_zero_lem_140 P.matrix_linear_le_lem_378.1) P.matrix_linear_le_lem_378.1.two (e := fun i => ⟨P.e i, submodule_mem_lem_332 i⟩)
    (f := fun i => ⟨P.f i, submodule_le_lem_174 i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.coreArithmeticDef_20 i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.coreArithmeticDef_570 i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := core_arithmetic_prop_lem_1694 (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, submodule_mem_lem_332 i⟩) ∪
        Set.range fun i => ⟨P.f i, submodule_le_lem_174 i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_eq_of_ideal_lem_10 K
  refine ⟨K, _, _, inferInstance, matrix_linear_prop_lem_1374 b P.matrix_linear_le_lem_378.2 (mvpoly_poly_eq_lem_1986 ▸ P.matrix_linear_le_lem_378.1.two) (mvpoly_poly_eq_lem_1986 ▸ P.matrix_linear_le_lem_378.1.con), this, H, b, K.incl.toLinearMap,
    LinearMap.toMatrix' p, mvpoly_poly_eq_lem_1986, Subtype.val_injective, fun _ _ => rfl, fun i => by rw [polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516]; exact ⟨rfl, rfl⟩,
    Submodule.range_subtype _, fun x => ⟨?_, ext_of_mulVec_single fun i => ?_⟩, fun x a => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exacts [(p1 x).1, core_arithmetic_ne_zero_lem_70 _ _, p2 x a]
theorem matrix_linear_eq_zero_lem_170 {x : IsPolynomialRingsEqPred490 n ℂ} (h : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 :=
  PureShimura.L.matrix_linear_eq_zero_lem_210 matrix_eq_zero_lem_168 (ext_of_mulVec_single fun i => (LinearMap.mem_ker.1 (LT.A.gen P (W := LinearMap.ker (B L x)) (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (IsDerivExistsPred14 x u v).trans (by rw [a, b]; simp)) h (submodule_eq_lem_112 _))).trans (zero_mulVec _).symm)
theorem matrix_linear_eq_lem_8692 : ConvexMeasureNs18 L := by
  refine ⟨Nat.pos_of_ne_zero fun z => (P.mem ⟨0, P.matrix_linear_le_lem_378.2⟩).1 (funext fun i => (Fin.cast z i).elim0), fun U h => ?_⟩
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, -, -, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := polynomialRingsDef_2 P matrix_eq_zero_lem_168
  have c : ∀ x, ∀ y ∈ core_arithmetic_le_lem U, B L x y ∈ core_arithmetic_le_lem U := fun x y a => Submodule.span_le (p := (core_arithmetic_le_lem U).comap ((B L).flip y)).2 (by
    rintro _ ⟨u, -, rfl⟩
    refine Submodule.span_le (p := (core_arithmetic_le_lem U).comap (B L (polynomialRingsDef_1212 ℂ u))).2 ?_ a
    rintro _ ⟨v, w, rfl⟩
    exact Submodule.subset_span ⟨_, h u v w, ((congrArg (· *ᵥ polynomialRingsDef_1212 ℂ v) (matrix_eq_lem_2538 u)).trans (matrix_linear_eq_of_matrix_lem_294 _ v)).symm⟩) (submodule_eq_lem_112 x)
  refine (IsSimple.eq_bot_or_eq_top (R := ℂ) (L := 𝔤) { (core_arithmetic_le_lem U).comap j with
    lie_mem := fun a => (congrArg (· ∈ core_arithmetic_le_lem U) (mvpolyPolyDef_950 _ _)).mpr (c _ _ a) }).imp (fun e => eq_bot_iff.2 fun u a => ?_)
    fun e => eq_top_iff.2 fun u _ => ?_
  · have : polynomialRingsDef_1212 ℂ u = 0 := matrix_linear_eq_zero_lem_170 P matrix_eq_zero_lem_168 fun σ i => by
      obtain ⟨y, hy⟩ := prop_fld_68.ge (polyIdealPrimeDef P (submodule_eq_lem_112 (polynomialRingsDef_1212 ℂ u)) (submodule_mem_lem_332 i))
      have z : y = 0 := (LieSubmodule.mem_bot _).1 (e.le (show j y ∈ core_arithmetic_le_lem U by
        rw [hy, det_sum_eq_of_matrix_lem]; exact neg_mem (c _ _ (Submodule.subset_span ⟨u, a, rfl⟩))))
      rw [show polynomialRingsDef_1212 ℂ u = S σ (polynomialRingsDef_1212 ℂ u) from funext fun k => (map_ratCast σ _).symm, ← matrix_eq_lem_1498, ← hy, z, map_zero, map_zero]
    exact funext fun k => Rat.cast_eq_zero.1 (congrFun this k)
  · obtain ⟨φ, t⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    have := LT.A.gen P (W := core_arithmetic_le_lem U) (fun x _ => c x) (fun σ i => PureShimura.L.convex_measure_iff_lem_52.2 fun φ => PureShimura.L.convex_measure_iff_lem_52.1
      ((core_arithmetic_eq_lem_9840 i).1 ▸ (e.ge trivial : j (b.e i) ∈ core_arithmetic_le_lem U)) (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)) (submodule_eq_lem_112 (polynomialRingsDef_1212 ℂ u))
    exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun t _)).mp (PureShimura.L.convex_measure_iff_lem_52.1 this φ)
theorem matrix_linear_ne_of_finrank_lem (cm : CombinatoricsGraphNs366 E) (F : P.Full) (h : 3 ≤ Module.finrank ℚ E) :
    ∃ ω : CoreArithmeticNs1920 n ℚ, (∀ z, ω * PureShimura.ad L ℚ z = PureShimura.ad L ℚ z * ω) ∧ ∀ q : ℚ, ω ≠ q • 1 := by
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, -, -, -, -, -, p1, p2⟩ := polynomialRingsDef_2 P matrix_eq_zero_lem_168
  by_contra! a
  choose q hq using fun φ : ℂ →ₗ[ℚ] ℚ => a (p.map φ) fun z => Matrix.ext fun i k => by
    have := congrArg φ (congrFun₂ (p1 (polynomialRingsDef_1212 ℂ z)).2 i k)
    simp only [matrix_eq_lem_2538, mvpolyPolyMvpolyDef_106, mul_apply, map_apply, map_sum, mul_comm (p _ _), ← Rat.smul_def, map_smul] at this
    simpa only [mul_apply, map_apply, mul_comm (φ _), smul_eq_mul] using this
  have i₀ : Fin r := ⟨0, P.matrix_linear_le_lem_378.2⟩
  have k₀ : Fin n := ⟨0, (matrix_linear_eq_lem_8692 P matrix_eq_zero_lem_168).1⟩
  have e : p = p k₀ k₀ • 1 := Matrix.ext fun i k => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have x : φ (p i k) = _ := congrFun₂ (hq φ) i k
    have y : φ (p k₀ k₀) = _ := congrFun₂ (hq φ) k₀ k₀
    rw [map_sub, x]
    by_cases d : i = k <;> simp [y, one_apply, d])
  have o : p k₀ k₀ = 1 := smul_left_injective ℂ (P.mem i₀).1 (by
    have := p2 _ (submodule_mem_lem_332 i₀)
    rwa [e, smul_mulVec, one_mulVec, ← one_smul ℂ (P.e i₀), smul_smul, mul_one] at this)
  rw [o, one_smul] at e
  have := cm.1
  obtain ⟨t, t1, t2⟩ := galois_mem_lem_4 (fun L c => (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 L c).1) (bot_le (a := E)) (n := 3)
    (by rwa [IntermediateField.finrank_bot, mul_one]) id
  have s : ∀ k, k = t (.refl ℂ) ∨ k = t val_lt_lem_128 := fun k => by
    obtain ⟨σ, -, rfl : _ = k⟩ := t2 (.refl ℂ) k
    refine (CoreArithmeticNs226.IsCoreArithmeticEqPred2 cm (σ := .refl ℂ) (ρ := σ) fun a x y => ((F σ).resolve_right (fun z => artin_galois_exists_lem_728 (σ := σ) (P.mem i₀).1
      (matrix_linear_eq_zero_lem_170 P matrix_eq_zero_lem_168 fun ρ i => ?_)) a x y).symm).imp (t1 _ _) (t1 _ _)
    have := submodule_iff_lem_90.1 (matrix_linear_exists_lem_546 (L := L) (W := ⊥) (x := S σ (P.e i₀)) (fun v _ w (c : w = 0) => by rw [c, map_zero]; rfl) (z i₀)) _
      (p1 (S ρ (P.e i))).1
    rwa [e, one_mulVec] at this
  revert s
  generalize t (.refl ℂ) = x, t val_lt_lem_128 = y
  revert x y
  decide
end PureShimura.Top.U
