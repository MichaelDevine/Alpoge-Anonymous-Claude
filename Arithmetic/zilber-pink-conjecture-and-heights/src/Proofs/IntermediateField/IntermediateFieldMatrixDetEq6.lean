import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq13
import Proofs.IntermediateField.IntermediateFieldPolyMatrix37
import Proofs.Matrix.MatrixSubmoduleLinearMap122

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Top.U
open Matrix LieAlgebra LieModule LieSubalgebra aux_sym_6671.LT aux_sym_6671.LT.A aux_sym_6671.Lie

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {r : ℕ}
theorem complex_eq_of_matrix_det_lem {A : Matrix (Fin r) (Fin r) ℤ} (dA : A.det ≠ 0) (two : ∀ i, A i i = 2) {e f : Fin r → 𝔤} (e0 : ∀ i, e i ≠ 0)
    (he : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i) (hf : ∀ i j, ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i)
    (aux_sym_2110 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) (g : lieSpan ℂ 𝔤 (Set.range e ∪ Set.range f) = ⊤) :
    ∃ (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H), b.A = A ∧ b.e = e ∧ b.f = f := by
  have li : LinearIndependent ℂ fun i => ⁅e i, f i⁆ := Fintype.linearIndependent_iff.2 fun c h => congrFun
    (eq_zero_of_mulVec_eq_zero (M := A.map (Int.cast : ℤ → ℂ)) (by rw [← Int.cast_det]; exact Int.cast_ne_zero.2 dA)
      (funext fun i => (smul_eq_zero.1 (show (∑ j, (A i j : ℂ) * c j) • e i = 0 by
        have := congrArg (fun x => ⁅x, e i⁆) h
        simp only [sum_lie, smul_lie, he, zero_lie, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul] at this
        simpa only [mul_comm] using this)).resolve_right (e0 i)))
  refine ⟨_, ⟨A, fun i => ⁅e i, f i⁆, e, f, rfl, g, li, nondegenerate_of_det_ne_zero dA, fun i => ⟨li.ne_zero i, rfl, ?_, ?_⟩,
    fun i j => ?_, he, hf, aux_sym_2110⟩, rfl, rfl, rfl⟩
  · rw [he, two, two_smul, two_smul]
  · rw [hf, two, neg_smul, two_smul, two_smul]
  · rw [leibniz_lie, he, hf]; simp
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
theorem complex_lem_168 (K : LieIdeal ℂ 𝔤) : IsKilling ℂ K := ⟨eq_bot_iff.2 fun x a => Subtype.ext
  ((LieSubmodule.mem_bot _).1 (K.isCompl_killingCompl.inf_eq_bot.le ⟨x.2, (LieIdeal.mem_killingCompl ℂ _ _).2 fun y b => by
    have := (LieIdeal.mem_killingCompl ℂ _ _).1 a ⟨y, b⟩ trivial
    rwa [LieIdeal.killingForm_eq] at this⟩))⟩
theorem linear_map_complex_eq_lem (K : LieIdeal ℂ 𝔤) : ∃ p : 𝔤 →ₗ[ℂ] 𝔤, (∀ x, p x ∈ K ∧ x - p x ∈ K.killingCompl ℂ 𝔤) ∧ (∀ x ∈ K, p x = x) ∧
    ∀ x y : 𝔤, p ⁅x, y⁆ = ⁅x, p y⁆ := by
  have c := LieSubmodule.isCompl_toSubmodule.2 K.isCompl_killingCompl
  have a : ∀ x ∈ K, Submodule.projection _ _ c x = x := fun x h => Submodule.projection_apply_left c ⟨x, h⟩
  have b : ∀ x, Submodule.projection _ _ c x ∈ K ∧ x - Submodule.projection _ _ c x ∈ K.killingCompl ℂ 𝔤 := fun x =>
    ⟨Submodule.projection_apply_mem c x, (Submodule.projection_apply_eq_zero_iff c).1 (by
      rw [map_sub, a _ (Submodule.projection_apply_mem c x), sub_self])⟩
  refine ⟨_, b, a, fun x y => ?_⟩
  rw [← a _ (K.lie_mem (b y).1), ← sub_eq_zero, ← map_sub, ← lie_sub]
  exact (Submodule.projection_apply_eq_zero_iff c).2 (LieSubmodule.lie_mem _ (b y).2)
theorem complex_lem_209 {H : LieSubalgebra ℂ 𝔤} (b : Basis (Fin r) H) (aux_sym_6612 : 0 < r) (two : ∀ i, b.A i i = 2)
    (con : ∀ S : Set (Fin r), S.Nonempty → (∀ i ∈ S, ∀ j, b.A i j ≠ 0 → j ∈ S) → S = Set.univ) : IsSimple ℂ 𝔤 := by
  have h : ∀ (K : LieIdeal ℂ 𝔤) i, b.e i ∈ K → b.h i ∈ K := fun K i a => (b.sl2 i).lie_e_f ▸ lie_mem_left ℂ 𝔤 K _ _ a
  have z : ∀ (K : LieIdeal ℂ 𝔤) (c : ℤ) x, c ≠ 0 → c • x ∈ K → x ∈ K := fun K c x a m =>
    (K.toSubmodule.smul_mem_iff (Int.cast_ne_zero (α := ℂ).2 a)).1 (by rwa [Int.cast_smul_eq_zsmul])
  have t : ∀ K : LieIdeal ℂ 𝔤, (∀ i, b.e i ∈ K) → K = ⊤ := fun K a => eq_top_iff.2 fun x _ =>
    lieSpan_le (K := K.toLieSubalgebra).2 (Set.union_subset (Set.range_subset_iff.2 a) (Set.range_subset_iff.2 fun i =>
      z K (-b.A i i) _ (by rw [two]; decide) (b.lie_h_f i i ▸ lie_mem_left ℂ 𝔤 K _ _ (h K i (a i)))))
      (b.span_ef.ge trivial)
  refine ⟨fun K => or_iff_not_imp_right.2 fun k => ?_, fun a => (b.sl2 ⟨0, aux_sym_6612⟩).h_ne_zero
    ((b.sl2 _).lie_e_f.symm.trans (trivial_lie_zero _ _ _ _))⟩
  have s := con {i | b.e i ∉ K} (not_forall.1 (mt (t K) k)) fun i a j d m =>
    a (z K _ _ d (b.lie_h_e i j ▸ lie_mem_left ℂ 𝔤 K _ _ (h K j m)))
  obtain ⟨p, p1, -, aux_sym_838⟩ := linear_map_complex_eq_lem K
  refine eq_bot_of_isCompl_top (t _ (fun i => ?_) ▸ K.isCompl_killingCompl)
  obtain ⟨c, e⟩ := complex_eq_lem_554 b (i := i) (y := p (b.e i)) fun x => by
    rw [← aux_sym_838, ← map_smul, b.baseSupp_apply_smul_e]; rfl
  have c0 : c = 0 := by_contra fun c0 => (s.ge trivial : b.e i ∉ K) ((K.toSubmodule.smul_mem_iff c0).1 (e ▸ (p1 _).1))
  simpa [← e, c0] using (p1 (b.e i)).2
end

variable {n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : aux_sym_6424} {A : Matrix (Fin r) (Fin r) ℤ} (P : AuxNs2409 L J E A ⊤) (aux_sym_5952 : J ∈ aux_sym_8060 L)
theorem aux_lem_7321 (x : aux_sym_3583 n ℂ) : x ∈ aux_sym_13 ⊤ := aux_sym_6671.L.aux_lem_3956.2 fun _ => trivial
theorem det_ne_zero_lem_42 (h : aux_sym_7490 A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  have := p.det_pos
  rw [det_mul, z, zero_mul] at this
  exact this.false
include P aux_sym_5952
theorem aux_decl_11 : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (_ : IsKilling ℂ 𝔤)
    (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H) (j : 𝔤 →ₗ[ℂ] aux_sym_3583 n ℂ) (p : aux_sym_5046 n ℂ), b.A = A ∧ Function.Injective j ∧
    (∀ x y, j ⁅x, y⁆ = B L (j x) (j y)) ∧ (∀ i, j (b.e i) = P.e i ∧ j (b.f i) = P.f i) ∧ LinearMap.range j = aux_sym_5737 L P.e P.f ∧
    (∀ x, p *ᵥ x ∈ aux_sym_5737 L P.e P.f ∧ p * aux_sym_6671.ad L ℂ x = aux_sym_6671.ad L ℂ x * p) ∧ ∀ x ∈ aux_sym_5737 L P.e P.f, p *ᵥ x = x := by
  letI := aux_sym_8942 L ℂ
  letI := la L ℂ
  have := aux_lem_29580 L ℂ aux_sym_5952
  let K : LieIdeal ℂ (aux_sym_3583 n ℂ) := { aux_sym_5737 L P.e P.f with lie_mem := fun h => aux_sym_407 P (aux_lem_7321 _) h }
  have := complex_lem_168 K
  have t := aux_sym_9805 P
  obtain ⟨H, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_eq_of_matrix_det_lem (𝔤 := K) (det_ne_zero_lem_42 P.aux_sym_1814.1) P.aux_sym_1814.1.two (e := fun i => ⟨P.e i, aux_mem_lem_1976 i⟩)
    (f := fun i => ⟨P.f i, aux_mem_lem_1644 i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.aux_sym_106 i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.aux_sym_2110 i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := aux_le_lem_4531 (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, aux_mem_lem_1976 i⟩) ∪
        Set.range fun i => ⟨P.f i, aux_mem_lem_1644 i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, aux_sym_838⟩ := linear_map_complex_eq_lem K
  refine ⟨K, _, _, inferInstance, complex_lem_209 b P.aux_sym_1814.2 (aux_sym_8407 ▸ P.aux_sym_1814.1.two) (aux_sym_8407 ▸ P.aux_sym_1814.1.con), this, H, b, K.incl.toLinearMap,
    LinearMap.toMatrix' p, aux_sym_8407, Subtype.val_injective, fun _ _ => rfl, fun i => by rw [aux_sym_6691, aux_sym_5404]; exact ⟨rfl, rfl⟩,
    Submodule.range_subtype _, fun x => ⟨?_, ext_of_mulVec_single fun i => ?_⟩, fun x a => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exacts [(p1 x).1, aux_sym_838 _ _, p2 x a]
theorem aux_lem_4078 {x : aux_sym_3583 n ℂ} (h : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 :=
  aux_sym_6671.L.aux_eq_zero_lem_300 aux_sym_5952 (ext_of_mulVec_single fun i => (LinearMap.mem_ker.1 (LT.A.gen P (W := LinearMap.ker (B L x)) (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (aux_sym_7980 x u v).trans (by rw [a, b]; simp)) h (aux_lem_7321 _))).trans (zero_mulVec _).symm)
theorem aux_lem_20427 : AuxNs46 L := by
  refine ⟨Nat.pos_of_ne_zero fun z => (P.mem ⟨0, P.aux_sym_1814.2⟩).1 (funext fun i => (Fin.cast z i).elim0), fun U h => ?_⟩
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, -, -, -, aux_sym_7167, aux_sym_4350, aux_sym_725, -⟩ := aux_decl_11 P aux_sym_5952
  have c : ∀ x, ∀ y ∈ aux_sym_13 U, B L x y ∈ aux_sym_13 U := fun x y a => Submodule.span_le (p := (aux_sym_13 U).comap ((B L).flip y)).2 (by
    rintro _ ⟨u, -, rfl⟩
    refine Submodule.span_le (p := (aux_sym_13 U).comap (B L (aux_sym_10744 ℂ u))).2 ?_ a
    rintro _ ⟨v, w, rfl⟩
    exact Submodule.subset_span ⟨_, h u v w, ((congrArg (· *ᵥ aux_sym_10744 ℂ v) (aux_eq_lem_13835 u)).trans (aux_sym_2247 _ v)).symm⟩) (aux_lem_7321 x)
  refine (IsSimple.eq_bot_or_eq_top (R := ℂ) (L := 𝔤) { (aux_sym_13 U).comap j with
    lie_mem := fun a => (congrArg (· ∈ aux_sym_13 U) (aux_sym_7167 _ _)).mpr (c _ _ a) }).imp (fun e => eq_bot_iff.2 fun u a => ?_)
    fun e => eq_top_iff.2 fun u _ => ?_
  · have : aux_sym_10744 ℂ u = 0 := aux_lem_4078 P aux_sym_5952 fun σ i => by
      obtain ⟨y, hy⟩ := aux_sym_725.ge (aux_sym_407 P (aux_lem_7321 (aux_sym_10744 ℂ u)) (aux_mem_lem_1976 i))
      have z : y = 0 := (LieSubmodule.mem_bot _).1 (e.le (show j y ∈ aux_sym_13 U by
        rw [hy, aux_sym_144]; exact neg_mem (c _ _ (Submodule.subset_span ⟨u, a, rfl⟩))))
      rw [show aux_sym_10744 ℂ u = S σ (aux_sym_10744 ℂ u) from funext fun k => (map_ratCast σ _).symm, ← aux_eq_lem_8101, ← hy, z, map_zero, map_zero]
    exact funext fun k => Rat.cast_eq_zero.1 (congrFun this k)
  · obtain ⟨φ, t⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    have := LT.A.gen P (W := aux_sym_13 U) (fun x _ => c x) (fun σ i => aux_sym_6671.L.aux_lem_3956.2 fun φ => aux_sym_6671.L.aux_lem_3956.1
      ((aux_sym_4350 i).1 ▸ (e.ge trivial : j (b.e i) ∈ aux_sym_13 U)) (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)) (aux_lem_7321 (aux_sym_10744 ℂ u))
    exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun t _)).mp (aux_sym_6671.L.aux_lem_3956.1 this φ)
theorem ne_of_finrank_lem (cm : aux_sym_3590 E) (F : P.aux_sym_142) (h : 3 ≤ Module.finrank ℚ E) :
    ∃ ω : aux_sym_5046 n ℚ, (∀ z, ω * aux_sym_6671.ad L ℚ z = aux_sym_6671.ad L ℚ z * ω) ∧ ∀ q : ℚ, ω ≠ q • 1 := by
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, -, -, -, -, -, p1, p2⟩ := aux_decl_11 P aux_sym_5952
  by_contra! a
  choose q hq using fun φ : ℂ →ₗ[ℚ] ℚ => a (p.map φ) fun z => Matrix.ext fun i k => by
    have := congrArg φ (congrFun₂ (p1 (aux_sym_10744 ℂ z)).2 i k)
    simp only [aux_eq_lem_13835, aux_sym_3042, mul_apply, map_apply, map_sum, mul_comm (p _ _), ← Rat.smul_def, map_smul] at this
    simpa only [mul_apply, map_apply, mul_comm (φ _), smul_eq_mul] using this
  have i₀ : Fin r := ⟨0, P.aux_sym_1814.2⟩
  have k₀ : Fin n := ⟨0, (aux_lem_20427 P aux_sym_5952).1⟩
  have e : p = p k₀ k₀ • 1 := Matrix.ext fun i k => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have x : φ (p i k) = _ := congrFun₂ (hq φ) i k
    have y : φ (p k₀ k₀) = _ := congrFun₂ (hq φ) k₀ k₀
    rw [map_sub, x]
    by_cases d : i = k <;> simp [y, one_apply, d])
  have o : p k₀ k₀ = 1 := smul_left_injective ℂ (P.mem i₀).1 (by
    have := p2 _ (aux_mem_lem_1976 i₀)
    rwa [e, smul_mulVec, one_mulVec, ← one_smul ℂ (P.e i₀), smul_smul, mul_one] at this)
  rw [o, one_smul] at e
  have := cm.1
  obtain ⟨t, t1, t2⟩ := aux_sym_7594 (fun L c => (aux_sym_9078.F.aux_lem_3728 L c).1) (bot_le (a := E)) (n := 3)
    (by rwa [IntermediateField.finrank_bot, mul_one]) id
  have s : ∀ k, k = t (.refl ℂ) ∨ k = t aux_sym_4629 := fun k => by
    obtain ⟨σ, -, rfl : _ = k⟩ := t2 (.refl ℂ) k
    refine (aux_sym_360.aux_sym_105 cm (σ := .refl ℂ) (ρ := σ) fun a x y => ((F σ).resolve_right (fun z => aux_ne_zero_lem_852 (σ := σ) (P.mem i₀).1
      (aux_lem_4078 P aux_sym_5952 fun ρ i => ?_)) a x y).symm).imp (t1 _ _) (t1 _ _)
    have := aux_iff_lem_929.1 (aux_lem_12184 (L := L) (W := ⊥) (x := S σ (P.e i₀)) (fun v _ w (c : w = 0) => by rw [c, map_zero]; rfl) (z i₀)) _
      (p1 (S ρ (P.e i))).1
    rwa [e, one_mulVec] at this
  revert s
  generalize t (.refl ℂ) = x, t aux_sym_4629 = y
  revert x y
  decide
end aux_sym_6671.Top.U
