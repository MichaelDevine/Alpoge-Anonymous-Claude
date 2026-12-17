import Proofs.Matrix.MatrixDetFinrank28
import Proofs.Convex.ConvexMatrixDet2
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31.aux_sym_9090
open Matrix aux_sym_6671 aux_sym_6671.L Module
open aux_sym_9078 (AuxNs196 aux_sym_345 aux_sym_2941)
open aux_sym_2832 (aux_sym_241)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem aux_sym_5846 {G : ℕ} (𝔭 : aux_sym_9078.Lie G) : ∃ (n : ℕ) (L : MatrixSumStruct n) (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 G ℚ), Function.Injective ρ ∧
    (∀ A, A ∈ 𝔭 ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = aux_sym_7755 b) ↔ ∃ B, ρ x = aux_sym_345 B) ∧ ∀ x y, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := by
  let q : AuxNs196 G ℤ →+* AuxNs196 G ℚ := (Int.castRingHom ℚ).mapMatrix
  let M := (𝔭.toSubmodule.restrictScalars ℤ).comap q.toIntAlgHom.toLinearMap
  let b := finBasis ℤ M
  let T : M →ₗ[ℤ] M →ₗ[ℤ] M := .mk₂ ℤ (fun x y => ⟨x.1 * y.1 - y.1 * x.1, show q _ ∈ 𝔭 by
      rw [map_sub, map_mul, map_mul]; exact 𝔭.lie_mem x.2 y.2⟩) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])
  let L : MatrixSumStruct _ := ⟨fun i => LinearMap.toMatrix b b (T (b i)), fun i j k => by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← Finsupp.neg_apply, ← map_neg]
    exact congrArg (b.repr · k) (Subtype.ext (neg_sub _ _).symm), fun i j => by
    simp only [LinearMap.toMatrix_apply, ← map_smul, ← map_sum, b.sum_repr, ← LinearMap.toMatrix_mul, ← map_sub]
    exact congrArg _ (LinearMap.ext fun z => Subtype.ext (by simp [T]; noncomm_ring))⟩
  let ρ := Fintype.linearCombination ℚ fun i => q (b i)
  have aux_sym_5026 : ∀ x, ρ x = ∑ i, x i • q (b i) := Fintype.linearCombination_apply _ _
  have aux_sym_8374 : ∀ m : M, ρ (aux_sym_7755 (b.repr m)) = q m := fun m => by
    conv_rhs => rw [← b.sum_repr m, AddSubmonoidClass.coe_finset_sum, map_sum]
    exact (aux_sym_5026 _).trans <| Finset.sum_congr rfl fun k _ => ((map_zsmul q (b.repr m k) (b k).1).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm).symm
  have aux_sym_9412 : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (q.toIntAlgHom.toLinearMap ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
      ((Matrix.map_injective Int.cast_injective).comp Subtype.val_injective)))) x ((aux_sym_5026 x).symm.trans e))
  have aux_sym_5495 : ∀ x, ρ x ∈ 𝔭 := fun x => aux_sym_5026 x ▸ sum_mem fun i _ => 𝔭.smul_mem _ (b i).2
  refine ⟨_, L, ρ, aux_sym_9412, fun A => ⟨fun h => ?_, fun ⟨x, e⟩ => e ▸ aux_sym_5495 x⟩, fun x => ⟨?_, fun ⟨B, e⟩ =>
    ⟨_, aux_sym_9412 (e.trans (aux_sym_8374 ⟨B, show aux_sym_345 B ∈ 𝔭 from e ▸ aux_sym_5495 x⟩).symm)⟩⟩, fun x y => ?_⟩
  · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i : _ × _ => A i.1 i.2
    choose B e using e
    have : q (of fun i j => B (i, j)) = (d.1 : ℚ) • A := Matrix.ext fun i j => (e (i, j)).trans (zsmul_eq_mul _ _)
    exact ⟨(d.1 : ℚ)⁻¹ • aux_sym_7755 (b.repr ⟨_, show q _ ∈ 𝔭 from this ▸ 𝔭.smul_mem _ h⟩), by
      rw [map_smul, aux_sym_8374, this, inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d))]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (congrArg (ρ ∘ aux_sym_7755) (b.equivFun.apply_symm_apply a).symm).trans (aux_sym_8374 _)⟩
  · rw [aux_sym_5026, aux_sym_5026, aux_sym_5026]
    refine aux_sym_4242 _ (fun i j => ?_) x y
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (aux_sym_8374 (T (b i) (b j))).symm.trans ((aux_sym_5026 _).trans (Finset.sum_congr rfl fun k _ => by simp [L, aux_sym_7755, LinearMap.toMatrix_apply]))
theorem aux_sym_3853 (D : AuxStruct54) (f : aux_sym_3583 D.n ℚ →ₗ[ℚ] ℚ) (h : ∀ x y, f (ad D.L ℚ x *ᵥ y) = 0) (x) : f x = 0 := by
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℚ) D.mem).isUnit
  obtain ⟨z, e⟩ := mulVec_surjective_iff_isUnit.2 u fun j => f (Pi.single j 1)
  have k : ∀ x, f x = x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ z := fun x => by
    rw [e, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j * f ·) (funext fun i => by simp [Pi.single_apply, eq_comm])
  rw [k, aux_eq_zero_lem_300 (L := D.L) (x := z) D.mem (Matrix.ext_iff_mulVec.2 fun x => mulVec_injective_iff_isUnit.2 u
    (dotProduct_eq _ _ fun y => ?_)), mulVec_zero, dotProduct_zero]
  rw [dotProduct_comm, aux_eq_lem_10312, mulVec_neg, dotProduct_neg, ← aux_eq_lem_8861, ← k, h]; simp
theorem aux_decl_110 {n : ℕ} {P : aux_sym_5046 n ℚ} (h : P * P = P) : 0 ≤ P.trace ∧ (P.trace = 0 → P = 0) := by
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [h]))).trace]
  exact ⟨Nat.cast_nonneg _, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 z)))⟩
theorem aux_sym_7449 {n : ℕ} {A : aux_sym_5046 n ℚ} (h : A * A * A + (2 : ℚ) • A = (3 : ℚ) • (A * A)) (z : (A * A).trace = 0) : A * A = A := by
  have e := congrArg (· * A) h
  simp only [add_mul, smul_mul_assoc] at e
  have a := aux_decl_110 (P := (2 : ℚ) • A - A * A) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) e - h)
  have b := aux_decl_110 (P := (2 : ℚ)⁻¹ • (A * A - A)) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) (4 : ℚ)⁻¹ • (e + h))
  simp only [trace_sub, trace_smul, z, smul_eq_mul] at a b
  exact sub_eq_zero.1 ((smul_eq_zero.1 (b.2 (by linarith [a.1, b.1]))).resolve_left (by norm_num))
theorem aux_lem_16705 (m1 : aux_sym_2832.auxDef_11792) (aux_sym_8362 : aux_sym_2832.finrankComplexIInfDef) (sp : aux_sym_2902.linearMapDef_113) (g r) (𝔲 : aux_sym_2832.Sub r) : ∃ (n : ℕ) (D : aux_sym_2482 n) (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ),
    Function.Injective ρ ∧ (∀ A, aux_sym_2832.auxDef_2505 A ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = aux_sym_7755 b) ↔ ∃ B, ρ x = aux_sym_345 B) ∧
      (∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) ∧ ρ D.w = -aux_sym_2832.aux_sym_237 g r ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ aux_sym_2832.aux_decl_215 g 𝔲 := by
  obtain ⟨e1, e2, aux_sym_7858, -⟩ := m1 g r
  obtain ⟨-, ⟨𝔭, hp, -⟩, -⟩ := aux_sym_8362 g r
  obtain ⟨n, L, ρ, aux_sym_9412, aux_sym_5923, it, aux_sym_1028⟩ := aux_sym_5846 𝔭
  obtain ⟨D, ϱ, _, -, s1, -, s2, -⟩ := sp g
  have s0 : aux_sym_2941 (0 : AuxNs196 g ℚ) := (s1 _).2 (zero_mem _)
  have li := fun t c c' a a' v v' S S' => (e1 ℚ c c' t a a' v v' S S').1
  have z0 : aux_sym_241 (0 : ℚ) 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 = 0 := by simpa using li 1 0 0 0 0 0 0 0 0
  have aux_sym_10448 : ∀ (t c : ℚ) a (v : aux_sym_2832.aux_sym_8656 g r ℚ) S, t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) := fun t c a v S => by
    simpa [z0] using li t 0 c 0 a 0 v 0 S
  have ex : ∀ c a, aux_sym_2941 a → ∃ x, ρ x = aux_sym_241 c a 0 0 := fun c a h =>
    (aux_sym_5923 _).1 ((hp _).2 (((e2 ℚ _ c).2 ⟨a, 0, 0, h, isSymm_zero, rfl⟩).imp_right fun k => ⟨_, k⟩))
  have pa : ∀ x, ∃ c a v S, aux_sym_2941 a ∧ ρ x = aux_sym_241 c a v S := fun x =>
    let ⟨h, c, k⟩ := (hp _).1 ((aux_sym_5923 _).2 ⟨x, rfl⟩)
    let ⟨a, v, S, p, _, q⟩ := (e2 ℚ _ (-c)).1 ⟨h, by rwa [neg_neg]⟩
    ⟨_, a, v, S, p, q⟩
  obtain ⟨w, hw⟩ := ex (-1) 0 s0
  have aux_sym_7481 : ∀ {x c a v S}, aux_sym_2941 a → ρ x = aux_sym_241 c a v S → ρ (ad L ℚ w *ᵥ x) = aux_sym_241 0 0 v ((2 : ℚ) • S) := fun h e => by
    rw [aux_sym_1028, hw, e, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 s0 h]; simp [aux_sym_2832.aux_sym_6869]
  have aux_sym_1945 : ad L ℚ w * ad L ℚ w * ad L ℚ w + (2 : ℚ) • ad L ℚ w = (3 : ℚ) • (ad L ℚ w * ad L ℚ w) := Matrix.ext_iff_mulVec.2 fun x => aux_sym_9412 (by
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_add, map_smul, map_smul,
      aux_sym_7481 s0 (aux_sym_7481 s0 (aux_sym_7481 h e)), aux_sym_7481 s0 (aux_sym_7481 h e), aux_sym_7481 h e, li, aux_sym_10448]
    congr 1 <;> first | module | simp)
  choose ψ hψ using fun z => ex 0 (ϱ z) ((s1 _).2 ⟨z, rfl⟩)
  have aux_sym_5270 := aux_sym_3853 D ⟨⟨fun z => ψ z ⬝ᵥ aux_sym_9261 L ℚ *ᵥ w, fun z z' => by
      rw [← add_dotProduct, aux_sym_9412 (show ρ (ψ (z + z')) = ρ (ψ z + ψ z') by simpa [hψ] using (li 1 0 0 (ϱ z) (ϱ z') 0 0 0 0).symm)]⟩, fun t z => by
      simp only [aux_sym_9412 (show ρ (ψ (t • z)) = ρ (t • ψ z) by simp [hψ, aux_sym_10448]), smul_dotProduct, RingHom.id_apply]⟩ fun z z' => by
    have h := fun z => (s1 _).2 ⟨z, rfl⟩
    show ψ _ ⬝ᵥ _ = 0
    rw [aux_sym_9412 (show ρ (ψ _) = ρ (ad L ℚ (ψ z) *ᵥ ψ z') by
      rw [aux_sym_1028, hψ, hψ, hψ, s2, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (h z) (h z')]; simp [aux_sym_2832.aux_sym_6869]), aux_eq_lem_8861, aux_eq_lem_10312,
      aux_sym_9412 (show ρ (ad L ℚ w *ᵥ ψ z) = ρ 0 by rw [aux_sym_7481 (h z) (hψ z), smul_zero, z0, map_zero])]
    simp
  refine ⟨n, ⟨L, w, (aux_sym_2832.aux_decl_215 g 𝔲).toSubmodule.comap ρ, ?_, fun x p k s q => by_contra fun z => ?_, fun x p => aux_sym_9412 ?_⟩, ρ, aux_sym_9412,
    fun A => (hp A).symm.trans (aux_sym_5923 A), it, aux_sym_1028, by rw [hw, aux_sym_2832.aux_sym_237, ← neg_one_smul ℚ (aux_sym_241 _ _ _ _), aux_sym_10448]; simp, fun _ => Iff.rfl⟩
  · rw [← one_add_one_eq_two]
    simp only [mul_sub, sub_mul, mul_add, mul_one]
    linear_combination (norm := module) aux_sym_1945
  · replace p : ad L ℚ w *ᵥ x = 0 := p.trans (by simp)
    replace q : ad L ℚ w *ᵥ s = (2 : ℚ) • s := q
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    obtain ⟨-, -, rfl, i⟩ := (e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((aux_sym_7481 h e).symm.trans (by rw [p, map_zero, ← z0]))
    obtain rfl := (smul_eq_zero.1 i).resolve_left two_ne_zero
    obtain ⟨y, rfl⟩ := (s1 a).1 h
    obtain ⟨c', a', v, S, h', e'⟩ := pa s
    have f := aux_sym_7481 h' e'
    have f' := aux_sym_7481 s0 f
    rw [q, mulVec_smul, map_smul, f, aux_sym_10448] at f'
    obtain rfl : v = 0 := by linear_combination (norm := module) ((e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 f').2.2.1
    rw [aux_sym_9412 (show ρ x = ρ (ψ y + -c • w) by rw [map_add, map_smul, hψ, hw, li, e]; simp), add_dotProduct, show ψ y ⬝ᵥ _ = 0 from aux_sym_5270 y,
      zero_add, smul_dotProduct, smul_eq_zero, neg_eq_zero, trace_eq_lem_82] at k
    refine z ((smul_eq_zero.1 (k.elim (fun k => aux_sym_9412 ?_) fun k => ?_)).resolve_left (two_ne_zero' ℚ))
    · rw [← mulVec_smul, ← q, aux_sym_1028, e, f, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 h s0, k]; simp [aux_sym_2832.aux_sym_6869, z0]
    · have := congrArg (· *ᵥ s) (aux_sym_7449 aux_sym_1945 k)
      simp only [← mulVec_mulVec, q, mulVec_smul] at this
      rw [← mulVec_smul, show (2 : ℚ) • s = 0 by linear_combination (norm := module) this, mulVec_zero]
  · obtain ⟨S, -, e⟩ := (aux_sym_7858 𝔲 _).1 p
    exact (aux_sym_7481 s0 e).trans (by rw [map_smul, e, aux_sym_10448]; simp)

end AuxNs1671.AuxNs31.aux_sym_9090
