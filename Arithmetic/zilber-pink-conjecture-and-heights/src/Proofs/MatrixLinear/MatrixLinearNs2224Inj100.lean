import Proofs.ArtinGalois.AArtinGaloisIffPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.MatrixLinearNs2224
open Matrix Finset PureShimura.TensorLiouvilleNs180 PureShimura.L PureShimura.BinaryPolynomial.A Polynomial
open CoreArithmeticNs1734 (LinearRecurrenceNs158)
open CoreArithmeticNs1734.H (combinatorics_graph_eq_zero_of_mvpoly_poly_lem core_arithmetic_eq_lem_20068 card_abs_prod_le_lem)
open E (AlgClosureLoc10)
section
variable {n m : ℕ} {R : Type} [Field R] [CharZero R] {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {v : IsPolynomialRingsEqPred490 n R}
abbrev injDef_100 (R : Type) [Field R] [CharZero R] (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) R := A.map (Rat.castHom R)
theorem matrix_exists_lem_184 (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ v = 0) : v = 0 :=
  _root_.funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
theorem matrix_linear_eq_zero_lem_1356 (φ : R →ₗ[ℚ] ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (v : IsPolynomialRingsEqPred490 n R) : φ ∘ (injDef_100 R A *ᵥ v) = A *ᵥ (φ ∘ v) := _root_.funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem matrix_eq_lem_2626 (φ : R →ₗ[ℚ] ℚ) (v : IsPolynomialRingsEqPred490 n R) (a : IsPolynomialRingsEqPred490 n ℚ) : φ ∘ (ad L R v *ᵥ polynomial_rings_eq_lem_1228 R a) = ad L ℚ (φ ∘ v) *ᵥ a := by
  rw [matrix_eq_lem_1910, matrix_eq_lem_1910 _ a, ← matrix_linear_eq_zero_lem_1356, injDef_100, val_eq_lem_8]
  exact _root_.funext fun _ => map_neg φ _
theorem matrix_eq_lem_126 (A : Matrix (Fin m) (Fin n) ℚ) (a : IsPolynomialRingsEqPred490 n ℚ) : injDef_100 R A *ᵥ polynomial_rings_eq_lem_1228 R a = polynomial_rings_eq_lem_1228 R (A *ᵥ a) := (matrix_linear_eq_of_matrix_lem_70 (Rat.castHom R) A a).symm
theorem matrix_linear_eq_lem_1272 {A B : Matrix (Fin m) (Fin n) R} (h : ∀ a, A *ᵥ polynomial_rings_eq_lem_1228 R a = B *ᵥ polynomial_rings_eq_lem_1228 R a) : A = B := Matrix.ext fun i j => by
  simpa [mulVec, dotProduct, polynomial_rings_eq_lem_1228, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j 1)) i
theorem matrix_eq_lem_2168 (a b : IsPolynomialRingsEqPred490 n ℚ) : polynomial_rings_eq_lem_1228 R (a + b) = polynomial_rings_eq_lem_1228 R a + polynomial_rings_eq_lem_1228 R b := _root_.funext fun _ => Rat.cast_add _ _
theorem matrix_linear_eq_of_matrix_lem_742 {α : Matrix (Fin m) (Fin n) ℚ} (h : ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) (v : IsPolynomialRingsEqPred490 n R) :
    injDef_100 R α * ad L R v = ad L' R (injDef_100 R α *ᵥ v) * injDef_100 R α := matrix_linear_eq_lem_1272 fun a => sub_eq_zero.1 (matrix_exists_lem_184 fun φ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_126, show ∀ a b : IsPolynomialRingsEqPred490 m R, φ ∘ (a - b) = φ ∘ a - φ ∘ b from fun _ _ =>
    _root_.funext fun _ => map_sub φ _ _, matrix_linear_eq_zero_lem_1356, matrix_eq_lem_2626, matrix_eq_lem_2626, matrix_linear_eq_zero_lem_1356, mulVec_mulVec, h, mulVec_mulVec, sub_self])
theorem matrix_linear_ne_zero_lem_358 (v : IsPolynomialRingsEqPred490 n R) : ∃ ω : IsPolynomialRingsEqPred490 n R →ₗ[R] R, v ≠ 0 → ∀ t s, ad L R t *ᵥ v = s • v → ω t = s := by
  by_cases h : v = 0
  · exact ⟨0, fun k => (k h).elim⟩
  obtain ⟨j, k⟩ := Function.ne_iff.1 h
  exact ⟨(v j)⁻¹ • LinearMap.proj j ∘ₗ (-(ad L R v).mulVecLin), fun _ t s e => by
    show (v j)⁻¹ * (-(ad L R v *ᵥ t)) j = s
    rw [← matrix_eq_lem_1910, e, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ k]⟩
end
variable {D D' : PolynomialRingsNs280} {U V 𝔱 : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {δ : CoreArithmeticNs1920 D.n ℚ} {v w : IsPolynomialRingsEqPred490 D.n ℂ}
theorem matrix_eq_lem_2616 (h : U ≤ D.cen V) : V ≤ D.cen U := fun a p => matrix_linear_iff_lem_1120.2 fun b q => by rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 (h q) a p, neg_zero]
theorem matrix_linear_le_lem_1764 (a : U ≤ D.cen U) (b : V ≤ D.cen V) (c : U ≤ D.cen V) : U ⊔ V ≤ D.cen (U ⊔ V) :=
  sup_le (matrix_eq_lem_2616 (sup_le a (matrix_eq_lem_2616 c))) (matrix_eq_lem_2616 (sup_le c b))
theorem matrix_linear_eq_zero_lem_1252 : D.Sub (D.cen U) := fun a p b q => matrix_linear_iff_lem_1120.2 fun c r => by
  rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1120.1 p c r, matrix_linear_iff_lem_1120.1 q c r, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
theorem linear_recurrence_iff_lem_90 (h : U ≤ V) : core_arithmetic_le_lem U ≤ core_arithmetic_le_lem V := fun _ p => convex_measure_iff_lem_52.2 fun φ => h (convex_measure_iff_lem_52.1 p φ)
theorem submodule_le_lem_188 {a} (h : a ∈ U) : polynomial_rings_eq_lem_1228 ℂ a ∈ core_arithmetic_le_lem U := Submodule.subset_span ⟨a, h, rfl⟩
theorem witt_subspace_eq_lem_3280 : core_arithmetic_le_lem (U ⊔ V) ≤ core_arithmetic_le_lem U ⊔ core_arithmetic_le_lem V := submodule_le_lem_38 fun _ h => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 h
  exact matrix_eq_lem_2168 (R := ℂ) a b ▸ Submodule.add_mem_sup (submodule_le_lem_188 p) (submodule_le_lem_188 q)
theorem matrix_linear_eq_zero_lem_676 (h : U ≤ D.cen V) (a : v ∈ core_arithmetic_le_lem V) (b : w ∈ core_arithmetic_le_lem U) : ad D.L ℂ v *ᵥ w = 0 :=
  submodule_le_lem_38 (W := LinearMap.ker (ad D.L ℂ v).mulVecLin) (fun c p => matrix_exists_lem_184 fun φ => (matrix_eq_lem_2626 φ v c).trans (matrix_linear_iff_lem_1120.1 (h p) _ (convex_measure_iff_lem_52.1 a φ))) b
theorem artin_galois_eq_lem_418 (h : ad D.L ℂ v *ᵥ w = 0) : Commute (ad D.L ℂ v) (ad D.L ℂ w) := sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, h, sum_eq_zero_lem_176])
theorem polynomial_rings_exists_lem_736 (h : D.deriv_sum_eq_of_coeff_lem U = ⊥) : U ≤ D.cen U := fun a p => matrix_linear_iff_lem_1120.2 fun b q => h.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
theorem matrix_linear_iff_lem_452 (mt : LinearRecurrenceNs158 D 𝔱 x) : D.CombinatoricsGraphNs366 x :=
  have l : D.submoduleDef_14 x ≤ 𝔱 := sInf_le mt.1.2
  ⟨mt.1.1, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact (mt.2 b).1 (l q) a (l p))⟩
def MatrixLinearNs4 (x : IsPolynomialRingsEqPred490 D.n ℝ) (W : CoreArithmeticNs3798 D.n ℂ) : Prop := W ≤ core_arithmetic_le_lem (D.submoduleDef_14 x) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → ℚ) (w : ι → IsPolynomialRingsEqPred490 D.n ℂ)
  (ω : ι → IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, m i ≠ 0 → w i ≠ 0 ∧ ∀ z ∈ core_arithmetic_le_lem (D.submoduleDef_14 x), ad D.L ℂ z *ᵥ w i = ω i z • w i) →
    W ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i) → core_arithmetic_le_lem (D.submoduleDef_14 x) ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i)
theorem matrix_linear_eq_lem_5202 {W} (c : D.CombinatoricsGraphNs366 x) (h : ComplexAnalyticNs174 x W) : MatrixLinearNs4 x W := ⟨h.1, fun ι _ m w ω a b z p => by
  let e := (Fintype.equivFin {i // m i ≠ 0}).symm
  obtain ⟨d, A, -, d0, q, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 (fun j => m (e j)) (fun j => m (e j))
  have k : ∀ z, ∑ j, A j * ω (e j) z = d * (∑ i, (m i : ℂ) • ω i) z := fun z => by
    rw [LinearMap.sum_apply, mul_sum]
    refine Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun i r => ?_) fun j => ?_
    · simp [show m i = 0 from by_contra fun s => r ⟨e.symm ⟨i, s⟩, by simp⟩]
    · have : (A j : ℂ) = d * m (e j) := by exact_mod_cast (congrFun q j : (A j : ℚ) = d * m (e j))
      rw [this, mul_assoc]; rfl
  have matrixMatrixDef_208 : submoduleDef_176 x = D.submoduleDef_14 x := inf_eq_left.2 (polynomial_rings_exists_lem_736 c.2)
  have := h.2 _ A _ _ (fun j => matrixMatrixDef_208 ▸ a _ (e j).2) (fun z p => by
    rw [k, sup_le b (submodule_le_lem_38 fun a r => by rw [c.2.le r]; exact (_root_.funext fun _ => Rat.cast_zero : polynomial_rings_eq_lem_1228 ℂ 0 = 0) ▸ zero_mem _) p.2, mul_zero]) z (matrixMatrixDef_208 ▸ p)
  exact (mul_eq_zero.1 ((k z).symm.trans this)).resolve_left (Nat.cast_ne_zero.2 d0.ne')⟩
theorem both {l : ℕ} [Fact l.Prime] (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (P : CoreArithmeticNs226 l) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (fin : IsMvpolyPolyMatrixEventuallyPred) {C : D.LinearRecurrenceNs6} {C' : D'.LinearRecurrenceNs6} {k k' : AlgClosureLoc10} {y'}
    (h : C.ArtinGaloisNs846 k y) (h' : C'.ArtinGaloisNs846 k' y') {W} (H : ∀ σ g X g' X', CoreArithmeticNs3620 C y σ g X → CoreArithmeticNs3620 C' y' σ g' X' → P.j ∘ X' ∈ tensorLiouvilleDef_12 C' k' y' P → P.j ∘ X ∈ W) :
    tensorLiouvilleDef_12 C k y P ≤ W := by
  obtain ⟨E, f, a, b⟩ := deep matrixLinearDef_900 P matrix_linear_lt_lem_352 fin h'
  have := h.2.1
  rw [← abs_eq_lem_1274 matrixLinearDef_900 P (le_sup_left : k ≤ k ⊔ E)]
  refine deg_le_lem_12.2 fun σ g X s r => ?_
  obtain ⟨g', X', r'⟩ := b σ fun c p => s c ((le_sup_right : E ≤ k ⊔ E) p)
  exact H σ g X g' X' r r' (deg_le_lem_12.1 le_rfl σ g' X' (fun c p => s c ((le_sup_right : E ≤ k ⊔ E) (a p))) r')
def MatrixLinearNs342 (π : CoreArithmeticNs1920 D.n ℂ) : Prop := π * π = π ∧ ∀ σ : LinearRecurrenceNs94, (π.map σ)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * (π.map σ).map (starRingEnd ℂ)
theorem matrixDef_10 (sep : IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2) (mt : LinearRecurrenceNs158 D 𝔱 x) : ∃ (S : Finset ℂ) (f : ℂ → CoreArithmeticNs1920 D.n ℂ) (ω : ℂ → IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ) (r : ℂ → ℕ),
    ∑ b ∈ S, f b = 1 ∧ (∀ b ∈ S, f b ≠ 0 ∧ 0 < r b ∧ (f b).trace = r b ∧ ∀ t ∈ core_arithmetic_le_lem 𝔱, ad D.L ℂ t * f b = ω b t • f b ∧
      f b * ad D.L ℂ t = ω b t • f b) ∧ ∀ T ⊆ S, MatrixLinearNs342 (∑ b ∈ T, f b) ∧ ∀ Z, (∀ b ∈ T, ∀ c ∈ S, c ∉ T → ∃ t ∈ core_arithmetic_le_lem 𝔱, ω b t ≠ ω c t ∧
        Commute Z (ad D.L ℂ t)) → Commute (∑ b ∈ T, f b) Z := by
  obtain ⟨δ, sp, -⟩ := sep D 𝔱 x mt
  obtain ⟨ω, _, hω⟩ := tor mt sp
  have K := CoreArithmeticNs1734.H.linear_recurrence_eq_of_separable_lem_2 sp.2.2.1
  have fx : ∀ (R : Type) [Field R] [CharZero R] (t : IsPolynomialRingsEqPred490 D.n R), (∀ φ : R →ₗ[ℚ] ℚ, φ ∘ t ∈ 𝔱) → injDef_100 R δ *ᵥ t = t := fun R _ _ t p =>
    sub_eq_zero.1 (matrix_exists_lem_184 fun φ => (_root_.funext fun _ => map_sub φ _ _ : _ = φ ∘ _ - φ ∘ t).trans (by
      rw [matrix_linear_eq_zero_lem_1356, sp.1.2.2 _ (p φ), sub_self]))
  have nm := (artinGaloisDef_260 D x mt.1.1 δ sp.1.1.1 sp.1.2.1 (fx ℝ x (matrix_linear_iff_lem_1258.1 mt.1.2.2))).2.2.1
  have hm : MatrixLinearNs2814 D.L (core_arithmetic_eq_lem_20068 ℂ δ) := matrix_linear_eq_of_matrix_lem_742 sp.1.1.1
  have e1 : ∀ b, core_arithmetic_eq_lem_20068 ℂ δ * card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b = b • card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b := fun b => Matrix.ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, K.norm_le_of_matrix_abs_lem_2, smul_mulVec]
  have e2 : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ∀ c ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b * card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ c = if b = c then card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ c else 0 := fun b p c q =>
    Matrix.ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec]
      split_ifs with s
      · exact CoreArithmeticNs1734.H.linear_recurrence_subset_lem p (s ▸ K.norm_le_of_matrix_abs_lem_2 _ v)
      · exact (CoreArithmeticNs1734.H.linear_recurrence_eq_lem_52 (K.norm_le_of_matrix_abs_lem_2 c v) _).trans (by
          rw [coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) s q, zero_smul, zero_mulVec])
  have matrix_linear_eq_lem_9940 : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ∀ t ∈ core_arithmetic_le_lem 𝔱, ad D.L ℂ t * card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b = ω b t • card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b ∧
      card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b * ad D.L ℂ t = ω b t • card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b := fun b p t q => by
    have c : Commute (ad D.L ℂ t) (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      ((hm t).trans (by rw [show core_arithmetic_eq_lem_20068 ℂ δ *ᵥ t = t from fx ℂ t (convex_measure_iff_lem_52.1 q)])).symm
    rw [← c.eq, and_self]
    exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, (hω b p).1 t q _ (K.norm_le_of_matrix_abs_lem_2 b v), smul_mulVec]
  have cut : ∀ {p q : ℂ → CoreArithmeticNs1920 D.n ℂ} {Z : CoreArithmeticNs1920 D.n ℂ}, ∑ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, p b = 1 → ∑ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, q b = 1 → ∀ T ⊆ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ,
      (∀ b ∈ T, ∀ c ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, c ∉ T → p b * Z * q c = 0 ∧ p c * Z * q b = 0) → (∑ b ∈ T, p b) * Z = Z * ∑ b ∈ T, q b :=
    fun {p q Z} a a' T s h => by
      rw [← mul_one (_ * Z), ← a', ← sum_sdiff s, mul_add, ← one_mul (Z * _), ← a, ← sum_sdiff s, add_mul, ← mul_assoc, ← mul_assoc,
        add_left_inj, sum_mul _ _ Z, sum_mul _ _ Z, sum_mul_sum, sum_mul_sum, sum_eq_zero fun b u => sum_eq_zero fun c w =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).1, sum_eq_zero fun c w => sum_eq_zero fun b u =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).2]
  have z0 : ∀ {a b : ℂ} {Y : CoreArithmeticNs1920 D.n ℂ}, a ≠ b → a • Y = b • Y → Y = 0 := fun n e => by_contra fun h => n (smul_left_injective ℂ h e)
  refine ⟨combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, _, ω, fun b => Module.finrank ℂ (LinearMap.range (toLin' (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b))), K.mvpoly_poly_eq_lem, fun b p => ?_, fun T s =>
    ⟨⟨?_, fun σ => ?_⟩, fun Z h => cut K.mvpoly_poly_eq_lem K.mvpoly_poly_eq_lem T s fun b p c q n => ?_⟩⟩
  · obtain ⟨v, v0, e⟩ := CoreArithmeticNs1734.H.linear_recurrence_exists_lem_80 p
    have i := CoreArithmeticNs1734.H.linear_recurrence_subset_lem p e
    refine ⟨fun z => v0 (by rw [← i, z, zero_mulVec]), Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, v, i⟩, fun z =>
      v0 (congrArg Subtype.val z)⟩, ?_, matrix_linear_eq_lem_9940 b p⟩
    rw [← trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [e2 b p b p, if_pos rfl]))).trace
  · rw [sum_mul_sum]
    exact sum_congr rfl fun b p => (sum_congr rfl fun c q => e2 b (s p) c (s q)).trans (by rw [sum_ite_eq, if_pos p])
  · have mp : ∀ τ : ℂ →+* ℂ, ∑ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, τ.mapMatrix (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b) = 1 ∧ ∀ b, core_arithmetic_eq_lem_20068 ℂ δ * τ.mapMatrix (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b) =
        τ b • τ.mapMatrix (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b) := fun τ => ⟨by rw [← map_sum, K.mvpoly_poly_eq_lem, map_one], fun b => by
      rw [← show τ.mapMatrix (core_arithmetic_eq_lem_20068 ℂ δ) = core_arithmetic_eq_lem_20068 ℂ δ from Matrix.ext fun _ _ => map_ratCast τ _, ← map_mul, e1]
      exact Matrix.ext fun _ _ => map_mul τ _ _⟩
    obtain ⟨a1, a2⟩ := mp σ
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := mp ((starRingEnd ℂ).comp σ)
    have o := hm.matrix_linear_mem_lem_2370 (g' := core_arithmetic_eq_lem_20068 ℂ δ⁻¹) (by rw [← map_mul, mul_nonsing_inv _ sp.1.2.1.isUnit, map_one])
    have k : ∀ b, ∀ c ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, b ≠ c → ((σ : ℂ →+* ℂ).mapMatrix (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ *
        ((starRingEnd ℂ).comp σ).mapMatrix (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ c) = 0 := fun b c q n => z0 (σ.injective.ne n) (by
      have u : σ c * starRingEnd ℂ (σ c) = 1 := by rw [Complex.mul_conj', nm _ (zmodZmodDef_8 σ (artin_galois_iff_lem_52.1 q))]; simp
      conv_rhs => rw [← o, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, a2, polynomial_rings_eq_lem_4406, transpose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [show σ c * ((starRingEnd ℂ).comp σ) c = 1 from u, one_smul, smul_mul_assoc]; rfl)
    have := cut (p := fun b => ((σ : ℂ →+* ℂ).mapMatrix (card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b))ᵀ) (by rw [← transpose_sum, a1, transpose_one]) mvpoly_poly_eq_lem_1986 T s
      fun b p c q n => ⟨k b c q fun e => n (e ▸ p), k c b (s p) fun e => n (e ▸ p)⟩
    rwa [← transpose_sum, ← map_sum, ← map_sum] at this
  · obtain ⟨t, m, d, z⟩ := h b p c q n
    have k : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ∀ c ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ω b t ≠ ω c t → card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ b * Z * card_abs_prod_le_lem (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ) δ c = 0 := fun b p c q d => z0 d (by
      rw [← mul_smul_comm (ω c t), ← (matrix_linear_eq_lem_9940 c q t m).1, ← mul_assoc, mul_assoc _ Z (ad D.L ℂ t), z.eq, ← mul_assoc, (matrix_linear_eq_lem_9940 b p t m).2,
        smul_mul_assoc, smul_mul_assoc])
    exact ⟨k b (s p) c q d, k c q b (s p) d.symm⟩

end PureShimura.BinaryPolynomial.MatrixLinearNs2224
