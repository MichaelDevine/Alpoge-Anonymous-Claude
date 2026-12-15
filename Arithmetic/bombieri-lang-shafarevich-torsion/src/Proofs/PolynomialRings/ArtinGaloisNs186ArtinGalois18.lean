import Proofs.PolynomialRings.MWittSubspaceNs304
import Proofs.PolynomialRings.ArtinGaloisNs186LogCardSum
import Proofs.PolynomialRings.BPolynomialRingsEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs1214ConvexMeasureEq
import Proofs.PolynomialRings.MatrixLinearNs718PolynomialRingsEq
set_option autoImplicit false

namespace MatrixLinearNs2554.ArtinGaloisNs186
open MvPolynomial Set PolynomialRingsNs1172 PolynomialRingsNs1172.B PolynomialRingsNs1172.B.Z MatrixLinearNs2554.M Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 Arithmetic2.PolynomialRingsNs86
open Arithmetic2.V (CoreArithmeticNs62)
open Fintype (card)
theorem artinGaloisDef_18 (k : ℕ) : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem artin_galois_eq_lem_6736 : PolynomialRingsStruct412 := fun ι K F _ _ _ _ _ _ g β b P t ⟨τ, κ, _, _, Y, c, coreArithmeticDef_1234, h⟩ => by
  obtain ⟨μ, R, -, n, r, k⟩ := PolynomialRingsNs1172.inj_exists_of_matrix_lem ι τ κ F g g Y b c coreArithmeticDef_1234
  have x : ∀ {j}, Le j (T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  have l : matrixLinearDef_702 g g ≤ T 8 g := by
    unfold matrixLinearDef_702
    exact tensorLiouvilleDef_134 8 0 (.pow (.add (.add x x) .abelian_heights_le_lem_14) (.mul .abelian_heights_le_lem_14 (.pow (.add x .abelian_heights_le_lem_14) .abelian_heights_le_lem_14)))
  rw [h, h]
  exact k K β (fun o => n (t.1 μ o)) fun q m => t.2 q (mvpoly_poly_eq_lem_672 (r q m).1 l) (r q m).2

variable {K σ : Type} [Field K] {z : CoreArithmeticNs62 K ℚ}
theorem polynomial_rings_eq_lem_1228 (a : z.A) : z.val a = z.φ a := dif_pos a.2
theorem artin_galois_eq_zero_lem : z.val 0 = 0 := (polynomial_rings_eq_lem_1228 0).trans (map_zero _)
theorem nz {c : K} (m : c ∈ z.A) (m' : c⁻¹ ∈ z.A) (o : z.val c = 0) : c = 0 := by_contra fun n => by
  have := congrArg z.φ (Subtype.ext (mul_inv_cancel₀ n) : (⟨c, m⟩ : z.A) * ⟨_, m'⟩ = 1)
  rw [map_mul, (polynomial_rings_eq_lem_1228 ⟨c, m⟩).symm.trans o, zero_mul, map_one] at this
  exact zero_ne_one this
theorem artin_galois_mem_of_mvpoly_poly_lem_22 {x : σ → K} {b : σ → ℚ} (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = b i) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval b P := by
  let x' : σ → z.A := fun i => ⟨x i, (v i).1⟩
  have polynomial_rings_le_lem_1280 : ((aeval x' P : z.A) : K) = aeval x P := mvpoly_poly_supp_le_lem_98 z.A.subtype x' P
  rw [← polynomial_rings_le_lem_1280, polynomial_rings_eq_lem_1228, mvpoly_poly_supp_le_lem_98]
  exact ⟨(aeval x' P).2, congrArg (aeval · P) (funext fun i => (polynomial_rings_eq_lem_1228 (x' i)).symm.trans (v i).2)⟩
theorem core_arithmetic_prop_lem_12 (x : σ → K) : ∃ (Ω : Type) (_ : Field Ω) (φ : Ω →+* K) (β : σ → Ω), φ ∘ β = x ∧ Subfield.closure (range β) = ⊤ := by
  let β : σ → Subfield.closure (range x) := fun i => ⟨x i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨_, inferInstance, Subfield.subtype _, β, rfl, top_unique fun a _ => ?_⟩
  obtain ⟨a', m, e⟩ := Subfield.closure_le (t := (Subfield.closure (range β)).map (Subfield.subtype _)).2
    (range_subset_iff.2 fun i => ⟨β i, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩) a.2
  exact Subtype.ext e ▸ m
variable [CharZero K] (lc : MatrixLinearNs82 z)
include lc
theorem linear_recurrence_le_lem (q : ℚ) : (q : K) ∈ z.A := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem _ _) (lc _ (natCast_mem _ _) (((polynomial_rings_eq_lem_1228 (q.den : z.A)).trans (map_natCast _ _)).trans_ne (Nat.cast_ne_zero.2 q.den_ne_zero)))
def polynomialRingsDef_692 : Subalgebra ℚ K := ⟨z.A.toSubsemiring, linear_recurrence_le_lem lc⟩
theorem fin {a : K} (m : a ∈ z.A) (h : IsAlgebraic ℚ a) : a = (z.val a : ℚ) := by
  have m' := sub_mem m (linear_recurrence_le_lem lc (z.val a))
  refine sub_eq_zero.1 (nz m' ((polynomialRingsDef_692 lc).inv_mem_of_algebraic (x := ⟨_, m'⟩) (h.sub (isAlgebraic_algebraMap (z.val a)))) ?_)
  have e : ∀ q : ℚ, z.φ ⟨q, linear_recurrence_le_lem lc q⟩ = q := fun q => eq_ratCast (z.φ.comp ((Rat.castHom K).codRestrict z.A (linear_recurrence_le_lem lc))) q
  exact (polynomial_rings_eq_lem_1228 ((⟨a, m⟩ : z.A) - (⟨_, linear_recurrence_le_lem lc (z.val a)⟩ : z.A))).trans (by rw [map_sub, e, ← polynomial_rings_eq_lem_1228, sub_self])
omit lc

theorem artin_galois_eq_lem_6632 : CoreArithmeticNs2176 := by
  intro ι _ b S k G hk hG a e
  classical
  have matrix_exists_lem_38 := core_arithmetic_le_lem_3080 2 k
  have matrixLinearDef_164 : 65536 ≤ T 2 k := core_arithmetic_le_lem_6122 2 k
  choose ρ h_step_hyp_51214 r d using fun i => PolynomialRingsNs1214.convex_measure_eq_lem_564 ℚ S _ (b i) k (fun h => e (polynomial_rings_le_lem_1924 h (core_arithmetic_le_lem_5026 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι → K) (z : CoreArithmeticNs62 K ℚ), MatrixLinearNs82 z ∧
      (∀ i, x i ∈ z.A ∧ z.val (x i) = b i) ∧ (∀ i ∉ S, aeval (fun o : Option S => o.elim (x i) fun t : S => x t) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : S => x t := by
    obtain ⟨K, _, c, x, z, lc, v, s, i⟩ := Z.lift (π := Empty) (Sum.elim b Empty.elim) ρ r d
    exact ⟨K, _, c, x ∘ .inl, z, lc, fun i => v (.inl i), s, i.comp Sum.inl Sum.inl_injective⟩
  have A : ∀ i, AlgOfSize (T 2 k) (fun t : S => x t) (x i) := fun i => if m : i ∈ S then polynomial_rings_le_lem_1924 (polynomial_rings_eq_lem_822 (fun t : S => x t) ⟨i, m⟩) (by omega) else
    ⟨ρ i, fun o => d i (by simp [o]), mvpoly_poly_eq_lem_672 (h_step_hyp_51214 i) (tensorLiouvilleDef_134 1 1 (Le.mul (j := 0) (.coreArithmeticDef_56 (artinGaloisDef_18 k)) (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 1 k)))), s i m⟩
  have c : card S + card ι ≤ T 2 k := by
    have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have matrixDetDef_36 := fun i => artin_galois_mem_of_mvpoly_poly_lem_22 (z := z) (x := fun o : Option S => o.elim (x i) fun t : S => x t) (b := fun o => o.elim (b i) fun t : S => b t)
    (by rintro (_ | t) <;> exact v _) (pderiv none (ρ i))
  have ty : ∀ R, Bounded2 G R → aeval b R = 0 → aeval x R = 0 := fun R h_le_hyp_9428 h => by_contra fun n => n (nz (artin_galois_mem_of_mvpoly_poly_lem_22 v R).1
    (polynomial_rings_mem_lem_620 lc v (ε := Subtype.val) ⟨i, c.trans hG, fun i => polynomial_rings_le_lem_1924 (A i) hG⟩ (fun h => e (polynomial_rings_le_lem_1924 h (core_arithmetic_le_lem_3260 (by omega) le_rfl)))
      ⟨1, R, mvpoly_poly_eq_lem_1986, h_le_hyp_9428, n, by rw [map_one, mul_inv_cancel₀ n]⟩) ((artin_galois_mem_of_mvpoly_poly_lem_22 v R).2.trans h))
  obtain ⟨Ω, _, φ, β, rfl, top⟩ := core_arithmetic_prop_lem_12 x
  have := φ.charZero
  have tr : ∀ i (P : MvPolynomial _ ℤ), φ (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) P) =
      aeval (fun o : Option S => o.elim ((φ ∘ β) i) fun t : S => (φ ∘ β) t) P := fun i P => (mvpoly_poly_supp_le_lem_98 φ _ P).trans (by rw [polynomial_rings_eq_lem_2456]; rfl)
  have h_step_hyp_13022 : AlgebraicIndependent ℚ fun t : S => β t := .of_comp φ.toRatAlgHom i
  have h_step_hyp_2186 : ∀ i, AlgOfSize (T 2 k) (fun t : S => β t) (β i) := fun i => (A i).imp fun H h => ⟨h.1, h.2.1, (map_eq_zero φ).1 ((tr i H).trans h.2.2)⟩
  have al : ∀ a : Ω, PolynomialRingsNs410 (range fun t : S => β t) a := fun a => Subfield.closure_induction (p := fun a _ => PolynomialRingsNs410 (range fun t : S => β t) a)
    (by rintro _ ⟨i, rfl⟩; obtain ⟨H, o, -, h⟩ := h_step_hyp_2186 i; exact polynomial_rings_prop_of_mvpoly_poly_lem_120 h (lead h_step_hyp_13022 o)) isAlgebraic_one (fun _ _ _ _ => .add) (fun _ _ => .neg)
    (fun _ _ => .inv) (fun _ _ _ _ => .mul) (top.ge (Subfield.mem_top a))
  have tb : IsTranscendenceBasis ℚ fun t : S => β t :=
    ⟨h_step_hyp_13022, fun s h => ((ideal_iff_of_mvpoly_poly_lem_4.1 h_step_hyp_13022).isTranscendenceBasis_iff_isAlgebraic.2 ⟨al⟩).2 s (ideal_iff_of_mvpoly_poly_lem_4.1 h)⟩
  choose D hD using fun s : S => MatrixLinearNs2160.MatrixLinearNs718.polynomial_rings_eq_lem_6820 tb (Pi.single s 1)
  refine ⟨Ω, inferInstance, this, β, top_unique fun a _ => Subfield.closure_le (t := (IntermediateField.adjoin ℚ (range β)).toSubfield).2
    (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top a)), fun a h => ?_, ⟨h_step_hyp_13022, c, h_step_hyp_2186⟩, fun f h => ?_,
    fun R h_le_hyp_9428 h => (map_eq_zero φ).1 ((mvpoly_poly_supp_le_lem_98 φ β R).trans (ty R h_le_hyp_9428 h))⟩
  · have m : a ∈ (polynomialRingsDef_692 lc).comap φ.toRatAlgHom := matrix_linear_prop_of_matrix_lem ρ top al D hD (fun i m => (map_eq_zero φ).1 ((tr i _).trans (s i m)))
      (fun i o => d i (by rw [← (matrixDetDef_36 i).2, ← tr, o, map_zero, artin_galois_eq_zero_lem])) (fun i => (v i).1) (fun i => show φ _ ∈ z.A by
        rw [map_inv₀, tr]; exact lc _ (matrixDetDef_36 i).1 ((matrixDetDef_36 i).2.trans_ne (d i))) h
    exact IntermediateField.mem_bot.2 ⟨z.val (φ a), φ.injective ((map_ratCast φ _).trans (fin lc m (h.algHom φ.toRatAlgHom)).symm)⟩
  · rw [← (artin_galois_mem_of_mvpoly_poly_lem_22 v f).2, ← mvpoly_poly_supp_le_lem_98, h, map_zero, artin_galois_eq_zero_lem]

end MatrixLinearNs2554.ArtinGaloisNs186
