import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs2040
import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisMem
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs70
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs
noncomputable section
variable {σ : CoreArithmeticNs3364} {τ τ' : Type}

def MatrixLinearNs98 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) : τ → L := fun j => aeval x (a j)
theorem artin_galois_eq_of_mvpoly_poly_lem_38 {k L : Type} [Field k] [CommRing L] [Algebra k L] {a : τ → MvPolynomial τ' k} {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d)
    (c : L) (x : τ' → L) : MatrixLinearNs98 a (c • x) = c ^ d • MatrixLinearNs98 a x := funext fun j => matrix_linear_eq_lem_13884 (h j) c x
theorem artin_galois_eq_of_mvpoly_poly_lem_376 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) (G : MvPolynomial τ R) :
    aeval (MatrixLinearNs98 a x) G = aeval x (bind₁ a G) := (aeval_bind₁ x a G).symm
theorem artin_galois_eq_zero_of_mvpoly_poly_lem_26 {k L : Type} [Field k] [CommRing L] [Algebra k L] {I : Ideal (MvPolynomial τ k)} (h : Hom I) {x : τ → L}
    (hx : ∀ G ∈ I, aeval x G = 0) (c : L) : ∀ G ∈ I, aeval (c • x) G = 0 := fun G g => by
  rw [← sum_homogeneousComponent G, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [matrix_linear_eq_lem_13884 (homogeneousComponent_isHomogeneous m G), hx _ (h G g m), mul_zero]

def matrix_linear_le_lem_32 (p : MvPolynomial τ σ.Q) (i : σ.I) : MvPolynomial τ ArtinGaloisStruct462 := ∑ α ∈ p.support, monomial α (σ.rep (p.coeff α) i)
def IsMvpolyPolyCoeffEventuallyPred (x : τ → σ.Q) (i : σ.I) : τ → ArtinGaloisStruct462 := fun j => σ.rep (x j) i
theorem mvpoly_poly_supp_eventually_lem_12 (p : MvPolynomial τ σ.Q) (α : τ →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (p.coeff α) i = (matrix_linear_le_lem_32 p i).coeff α := by
  classical
  simp only [matrix_linear_le_lem_32, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact .of_forall fun _ => rfl
  · rw [notMem_support_iff.1 h]; exact σ.combinatorics_graph_eventually_lem_28
theorem mvpoly_poly_supp_eventually_lem_4 {p : MvPolynomial τ σ.Q} {d : ℕ} (h : p.IsHomogeneous d) (i : σ.I) : (matrix_linear_le_lem_32 p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
theorem artin_galois_eventually_of_mvpoly_poly_lem_4 (p : MvPolynomial τ σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval x p) i = aeval (IsMvpolyPolyCoeffEventuallyPred x i) (matrix_linear_le_lem_32 p i) := by
  have e : ∀ a : σ.Q, Germ.coeRingHom (σ.U : Filter σ.I) (σ.rep a) = a := σ.artin_galois_eventually_lem_144
  refine (σ.combinatorics_graph_iff_lem_24 (a := aeval x p) (f := ∑ α ∈ p.support, σ.rep (p.coeff α) * ∏ j ∈ α.support, σ.rep (x j) ^ α j) ?_).mono fun i h => ?_
  · change _ = Germ.coeRingHom (σ.U : Filter σ.I) _
    simp only [map_sum, map_mul, map_prod, map_pow, e]
    rw [aeval_def, eval₂_eq]; rfl
  · rw [h, matrix_linear_le_lem_32, map_sum]
    simp only [aeval_monomial, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]; rfl
theorem artin_galois_eventually_of_mvpoly_poly_lem_18 [Finite τ] (a : τ → MvPolynomial τ' σ.Q) (x : τ' → σ.Q) :
    ∀ᶠ i in σ.U, IsMvpolyPolyCoeffEventuallyPred (MatrixLinearNs98 a x) i = MatrixLinearNs98 (fun j => matrix_linear_le_lem_32 (a j) i) (IsMvpolyPolyCoeffEventuallyPred x i) :=
  (eventually_all.2 fun j => artin_galois_eventually_of_mvpoly_poly_lem_4 (a j) x).mono fun _ h => funext h
theorem artin_galois_eventually_lem_18 [Finite τ] (c : σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, IsMvpolyPolyCoeffEventuallyPred (c • x) i = σ.rep c i • IsMvpolyPolyCoeffEventuallyPred x i :=
  (eventually_all.2 fun j => σ.combinatorics_graph_eventually_lem_20 c (x j)).mono fun _ h => funext h
theorem artin_galois_eq_lem_1890 (D : CoreArithmeticNs228 σ) (j) : (D.F j).IsHomogeneous D.δ := fun α h => by_contra fun n => by
  obtain ⟨i, a, b⟩ := ((D.lim j α).and (σ.abs_iff_lem_24 ((D.F j).coeff α))).exists
  exact h (b.1 (a.trans (by_contra fun e => n (D.prop_fld_1646 i j e))))
theorem mvpoly_poly_coeff_eventually_lem (D : CoreArithmeticNs228 σ) : ∀ᶠ i in σ.U, D.f i = fun j => matrix_linear_le_lem_32 (D.F j) i := by
  refine (eventually_all.2 fun j => (eventually_all_finite (Finsupp.finite_of_degree_le D.δ)).2 fun α _ =>
    (D.lim j α).and (mvpoly_poly_supp_eventually_lem_12 (D.F j) α)).mono fun i h => funext fun j => MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = D.δ
  · exact (h j α e.le).1.symm.trans (h j α e.le).2
  · exact ((D.prop_fld_1646 i j).coeff_eq_zero e).trans ((mvpoly_poly_supp_eventually_lem_4 (artin_galois_eq_lem_1890 D j) i).coeff_eq_zero e).symm
theorem artin_galois_eventually_lem_60 (D : CoreArithmeticNs228 σ) (x : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, IsMvpolyPolyCoeffEventuallyPred (matrix_linear_exists_lem_20 D.F x) i = matrix_linear_exists_lem_20 (D.f i) (IsMvpolyPolyCoeffEventuallyPred x i) := by
  filter_upwards [mvpoly_poly_coeff_eventually_lem D, artin_galois_eventually_of_mvpoly_poly_lem_18 D.F x] with i a b
  rw [a]; exact b
theorem artin_galois_eventually_lem_130 [Finite τ] (z : σ.I → τ → ArtinGaloisStruct462) : ∃ x : τ → σ.Q, ∀ᶠ i in σ.U, IsMvpolyPolyCoeffEventuallyPred x i = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → ArtinGaloisStruct462) : σ.Q), (eventually_all.2 fun j => σ.artin_galois_iff_lem_880 fun i => z i j).mono fun _ h => funext h⟩
theorem artin_galois_eventually_lem_82 [Finite τ] {Φ : σ.I → (τ → ArtinGaloisStruct462) → Prop} (h : ∀ x : τ → σ.Q, ∀ᶠ i in σ.U, Φ i (IsMvpolyPolyCoeffEventuallyPred x i)) : ∀ᶠ i in σ.U, ∀ z, Φ i z := by
  have : ∀ i, ∃ z, Φ i z → ∀ z', Φ i z' := fun i => by
    by_cases a : ∀ z', Φ i z'
    · exact ⟨0, fun _ => a⟩
    · obtain ⟨z, a⟩ := not_forall.1 a
      exact ⟨z, fun b => (a b).elim⟩
  choose z hz using this
  obtain ⟨x, hx⟩ := artin_galois_eventually_lem_130 z
  filter_upwards [h x, hx] with i a b
  exact hz i (b ▸ a)
theorem artin_galois_iff_of_mvpoly_poly_lem_62 [Finite τ] (I : Ideal (MvPolynomial τ σ.Q)) :
    ∃ V : σ.I → Set (τ → ArtinGaloisStruct462), ∀ x : τ → σ.Q, I ≤ polyIdealPrimeDef σ.Q x ↔ ∀ᶠ i in σ.U, IsMvpolyPolyCoeffEventuallyPred x i ∈ V i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  refine ⟨fun i => {z | ∀ g ∈ s, aeval z (matrix_linear_le_lem_32 g i) = 0}, fun x => Submodule.span_le.trans
    (Iff.trans (forall₂_congr fun g _ => ?_) (eventually_all_finset s).symm)⟩
  have e : ∀ᶠ i in σ.U, aeval (IsMvpolyPolyCoeffEventuallyPred x i) (matrix_linear_le_lem_32 g i) = 0 ↔ aeval x g = 0 := by
    filter_upwards [artin_galois_eventually_of_mvpoly_poly_lem_4 g x, σ.abs_iff_lem_24 (aeval x g)] with i a b
    rwa [← a]
  exact ⟨fun h => e.mono fun _ a => a.2 h, fun h => let ⟨_, a, b⟩ := (h.and e).exists; b.1 a⟩
theorem log_exp_le_of_norm_lem_12 {k : Type} [Field k] (V : Set (τ' → k)) (f' : (τ' → k) → τ' → k) (f : (τ → k) → τ → k) (a : (τ' → k) → τ → k) {δ d : ℕ}
    (hf : ∀ (c : k) y, f (c • y) = c ^ δ • f y) (ha : ∀ (c : k) x, a (c • x) = c ^ d • a x)
    (h : ∀ z ∈ V, f' z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f' z) = c • f (a z)) {z} (hz : z ∈ V) {m n : ℕ} {c : k}
    (e : f'^[n] z = c • f'^[m] z) : ∃ c' : k, f^[n] (a z) = c' • f^[m] (a z) := by
  have l : ∀ n, f'^[n] z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f'^[n] z) = c • f^[n] (a z) := fun n => by
    induction n with
    | zero => exact ⟨hz, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨v, c, c0, e⟩ := ih
      obtain ⟨v', c', c1, e'⟩ := h _ v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨v', c' * c ^ δ, mul_ne_zero c1 (pow_ne_zero _ c0), by rw [e', e, hf, mul_smul]⟩
  obtain ⟨-, p, p0, hp⟩ := l n
  obtain ⟨-, q, -, hq⟩ := l m
  exact ⟨p⁻¹ * (c ^ d * q), by rw [mul_smul, mul_smul, ← hq, ← ha, ← e, hp, inv_smul_smul₀ p0]⟩
theorem artin_galois_exists_lem_480 (D : CoreArithmeticNs228 σ) {x : Fin (D.M + 1) → σ.Q} (h : D.I ≤ polyIdealPrimeDef σ.Q x) : D.I ≤ polyIdealPrimeDef σ.Q (matrix_linear_exists_lem_20 D.F x) := fun G g =>
  (artin_galois_eq_of_mvpoly_poly_lem_376 D.F x G).trans (h (D.maps G g))
theorem artin_galois_mem_lem_72 (D D' : CoreArithmeticNs228 σ) (a : Fin (D.M + 1) → ArtinGaloisNs1316 D'.M σ.Q) {d : ℕ} (ha : ∀ j, (a j).IsHomogeneous d)
    (h : ∀ x : Fin (D'.M + 1) → σ.Q, D'.I ≤ polyIdealPrimeDef σ.Q x → ∃ c : σ.Q, c ≠ 0 ∧ MatrixLinearNs98 a (matrix_linear_exists_lem_20 D'.F x) = c • matrix_linear_exists_lem_20 D.F (MatrixLinearNs98 a x)) {x} (hx : x ∈ D'.P)
    (h0 : MatrixLinearNs98 a x ≠ 0) (h1 : D.I ≤ polyIdealPrimeDef σ.Q (MatrixLinearNs98 a x)) (h2 : ∀ j, ArtinGaloisNs2632 (MatrixLinearNs98 a x j)) : MatrixLinearNs98 a x ∈ D.P := by
  obtain ⟨V, hV⟩ := artin_galois_iff_of_mvpoly_poly_lem_62 D'.I
  have E : ∀ᶠ i in σ.U, ∀ z ∈ V i, matrix_linear_exists_lem_20 (D'.f i) z ∈ V i ∧ ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧
      MatrixLinearNs98 (fun j => matrix_linear_le_lem_32 (a j) i) (matrix_linear_exists_lem_20 (D'.f i) z) = c • matrix_linear_exists_lem_20 (D.f i) (MatrixLinearNs98 (fun j => matrix_linear_le_lem_32 (a j) i) z) :=
    artin_galois_eventually_lem_82 fun x => Ultrafilter.eventually_imp.2 fun v => by
      have v := (hV x).2 v
      obtain ⟨c, c0, e⟩ := h x v
      filter_upwards [(hV _).1 (artin_galois_exists_lem_480 D' v), artin_galois_eventually_lem_60 D' x, artin_galois_eventually_of_mvpoly_poly_lem_18 a (matrix_linear_exists_lem_20 D'.F x), artin_galois_eventually_of_mvpoly_poly_lem_18 a x, artin_galois_eventually_lem_60 D (MatrixLinearNs98 a x),
        artin_galois_eventually_lem_18 c (matrix_linear_exists_lem_20 D.F (MatrixLinearNs98 a x)), σ.abs_iff_lem_24 c] with i e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 h_eq_hyp_5750
      rw [← e2, ← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_8308]
      exact ⟨e1, _, fun z => c0 (h_eq_hyp_5750.1 z), by rw [e, core_arithmetic_eq_lem_18972]⟩
  refine ⟨h0, h1, h2, ?_⟩
  filter_upwards [E, (hV x).1 hx.2.1, hx.2.2.2, artin_galois_eventually_of_mvpoly_poly_lem_18 a x] with i e1 e2 ⟨m, n, c, mvpolyPolySumDef_62, matrix_linear_eq_lem_9940⟩ matrix_linear_eq_lem_662
  obtain ⟨c', e⟩ := log_exp_le_of_norm_lem_12 (V i) _ _ _ (artin_galois_eq_of_mvpoly_poly_lem_38 (D.prop_fld_1646 i)) (artin_galois_eq_of_mvpoly_poly_lem_38 fun j => mvpoly_poly_supp_eventually_lem_4 (ha j) i) e1 e2 matrix_linear_eq_lem_9940
  rw [← matrix_linear_eq_lem_662] at e
  exact ⟨m, n, c', mvpolyPolySumDef_62, e⟩

theorem artin_galois_eq_lem_9790 (q : ℚ) : ArtinGaloisNs2632 (q : σ.Q) := (σ.artin_galois_eventually_lem_128 q).mono fun _ h => ⟨q, by rwa [map_ratCast] at h⟩
theorem artin_galois_eq_lem_4368 {a b : σ.Q} (h : ArtinGaloisNs2632 a) (h' : ArtinGaloisNs2632 b) : ArtinGaloisNs2632 (a + b) := by
  filter_upwards [h, h', σ.artin_galois_eventually_lem_68 a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p + q, by rw [e2, e, e', Rat.cast_add]⟩
theorem artin_galois_eq_lem_5204 {a b : σ.Q} (h : ArtinGaloisNs2632 a) (h' : ArtinGaloisNs2632 b) : ArtinGaloisNs2632 (a * b) := by
  filter_upwards [h, h', σ.combinatorics_graph_eventually_lem_20 a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p * q, by rw [e2, e, e', Rat.cast_mul]⟩
theorem artin_galois_eq_lem_2288 {a : σ.Q} (h : ArtinGaloisNs2632 a) : ArtinGaloisNs2632 a⁻¹ := by
  filter_upwards [h, σ.artin_galois_eventually_lem_58 a] with i ⟨p, e⟩ e2
  exact ⟨p⁻¹, by rw [e2, e, Rat.cast_inv]⟩
theorem artin_galois_ne_zero_lem_318 {a : σ.Q} (h : ArtinGaloisNs2632 a) : ArtinGaloisNs2632 (-a) := by simpa using artin_galois_eq_lem_5204 (artin_galois_eq_lem_9790 (-1)) h
theorem artin_galois_mem_lem_746 (D : CoreArithmeticNs228 σ) {x} (hx : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : ArtinGaloisNs2632 c) : c • x ∈ D.P := by
  have e : ∀ y : Fin (D.M + 1) → σ.Q, MatrixLinearNs98 (fun j => C c * X j) y = c • y := fun y => funext fun j => by simp [MatrixLinearNs98]
  have := artin_galois_mem_lem_72 D D (fun j => C c * X j) (fun j => (isHomogeneous_X _ j).C_mul c) (fun y _ => ⟨c * (c ^ D.δ)⁻¹,
    mul_ne_zero c0 (inv_ne_zero (pow_ne_zero _ c0)), by
      rw [e, e, mul_smul]
      exact congrArg _ ((eq_inv_smul_iff₀ (pow_ne_zero _ c0)).2 (artin_galois_eq_of_mvpoly_poly_lem_38 (artin_galois_eq_lem_1890 D) c y).symm)⟩) hx
  rw [e] at this
  exact this (smul_ne_zero c0 hx.1) (artin_galois_eq_zero_of_mvpoly_poly_lem_26 D.hom hx.2.1 c) fun j => artin_galois_eq_lem_5204 r (hx.2.2.1 j)
theorem artin_galois_le_lem_3374 (D : CoreArithmeticNs228 σ) {x} (hx : x ∈ D.P) {j} (h : x j ≠ 0) : (x j)⁻¹ • x ∈ D.P ∧ ((x j)⁻¹ • x) j = 1 :=
  ⟨artin_galois_mem_lem_746 D hx (inv_ne_zero h) (artin_galois_eq_lem_2288 (hx.2.2.1 j)), inv_mul_cancel₀ h⟩
theorem log_height_abs_exists_lem_2 [Fintype τ] [Fintype τ'] (x : τ → ArtinGaloisStruct462) (g : τ' → τ) : affineHeight (x ∘ g) ≤ affineHeight x :=
  (matrix_linear_exists_lem_724 (WittSubspaceNs70.gen x) fun i => ⟨x (g i), WittSubspaceNs70.witt_subspace_mem_lem_370 x _⟩).trans_le
    (div_le_div_of_nonneg_right (Height.logHeight_comp_le g fun i => (⟨x i, WittSubspaceNs70.witt_subspace_mem_lem_370 x i⟩ : (WittSubspaceNs70.gen x).F)) (Nat.cast_nonneg _))
theorem abs_exists_lem_226 (B : ℝ) : {a : ArtinGaloisStruct462 | (∃ q : ℚ, a = q) ∧ affineHeight ![1, a] ≤ B}.Finite := by_contra fun h => by
  let e := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, mvpolyPolySumDef_62, c, hc⟩ := WittSubspaceNs1120.artin_galois_eq_lem_6746 ⟨⊥, inferInstance⟩ (fun n => ![1, (e n).1])
    (fun n => Fin.forall_fin_two.2 ⟨one_mem _, by obtain ⟨q, hq⟩ := (e n).2.1; exact hq ▸ SubfieldClass.ratCast_mem _ q⟩)
    (fun n z => one_ne_zero (congrFun z 0)) B fun n => (e n).2.2
  have c1 : (1 : ArtinGaloisStruct462) = c * 1 := congrFun hc 0
  have c2 : (e m).1 = c * (e n).1 := congrFun hc 1
  exact mvpolyPolySumDef_62 (e.injective (Subtype.ext (by rw [c2, ← mul_one c, ← c1, one_mul])))

end
end MatrixLinearNs2160.MatrixLinearNs70
