import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open Matrix PureShimura.L
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {U : MatrixLinearNs1520 D.n} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {G : MatrixLinearNs1520 E.n}

theorem matrix_linear_iff_lem_416 (φ : ℝ →ₗ[ℚ] ℚ) (a : IsPolynomialRingsEqPred490 D.n ℝ) (b : IsPolynomialRingsEqPred490 D'.n ℝ) : φ ∘ tendstoDef_18 e a b = tendstoDef_18 e (φ ∘ a) (φ ∘ b) := core_arithmetic_eq_lem_16482 a b φ
theorem matrix_eq_zero_lem_182 {n : ℕ} {a b : IsPolynomialRingsEqPred490 n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub]; exact sub_eq_zero.2 (congrFun (h φ) i))
variable (e α) in
def IsMatrixLinearIffPred132 : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 E.n ℚ := (coreArithmeticDef_2656 ℚ e).comp (LinearMap.id.prod α.mulVecLin)
theorem matrix_linear_iff_lem_474 (g : PolynomialRingsNs712 e U α G) {a : IsPolynomialRingsEqPred490 D.n ℚ} {b : IsPolynomialRingsEqPred490 D'.n ℚ} : tendstoDef_18 e a b ∈ G ↔ a ∈ U ∧ b = α *ᵥ a :=
  (g _).trans ⟨fun ⟨x, c, q⟩ => by
    obtain ⟨rfl, rfl⟩ := (core_arithmetic_iff_lem_662 a x b (α *ᵥ x)).1 q
    exact ⟨c, rfl⟩, fun ⟨c, q⟩ => ⟨a, c, by rw [q]; rfl⟩⟩
theorem matrix_linear_iff_lem_1222 (g : PolynomialRingsNs712 e U α G) {a : IsPolynomialRingsEqPred490 D.n ℝ} {b : IsPolynomialRingsEqPred490 D'.n ℝ} : tendstoDef_18 e a b ∈ matrixLinearDef_666 G ↔ a ∈ matrixLinearDef_666 U ∧ b = submoduleMatrixMatrixDef_2 α *ᵥ a := by
  simp only [L.matrix_linear_iff_lem_1258, matrix_linear_iff_lem_416, matrix_linear_iff_lem_474 g, forall_and, ← matrix_iff_lem_134]
  exact and_congr_right fun _ => ⟨matrix_eq_zero_lem_182, fun q _ => by rw [q]⟩
theorem matrix_linear_iff_lem_356 (h : MatrixLinearStruct24 e) {y a : IsPolynomialRingsEqPred490 D.n ℝ} {y₁ b : IsPolynomialRingsEqPred490 D'.n ℝ} : tendstoDef_18 e a b ∈ E.pp (tendstoDef_18 e y y₁) ↔ a ∈ D.pp y ∧ b ∈ D'.pp y₁ := by
  constructor
  · rintro ⟨z, q⟩
    obtain ⟨u, v, rfl⟩ := core_arithmetic_iff_lem_196 e z
    rw [mulVecLin_apply, core_arithmetic_eq_lem_24304 h, core_arithmetic_iff_lem_662] at q
    exact ⟨⟨u, q.1⟩, v, q.2⟩
  · rintro ⟨⟨u, rfl⟩, v, rfl⟩
    exact ⟨tendstoDef_18 e u v, core_arithmetic_eq_lem_24304 h _ _ _ _⟩
theorem matrix_linear_iff_lem_254 (h : MatrixLinearStruct24 e) (g : PolynomialRingsNs712 e U α G) {y : IsPolynomialRingsEqPred490 D.n ℝ} {y₁ : IsPolynomialRingsEqPred490 D'.n ℝ} : E.ArtinGaloisNs1668 G (tendstoDef_18 e y y₁) ↔ D.ArtinGaloisNs1668 U y ∧ y₁ ∈ D'.X ∧
    ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
      ad D'.L ℝ y₁ *ᵥ matrix_linear_prop_of_prime_lem_26 (α *ᵥ x) = submoduleMatrixMatrixDef_2 α *ᵥ (ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x) := by
  constructor
  · rintro ⟨a, b, c⟩
    have b' := fun x (u : x ∈ U) x' (u' : x' ∈ U) =>
      (matrix_linear_iff_lem_474 g).1 (core_arithmetic_eq_lem_24304 h x x' _ _ ▸ b _ ((matrix_linear_iff_lem_474 g).2 ⟨u, rfl⟩) _ ((matrix_linear_iff_lem_474 g).2 ⟨u', rfl⟩))
    have c' : ∀ x ∈ U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U ∧ ad D'.L ℝ y₁ *ᵥ matrix_linear_prop_of_prime_lem_26 (α *ᵥ x) = submoduleMatrixMatrixDef_2 α *ᵥ (ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x) := fun x u => by
      have := c _ ((matrix_linear_iff_lem_474 g).2 ⟨u, rfl⟩)
      rwa [core_arithmetic_eq_lem_21598, core_arithmetic_eq_lem_24304 h, matrix_linear_iff_lem_1222 g] at this
    exact ⟨⟨((core_arithmetic_iff_lem_788 h _ _).1 a).1, fun x u x' u' => (b' x u x' u').1, fun x u => (c' x u).1⟩, ((core_arithmetic_iff_lem_788 h _ _).1 a).2,
      fun x u => ⟨fun x' u' => (b' x u x' u').2.symm, (c' x u).2⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨(core_arithmetic_iff_lem_788 h _ _).2 ⟨a.1, b⟩, fun z u z' u' => ?_, fun z u => ?_⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      obtain ⟨x', v', rfl⟩ := (g z').1 u'
      rw [supp_sum_mem_lem, supp_sum_mem_lem, core_arithmetic_eq_lem_24304 h, matrix_linear_iff_lem_474 g]
      exact ⟨a.2.1 x v x' v', ((c x v).1 x' v').symm⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      rw [supp_sum_mem_lem, core_arithmetic_eq_lem_21598, core_arithmetic_eq_lem_24304 h, matrix_linear_iff_lem_1222 g]
      exact ⟨a.2.2 x v, (c x v).2⟩

theorem complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392 := by
  intro D D' E e h
  have matrixLinearDef_1292 : ∀ U α, PolynomialRingsNs712 e U α (U.map (IsMatrixLinearIffPred132 e α)) := fun U α z => ⟨fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩, fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩⟩
  let p : IsPolynomialRingsEqPred490 E.n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 D.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inl i)
  let p' : IsPolynomialRingsEqPred490 E.n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 D'.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inr i)
  have hp : ∀ a b, p (tendstoDef_18 e a b) = a := core_arithmetic_eq_lem_6668
  have hp' : ∀ a b, p' (tendstoDef_18 e a b) = b := core_arithmetic_exists_lem_1236
  refine ⟨fun U α => ⟨_, matrixLinearDef_1292 U α⟩, fun G z => ?_, fun U α G g => ⟨?_, fun _ _ => matrix_linear_iff_lem_1222 g, fun y y₁ => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (p.comp G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨w, a⟩ q => by
      obtain ⟨u, v, rfl⟩ := core_arithmetic_iff_lem_196 e w
      obtain rfl : u = 0 := (hp u v).symm.trans q
      obtain rfl : v = 0 := z v a
      exact Subtype.ext core_arithmetic_eq_zero_lem_992)
    have k : ∀ u v, tendstoDef_18 e u v ∈ G → LinearMap.toMatrix' (p'.comp (G.subtype.comp s)) *ᵥ u = v := fun u v a => by
      have := congrArg (fun w : G => p' w.1) (LinearMap.congr_fun hs ⟨_, a⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, hp', LinearMap.id_apply] at this
      rw [← toLin'_apply, toLin'_toMatrix']
      exact this
    refine ⟨G.map p, LinearMap.toMatrix' (p'.comp (G.subtype.comp s)), fun w => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨u, v, rfl⟩ := core_arithmetic_iff_lem_196 e w
      exact ⟨u, ⟨_, a, hp u v⟩, by rw [k u v a]; rfl⟩
    · rintro ⟨_, ⟨w', a, rfl⟩, rfl⟩
      obtain ⟨u, v, rfl⟩ := core_arithmetic_iff_lem_196 e w'
      rwa [hp, k u v a]
  · obtain rfl : G = U.map (IsMatrixLinearIffPred132 e α) := Submodule.ext fun z => (g z).trans (matrixLinearDef_1292 U α z).symm
    exact (Submodule.equivMapOfInjective _ (fun a b q => ((core_arithmetic_iff_lem_662 _ _ _ _).1 q).1) U).finrank_eq.symm
  rw [supp_sum_mem_lem]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, b⟩ := (matrix_linear_iff_lem_254 h g).1 t.1
    refine ⟨⟨a, fun V s l x u => ?_⟩, b⟩
    refine hp x (α *ᵥ x) ▸ t.2 (V.comap p) (fun z c z' c' => ?_) (fun z c => ?_) ((matrix_linear_iff_lem_474 g).2 ⟨u, rfl⟩)
    · obtain ⟨v, w, rfl⟩ := core_arithmetic_iff_lem_196 e z
      obtain ⟨v', w', rfl⟩ := core_arithmetic_iff_lem_196 e z'
      rw [Submodule.mem_comap, hp] at c c'
      rw [core_arithmetic_eq_lem_24304 h, Submodule.mem_comap, hp]
      exact s v c v' c'
    · obtain ⟨v, w, rfl⟩ := core_arithmetic_iff_lem_196 e z
      refine L.matrix_linear_iff_lem_1258.2 fun φ => ?_
      rw [matrix_linear_iff_lem_416, Submodule.mem_comap, hp]
      exact L.matrix_linear_iff_lem_1258.1 (l ⟨((matrix_linear_iff_lem_1222 g).1 c.1).1, ((matrix_linear_iff_lem_356 h).1 c.2).1⟩) φ
  · have norm_sum_eq_lem_28 := (matrix_linear_iff_lem_254 h g).2 ⟨t.1.1, t.2⟩
    refine ⟨norm_sum_eq_lem_28, fun V s l z u => ?_⟩
    obtain ⟨x, v, rfl⟩ := (g z).1 u
    refine (t.1.2 (U ⊓ V.comap (IsMatrixLinearIffPred132 e α)) (fun a c a' c' => ⟨t.1.1.2.1 a c.1 a' c'.1, ?_⟩) (fun a c => ?_) v).2
    · have := s _ c.2 _ c'.2
      change ad E.L ℚ (tendstoDef_18 e a (α *ᵥ a)) *ᵥ tendstoDef_18 e a' (α *ᵥ a') ∈ V at this
      rwa [core_arithmetic_eq_lem_24304 h, ← (t.2.2 a c.1).1 a' c'.1] at this
    · have k : ∀ b ∈ matrixLinearDef_666 U, ad D'.L ℝ y₁ *ᵥ (submoduleMatrixMatrixDef_2 α *ᵥ b) = submoduleMatrixMatrixDef_2 α *ᵥ (ad D.L ℝ y *ᵥ b) := fun b d => by
        have := WittSubspaceNs26.matrix_linear_mem_lem_2298 norm_sum_eq_lem_28 ((matrix_linear_iff_lem_1222 g).2 ⟨d, rfl⟩)
        rw [core_arithmetic_eq_lem_24304 h, matrix_linear_iff_lem_1222 g] at this
        exact this.2
      have m : tendstoDef_18 e a (submoduleMatrixMatrixDef_2 α *ᵥ a) ∈ matrixLinearDef_666 V := l ⟨(matrix_linear_iff_lem_1222 g).2 ⟨c.1, rfl⟩, (matrix_linear_iff_lem_356 h).2 ⟨c.2, -(submoduleMatrixMatrixDef_2 α *ᵥ (ad D.L ℝ y *ᵥ a)), by
        rw [mulVecLin_apply, mulVec_neg, k _ (WittSubspaceNs26.matrix_linear_mem_lem_2298 t.1.1 c.1), matrix_linear_eq_lem_10982 t.1.1.1 c.2, mulVec_neg, neg_neg]⟩⟩
      refine L.matrix_linear_iff_lem_1258.2 fun φ => ⟨L.matrix_linear_iff_lem_1258.1 c.1 φ, ?_⟩
      have := L.matrix_linear_iff_lem_1258.1 m φ
      rwa [matrix_linear_iff_lem_416, matrix_iff_lem_134] at this

end PureShimura.MatrixLinearNs806.MatrixLinearNs1610
