import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.SchemesCurves.TMatrixDetSum

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgClosureLoc10} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers}
  {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (PolynomialRingsStruct384 n)} {R : Finset (PolynomialRingsStruct384 n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure MatrixLinearNs372 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  sumDef_606 : ∀ i j, β (u i) (u j) = 0
  polynomial_rings_eq_lem_2610 : ∀ i j, β (v i) (v j) = 0
  matrixMatrixDef_198 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem MatrixLinearNs372.propIndicator (alt : ∀ x y, β x y = -β y x) (G : MatrixLinearNs372 β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.polynomial_rings_eq_lem_2610, G.matrixMatrixDef_198] using congrArg (fun x => β x (v i)) ha
  · simpa [G.sumDef_606, G.matrixMatrixDef_198] using congrArg (β (u i)) ha

theorem MatrixLinearNs372.matrix_linear_eq_lem_192 (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : MatrixLinearNs372 β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.IsMatrixDetSumNeZeroPred4 β u v w ≠ 0) : ∃ u' v' : Option κ → W, MatrixLinearNs372 β Λ u' v' := by
  have val_iff_lem_340 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.matrixMatrixDef_198]; split_ifs <;> simp
  have matrix_linear_eq_zero_lem_1342 : ∀ w j, β (T.IsMatrixDetSumNeZeroPred4 β u v w) (u j) = 0 ∧ β (T.IsMatrixDetSumNeZeroPred4 β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.IsMatrixDetSumNeZeroPred4, LinearMap.sum_apply, G.sumDef_606, G.polynomial_rings_eq_lem_2610, G.matrixMatrixDef_198, val_iff_lem_340]
  have matrix_linear_le_lem_2338 : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.IsMatrixDetSumNeZeroPred4 β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => matrix_linear_le_lem_2338 hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => matrix_linear_le_lem_2338 hw (G.mem i).1 (G.mem i).2))
  have hx := matrix_linear_eq_zero_lem_1342 w
  have hx' := mem w hΛ
  generalize T.IsMatrixDetSumNeZeroPred4 β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := matrix_linear_eq_zero_lem_1342 y
  have a : β x (T.IsMatrixDetSumNeZeroPred4 β u v y) = d := by simp [T.IsMatrixDetSumNeZeroPred4, hx, y2]
  have hy' := mem y core_arithmetic_le_lem_1694
  generalize T.IsMatrixDetSumNeZeroPred4 β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have matrix_linear_eq_lem_2540 : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, matrix_linear_eq_lem_2540 hx, G.sumDef_606]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, matrix_linear_eq_lem_2540 hy, G.polynomial_rings_eq_lem_2610]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, matrix_linear_eq_lem_2540 hy, G.matrixMatrixDef_198]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem MatrixLinearStruct54 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      MatrixLinearNs372 β Λ u v ∧ ∀ w ∈ Λ, T.IsMatrixDetSumNeZeroPred4 β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      MatrixLinearNs372 β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.matrix_linear_eq_lem_192 alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.propIndicator alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def matrixLinearDef_834 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (PolynomialRingsStruct384 n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def IsMatrixLinearEqPred1756 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (PolynomialRingsStruct384 n) :=
  LinearMap.mk₂ ℚ IsMatrixSumEqPred2 (fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring) (fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring)
    (fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring) fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring

omit [DecidableEq n] in
theorem abs_lt_lem_164 (a : PolynomialRingsStruct384 n) : ∀ i, (matrixLinearDef_834 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [matrixLinearDef_834]

theorem matrix_linear_eq_lem_9466 (a : PolynomialRingsStruct384 n) (i : n) :
    IsMatrixSumEqPred2 a (matrixLinearDef_834 n (.inr i)) = a.1 i ∧ IsMatrixSumEqPred2 a (matrixLinearDef_834 n (.inl i)) = -a.2 i := by
  simp [matrixLinearDef_834, IsMatrixSumEqPred2, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem matrix_linear_iff_lem_1260 (a b : PolynomialRingsStruct384 n) : IsMatrixLinearEqPred1756 n a b = -IsMatrixLinearEqPred1756 n b a := by
  simp [IsMatrixLinearEqPred1756, IsMatrixSumEqPred2, dotProduct_comm]

omit [DecidableEq n] in
theorem matrix_linear_mem_lem_2572 {a : PolynomialRingsStruct384 n} : a ∈ MatrixLinearNs2444 n ↔ ∀ i, ∃ z : ℤ, (matrixLinearDef_834 n).repr a i = z := by
  simp [MatrixLinearNs2444, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, abs_lt_lem_164,
    eq_comm]

theorem matrix_linear_exists_lem_1404 (i) : matrixLinearDef_834 n i ∈ MatrixLinearNs2444 n := matrix_linear_mem_lem_2572.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem sum_eq_zero_lem_48 {a b : PolynomialRingsStruct384 n} (ha : a ∈ MatrixLinearNs2444 n) (hb : b ∈ MatrixLinearNs2444 n) : ∃ z : ℤ, IsMatrixSumEqPred2 a b = z := by
  choose x hx using matrix_linear_mem_lem_2572.1 ha
  choose y hy using matrix_linear_mem_lem_2572.1 hb
  simp only [abs_lt_lem_164] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [IsMatrixSumEqPred2, dotProduct, ← hx, ← hy]

theorem matrix_linear_eq_zero_lem_1650 {ι : Type} (v : Module.Basis ι ℚ (PolynomialRingsStruct384 n)) {a : PolynomialRingsStruct384 n} (h : ∀ i, IsMatrixSumEqPred2 (v i) a = 0) :
    a = 0 := by
  have : (IsMatrixLinearEqPred1756 n).flip a = 0 := v.ext h
  have k := fun i => (matrix_linear_iff_lem_1260 a (matrixLinearDef_834 n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (matrix_linear_eq_lem_9466 a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((matrix_linear_eq_lem_9466 a i).2.symm.trans ((k _).trans neg_zero)))

end CoreArithmeticNs3620
