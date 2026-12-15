import Mathlib.Data.Rat.Star
import Proofs.ArtinGalois.PolynomialRingsNs24ArtinGaloisEq
import Proofs.WittSubspace.WittSubspaceNs914InfPlaceNorm
import Proofs.MatrixLinear.AbelianHeightsNs2MatrixLinearMem
import Proofs.CoreArithmetic.TorusFourierNs22CoreArithmeticEq
import Proofs.CoreArithmetic.TorusFourierNs22MatrixPred52

section

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : artinGaloisDef_1604} [NumberField M] {E : ℚ →
    artinGaloisDef_782} {θ : WittSubspaceStruct296 n → artinGaloisDef_782}
  {Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {e : artinGaloisDef_782 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (WittSubspaceStruct296 n)} {R : Finset (WittSubspaceStruct296 n)} {F : MatrixStruct42 n → ℂ}

theorem matrix_linear_ne_zero_lem_216 (t : ℚ) : wittSubspaceDef_304 (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [wittSubspaceDef_304, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def matrixLinearDef_1084 (n : Type) [Fintype n] : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ wittSubspaceDef_194 (fun _ _ _ => by simp [wittSubspaceDef_194]; ring) (fun _ _ _ => by
    simp [wittSubspaceDef_194]; ring)
    (fun _ _ _ => by simp [wittSubspaceDef_194]; ring) (fun _ _ _ => by simp [wittSubspaceDef_194]; ring)

omit [DecidableEq n] in
theorem matrix_linear_exists_lem_684 (a b : WittSubspaceStruct296 n) : wittSubspaceDef_194 a b = matrixLinearDef_1084 n a b := rfl

theorem matrix_linear_mem_lem_728 {a : WittSubspaceStruct296 n} (h : ∀ b ∈ submoduleMatrixPrimeDef n,
    ∃ z : ℤ, wittSubspaceDef_194 a b = z) : a ∈ submoduleMatrixPrimeDef n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine complex_analytic_eq_lem_222.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [wittSubspaceDef_194] using h (0, Pi.single i 1) (complex_analytic_eq_lem_222.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (complex_analytic_eq_lem_222.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [wittSubspaceDef_194, neg_eq_iff_eq_neg] using hz⟩

end ExplicitBounds.TorusFourierNs22

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : artinGaloisDef_1604} [NumberField M] {E : ℚ →
    artinGaloisDef_782} {θ : WittSubspaceStruct296 n → artinGaloisDef_782}
  {Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {e : artinGaloisDef_782 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (WittSubspaceStruct296 n)} {R : Finset (WittSubspaceStruct296 n)} {F : MatrixStruct42 n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure MatrixLinearNs1436 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  sumDef_606 : ∀ i j, β (u i) (u j) = 0
  polynomial_rings_eq_lem_2610 : ∀ i j, β (v i) (v j) = 0
  matrixMatrixDef_198 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem MatrixLinearNs1436.nat_deg_eq_of_lin_indep_deriv_lem (h_step_hyp_51956 : ∀ x y,
    β x y = -β y x) (G : MatrixLinearNs1436 β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.polynomial_rings_eq_lem_2610, G.matrixMatrixDef_198] using congrArg (fun x => β x (v i)) ha
  · simpa [G.sumDef_606, G.matrixMatrixDef_198] using congrArg (β (u i)) ha

theorem MatrixLinearNs1436.matrix_linear_prop_lem_1356 (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : MatrixLinearNs1436 β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : IsMatrixDetSumNeZeroPred β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, MatrixLinearNs1436 β Λ u' v' := by
  have val_iff_lem_340 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.matrixMatrixDef_198]; split_ifs <;> simp
  have matrix_linear_eq_zero_lem_1342 : ∀ w j, β (IsMatrixDetSumNeZeroPred β u v w) (u j) = 0 ∧
    β (IsMatrixDetSumNeZeroPred β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [IsMatrixDetSumNeZeroPred, LinearMap.sum_apply, G.sumDef_606, G.polynomial_rings_eq_lem_2610, G.matrixMatrixDef_198, val_iff_lem_340]
  have matrix_linear_le_lem_2338 : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, IsMatrixDetSumNeZeroPred β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => matrix_linear_le_lem_2338 hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => matrix_linear_le_lem_2338 hw (G.mem i).1 (G.mem i).2))
  have hx := matrix_linear_eq_zero_lem_1342 w
  have hx' := mem w hΛ
  generalize IsMatrixDetSumNeZeroPred β u v w = x at hw hx hx'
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
  have a : β x (IsMatrixDetSumNeZeroPred β u v y) = d := by simp [IsMatrixDetSumNeZeroPred, hx, y2]
  have hy' := mem y core_arithmetic_le_lem_1694
  generalize IsMatrixDetSumNeZeroPred β u v y = y at hy a hy'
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

theorem MatrixLinearStruct94 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      MatrixLinearNs1436 β Λ u v ∧ ∀ w ∈ Λ, IsMatrixDetSumNeZeroPred β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      MatrixLinearNs1436 β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.matrix_linear_prop_lem_1356 alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.nat_deg_eq_of_lin_indep_deriv_lem alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def matrixLinearDef_684 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (WittSubspaceStruct296 n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def IsMatrixLinearEqPred1452 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (WittSubspaceStruct296 n) :=
  LinearMap.mk₂ ℚ wittSubspaceDef_194 (fun _ _ _ => by simp [wittSubspaceDef_194]; ring) (fun _ _ _ => by
    simp [wittSubspaceDef_194]; ring)
    (fun _ _ _ => by simp [wittSubspaceDef_194]; ring) fun _ _ _ => by simp [wittSubspaceDef_194]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_10060 (a : WittSubspaceStruct296 n) :
    ∀ i, (matrixLinearDef_684 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [matrixLinearDef_684]

theorem matrix_linear_eq_lem_13470 (a : WittSubspaceStruct296 n) (i : n) :
    wittSubspaceDef_194 a (matrixLinearDef_684 n (.inr i)) = a.1 i ∧
      wittSubspaceDef_194 a (matrixLinearDef_684 n (.inl i)) = -a.2 i := by
  simp [matrixLinearDef_684, wittSubspaceDef_194, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_6862 (a b : WittSubspaceStruct296 n) :
    IsMatrixLinearEqPred1452 n a b = -IsMatrixLinearEqPred1452 n b a := by
  simp [IsMatrixLinearEqPred1452, wittSubspaceDef_194, dotProduct_comm]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_1724 {a : WittSubspaceStruct296 n} :
    a ∈ submoduleMatrixPrimeDef n ↔ ∀ i, ∃ z : ℤ, (matrixLinearDef_684 n).repr a i = z := by
  simp [submoduleMatrixPrimeDef, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    matrix_linear_eq_lem_10060,
    eq_comm]

theorem matrix_linear_exists_lem_636 (i) : matrixLinearDef_684 n i ∈ submoduleMatrixPrimeDef n :=
    matrix_linear_eq_lem_1724.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_7478 {a b : WittSubspaceStruct296 n}
    (ha : a ∈ submoduleMatrixPrimeDef n) (hb : b ∈ submoduleMatrixPrimeDef n) : ∃ z : ℤ, wittSubspaceDef_194 a b = z := by
  choose x hx using matrix_linear_eq_lem_1724.1 ha
  choose y hy using matrix_linear_eq_lem_1724.1 hb
  simp only [matrix_linear_eq_lem_10060] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [wittSubspaceDef_194, dotProduct, ← hx, ← hy]

theorem matrix_linear_eq_zero_lem_1200 {ι : Type} (v : Module.Basis ι ℚ (WittSubspaceStruct296 n))
    {a : WittSubspaceStruct296 n} (h : ∀ i, wittSubspaceDef_194 (v i) a = 0) :
    a = 0 := by
  have : (IsMatrixLinearEqPred1452 n).flip a = 0 := v.ext h
  have k := fun i => (matrix_linear_eq_lem_6862 a (matrixLinearDef_684 n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (matrix_linear_eq_lem_13470 a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((matrix_linear_eq_lem_13470 a i).2.symm.trans ((k _).trans neg_zero)))

end ExplicitBounds.TorusFourierNs22

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : artinGaloisDef_1604} [NumberField M]
  {E : ℚ → artinGaloisDef_782} {θ : WittSubspaceStruct296 n → artinGaloisDef_782} {Φ : primeDef_158 M →* AddMonoid.End
    (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {θ' : WittSubspaceStruct296 n' → artinGaloisDef_782}
  {Φ' : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n' ⧸ submoduleMatrixPrimeDef n')} {e : artinGaloisDef_782 →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_12386 (a b : WittSubspaceStruct296 n) :
    wittSubspaceDef_194 a b = -wittSubspaceDef_194 b a := by simp [wittSubspaceDef_194, dotProduct_comm]

theorem matrix_linear_mem_lem_796 {l : ℕ} (convexMeasureDef_642 : l ≠ 0) {Q : AddSubgroup (WittSubspaceStruct296 n)}
    (h : submoduleMatrixPrimeDef n ≤ Q) {x : WittSubspaceStruct296 n}
    (hx : l • x ∈ submoduleMatrixPrimeDef n) (k : ∀ b ∈ submoduleMatrixPrimeDef n,
      (∀ y ∈ Q, l • y ∈ submoduleMatrixPrimeDef n → ∃ z : ℤ, wittSubspaceDef_194 b y = z) →
      ∃ z : ℤ, wittSubspaceDef_194 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : WittSubspaceStruct296 n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 convexMeasureDef_642
  have key : ∀ y : WittSubspaceStruct296 n, l • y ∈ submoduleMatrixPrimeDef n →
    (f y = 0 ↔ ∃ z : ℤ, wittSubspaceDef_194 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := complex_analytic_eq_lem_222.1 hy
    choose u hu using h1
    choose v core_arithmetic_eq_lem_15176 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace core_arithmetic_eq_lem_15176 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (core_arithmetic_eq_lem_15176 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : WittSubspaceStruct296 n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : WittSubspaceStruct296 n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← core_arithmetic_eq_lem_15176] <;>
        field_simp
    have e' : wittSubspaceDef_194 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [wittSubspaceDef_194, dotProduct, ← hu, ← core_arithmetic_eq_lem_15176, mul_assoc, mul_left_comm]
    have : f y = (wittSubspaceDef_194 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ submoduleMatrixPrimeDef n → ∃ z : ℤ, wittSubspaceDef_194 (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [matrix_linear_eq_lem_12386, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (matrix_linear_mem_lem_728 fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end ExplicitBounds.TorusFourierNs22

end

end

section

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.WittSubspaceNs914
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.TorusFourierNs22

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : artinGaloisDef_1604} [NumberField M] {e : infPlaceNormDef →+* ℂ} {ε : ℚ →
    infPlaceNormDef}

structure MatrixLinearStruct148 (M : artinGaloisDef_1604) (e : infPlaceNormDef →+* ℂ) (ε : ℚ →
    infPlaceNormDef) (n : Type) [Fintype n] [DecidableEq n] where
  θ : WittSubspaceStruct296 n → infPlaceNormDef
  Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)
  Ω : Matrix n n ℂ
  c : ℂ
  IsIntegralExistsPred : CoreArithmeticStruct440 ε θ Φ
  finrankDef_12 : MatrixStruct30 e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_9904 (t : ℚ) (a : WittSubspaceStruct296 n) :
    wittSubspaceDef_998 (t • a) = (t : ℝ) • wittSubspaceDef_998 a := by ext <;> simp [wittSubspaceDef_998]

structure MatrixLinearNs426 (Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n))
    (l : ℕ) (L : AddSubgroup (WittSubspaceStruct296 n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, wittSubspaceDef_194 a b = z
  le : ∀ a ∈ L, l • a ∈ submoduleMatrixPrimeDef n
  artin_galois_exists_of_submodule_lem : ∀ g (a a' : WittSubspaceStruct296 n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end ExplicitBounds.TorusFourierNs22

end

end

section
open ExplicitBounds.PolynomialRingsNs24
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

theorem matrix_linear_eq_lem_8518 (e : artinGaloisDef_782 →+* ℂ) :
    ∃ E : ℚ → artinGaloisDef_782, ∀ t, e (E t) = wittSubspaceDef_304 t := by
  choose E hE using fun t : ℚ => matrix_linear_exists_lem_1038 e (core_arithmetic_eq_lem_13028 t)
  exact ⟨E, hE⟩

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open ExplicitBounds.PolynomialRingsNs24
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.TorusFourierNs22

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : artinGaloisDef_1604} [NumberField M] {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782}

theorem matrix_eq_lem_2136 : IsMatrixPropPred48 Ω Ω (LinearMap.id : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem matrix_linear_prop_of_matrix_lem_240 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n'}
    {ψ : WittSubspaceStruct296 n' →ₗ[ℚ] WittSubspaceStruct296 m} (k : IsMatrixPropPred48 Ω Ω' φ)
      (k' : IsMatrixPropPred48 Ω' W ψ) : IsMatrixPropPred48 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def matrixLinearDef_700 (i : ι) : WittSubspaceStruct296 (m i) →ₗ[ℚ] WittSubspaceStruct296 (Σ i, m i) where
  toFun a := matrixLinearDef_798 (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem matrix_linear_eq_lem_560 (i j : ι) (a : WittSubspaceStruct296 (m j)) :
    IsMatrixLinearEqPred254 i (matrixLinearDef_700 j a) = Pi.single (M := fun i => WittSubspaceStruct296 (m i)) j a i :=
  rfl

theorem matrix_linear_prop_lem_1446 (i : ι) :
    IsMatrixPropPred48 (blockDiagonal' W) (W i) (IsMatrixLinearEqPred254 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (matrix_linear_eq_lem_9178 (wittSubspaceDef_998 a) i).symm⟩

theorem matrix_linear_prop_lem_474 (i : ι) :
    IsMatrixPropPred48 (W i) (blockDiagonal' W) (matrixLinearDef_700 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (matrix_linear_eq_lem_9178 (Ω := W) (wittSubspaceDef_998 (matrixLinearDef_700 i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => matrixDef_462 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem matrix_linear_eq_lem_5536 (y : ∀ i, WittSubspaceStruct296 (m i) →ₗ[ℚ] WittSubspaceStruct296 (m i)) (i a) :
    IsMatrixLinearEqPred254 i (infPlaceMatrixDef_4 y a) = y i (IsMatrixLinearEqPred254 i a) := rfl

end

end ExplicitBounds.TorusFourierNs22

end

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.WittSubspaceNs914
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.TorusFourierNs22

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : artinGaloisDef_1604} [NumberField M] {e : infPlaceNormDef →+* ℂ} {ε : ℚ →
    infPlaceNormDef}

theorem MatrixLinearNs426.core_arithmetic_mem_lem_36 {Φ : primeDef_158 M →* AddMonoid.End
    (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {l : ℕ} {L : AddSubgroup (WittSubspaceStruct296 n)}
    (h : MatrixLinearNs426 Φ l L) {a : WittSubspaceStruct296 n} (ha : a ∈ submoduleMatrixPrimeDef n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := matrix_linear_eq_lem_7478 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change IsMatrixLinearEqPred1452 n _ _ = IsMatrixLinearEqPred1452 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem MatrixLinearNs426.matrix_linear_iff_lem_440 {Φ : primeDef_158 M →* AddMonoid.End
    (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {l : ℕ} {L : AddSubgroup (WittSubspaceStruct296 n)}
    (h : MatrixLinearNs426 Φ l L) : ∃ T : WittSubspaceStruct296 n ≃ₗ[ℚ] WittSubspaceStruct296 n,
      (∀ a b, wittSubspaceDef_194 (T a) (T b) = wittSubspaceDef_194 a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ submoduleMatrixPrimeDef n := by
  have hl := h.ne
  have convexMeasureDef_642 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ submoduleMatrixPrimeDef n, l • a ∈ L := fun _ => h.core_arithmetic_mem_lem_36
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    MatrixLinearStruct94 (β := IsMatrixLinearEqPred1452 n) (Λ := L) matrix_linear_eq_lem_6862
    (fun x hx =>
    matrix_linear_eq_zero_lem_1200 (matrixLinearDef_684 n) fun i => by
      have := hx _ (m _ (matrix_linear_exists_lem_636 i))
      rw [map_nsmul, matrix_linear_eq_lem_6862] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (matrixLinearDef_684 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ convexMeasureDef_642, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (matrix_linear_exists_lem_636 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.nat_deg_eq_of_lin_indep_deriv_lem matrix_linear_eq_lem_6862) sp
  have c := Fintype.card_congr ((matrixLinearDef_684 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (matrixLinearDef_684 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (matrixLinearDef_684 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (matrixLinearDef_684 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (IsMatrixLinearEqPred1452 n).comp T T = IsMatrixLinearEqPred1452 n :=
    LinearMap.BilinForm.ext_basis (matrixLinearDef_684 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.sumDef_606]
      simp [IsMatrixLinearEqPred1452, matrixLinearDef_684, wittSubspaceDef_194]
    · rw [t1, t2, G.matrixMatrixDef_198]
      simp [IsMatrixLinearEqPred1452, matrixLinearDef_684, wittSubspaceDef_194, Pi.single_apply, eq_comm]
    · rw [t2, t1, matrix_linear_eq_lem_6862, G.matrixMatrixDef_198]
      simp [IsMatrixLinearEqPred1452, matrixLinearDef_684, wittSubspaceDef_194, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.polynomial_rings_eq_lem_2610]
      simp [IsMatrixLinearEqPred1452, matrixLinearDef_684, wittSubspaceDef_194])
  replace k : ∀ a b, wittSubspaceDef_194 (T a) (T b) = wittSubspaceDef_194 a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => matrix_linear_eq_lem_1724.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [matrix_linear_eq_lem_10060, Sum.elim_inl, ← (matrix_linear_eq_lem_13470 a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (matrix_linear_eq_lem_13470 a i).2] at hz
      exact ⟨-z, by rw [matrix_linear_eq_lem_10060, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (matrixLinearDef_684 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := matrix_linear_eq_lem_1724.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end ExplicitBounds.TorusFourierNs22

end

end

section
open ExplicitBounds.PolynomialRingsNs24
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev matrixLinearDef_868 (L : artinGaloisDef_1604) (n : Type) :=
  primeDef_158 L →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)

def IsMatrixLinearPropPred112 {L : artinGaloisDef_1604} (E : ℚ → artinGaloisDef_782) (θ : WittSubspaceStruct296 n →
    artinGaloisDef_782) (Φ : matrixLinearDef_868 L n) : Prop :=
  ∀ τ (a a' : WittSubspaceStruct296 n), Φ τ a = a' → ∃ c : artinGaloisDef_782, c ≠ 0 ∧
    (fun b => τ.1 (wittSubspaceDef_944 4 E θ a b)) = c • wittSubspaceDef_944 4 E θ a'

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24
open Matrix Module
noncomputable section
namespace ExplicitBounds.TorusFourierNs22

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ}
  {ε : ℚ → artinGaloisDef_782} {g l : ℕ} {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}

theorem ncard_abs_eq_zero_lem_22 {N g : ℕ} (MatrixLinearNs996 : N ≠ 0) :
    {y : WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g) | N • y = 0}.Finite ∧
    {y : WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g) | N • y = 0} ⊆
      Set.range fun b : CoreArithmeticStruct10 (Fin g) N =>
        (wittSubspaceDef_624 b : WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := complex_analytic_mem_lem_92 MatrixLinearNs996 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end ExplicitBounds.TorusFourierNs22

end

end

end
