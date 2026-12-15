import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.L
open Matrix Module PureShimura PureShimura.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
open MatrixLinearNs806 (card_abs_prod_le_lem matrixLinearDef_486)
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x : IsPolynomialRingsEqPred490 D.n α} {x' : IsPolynomialRingsEqPred490 D'.n α}
theorem matrix_linear_eq_lem_11444 (a) : card_abs_prod_le_lem e x x' (e a) = Sum.elim x x' a := by simp only [card_abs_prod_le_lem, Function.comp_apply, Equiv.symm_apply_apply]
theorem matrix_linear_eq_lem_8066 (a) : card_abs_prod_le_lem e x x' (e (.inl a)) = x a := matrix_linear_eq_lem_11444 _
theorem matrix_linear_exists_lem_1056 (a) : card_abs_prod_le_lem e x x' (e (.inr a)) = x' a := matrix_linear_eq_lem_11444 _
variable (e) in
theorem abs_exists_lem_418 (u : IsPolynomialRingsEqPred490 E.n α) : ∃ x x', u = card_abs_prod_le_lem e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]⟩
theorem matrix_linear_eq_lem_12088 (f : α → β) : f ∘ card_abs_prod_le_lem e x x' = card_abs_prod_le_lem e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]
theorem core_arithmetic_eq_lem_3704 (P : α → Prop) : (∀ i, P (card_abs_prod_le_lem e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056])
end
section
variable {R : Type} [CommRing R] {x : IsPolynomialRingsEqPred490 D.n R} {x' : IsPolynomialRingsEqPred490 D'.n R} {A : CoreArithmeticNs1920 D.n R} {B : CoreArithmeticNs1920 D'.n R}
theorem matrix_linear_iff_lem_894 : card_abs_prod_le_lem e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((core_arithmetic_eq_lem_3704 (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem matrix_linear_eq_lem_4802 (a b) : matrixLinearDef_486 e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [matrixLinearDef_486, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem abs_eq_lem_874 : matrixLinearDef_486 e A B *ᵥ card_abs_prod_le_lem e x x' = card_abs_prod_le_lem e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056, matrix_linear_eq_lem_4802, Fintype.sum_sum_type] <;> simp
end
end

section
variable {D D' : PolynomialRingsNs280} {f : Fin D'.n → Fin D.n} {U U' : MatrixLinearNs1520 D.n} {V : MatrixLinearNs1520 D'.n} {y y' y'' w : IsPolynomialRingsEqPred490 D.n ℝ}
def MatrixLinearNs1568 (D D' : PolynomialRingsNs280) (f : Fin D'.n → Fin D.n) : Prop :=
  ∀ (R : Type) [CommRing R] (a b : IsPolynomialRingsEqPred490 D.n R), (ad D.L R a *ᵥ b) ∘ f = ad D'.L R (a ∘ f) *ᵥ (b ∘ f)
def matrixLinearDef_962 {n n' : ℕ} (f : Fin n' → Fin n) (V : MatrixLinearNs1520 n') : MatrixLinearNs1520 n := V.comap (LinearMap.funLeft ℚ ℚ f)
theorem matrix_linear_iff_lem_1224 : w ∈ matrixLinearDef_666 (matrixLinearDef_962 f V) ↔ w ∘ f ∈ matrixLinearDef_666 V := by
  simp only [matrix_linear_iff_lem_1258]; rfl
theorem MatrixLinearNs1568.core_arithmetic_prop_lem_12 (h : MatrixLinearNs1568 D D' f) (s : D'.Sub V) : D.Sub (matrixLinearDef_962 f V) := fun a u b v => by
  show (ad D.L ℚ a *ᵥ b) ∘ f ∈ V
  rw [h]; exact s _ u _ v
theorem MatrixLinearNs1568.matrix_linear_prop_lem_2132 (h : MatrixLinearNs1568 D D' f) (hy : y ∈ D.X) (s : D'.ArtinGaloisNs1668 V (y ∘ f)) : D.ArtinGaloisNs1668 (matrixLinearDef_962 f V) y :=
  ⟨hy, h.core_arithmetic_prop_lem_12 s.2.1, fun a u => matrix_linear_iff_lem_1224.2 (by rw [h]; exact s.2.2 _ u)⟩
theorem MatrixLinearNs1568.pp (h : MatrixLinearNs1568 D D' f) (u : w ∈ D.pp y) : w ∘ f ∈ D'.pp (y ∘ f) := by
  obtain ⟨z, rfl⟩ := u
  exact ⟨z ∘ f, (h ℝ y z).symm⟩
theorem MatrixLinearNs1568.submoduleDef_14 (h : MatrixLinearNs1568 D D' f) (hy : y ∘ f ∈ D'.X) : D.submoduleDef_14 y ≤ matrixLinearDef_962 f (D'.submoduleDef_14 (y ∘ f)) :=
  sInf_le ⟨h.core_arithmetic_prop_lem_12 (matrix_linear_eq_lem_13516 hy).2.1, matrix_linear_iff_lem_1224.2 (matrix_linear_eq_lem_13516 hy).2.2⟩
theorem finrank_submodule_le_lem_26 (h : ∀ w ∈ matrixLinearDef_666 U, w ∈ D.pp y → w ∈ matrixLinearDef_666 U') : D.finrankDef_12 U y ≤ D.finrankDef_12 U' y :=
  Nat.div_le_div_right (Submodule.finrank_mono fun w u => ⟨h w u.1 u.2, u.2⟩)
theorem finrank_submodule_le_lem_6 (h : U ≤ U') : D.finrankDef_12 U y ≤ D.finrankDef_12 U' y := finrank_submodule_le_lem_26 fun _ u _ => matrix_linear_iff_lem_238.2 h u
theorem submodule_eq_zero_lem_6 {n : ℕ} : matrixLinearDef_666 (⊥ : MatrixLinearNs1520 n) = ⊥ := le_bot_iff.1 (submodule_iff_lem_198.2 fun x u => by
  rw [(Submodule.mem_bot _).1 u]; exact funext fun _ => Rat.cast_zero)
theorem finrank_eq_zero_lem_8 : D.finrankDef_12 ⊥ y = 0 := by rw [PolynomialRingsNs280.finrankDef_12, submodule_eq_zero_lem_6, bot_inf_eq, finrank_bot]
theorem submodule_eq_zero_lem_40 (h : y ∈ D.X) : D.ArtinGaloisNs1668 ⊥ y := ⟨h, fun x _ z u => by rw [(Submodule.mem_bot _).1 u, mulVec_zero]; exact zero_mem _,
  fun x u => by rw [(Submodule.mem_bot _).1 (submodule_eq_zero_lem_6.le (submodule_iff_lem_144 u)), mulVec_zero]; exact zero_mem _⟩
theorem matrix_linear_eq_zero_lem_106 (h : ∀ w ∈ matrixLinearDef_666 U, w ∈ D.pp y → w = 0) : D.finrankDef_12 U y = 0 :=
  Nat.le_zero.1 ((finrank_submodule_le_lem_26 fun w u v => by rw [h w u v]; exact zero_mem _).trans finrank_eq_zero_lem_8.le)
theorem finrank_submodule_le_lem_24 (h : D.ArtinGaloisNs1668 U y) (h' : D.ArtinGaloisNs1668 U' y) (s : U ≤ U') (m : D.finrankDef_12 U' y ≤ D.finrankDef_12 U y) (u : w ∈ matrixLinearDef_666 U') (v : w ∈ D.pp y) : w ∈ matrixLinearDef_666 U :=
  ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (D.pp y) (matrix_linear_iff_lem_238.2 s)) (by rw [finrank_eq_lem_152 h, finrank_eq_lem_152 h']; omega)).ge ⟨u, v⟩).1
theorem submodule_exists_lem_20 (h : U ≤ U') : D.submoduleAbsDef U y ⊆ D.submoduleAbsDef U' y := fun _ u => ⟨u.1, matrix_linear_iff_lem_238.2 h u.2⟩
theorem matrix_linear_mem_lem_2458 (h : y ∈ D.X) (u : y' ∈ D.submoduleAbsDef U y) : y ∈ D.submoduleAbsDef U y' := ⟨h, by simpa using neg_mem u.2⟩

theorem matrix_linear_eq_lem_2740 (x : CoreArithmeticStruct38) (h : D.ArtinGaloisNs1668 U y) (u : y' ∈ D.submoduleAbsDef U y) :
    D.sd y' + D.finrankDef_12 (U ⊓ D.submoduleDef_14 y) y = D.sd y + D.finrankDef_12 (U ⊓ D.submoduleDef_14 y') y' := by
  obtain ⟨h', m⟩ := (x.val_fld_3436 D U y h).1 y' u
  have k : ∀ z, D.ArtinGaloisNs1668 U z → D.ConvexMeasureNs1540 (U ⊔ D.submoduleDef_14 z) z ∧ D.finrankDef_12 (U ⊔ D.submoduleDef_14 z) z + D.finrankDef_12 (U ⊓ D.submoduleDef_14 z) z = D.sd z + D.finrankDef_12 U z := fun z hz => by
    obtain ⟨a, b⟩ := (x.val_fld_5530 D U z).2 hz
    refine ⟨a, ?_⟩
    rw [← b, ← (x.core_arithmetic_le_lem_6338 D _ z (matrix_linear_mem_lem_2098 hz (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 hz.1)))).2.2.2.2.2.2.1, PolynomialRingsNs280.slice, submodule_iff_lem_50, inf_inf_distrib_right]
    rfl
  have s : ∀ z z', D.ArtinGaloisNs1668 U z → z' ∈ D.submoduleAbsDef U z → U ⊔ D.submoduleDef_14 z' ≤ U ⊔ D.submoduleDef_14 z := fun z z' a b => sup_le le_sup_left
    (sInf_le ⟨(k z a).1.2.1, by simpa using add_mem (matrix_linear_iff_lem_238.2 le_sup_left b.2) (k z a).1.2.2⟩)
  have e := le_antisymm (s _ _ h u) (s _ _ h' (matrix_linear_mem_lem_2458 h.1 u))
  have e' := ((x.val_fld_3436 D _ y (abelian_heights_eq_lem_404 (k y h).1)).1 y' (submodule_exists_lem_20 le_sup_left u)).2
  have linear_recurrence_eq_lem_486 := (k y h).2
  have linear_recurrence_eq_lem_500 := (k y' h').2
  rw [e] at linear_recurrence_eq_lem_500
  omega
theorem matrix_linear_eq_zero_lem_1674 {t} (h : y ∈ D.X) (p : MatrixLinearNs806.MatrixLinearNs946 D U t y) : D.ConvexMeasureNs1540 (LinearMap.ker (ad D.L ℚ (submoduleDef_248 t)).mulVecLin) y ∧
    D.finrankDef_12 (U ⊓ LinearMap.ker (ad D.L ℚ (submoduleDef_248 t)).mulVecLin) y = 0 := by
  refine ⟨⟨h, fun a u b v => ?_, matrix_linear_iff_lem_1258.2 fun φ => ?_⟩, matrix_linear_eq_zero_lem_106 fun w u v => ?_⟩
  · have u' : ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0 := u
    have v' : ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 := v
    have := congrArg (· *ᵥ b) (matrix_linear_eq_lem_4996 (L := D.L) (submoduleDef_248 t) a)
    simp only [u', sum_eq_zero_lem_176, zero_mulVec, sub_mulVec, ← mulVec_mulVec, v', mulVec_zero, sub_zero] at this
    exact this.symm
  · show ad D.L ℚ (submoduleDef_248 t) *ᵥ _ = 0
    rw [matrix_eq_lem_1910, ← submodule_mem_lem_92, show ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 from p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _), neg_eq_zero]
    exact funext fun _ => φ.map_zero
  · have : ad D.L ℝ y *ᵥ w = 0 := matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (U := U ⊓ _) (fun a s => p.2 a s.1 (by rw [matrix_eq_lem_1910, neg_eq_zero]; exact s.2)) w u
    rw [← neg_eq_zero, ← matrix_linear_eq_lem_10982 h v, this, mulVec_zero]
theorem matrix_linear_eq_zero_lem_570 {t} (h : y ∈ D.X) (p : MatrixLinearNs806.MatrixLinearNs946 D U t y) : D.finrankDef_12 (U ⊓ D.submoduleDef_14 y) y = 0 :=
  Nat.le_zero.1 ((finrank_submodule_le_lem_6 (inf_le_inf_left _ (sInf_le (matrix_linear_eq_zero_lem_1674 h p).1.2))).trans (matrix_linear_eq_zero_lem_1674 h p).2.le)
theorem matrix_linear_eq_lem_5336 (x : CoreArithmeticStruct38) {t} (h : D.ArtinGaloisNs1668 U y) (u : y' ∈ D.submoduleAbsDef U y) (p : MatrixLinearNs806.MatrixLinearNs946 D U t y) (p' : MatrixLinearNs806.MatrixLinearNs946 D U t y') : y' = y := by
  obtain ⟨a, m⟩ := matrix_linear_eq_zero_lem_1674 h.1 p
  have := ((x.val_fld_3436 D ⊥ y (submodule_eq_zero_lem_40 h.1)).2.1 _ (matrix_linear_mem_lem_2098 h (abelian_heights_eq_lem_404 a)) (submodule_exists_lem_20 bot_le)).2 (m.trans finrank_eq_zero_lem_8.symm).le
  exact sub_eq_zero.1 (submodule_eq_zero_lem_6.le (this.ge ⟨u.1, submodule_eq_lem_226.ge ⟨u.2, sub_mem (matrix_linear_eq_zero_lem_1674 u.1 p').1.2.2 a.2.2⟩⟩).2)
theorem matrix_linear_eq_lem_5074 {s : Fin D.n → Fin D'.n} (h : MatrixLinearNs1568 D D' f) (h' : MatrixLinearNs1568 D' D s) (e : ∀ i, f (s i) = i) (hy : y ∈ D.X) (hy' : y ∘ f ∈ D'.X) :
    D'.finrankDef_12 (V ⊓ D'.submoduleDef_14 (y ∘ f)) (y ∘ f) = D.finrankDef_12 (matrixLinearDef_962 f V ⊓ D.submoduleDef_14 y) y := by
  have c : ∀ {R : Type} (a : IsPolynomialRingsEqPred490 D.n R), (a ∘ f) ∘ s = a := fun a => funext fun i => congrArg a (e i)
  have m : D'.submoduleDef_14 (y ∘ f) ≤ LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ (s ∘ f)) LinearMap.id := sInf_le ⟨fun a u b v => by
    have u' : (a ∘ s) ∘ f = a := u
    have v' : (b ∘ s) ∘ f = b := v
    show ((ad D'.L ℚ a *ᵥ b) ∘ s) ∘ f = ad D'.L ℚ a *ᵥ b
    rw [h', h, u', v'], matrix_linear_iff_lem_1258.2 fun φ => congrArg (· ∘ f) (c (φ ∘ y))⟩
  have m' : matrixLinearDef_666 (D'.submoduleDef_14 (y ∘ f)) ≤ LinearMap.eqLocus (LinearMap.funLeft ℝ ℝ (s ∘ f)) LinearMap.id :=
    submodule_iff_lem_198.2 fun a u => congrArg matrix_linear_prop_of_prime_lem_26 (m u)
  have k : (matrixLinearDef_666 (matrixLinearDef_962 f V ⊓ D.submoduleDef_14 y) ⊓ D.pp y).map (LinearMap.funLeft ℝ ℝ f) = matrixLinearDef_666 (V ⊓ D'.submoduleDef_14 (y ∘ f)) ⊓ D'.pp (y ∘ f) := by
    rw [submodule_eq_lem_226, submodule_eq_lem_226]
    refine le_antisymm ?_ fun w ⟨⟨u, v⟩, p⟩ => ?_
    · rintro _ ⟨w, ⟨⟨u, v⟩, p⟩, rfl⟩
      exact ⟨⟨(matrix_linear_iff_lem_1224 (f := f)).1 u, (matrix_linear_iff_lem_1224 (f := f)).1 (matrix_linear_iff_lem_238.2 (h.submoduleDef_14 hy') v)⟩, h.pp p⟩
    · have q : (w ∘ s) ∘ f = w := m' v
      have v' := matrix_linear_iff_lem_1224.1 (matrix_linear_iff_lem_238.2 (h'.submoduleDef_14 (by rwa [c])) v)
      have p' := h'.pp p
      rw [c] at v' p'
      exact ⟨w ∘ s, ⟨⟨matrix_linear_iff_lem_1224.2 (by rwa [q]), v'⟩, p'⟩, q⟩
  rw [PolynomialRingsNs280.finrankDef_12, PolynomialRingsNs280.finrankDef_12, ← k, ← (Submodule.equivMapOfInjective _ (fun a b u => by
    rw [← c a, ← c b]; exact congrArg (· ∘ s) u) _).finrank_eq]
variable {E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem tensorLiouvilleDef_136 {R : Type} (a : IsPolynomialRingsEqPred490 D.n R) (b : IsPolynomialRingsEqPred490 D'.n R) : MatrixLinearNs806.card_abs_prod_le_lem e a b ∘ (e ∘ .inl) = a := funext matrix_linear_eq_lem_8066
theorem tensorLiouvilleDef_94 {R : Type} (a : IsPolynomialRingsEqPred490 D.n R) (b : IsPolynomialRingsEqPred490 D'.n R) : MatrixLinearNs806.card_abs_prod_le_lem e a b ∘ (e ∘ .inr) = b := funext matrix_linear_exists_lem_1056
theorem matrix_linear_eq_lem_8366 (h : MatrixLinearNs806.MatrixLinearStruct24 e) : MatrixLinearNs1568 E D (e ∘ .inl) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := abs_exists_lem_418 e a
  obtain ⟨b, b', rfl⟩ := abs_exists_lem_418 e b
  rw [h.1, abs_eq_lem_874, tensorLiouvilleDef_136, tensorLiouvilleDef_136, tensorLiouvilleDef_136]
theorem matrix_linear_eq_lem_1284 (h : MatrixLinearNs806.MatrixLinearStruct24 e) : MatrixLinearNs1568 E D' (e ∘ .inr) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := abs_exists_lem_418 e a
  obtain ⟨b, b', rfl⟩ := abs_exists_lem_418 e b
  rw [h.1, abs_eq_lem_874, tensorLiouvilleDef_94, tensorLiouvilleDef_94, tensorLiouvilleDef_94]
theorem matrix_linear_eq_zero_lem_380 {f : Fin D.n → Fin D'.n} (h : MatrixLinearNs806.MatrixLinearStruct24 e) (h' : MatrixLinearNs1568 D' D f) : MatrixLinearNs1568 D' E (MatrixLinearNs806.card_abs_prod_le_lem e f id) := fun R _ a b => by
  rw [matrix_linear_eq_lem_12088, matrix_linear_eq_lem_12088, matrix_linear_eq_lem_12088, h.1, abs_eq_lem_874, h']; rfl
theorem artin_galois_iff_lem_512 {w : IsPolynomialRingsEqPred490 E.n ℝ} (a : w ∘ (e ∘ .inl) = 0) (b : w ∘ (e ∘ .inr) = 0) : w = 0 := by
  obtain ⟨u, v, rfl⟩ := abs_exists_lem_418 e w
  exact matrix_linear_iff_lem_894.2 ⟨(tensorLiouvilleDef_136 u v).symm.trans a, (tensorLiouvilleDef_94 u v).symm.trans b⟩
end
theorem matrix_linear_mem_lem_1292 {n a b : ℕ} {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {W₁ : Submodule ℝ (IsPolynomialRingsEqPred490 a ℝ)} {W₂ : Submodule ℝ (IsPolynomialRingsEqPred490 b ℝ)} (f₁ : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 a ℝ)
    (f₂ : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 b ℝ) (h : ∀ w ∈ W, f₁ w ∈ W₁) (h' : ∀ w ∈ W, f₁ w = 0 → f₂ w ∈ W₂ ∧ (f₂ w = 0 → w = 0)) :
    finrank ℝ W ≤ finrank ℝ W₁ + finrank ℝ W₂ := by
  rw [← (f₁.restrict h).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := (f₂ ∘ₗ W.subtype ∘ₗ
    (LinearMap.ker (f₁.restrict h)).subtype).codRestrict W₂ fun w => (h' _ w.1.2 (congrArg Subtype.val w.2)).1) ?_)
  exact (injective_iff_map_eq_zero _).2 fun w u => Subtype.ext (Subtype.ext
    ((h' _ w.1.2 (congrArg Subtype.val w.2)).2 (congrArg Subtype.val u)))

section
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 PolynomialRingsNs660 IsMatrixMatrixEqZeroPred2 CoreArithmeticNs3204 absDef_314 artinGaloisDef_1512)
open OptimalSubvarieties (IsTensorLiouvilleExistsPred10 artin_galois_mem_lem_1100 linearRecurrenceDef tensorLiouvilleDef_20 submoduleAbsDef_2 core_arithmetic_eq_lem_192 IsConvexMeasureLtPred tau_2 absDef_574 subsetEqualIndicator polynomial_rings_eq_lem_2610 matrixLinearDef_1370 submoduleMatrixSubmoduleDef)
variable {g r : ℕ} {A A' : AbelianHeightsNs14 (g + r) ℚ} {𝔩 𝔨 : MatrixLinearNs2372.Lie (g + r)} {𝔥 : MatrixLinearNs2372.Lie g} {T T' : ArtinGaloisNs1088 (g + r)} {𝔲 h_step_hyp_2372 : OptimalSubvarieties.Sub r}
def polynomial_rings_eq_lem_2 (g r : ℕ) : MatrixLinearNs2372.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | IsTensorLiouvilleExistsPred10 A ∧ artin_galois_mem_lem_1100 A = 0}
def matrix_linear_mem_of_mvpoly_poly_lem_134 (r : ℕ) (𝔥 : MatrixLinearNs2372.Lie g) : MatrixLinearNs2372.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | IsTensorLiouvilleExistsPred10 A ∧ artin_galois_mem_lem_1100 A ∈ 𝔥}
def mvpoly_poly_coeff_ne_zero_lem (𝔩 : MatrixLinearNs2372.Lie (g + r)) : MatrixLinearNs2372.Lie g := LieSubalgebra.lieSpan ℚ _ (artin_galois_mem_lem_1100 '' (𝔩 : Set (AbelianHeightsNs14 (g + r) ℚ)))
theorem matrix_linear_le_lem_2196 (h : 𝔩 ≤ 𝔨) : mvpoly_poly_coeff_ne_zero_lem 𝔩 ≤ mvpoly_poly_coeff_ne_zero_lem 𝔨 := LieSubalgebra.lieSpan_mono (Set.image_mono h)
theorem schemes_curves_eq_lem_1568 : polynomial_rings_eq_lem_2 g r = matrix_linear_mem_of_mvpoly_poly_lem_134 r ⊥ := by simp only [polynomial_rings_eq_lem_2, matrix_linear_mem_of_mvpoly_poly_lem_134, LieSubalgebra.mem_bot]
theorem matrix_linear_eq_zero_lem_1610 (τ : ArtinGaloisNs1088 g) : MatrixLinearNs2372.finrankDef_12 ⊥ τ = 0 := by
  have : MatrixLinearNs2372.matrixLinearDef_666 (⊥ : MatrixLinearNs2372.Lie g) = ⊥ := Submodule.span_eq_bot.2 (by
    rintro _ ⟨A, u, rfl⟩
    rw [(LieSubalgebra.mem_bot _).1 u]; exact Matrix.map_zero _ Rat.cast_zero)
  rw [MatrixLinearNs2372.finrankDef_12, this, bot_inf_eq, finrank_bot]
variable (a : CoreArithmeticStruct268)
include a
theorem polynomial_rings_ne_zero_lem_164 : IsTensorLiouvilleExistsPred10 A ↔ ∃ c b v S, PolynomialRingsNs660 b ∧ S.IsSymm ∧ A = linearRecurrenceDef c b v S :=
  ⟨fun ⟨u, c, v⟩ => ⟨-c, ((a.l.val_fld_388 g r).2.1 ℚ A (-c)).1 ⟨u, by simpa using v⟩⟩, fun ⟨c, u⟩ =>
    let k := ((a.l.val_fld_388 g r).2.1 ℚ A c).2 u; ⟨k.1, -c, k.2⟩⟩
theorem matrix_linear_eq_lem_12902 (c : ℚ) b (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S : artin_galois_mem_lem_1100 (linearRecurrenceDef c b v S) = b := ((a.l.val_fld_388 g r).1 ℚ c c c b b v v S S).2.2.1
theorem matrix_linear_eq_lem_10482 (h : IsTensorLiouvilleExistsPred10 A) : PolynomialRingsNs660 (artin_galois_mem_lem_1100 A) := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 a).1 h
  rwa [matrix_linear_eq_lem_12902 a]
theorem matrix_linear_eq_lem_4242 (h : IsTensorLiouvilleExistsPred10 A) (h' : IsTensorLiouvilleExistsPred10 A') : artin_galois_mem_lem_1100 ⁅A, A'⁆ = ⁅artin_galois_mem_lem_1100 A, artin_galois_mem_lem_1100 A'⁆ := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 a).1 h
  obtain ⟨c', b', v', S', u', -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 a).1 h'
  rw [Ring.lie_def, ((a.l.val_fld_388 g r).1 ℚ c c' c b b' v v' S S').2.2.2.2 u u', matrix_linear_eq_lem_12902 a, matrix_linear_eq_lem_12902 a, matrix_linear_eq_lem_12902 a, Ring.lie_def]
theorem matrix_linear_iff_lem_710 : A ∈ matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥 ↔ IsTensorLiouvilleExistsPred10 A ∧ artin_galois_mem_lem_1100 A ∈ 𝔥 := by
  obtain ⟨𝔭, p, -⟩ := (a.l.val_fld_3830 g r).2.1
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  simp only [matrix_linear_mem_of_mvpoly_poly_lem_134, ← p] at h ⊢
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨{A | A ∈ 𝔭 ∧ artin_galois_mem_lem_1100 A ∈ 𝔥}, fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩⟩,
    zero_mem _, zero_mem 𝔥⟩, fun c _ u => ⟨𝔭.smul_mem c u.1, 𝔥.smul_mem c u.2⟩⟩, fun u v => ⟨𝔭.lie_mem u.1 v.1, by
      rw [matrix_linear_eq_lem_4242 a ((p _).1 u.1) ((p _).1 v.1)]; exact 𝔥.lie_mem u.2 v.2⟩⟩)).2 subset_rfl h
theorem submodule_iff_lem_34 : A ∈ polynomial_rings_eq_lem_2 g r ↔ IsTensorLiouvilleExistsPred10 A ∧ artin_galois_mem_lem_1100 A = 0 := by rw [schemes_curves_eq_lem_1568, matrix_linear_iff_lem_710 a, LieSubalgebra.mem_bot]
theorem matrix_linear_iff_lem_1106 (p : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) {b} : b ∈ mvpoly_poly_coeff_ne_zero_lem 𝔩 ↔ ∃ A ∈ 𝔩, artin_galois_mem_lem_1100 A = b := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨artin_galois_mem_lem_1100 '' (𝔩 : Set (AbelianHeightsNs14 (g + r) ℚ)), by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨A + B, add_mem u v, rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro c _ ⟨A, u, rfl⟩; exact ⟨c • A, 𝔩.smul_mem c u, rfl⟩⟩, by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨⁅A, B⁆, 𝔩.lie_mem u v, matrix_linear_eq_lem_4242 a (p _ u) (p _ v)⟩⟩)).2 subset_rfl h
theorem matrix_linear_eq_lem_8084 (p : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : IsMatrixMatrixEqZeroPred2 (mvpoly_poly_coeff_ne_zero_lem 𝔩) := fun b h => by
  obtain ⟨A, u, rfl⟩ := (matrix_linear_iff_lem_1106 a p).1 h
  exact matrix_linear_eq_lem_10482 a (p A u)
theorem det_card_zmod_ne_zero_lem : polynomial_rings_eq_lem_2 g r ≤ matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥 := fun _ h => (matrix_linear_iff_lem_710 a).2 ⟨((submodule_iff_lem_34 a).1 h).1, ((submodule_iff_lem_34 a).1 h).2 ▸ zero_mem _⟩
theorem witt_subspace_le_of_fin_place_lem_118 (p : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : 𝔩 ≤ matrix_linear_mem_of_mvpoly_poly_lem_134 r (mvpoly_poly_coeff_ne_zero_lem 𝔩) := fun A h => (matrix_linear_iff_lem_710 a).2 ⟨p A h, (matrix_linear_iff_lem_1106 a p).2 ⟨A, h, rfl⟩⟩
theorem matrix_linear_eq_lem_3176 (p : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : polynomial_rings_eq_lem_2 g r ⊔ 𝔩 = matrix_linear_mem_of_mvpoly_poly_lem_134 r (mvpoly_poly_coeff_ne_zero_lem 𝔩) := le_antisymm (sup_le (det_card_zmod_ne_zero_lem a) (witt_subspace_le_of_fin_place_lem_118 a p)) fun A h => by
  obtain ⟨B, u, e⟩ := (matrix_linear_iff_lem_1106 a p).1 ((matrix_linear_iff_lem_710 a).1 h).2
  rw [← sub_add_cancel A B]
  exact add_mem (le_sup_left (α := MatrixLinearNs2372.Lie (g + r)) ((submodule_iff_lem_34 a).2 ⟨((matrix_linear_iff_lem_710 a).1 (sub_mem h (witt_subspace_le_of_fin_place_lem_118 a p u))).1, sub_eq_zero.2 e.symm⟩))
    (le_sup_right (α := MatrixLinearNs2372.Lie (g + r)) u)
theorem matrix_linear_mem_lem_2234 (h : IsTensorLiouvilleExistsPred10 A) : A ∈ (polynomial_rings_eq_lem_2 g r).normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun B u => by
  obtain ⟨u, v⟩ := (submodule_iff_lem_34 a).1 u
  refine (submodule_iff_lem_34 a).2 ⟨((matrix_linear_iff_lem_710 a (𝔥 := ⊤)).1 (LieSubalgebra.lie_mem _ ((matrix_linear_iff_lem_710 a).2 ⟨h, trivial⟩) ((matrix_linear_iff_lem_710 a).2 ⟨u, trivial⟩))).1, ?_⟩
  rw [matrix_linear_eq_lem_4242 a h u, v, lie_zero]
theorem matrix_linear_eq_lem_2588 (h : T ∈ absDef_574 g r) : OptimalSubvarieties.ArtinGaloisNs1668 (polynomial_rings_eq_lem_2 g r) T :=
  let k := (a.l.val_fld_3830 g r).2.2 T h
  (k.2.2.2.1 _ fun _ u => ((submodule_iff_lem_34 a).1 u).1).2 fun A u => matrix_linear_mem_lem_2234 a (k.1.2.1 A u)
theorem matrix_linear_mem_lem_550 : IsConvexMeasureLtPred g r ∈ polynomial_rings_eq_lem_2 g r :=
  (submodule_iff_lem_34 a).2 ⟨(polynomial_rings_ne_zero_lem_164 a).2 ⟨1, 0, 0, 0, by simp [PolynomialRingsNs660], isSymm_zero, rfl⟩, matrix_linear_eq_lem_12902 a _ _ _ _⟩
theorem matrix_linear_iff_lem_1236 (p : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : submoduleAbsDef_2 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) = submoduleAbsDef_2 𝔩 ∧ core_arithmetic_eq_lem_192 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) = core_arithmetic_eq_lem_192 𝔩 := by
  have : ∀ v S, linearRecurrenceDef 0 0 v S ∈ 𝔩 ⊓ polynomial_rings_eq_lem_2 g r ↔ linearRecurrenceDef 0 0 v S ∈ 𝔩 := fun v S => ⟨fun u => u.1, fun u => ⟨u, (submodule_iff_lem_34 a).2 ⟨p _ u, matrix_linear_eq_lem_12902 a _ _ _ _⟩⟩⟩
  simp only [submoduleAbsDef_2, core_arithmetic_eq_lem_192, this, and_self]
theorem matrix_linear_le_lem_2004 : tensorLiouvilleDef_20 𝔩 ≤ mvpoly_poly_coeff_ne_zero_lem 𝔩 := LieSubalgebra.lieSpan_mono fun _ u => ⟨_, u, matrix_linear_eq_lem_12902 a _ _ _ _⟩
theorem matrix_linear_le_lem_1710 : mvpoly_poly_coeff_ne_zero_lem (matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥) ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨A, u, rfl⟩; exact ((matrix_linear_iff_lem_710 a).1 u).2)
theorem matrix_linear_eq_lem_8054 (h : IsMatrixMatrixEqZeroPred2 𝔥) : tensorLiouvilleDef_20 (matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥) = 𝔥 := le_antisymm ((matrix_linear_le_lem_2004 a).trans (matrix_linear_le_lem_1710 a)) fun b u => LieSubalgebra.subset_lieSpan
  ((matrix_linear_iff_lem_710 a).2 ⟨(polynomial_rings_ne_zero_lem_164 a).2 ⟨0, b, 0, 0, h b u, isSymm_zero, rfl⟩, by rwa [matrix_linear_eq_lem_12902 a]⟩)
theorem matrix_linear_mem_lem_2554 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (h' : OptimalSubvarieties.ArtinGaloisNs1668 𝔨 T) : OptimalSubvarieties.ArtinGaloisNs1668 (𝔩 ⊓ 𝔨) T := ((a.l.val_fld_546 g r 𝔩 T h).2.2.2.1 𝔨 h').1
theorem matrix_linear_eq_lem_2838 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (w : IsConvexMeasureLtPred g r ∈ 𝔩.normalizer) :
    MatrixLinearNs2372.ArtinGaloisNs1668 (tensorLiouvilleDef_20 𝔩) (tau_2 T) ∧ OptimalSubvarieties.finrankDef_12 𝔩 T = OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) T + MatrixLinearNs2372.finrankDef_12 (tensorLiouvilleDef_20 𝔩) (tau_2 T) := by
  obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := a.l.val_fld_4914 g r T h.1
  obtain ⟨t, -, -, k⟩ := linear_recurrence_eq_lem_500 𝔩 h.2.1 w
  have n := matrix_linear_mem_lem_2554 a h (matrix_linear_eq_lem_2588 a h.1)
  have e := ((linear_recurrence_eq_lem_500 _ n.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun B u =>
    ⟨(LieSubalgebra.mem_normalizer_iff _ _).1 w B u.1, LieSubalgebra.lie_mem _ (matrix_linear_mem_lem_550 a) u.2⟩)).2.2.2 n).2.2
  have z : tensorLiouvilleDef_20 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) = ⊥ := le_bot_iff.1 ((matrix_linear_le_lem_2004 a).trans ((matrix_linear_le_lem_2196 (inf_le_right.trans (det_card_zmod_ne_zero_lem a))).trans (matrix_linear_le_lem_1710 a)))
  rw [z, matrix_linear_eq_zero_lem_1610, (matrix_linear_iff_lem_1236 a h.2.1).1, (matrix_linear_iff_lem_1236 a h.2.1).2] at e
  have := (k h).2.2
  exact ⟨((linear_recurrence_eq_lem_486 _ _ _ t).2.1 (k h).1).1, by omega⟩
theorem matrix_linear_iff_lem_226 (s : IsMatrixMatrixEqZeroPred2 𝔥) (h : T ∈ absDef_574 g r) : (OptimalSubvarieties.ConvexMeasureNs1540 (matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥) T ↔ MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T)) ∧
    (OptimalSubvarieties.ArtinGaloisNs1668 (matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥) T → ∀ T' ∈ absDef_574 g r, T' ∈ OptimalSubvarieties.submoduleAbsDef (matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥) T ↔ tau_2 T' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔥 (tau_2 T)) := by
  have q : ∀ 𝔩 : MatrixLinearNs2372.Lie (g + r), (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → polynomial_rings_eq_lem_2 g r ≤ 𝔩 → ∀ T ∈ absDef_574 g r,
      (OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T ↔ MatrixLinearNs2372.ConvexMeasureNs1540 (tensorLiouvilleDef_20 𝔩) (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 (polynomial_rings_eq_lem_2 g r)) ∧ matrixLinearDef_1370 T ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 (polynomial_rings_eq_lem_2 g r))) ∧ (OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T → OptimalSubvarieties.submoduleAbsDef 𝔩 T =
        {T' ∈ absDef_574 g r | tau_2 T' ∈ MatrixLinearNs2372.submoduleAbsDef (tensorLiouvilleDef_20 𝔩) (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T' - polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 (polynomial_rings_eq_lem_2 g r)) ∧ matrixLinearDef_1370 T' - matrixLinearDef_1370 T ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 (polynomial_rings_eq_lem_2 g r))}) := by
    intro 𝔩 p s T h
    obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := a.l.val_fld_4914 g r T h
    obtain ⟨t, -, e, k⟩ := linear_recurrence_eq_lem_500 𝔩 p (𝔩.le_normalizer (s (matrix_linear_mem_lem_550 a)))
    rw [← inf_eq_right.2 s, (matrix_linear_iff_lem_1236 a p).1, (matrix_linear_iff_lem_1236 a p).2, ← (linear_recurrence_eq_lem_486 _ _ _ t).1, ← e (s (matrix_linear_mem_lem_550 a))]
    exact ⟨Iff.rfl, fun n => (k n).2.1⟩
  obtain ⟨𝔭, p, v⟩ := (a.l.val_fld_3830 g r).2.1
  have v' := fun T h => ((q 𝔭 (fun A => (p A).1) (fun A u => (p A).2 ((submodule_iff_lem_34 a).1 u).1) T h).1.1 (v T h).1).2
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := q (matrix_linear_mem_of_mvpoly_poly_lem_134 r 𝔥) (fun A u => ((matrix_linear_iff_lem_710 a).1 u).1) (det_card_zmod_ne_zero_lem a) T h
  rw [matrix_linear_eq_lem_8054 a s] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  refine ⟨witt_subspace_eq_lem_336.trans (and_iff_left (v' T h)), fun n T' h' => ?_⟩
  rw [core_arithmetic_exists_lem_182 n]
  exact ⟨fun u => u.2.1, fun u => ⟨h', u, sub_mem (v' T' h').1 (v' T h).1, sub_mem (v' T' h').2 (v' T h).2⟩⟩
theorem matrix_linear_mem_lem_798 (h : T ∈ absDef_574 g r) (h' : T' ∈ absDef_574 g r) (e : tau_2 T' = tau_2 T) : T' ∈ OptimalSubvarieties.submoduleAbsDef (polynomial_rings_eq_lem_2 g r) T := by
  have n := matrix_linear_eq_lem_2588 a h
  rw [schemes_curves_eq_lem_1568] at n ⊢
  exact ((matrix_linear_iff_lem_226 a (fun b u => by simp [(LieSubalgebra.mem_bot _).1 u, PolynomialRingsNs660]) h).2 n T' h').2 ⟨h'.2, by simp [e]⟩
theorem matrix_linear_le_lem_1010 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) : MatrixLinearNs2372.ArtinGaloisNs1668 (mvpoly_poly_coeff_ne_zero_lem 𝔩) (tau_2 T) ∧ OptimalSubvarieties.finrankDef_12 𝔩 T = OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) T + MatrixLinearNs2372.finrankDef_12 (mvpoly_poly_coeff_ne_zero_lem 𝔩) (tau_2 T) ∧
    ∀ T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T, tau_2 T' ∈ MatrixLinearNs2372.submoduleAbsDef (mvpoly_poly_coeff_ne_zero_lem 𝔩) (tau_2 T) := by
  have s := matrix_linear_eq_lem_8084 a h.2.1
  obtain ⟨n, e⟩ := ((a.l.val_fld_546 g r _ T (matrix_linear_eq_lem_2588 a h.1)).2.2.2.1 𝔩 h).2.2.2.2 fun A u => matrix_linear_mem_lem_2234 a (h.2.1 A u)
  rw [matrix_linear_eq_lem_3176 a h.2.1] at n e
  obtain ⟨n', e'⟩ := matrix_linear_eq_lem_2838 a n (LieSubalgebra.le_normalizer _ (det_card_zmod_ne_zero_lem a (matrix_linear_mem_lem_550 a)))
  rw [matrix_linear_eq_lem_8054 a s] at n' e'
  rw [inf_eq_right.2 (det_card_zmod_ne_zero_lem a)] at e'
  rw [inf_comm] at e
  exact ⟨n', by omega, fun T' u => ((matrix_linear_iff_lem_226 a s h.1).2 n T' u.1).1 (OptimalSubvarieties.submodule_exists_lem_20 (witt_subspace_le_of_fin_place_lem_118 a h.2.1) T u)⟩
theorem matrix_linear_le_lem_330 (p : ∀ A ∈ subsetEqualIndicator g 𝔲, IsTensorLiouvilleExistsPred10 A) : subsetEqualIndicator g 𝔲 ≤ polynomial_rings_eq_lem_2 g r ∧ OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 := by
  have k := (a.l.val_fld_388 g r).2.2.1 𝔲
  refine ⟨fun A u => (submodule_iff_lem_34 a).2 ⟨p A u, ?_⟩, fun S u => ?_⟩
  · obtain ⟨S, -, rfl⟩ := (k A).1 u
    exact matrix_linear_eq_lem_12902 a _ _ _ _
  · obtain ⟨c, b, v, S', -, s, e⟩ := (polynomial_rings_ne_zero_lem_164 a).1 (p _ ((k _).2 ⟨S, u, rfl⟩))
    rwa [(((a.l.val_fld_388 g r).1 ℚ _ _ c _ _ _ _ _ _).2.1.1 e).2.2.2]
theorem matrix_linear_eq_lem_11160 (s : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (h : T ∈ absDef_574 g r) : mvpoly_poly_coeff_ne_zero_lem (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) = MatrixLinearNs2372.submoduleDef_14 (tau_2 T) := by
  obtain ⟨-, k, -, -, -, k'⟩ := (a.l.val_fld_3830 g r).2.2 T h
  obtain ⟨m, n, -⟩ := k' 𝔲 s
  obtain ⟨l, l'⟩ := (a.G.f.val_fld_4196 g).2.2.2.2 (tau_2 T) h.2
  exact le_antisymm ((matrix_linear_le_lem_2196 (sup_le (k _ ((matrix_linear_iff_lem_226 a l.2.1 h).1.2 l).2.2) ((matrix_linear_le_lem_330 a n.2.1).1.trans (det_card_zmod_ne_zero_lem a)))).trans (matrix_linear_le_lem_1710 a))
    (l' _ ((matrix_linear_iff_lem_226 a (matrix_linear_eq_lem_8084 a m.2.1) h).1.1 (m.up (witt_subspace_le_of_fin_place_lem_118 a m.2.1) fun A u => ((matrix_linear_iff_lem_710 a).1 u).1)).2.2)
theorem lift (h : T ∈ absDef_574 g r) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    ∃ T', tau_2 T' = τ ∧ ∀ 𝔩, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T → τ ∈ MatrixLinearNs2372.submoduleAbsDef (mvpoly_poly_coeff_ne_zero_lem 𝔩) (tau_2 T) → T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T := by
  obtain ⟨v, s, IsMatrixSumEqPred2, w⟩ := (a.l.val_fld_4914 g r T h).1
  obtain ⟨g1, -, g2⟩ := (a.l.val_fld_346 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.val_fld_1226 g r
  have q : OptimalSubvarieties.IsMatrixLinearMemPred2 (OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 v s) := (g1 _).2 ⟨1, one_mem _, v, s, IsMatrixSumEqPred2, rfl⟩
  have pc : ∀ A, IsTensorLiouvilleExistsPred10 A → artin_galois_mem_lem_1100 (OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 v s * A * (OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 v s)⁻¹) = artin_galois_mem_lem_1100 A := fun A u => by
    obtain ⟨c, b, v', S, u', -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 a).1 u
    rw [(g2 1 (one_mem _) v s).2.2 c b v' S u', mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det q.1), matrix_linear_eq_lem_12902 a,
      matrix_linear_eq_lem_12902 a, inv_one, mul_one, one_mul]
  have ta : ∀ X ∈ absDef_574 g r, tau_2 (artinGaloisDef_1512 (OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 v s) X) = tau_2 X := fun X u => by
    have m := ((a.l.val_fld_5166 g r X u).2.2.2 _ q).1
    have e := (c2 (tau_2 X) u.2 (polynomial_rings_eq_lem_2610 X) _ (c1 X u).2.1).2.2.2.2 1 (one_mem _) v s IsMatrixSumEqPred2
    rw [show OptimalSubvarieties.IsConvexMeasureExistsPred2 _ _ _ = X from (c1 X u).1, ((a.G.f.val_fld_4024 g).2.2.1 _).1] at e
    rw [e]
    ext i j
    simp [tau_2, OptimalSubvarieties.IsConvexMeasureExistsPred2]
  generalize OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 v s = α at q pc ta w
  obtain ⟨q', -, -, t⟩ := a.l.val_fld_1450 g r α q
  have d := SymplecticGroup.symplectic_det q.1
  have m := ((a.l.val_fld_5166 g r T h).2.2.2 _ q).1
  obtain ⟨m', e1, e2, matrix_linear_eq_lem_9940, -⟩ := c2 τ hτ (polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 α T)) _ (c1 _ m).2.1
  obtain ⟨m'', -, mu⟩ := (a.l.val_fld_5166 g r _ m').2.2.2 _ q'
  refine ⟨_, by rw [← ta _ m'', ← mu α q, mul_nonsing_inv _ d, ((a.G.f.val_fld_4024 _).2.2.1 _).1, e1], fun 𝔩 n u => ?_⟩
  obtain ⟨h_step_hyp_27536, c⟩ := (a.G.f.val_fld_6048 _ α q.1).1 𝔩
  obtain ⟨t1, -, t2, -⟩ := (t 𝔩 h_step_hyp_27536 c).2.2 T h
  have n' := t1 n
  have w' := (((a.l.val_fld_3830 g r).2.2 _ m).2.2.2.1 h_step_hyp_27536 n'.2.1).1 n' w
  obtain ⟨n0, d0⟩ := matrix_linear_eq_lem_2838 a n' w'
  obtain ⟨n1, d1, -⟩ := matrix_linear_le_lem_1010 a n'
  have mvpolyPolyDef_182 : ∀ {𝔞 𝔟 : MatrixLinearNs2372.Lie g} τ, 𝔞 ≤ 𝔟 → MatrixLinearNs2372.submoduleAbsDef 𝔞 τ ⊆ MatrixLinearNs2372.submoduleAbsDef 𝔟 τ := fun τ s _ u => ⟨u.1, Submodule.span_mono (Set.image_mono s) u.2⟩
  have e := (((a.G.f.val_fld_1554 g _ _ n0).2.2.2.1 _ n1).2 (mvpolyPolyDef_182 _ (matrix_linear_le_lem_2004 a))).2 (by omega)
  have : OptimalSubvarieties.IsConvexMeasureExistsPred2 τ (polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 α T)) (matrixLinearDef_1370 (artinGaloisDef_1512 α T)) ∈ OptimalSubvarieties.submoduleAbsDef h_step_hyp_27536 (artinGaloisDef_1512 α T) := by
    rw [(((a.l.val_fld_4914 g r _ m).2.2.1 h_step_hyp_27536 n'.2.1 w').2.2.2 n').2.1, e, ta T h]
    refine ⟨m', e1.symm ▸ mvpolyPolyDef_182 _ (LieSubalgebra.lieSpan_mono ?_) u, by simp [e2], by simp [matrix_linear_eq_lem_9940]⟩
    rintro _ ⟨A, s, rfl⟩
    exact ⟨_, (c A).1 s, pc A (n.2.1 A s)⟩
  obtain ⟨X, u, e⟩ := t2.ge this
  rwa [← e, ← ((a.l.val_fld_5166 g r X u.1).2.2.2 _ q).2.2 _ q', nonsing_inv_mul _ d, ((a.G.f.val_fld_4024 _).2.2.1 _).1]
theorem matrix_linear_eq_lem_10130 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (w : T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T) (u : subsetEqualIndicator g 𝔲 ≤ 𝔩) (u' : subsetEqualIndicator g h_step_hyp_2372 ≤ 𝔩) :
    OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 h_step_hyp_2372 T') T' + OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T + OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 h_step_hyp_2372 T') T' := by
  obtain ⟨h', e, m⟩ := (a.l.val_fld_546 g r 𝔩 T h).2.1 T' w
  have k : ∀ 𝔲 T, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T → subsetEqualIndicator g 𝔲 ≤ 𝔩 → OptimalSubvarieties.ConvexMeasureNs1540 (𝔩 ⊔ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T ∧
      OptimalSubvarieties.finrankDef_12 (𝔩 ⊔ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T + OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T = OptimalSubvarieties.finrankDef_12 𝔩 T + OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T := fun 𝔲 T h u => by
    obtain ⟨-, -, -, k, -, k'⟩ := (a.l.val_fld_3830 g r).2.2 T h.1
    have m := (k' 𝔲 (matrix_linear_le_lem_330 a fun A s => h.2.1 A (u s)).2).1
    have := ((a.l.val_fld_546 g r 𝔩 T h).2.2.2.1 _ (m.matrix_linear_prop_lem_2132 a.l)).2.2.2.2 (sup_le ((k 𝔩 h.2.1).1 h) (u.trans 𝔩.le_normalizer))
    exact ⟨m.up le_sup_right this.1.2.1, this.2⟩
  obtain ⟨b, linear_recurrence_eq_lem_486⟩ := k 𝔲 T h u
  obtain ⟨b', linear_recurrence_eq_lem_500⟩ := k h_step_hyp_2372 T' h' u'
  have c := b.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 le_sup_left _ w)
  have c' := b'.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 le_sup_left _ (e.ge (OptimalSubvarieties.matrix_linear_mem_lem_1500 𝔩 h.1)))
  rw [show 𝔩 ⊔ OptimalSubvarieties.tensorLiouvilleDef_70 h_step_hyp_2372 T' = 𝔩 ⊔ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T from le_antisymm (sup_le le_sup_left (sup_le (c.matrix_linear_le_lem_1848 a.l) (u'.trans le_sup_left)))
    (sup_le le_sup_left (sup_le (c'.matrix_linear_le_lem_1848 a.l) (u.trans le_sup_left))), b.submodule_mem_lem_382 a.l c] at linear_recurrence_eq_lem_500
  omega
end

section
open MatrixLinearNs2372 (ArtinGaloisNs1088)
open OptimalSubvarieties (IsTensorLiouvilleExistsPred10 tau_2 absDef_574 subsetEqualIndicator)
open CoreArithmeticNs3622
variable {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔩 𝔨 : MatrixLinearNs2372.Lie (g + r)} {T T' : ArtinGaloisNs1088 (g + r)} {𝔲 h_step_hyp_2372 : OptimalSubvarieties.Sub r} {l k : B.L r} {x z : B.P r}
def matrix_det_eq_lem (B : CoreArithmeticNs3622 g) (𝔩 : MatrixLinearNs2372.Lie (g + r)) : MatrixLinearNs1520 B.CoreArithmeticNs3580.n := (mvpoly_poly_coeff_ne_zero_lem 𝔩).toSubmodule.comap B.ρ
def mvpoly_poly_le_of_submodule_lem (l : B.L r) : MatrixLinearNs1520 B.E.n := l.2 ⊓ matrixLinearDef_962 (B.e ∘ .inl) (matrix_det_eq_lem B l.1)
theorem matrix_linear_le_lem_552 (h : 𝔩 ≤ 𝔨) : matrix_det_eq_lem B 𝔩 ≤ matrix_det_eq_lem B 𝔨 := fun _ u => matrix_linear_le_lem_2196 h u
theorem matrix_linear_le_lem_2302 (h : l ≤ k) : mvpoly_poly_le_of_submodule_lem l ≤ mvpoly_poly_le_of_submodule_lem k := inf_le_inf h.2 fun _ u => matrix_linear_le_lem_552 h.1 u
theorem coreArithmeticDef_2308 : B.IsMatrixLinearLePred x ∘ (B.e ∘ .inl) = B.π (tau_2 x.1) := tensorLiouvilleDef_136 _ _
theorem convex_measure_mem_lem_408 (h : T ∈ absDef_574 g r) : B.π (tau_2 T) ∈ B.CoreArithmeticNs3580.X := B.sum_prod_eq_lem_184.2.2.2.2.1.mapsTo h.2
theorem matrix_linear_mem_lem_328 (h : x ∈ B.X r) : B.IsMatrixLinearLePred x ∈ B.E.X := (B.card_prod_le_lem_40.2.1 _ _).2 ⟨convex_measure_mem_lem_408 h.1, h.2⟩
theorem matrix_linear_mem_lem_1662 (h : x.1 ∈ absDef_574 g r) (h' : B.IsMatrixLinearLePred x ∈ B.E.X) : x ∈ B.X r := ⟨h, ((B.card_prod_le_lem_40.2.1 _ _).1 h').2⟩
variable (a : CoreArithmeticStruct268)
include a
theorem submodule_mem_lem_382 (p : ∀ A ∈ l.1, IsTensorLiouvilleExistsPred10 A) : finrankDef_12 l x = OptimalSubvarieties.finrankDef_12 (l.1 ⊓ polynomial_rings_eq_lem_2 g r) x.1 + B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem l) (B.IsMatrixLinearLePred x) := by
  rw [finrankDef_12, mvpoly_poly_le_of_submodule_lem, ← Submodule.span_eq (matrixLinearDef_962 _ _)]
  exact congrArg (fun S => _ + B.E.finrankDef_12 (l.2 ⊓ Submodule.span ℚ S) (B.IsMatrixLinearLePred x)) (Set.ext fun _ => (matrix_linear_iff_lem_1106 a p).symm)
theorem matrix_linear_eq_lem_7320 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (w : T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T) : OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) T' = OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) T := by
  obtain ⟨h', -, m⟩ := (a.l.val_fld_546 g r 𝔩 T h).2.1 T' w
  obtain ⟨n, e, s⟩ := matrix_linear_le_lem_1010 a h
  have e' := (matrix_linear_le_lem_1010 a h').2.1
  have := ((a.G.f.val_fld_1554 g _ _ n).2.1 _ (s T' w)).2.2
  omega
theorem matrix_linear_eq_lem_9732 (s : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (h : T ∈ absDef_574 g r) : OptimalSubvarieties.ConvexMeasureNs1540 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T := (((a.l.val_fld_3830 g r).2.2 T h).2.2.2.2.2 𝔲 s).1
theorem matrix_linear_eq_lem_10312 (h : ArtinGaloisNs1668 l x) (h' : ArtinGaloisNs1668 k x) : ArtinGaloisNs1668 (l ⊓ k) x ∧ submoduleAbsDef (l ⊓ k) x = submoduleAbsDef l x ∩ submoduleAbsDef k x := by
  obtain ⟨n, e, -⟩ := (a.l.val_fld_546 g r _ _ h.1).2.2.2.1 _ h'.1
  exact ⟨⟨n, matrix_linear_mem_lem_2098 h.2 h'.2⟩, Set.ext fun z => ⟨fun u => ⟨⟨(e.le u.1).1, submodule_exists_lem_20 inf_le_left u.2⟩, (e.le u.1).2,
    submodule_exists_lem_20 inf_le_right u.2⟩, fun u => ⟨e.ge ⟨u.1.1, u.2.1⟩, u.1.2.1, submodule_eq_lem_226.ge ⟨u.1.2.2, u.2.2.2⟩⟩⟩⟩
variable (d : IsAbsIffPred12)
include d
theorem matrix_linear_mem_lem_70 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) : B.CoreArithmeticNs3580.ArtinGaloisNs1668 (matrix_det_eq_lem B 𝔩) (B.π (tau_2 T)) ∧
    OptimalSubvarieties.finrankDef_12 𝔩 T = OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) T + B.CoreArithmeticNs3580.finrankDef_12 (matrix_det_eq_lem B 𝔩) (B.π (tau_2 T)) ∧
    ∀ T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T, B.π (tau_2 T') ∈ B.CoreArithmeticNs3580.submoduleAbsDef (matrix_det_eq_lem B 𝔩) (B.π (tau_2 T)) := by
  obtain ⟨n, e, s⟩ := matrix_linear_le_lem_1010 a h
  obtain ⟨d1, d2, d3⟩ := ((d g _ _ _ B.sum_prod_eq_lem_184).2 _ n.1).2 _ n.2.1
  exact ⟨d1.1 n, e.trans (congrArg _ d3), fun T' u => d2.le ⟨_, s T' u, rfl⟩⟩
theorem matrix_linear_exists_lem_1048 (s : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (h : T ∈ absDef_574 g r) : matrix_det_eq_lem B (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) = B.CoreArithmeticNs3580.submoduleDef_14 (B.π (tau_2 T)) := by
  rw [matrix_det_eq_lem, matrix_linear_eq_lem_11160 a s h, ((d g _ _ _ B.sum_prod_eq_lem_184).2 (tau_2 T) h.2).1]
theorem matrix_linear_exists_lem_290 (h : T ∈ absDef_574 g r) {y} (hy : y ∈ B.CoreArithmeticNs3580.X) :
    ∃ T', B.π (tau_2 T') = y ∧ ∀ 𝔩, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T → y ∈ B.CoreArithmeticNs3580.submoduleAbsDef (matrix_det_eq_lem B 𝔩) (B.π (tau_2 T)) → T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T := by
  obtain ⟨τ, s, rfl⟩ := B.sum_prod_eq_lem_184.2.2.2.2.1.surjOn hy
  obtain ⟨T', rfl, k⟩ := lift a h s
  refine ⟨T', rfl, fun 𝔩 n u => k 𝔩 n ?_⟩
  obtain ⟨τ, v, e⟩ := (((d g _ _ _ B.sum_prod_eq_lem_184).2 (tau_2 T) h.2).2 _ (matrix_linear_eq_lem_8084 a n.2.1)).2.1.ge u
  rwa [← B.sum_prod_eq_lem_184.2.2.2.2.1.injOn v.1 s e]
theorem matrix_linear_exists_lem_1524 (h : ArtinGaloisNs1668 l x) : B.E.ArtinGaloisNs1668 (mvpoly_poly_le_of_submodule_lem l) (B.IsMatrixLinearLePred x) ∧ (∀ z ∈ submoduleAbsDef l x, B.IsMatrixLinearLePred z ∈ B.E.submoduleAbsDef (mvpoly_poly_le_of_submodule_lem l) (B.IsMatrixLinearLePred x)) ∧
    ∀ y ∈ B.E.submoduleAbsDef (mvpoly_poly_le_of_submodule_lem l) (B.IsMatrixLinearLePred x), ∃ z ∈ submoduleAbsDef l x, B.IsMatrixLinearLePred z = y := by
  obtain ⟨n, -, s⟩ := matrix_linear_mem_lem_70 (B := B) a d h.1
  refine ⟨matrix_linear_mem_lem_2098 h.2 ((matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).matrix_linear_prop_lem_2132 h.2.1 (by rwa [coreArithmeticDef_2308])), fun z u => ⟨u.2.1, submodule_eq_lem_226.ge ⟨u.2.2, matrix_linear_iff_lem_1224.2 ?_⟩⟩, fun y u => ?_⟩
  · rw [Pi.sub_comp, coreArithmeticDef_2308, coreArithmeticDef_2308]; exact (s _ u.1).2
  · obtain ⟨y, y', rfl⟩ := abs_exists_lem_418 B.e y
    have v := ((B.card_prod_le_lem_40.2.1 _ _).1 u.1).1
    obtain ⟨T', rfl, k⟩ := matrix_linear_exists_lem_290 a d h.1.1 v
    have w := matrix_linear_iff_lem_1224.1 (submodule_eq_lem_226.le u.2).2
    rw [Pi.sub_comp, coreArithmeticDef_2308, tensorLiouvilleDef_136] at w
    exact ⟨(T', y'), ⟨k _ h.1 ⟨v, w⟩, submodule_exists_lem_20 inf_le_left u⟩, rfl⟩
theorem matrix_linear_eq_lem_10394 (s : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (h : x ∈ B.X r) : finrankDef_12 (tensorLiouvilleDef_70 𝔲 x) x = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 x.1 ⊓ polynomial_rings_eq_lem_2 g r) x.1 + B.E.sd (B.IsMatrixLinearLePred x) := by
  have := (matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).submoduleDef_14 (y := B.IsMatrixLinearLePred x) (coreArithmeticDef_2308 (x := x) ▸ convex_measure_mem_lem_408 h.1)
  rw [coreArithmeticDef_2308, ← matrix_linear_exists_lem_1048 a d s h.1] at this
  rw [submodule_mem_lem_382 a (matrix_linear_eq_lem_9732 a s h.1).2.1, show mvpoly_poly_le_of_submodule_lem (tensorLiouvilleDef_70 𝔲 x) = B.E.submoduleDef_14 (B.IsMatrixLinearLePred x) from inf_eq_left.2 this]
  rfl
variable (y : CoreArithmeticStruct38)
include y
theorem matrix_linear_eq_lem_4474 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (h' : OptimalSubvarieties.ArtinGaloisNs1668 𝔨 T) :
    B.CoreArithmeticNs3580.finrankDef_12 (matrix_det_eq_lem B (𝔩 ⊓ 𝔨)) (B.π (tau_2 T)) = B.CoreArithmeticNs3580.finrankDef_12 (matrix_det_eq_lem B 𝔩 ⊓ matrix_det_eq_lem B 𝔨) (B.π (tau_2 T)) := by
  obtain ⟨n, e, -⟩ := (a.l.val_fld_546 g r _ _ h).2.2.2.1 _ h'
  obtain ⟨n', -, s⟩ := matrix_linear_mem_lem_70 (B := B) a d n
  refine le_antisymm (finrank_submodule_le_lem_6 (le_inf (matrix_linear_le_lem_552 inf_le_left) (matrix_linear_le_lem_552 inf_le_right)))
    ((y.val_fld_3436 _ _ _ (matrix_linear_mem_lem_2098 (matrix_linear_mem_lem_70 a d h).1 (matrix_linear_mem_lem_70 a d h').1)).2.1 _ n' fun v u => ?_).1
  obtain ⟨T', rfl, k⟩ := matrix_linear_exists_lem_290 a d h.1 u.1
  exact s T' (e.ge ⟨k _ h (submodule_exists_lem_20 inf_le_left u), k _ h' (submodule_exists_lem_20 inf_le_right u)⟩)
theorem matrix_linear_eq_lem_8960 (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (s : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) : OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T ⊓ polynomial_rings_eq_lem_2 g r) T + B.CoreArithmeticNs3580.sd (B.π (tau_2 T)) ∧
    OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T = OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T ⊓ polynomial_rings_eq_lem_2 g r) T + B.CoreArithmeticNs3580.finrankDef_12 (matrix_det_eq_lem B 𝔩 ⊓ B.CoreArithmeticNs3580.submoduleDef_14 (B.π (tau_2 T))) (B.π (tau_2 T)) := by
  have m := (matrix_linear_eq_lem_9732 a s h.1).matrix_linear_prop_lem_2132 a.l
  rw [PolynomialRingsNs280.sd, ← matrix_linear_exists_lem_1048 a d s h.1, ← matrix_linear_eq_lem_4474 a d y h m]
  exact ⟨(matrix_linear_mem_lem_70 a d m).2.1, (matrix_linear_mem_lem_70 a d (matrix_linear_mem_lem_2554 a h m)).2.1⟩
theorem matrix_linear_eq_lem_1074 (B : CoreArithmeticNs3622 g) (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) (w : T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T) (u : subsetEqualIndicator g 𝔲 ≤ 𝔩) (u' : subsetEqualIndicator g h_step_hyp_2372 ≤ 𝔩) :
    OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 h_step_hyp_2372 T' ⊓ polynomial_rings_eq_lem_2 g r) T' + OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T ⊓ polynomial_rings_eq_lem_2 g r) T =
      OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T ⊓ polynomial_rings_eq_lem_2 g r) T + OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 h_step_hyp_2372 T' ⊓ polynomial_rings_eq_lem_2 g r) T' := by
  obtain ⟨n, -, s⟩ := matrix_linear_mem_lem_70 (B := B) a d h
  have e1 := matrix_linear_eq_lem_10130 a h w u u'
  have e2 := matrix_linear_eq_lem_2740 y n (s T' w)
  have matrix_linear_eq_lem_9940 := matrix_linear_eq_lem_8960 (B := B) a d y h (matrix_linear_le_lem_330 a fun A v => h.2.1 A (u v)).2
  have matrix_linear_eq_lem_662 := matrix_linear_eq_lem_8960 (B := B) a d y ((a.l.val_fld_546 g r 𝔩 T h).2.1 T' w).1 (matrix_linear_le_lem_330 a fun A v => h.2.1 A (u' v)).2
  omega
end
open CoreArithmeticNs3622

theorem matrix_linear_eq_lem_12872 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) : IsFinrankIffPred4 := fun g r B => by
  refine ⟨fun 𝔲 s x h => ?_, fun l x => ⟨fun h => ⟨⟨h.1.matrix_linear_prop_lem_2132 a.l, abelian_heights_eq_lem_404 h.2⟩, fun z => and_congr h.1.artin_galois_iff_lem_678
    ⟨fun u => ⟨u.1, h.2.2.1, by simpa using add_mem u.2 h.2.2.2⟩, fun u => ⟨u.1, sub_mem u.2.2 h.2.2.2⟩⟩⟩, fun h =>
    ⟨⟨OptimalSubvarieties.matrix_linear_mem_lem_1500 _ h.1.1, h.2.1, by simp⟩, fun z u => matrix_linear_mem_lem_1662 u.1.1 u.2.1, fun z u => ?_, fun k h' => ?_⟩⟩⟩
  · obtain ⟨m, n, e, -⟩ := ((a.l.val_fld_3830 g r).2.2 _ h.1).2.2.2.2.2 𝔲 s
    refine ⟨⟨m, matrix_linear_eq_lem_13516 (matrix_linear_mem_lem_328 h)⟩, ⟨n, submodule_eq_zero_lem_40 (matrix_linear_mem_lem_328 h)⟩, ?_, ?_⟩
    · rw [submodule_mem_lem_382 a n.2.1, mvpoly_poly_le_of_submodule_lem, bot_inf_eq, finrank_eq_zero_lem_8, inf_eq_left.2 (matrix_linear_le_lem_330 a n.2.1).1]; exact e
    · rw [matrix_linear_eq_lem_10394 a d s h, (matrix_linear_le_lem_1010 a (m.matrix_linear_prop_lem_2132 a.l)).2.1, matrix_linear_eq_lem_11160 a s h.1, MatrixLinearNs2372.sd]; omega
  · obtain ⟨n, e, -⟩ := (a.l.val_fld_546 g r _ _ h.1).2.1 _ u.1
    obtain ⟨f1, f2, -⟩ := matrix_linear_exists_lem_1524 a d h
    have m := ((y.val_fld_3436 _ _ _ f1).1 _ (f2 z u)).2
    have m' := matrix_linear_eq_lem_7320 a h.1 u.1
    refine ⟨⟨n, ((y.val_fld_3436 _ _ _ h.2).1 _ u.2).1⟩, Set.ext fun w => and_congr (by rw [e]) (and_congr_right fun _ =>
      ⟨fun v => by simpa using add_mem v u.2.2, fun v => by simpa using sub_mem v u.2.2⟩),
      by rw [submodule_mem_lem_382 a h.1.2.1, submodule_mem_lem_382 a h.1.2.1, m, m'], fun 𝔲 v => ?_⟩
    have s := (matrix_linear_le_lem_330 a fun A t => h.1.2.1 A (v t)).2
    rw [matrix_linear_eq_lem_10394 a d s (matrix_linear_mem_lem_1662 u.1.1 u.2.1), matrix_linear_eq_lem_10394 a d s (matrix_linear_mem_lem_1662 h.1.1 h.2.1), submodule_mem_lem_382 a h.1.2.1,
      submodule_mem_lem_382 a (l := l ⊓ tensorLiouvilleDef_70 𝔲 x) fun A t => h.1.2.1 A t.1]
    have e1 : _ + OptimalSubvarieties.finrankDef_12 ((l ⊓ tensorLiouvilleDef_70 𝔲 x).1 ⊓ polynomial_rings_eq_lem_2 g r) x.1 = _ := matrix_linear_eq_lem_1074 a d y B h.1 u.1 v v
    have e2 := matrix_linear_eq_lem_2740 y f1 (f2 z u)
    have matrix_linear_eq_lem_9940 := OptimalSubvarieties.finrank_submodule_le_lem_6 (inf_le_inf_right (polynomial_rings_eq_lem_2 g r) (inf_le_left (a := l.1) (b := OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 z.1))) z.1
    have matrix_linear_eq_lem_662 := finrank_submodule_le_lem_6 (y := B.IsMatrixLinearLePred z) (inf_le_left (a := mvpoly_poly_le_of_submodule_lem l) (b := B.E.submoduleDef_14 (B.IsMatrixLinearLePred z)))
    have matrix_linear_eq_lem_8308 : B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem (l ⊓ tensorLiouvilleDef_70 𝔲 x)) (B.IsMatrixLinearLePred x) ≤ B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem l ⊓ B.E.submoduleDef_14 (B.IsMatrixLinearLePred x)) (B.IsMatrixLinearLePred x) :=
      finrank_submodule_le_lem_6 (le_inf (matrix_linear_le_lem_2302 inf_le_left) fun _ t => t.1.2)
    omega
  · obtain ⟨n, e⟩ := matrix_linear_eq_lem_10312 a h h'
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := matrix_linear_exists_lem_1524 a d h
    obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := matrix_linear_exists_lem_1524 a d n
    have e1 : OptimalSubvarieties.finrankDef_12 ((l ⊓ k).1 ⊓ polynomial_rings_eq_lem_2 g r) x.1 ≤ _ := OptimalSubvarieties.finrank_submodule_le_lem_6 (inf_le_inf_right (polynomial_rings_eq_lem_2 g r) (inf_le_left (a := l.1) (b := k.1))) x.1
    have e2 := finrank_submodule_le_lem_6 (y := B.IsMatrixLinearLePred x) (matrix_linear_le_lem_2302 (inf_le_left (a := l) (b := k)))
    have q : ∀ T, OptimalSubvarieties.ArtinGaloisNs1668 l.1 T → OptimalSubvarieties.ArtinGaloisNs1668 k.1 T → (OptimalSubvarieties.submoduleAbsDef l.1 T ∩ OptimalSubvarieties.submoduleAbsDef (polynomial_rings_eq_lem_2 g r) T ⊆ OptimalSubvarieties.submoduleAbsDef k.1 T ↔
        OptimalSubvarieties.finrankDef_12 (l.1 ⊓ polynomial_rings_eq_lem_2 g r) T ≤ OptimalSubvarieties.finrankDef_12 ((l ⊓ k).1 ⊓ polynomial_rings_eq_lem_2 g r) T) := fun T s t => by
      obtain ⟨s', e, -⟩ := (a.l.val_fld_546 g r _ _ s).2.2.2.1 _ (matrix_linear_eq_lem_2588 a s.1)
      rw [← e, ((a.l.val_fld_546 g r _ _ s').2.2.2.1 _ t).2.2.2.1, inf_right_comm]; rfl
    rw [submodule_mem_lem_382 a h.1.2.1, submodule_mem_lem_382 a n.1.2.1]
    refine ⟨n, e, by omega, fun s => add_le_add ((q _ h.1 h'.1).1 fun T u => (@s (T, x.2) ⟨u.1, ?_⟩).1)
      ((y.val_fld_3436 _ _ _ f1).2.1 _ g1 fun v u => ?_).1, fun s z u => ?_⟩
    · have := ((matrix_linear_mem_lem_70 (B := B) a d (matrix_linear_eq_lem_2588 a h.1.1)).2.2 T u.2).2
      rw [show matrix_det_eq_lem B (polynomial_rings_eq_lem_2 g r) = ⊥ from le_bot_iff.1 fun b t => B.sum_prod_eq_lem_184.1 (((LieSubalgebra.mem_bot _).1
        (matrix_linear_le_lem_1710 a (matrix_linear_le_lem_2196 (det_card_zmod_ne_zero_lem a) t))).trans B.ρ.map_zero.symm), submodule_eq_zero_lem_6] at this
      rw [show B.IsMatrixLinearLePred (T, x.2) = B.IsMatrixLinearLePred x from congrArg (MatrixLinearNs806.card_abs_prod_le_lem B.e · x.2) (sub_eq_zero.1 this)]
      exact ⟨h.2.1, by simp⟩
    · obtain ⟨z, t, rfl⟩ := linear_recurrence_eq_lem_228 v u
      exact g2 z (e.ge ⟨t, s t⟩)
    · have v := (((y.val_fld_3436 _ _ _ g1).2.1 _ f1 (submodule_exists_lem_20 (matrix_linear_le_lem_2302 inf_le_left))).2 (by omega)).ge (f2 z u)
      obtain ⟨w, t, c⟩ := coreArithmeticDef_2204 _ v
      obtain ⟨t1, t2⟩ := e.le t
      obtain ⟨n1, c1, -⟩ := (a.l.val_fld_546 g r _ _ h.1).2.1 _ t1.1
      obtain ⟨polynomial_rings_not_lem_24, c2, -⟩ := (a.l.val_fld_546 g r _ _ h'.1).2.1 _ t2.1
      refine ⟨c2.le ((q _ n1 polynomial_rings_not_lem_24).2 (by rw [matrix_linear_eq_lem_7320 a h.1 t1.1, matrix_linear_eq_lem_7320 a n.1 t.1]; omega) ⟨c1.ge u.1, matrix_linear_mem_lem_798 a t.1.1 u.1.1
        (B.sum_prod_eq_lem_184.2.2.2.2.1.injOn u.1.1.2 t.1.1.2 ?_)⟩), c ▸ t2.2⟩
      exact coreArithmeticDef_2308.symm.trans (c ▸ coreArithmeticDef_2308)

theorem matrix_linear_iff_lem_1096 (a : CoreArithmeticStruct268) (d : IsAbsIffPred12) : IsComplexAnalyticIffPred4 := fun g r B l x k h e => by
  have e' : ∀ w, w ∈ matrixLinearDef_666 k ↔ MatrixLinearNs806.card_abs_prod_le_lem B.e 0 w ∈ matrixLinearDef_666 l.2 := fun w => by
    simp only [matrix_linear_iff_lem_1258, e, matrix_linear_eq_lem_12088, show ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (0 : IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℝ) = 0 from fun φ => funext fun _ => φ.map_zero]
  have n : B.D.ArtinGaloisNs1668 k x.2 := ⟨(matrix_linear_mem_lem_1662 h.1.1 h.2.1).2, fun b u c v => (e _).2 (by
    simpa only [B.card_prod_le_lem_40.1, abs_eq_lem_874, mulVec_zero] using h.2.2.1 _ ((e b).1 u) _ ((e c).1 v)), fun b u => (e' _).2 (by
    simpa only [IsMatrixLinearLePred, B.card_prod_le_lem_40.1, abs_eq_lem_874, mulVec_zero] using matrix_linear_mem_of_submodule_lem_232 h.2.2.2 _ ((e' _).1 (submodule_iff_lem_144 u)))⟩
  obtain ⟨n', m, -⟩ := matrix_linear_mem_lem_70 (B := B) a d h.1
  have := matrix_linear_mem_lem_1292 (W := matrixLinearDef_666 (mvpoly_poly_le_of_submodule_lem l) ⊓ B.E.pp (B.IsMatrixLinearLePred x)) (W₁ := matrixLinearDef_666 (matrix_det_eq_lem B l.1) ⊓ B.CoreArithmeticNs3580.pp (B.π (OptimalSubvarieties.tau_2 x.1))) (W₂ := matrixLinearDef_666 k ⊓ B.D.pp x.2)
    (LinearMap.funLeft ℝ ℝ (B.e ∘ .inl)) (LinearMap.funLeft ℝ ℝ (B.e ∘ .inr))
    (fun w u => ⟨(matrix_linear_iff_lem_1224 (w := w)).1 (submodule_eq_lem_226.le u.1).2, coreArithmeticDef_2308 (x := x) ▸ (matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).pp u.2⟩) fun w u v => ⟨by
      obtain ⟨b, c, rfl⟩ := abs_exists_lem_418 B.e w
      obtain rfl : b = 0 := (tensorLiouvilleDef_136 b c).symm.trans v
      have := (matrix_linear_eq_lem_1284 B.card_prod_le_lem_40).pp u.2
      rw [IsMatrixLinearLePred, tensorLiouvilleDef_94, tensorLiouvilleDef_94] at this
      show MatrixLinearNs806.card_abs_prod_le_lem B.e 0 c ∘ (B.e ∘ .inr) ∈ _
      rw [tensorLiouvilleDef_94]; exact ⟨(e' c).2 (submodule_eq_lem_226.le u.1).1, this⟩, artin_galois_iff_lem_512 v⟩
  rw [finrank_eq_lem_152 (matrix_linear_exists_lem_1524 a d h).1, finrank_eq_lem_152 n', finrank_eq_lem_152 n] at this
  exact ⟨n, by rw [submodule_mem_lem_382 a h.1.2.1]; omega⟩

theorem matrix_linear_eq_lem_5652 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) : IsComplexAnalyticExistsPred72 := fun g r B => by
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := a.l.val_fld_1900 g r
  refine ⟨fun l x h => ?_, fun P c₀ c N p => ?_⟩
  · obtain ⟨N, u⟩ := m1 l.1
    obtain ⟨N', v⟩ := (y.core_arithmetic_le_lem_6338 _ _ _ h.2).1
    exact ⟨max N N', OptimalSubvarieties.convex_measure_eventually_lem_94 u (le_max_left _ _), N', le_max_right _ _, v⟩
  · obtain ⟨𝒩, f, k⟩ := log_sum_prod_exists_lem c N p
    refine ⟨𝒩 ×ˢ ⋃ N' ∈ Set.Iic N, {U | B.E.SchemesCurvesNs30 U N' ∧ ∃ y, B.E.PolynomialRingsNs6 P c y ∧ B.E.ArtinGaloisNs1668 U y},
      f.prod ((Set.finite_Iic N).biUnion fun N' _ => y.find _ P c N' p), fun l x u ⟨s, N', s', t⟩ => ?_⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k l.1 x.1 u.1 s
    refine ⟨fun h => ⟨linear_recurrence_eq_lem_486 h.1, Set.mem_biUnion s' ⟨t, _, u.2.2, abelian_heights_eq_lem_404 h.2⟩⟩, fun h => ?_⟩
    obtain ⟨𝔩, v1, v2, v3, matrix_linear_le_lem_1238⟩ := linear_recurrence_eq_lem_500 h.1
    exact ⟨(𝔩, l.2), ⟨v1, Set.mem_biUnion s' ⟨t, _, u.2.2, h.2⟩⟩, v2, rfl, ⟨v3, h.2⟩, matrix_linear_le_lem_1238⟩

theorem matrix_linear_eq_lem_476 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) : IsFinrankLePred80 := by
  rintro g r B E' e' h l 𝔮 val_fld_1926 𝔲 val_fld_1400 t x ⟨T', y'⟩ s u q ⟨n, w, q', w', p⟩
  change IsPolynomialRingsEqPred490 B.E.n ℝ at y'
  dsimp only at w q' w' p
  have polynomial_rings_not_lem_24 := ((y.val_fld_3436 _ _ _ n.2).1 _ w').1
  have matrix_linear_ne_zero_lem_38 := matrix_linear_eq_zero_lem_570 w'.1 p
  refine ⟨?_, (matrix_linear_eq_lem_2740 y n.2 w').trans (by rw [matrix_linear_ne_zero_lem_38, add_zero]), fun x'' v =>
    matrix_linear_eq_lem_5336 y polynomial_rings_not_lem_24 ⟨v.2.2.2.1.1, by simpa using sub_mem v.2.2.2.1.2 w'.2⟩ p v.2.2.2.2⟩
  have u₁ := s.le.2.2.2.trans inf_le_right
  obtain ⟨c₁, s₁⟩ := matrix_linear_le_lem_330 a fun A v => n.1.2.1 A (u₁ v)
  have s₀ := (matrix_linear_le_lem_330 a fun A v => n.1.2.1 A (u v)).2
  have n1 := ((a.l.val_fld_546 g r _ _ n.1).2.1 _ w).1
  have m := (matrix_linear_eq_lem_9732 a s₀ n.1.1).matrix_linear_prop_lem_2132 a.l
  obtain ⟨p1, -, p2⟩ := matrix_linear_mem_lem_70 (B := B) a d n.1
  have e1 := (a.l.val_fld_3704 g r _ _ _ _ _ _ _ s u q w q').1
  have e2 := matrix_linear_eq_lem_10130 a n.1 w u u₁
  have matrix_linear_eq_lem_9940 : _ + OptimalSubvarieties.finrankDef_12 ((l ⊓ tensorLiouvilleDef_70 𝔲 x).1 ⊓ polynomial_rings_eq_lem_2 g r) x.1 = _ := matrix_linear_eq_lem_1074 a d y B n.1 w u u₁
  have matrix_linear_eq_lem_662 := (matrix_linear_eq_lem_8960 (B := B) a d y n1 s₁).2
  have matrix_linear_eq_lem_8308 : _ ≤ OptimalSubvarieties.finrankDef_12 (l.1 ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 val_fld_1400 T' ⊓ polynomial_rings_eq_lem_2 g r) T' := (((a.l.val_fld_3830 g r).2.2 _ w.1).2.2.2.2.2 _ s₁).2.2.1.ge.trans
    (OptimalSubvarieties.finrank_submodule_le_lem_6 (le_inf (le_inf u₁ le_sup_right) c₁) T')
  have G : B.IsMatrixLinearLePred x ∘ MatrixLinearNs806.card_abs_prod_le_lem e' (B.e ∘ .inl) id = MatrixLinearNs806.card_abs_prod_le_lem e' (B.π (OptimalSubvarieties.tau_2 x.1)) (B.IsMatrixLinearLePred x) := by rw [matrix_linear_eq_lem_12088, coreArithmeticDef_2308]; rfl
  have CoreArithmeticNs3954 := (h.2.1 _ _).2 ⟨p1.1, n.2.1⟩
  have G2 := (h.2.1 _ _).2 ⟨convex_measure_mem_lem_408 w.1, w'.1⟩
  have matrixLinearDef_1292 := fun V => matrix_linear_eq_lem_5074 (V := V) (matrix_linear_eq_zero_lem_380 h (matrix_linear_eq_lem_8366 B.card_prod_le_lem_40)) (matrix_linear_eq_lem_1284 h) (fun i => matrix_linear_exists_lem_1056 i) n.2.1 (G ▸ CoreArithmeticNs3954)
  rw [G] at matrixLinearDef_1292
  have core_arithmetic_eq_lem_18972 := matrix_linear_eq_lem_2740 y (matrix_linear_mem_lem_2098 ((matrix_linear_eq_lem_8366 h).matrix_linear_prop_lem_2132 CoreArithmeticNs3954 (by rwa [tensorLiouvilleDef_136])) ((matrix_linear_eq_lem_1284 h).matrix_linear_prop_lem_2132 CoreArithmeticNs3954 (by rw [tensorLiouvilleDef_94]; exact n.2)))
    ⟨G2, submodule_eq_lem_226.ge ⟨matrix_linear_iff_lem_1224.2 (by rw [Pi.sub_comp, tensorLiouvilleDef_136, tensorLiouvilleDef_136]; exact (p2 _ w).2), matrix_linear_iff_lem_1224.2 (by rw [Pi.sub_comp, tensorLiouvilleDef_94, tensorLiouvilleDef_94]; exact w'.2)⟩⟩
  have h_eq_hyp_5750 : E'.sd (MatrixLinearNs806.card_abs_prod_le_lem e' (B.π (OptimalSubvarieties.tau_2 x.1)) (B.IsMatrixLinearLePred x)) = B.E.sd (B.IsMatrixLinearLePred x) := by
    simpa only [PolynomialRingsNs280.sd, matrixLinearDef_962, Submodule.comap_top, top_inf_eq] using matrixLinearDef_1292 ⊤
  rw [matrixLinearDef_1292, h_eq_hyp_5750, matrix_linear_eq_zero_lem_106 (y := MatrixLinearNs806.card_abs_prod_le_lem e' (B.π (OptimalSubvarieties.tau_2 T')) y') fun v b c => by
    obtain ⟨b, b'⟩ := submodule_eq_lem_226.le b
    have mvpoly_poly_eq_lem_1986 := matrix_linear_iff_lem_1224.1 (matrix_linear_iff_lem_238.2 ((matrix_linear_eq_lem_8366 h).submoduleDef_14 (by rw [tensorLiouvilleDef_136]; exact convex_measure_mem_lem_408 w.1)) b')
    have polynomial_rings_eq_lem_4406 := matrix_linear_iff_lem_1224.1 (matrix_linear_iff_lem_238.2 ((matrix_linear_eq_lem_1284 h).submoduleDef_14 (by rw [tensorLiouvilleDef_94]; exact w'.1)) b')
    have c1 := (matrix_linear_eq_lem_8366 h).pp c
    have c2 := (matrix_linear_eq_lem_1284 h).pp c
    rw [tensorLiouvilleDef_136] at mvpoly_poly_eq_lem_1986 c1
    rw [tensorLiouvilleDef_94] at polynomial_rings_eq_lem_4406 c2
    exact artin_galois_iff_lem_512 (submodule_eq_zero_lem_6.le (finrank_submodule_le_lem_24 (submodule_eq_zero_lem_40 (convex_measure_mem_lem_408 w.1)) (matrix_linear_mem_lem_2098 (matrix_linear_mem_lem_70 a d n1).1 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 (convex_measure_mem_lem_408 w.1)))) bot_le
      (by omega) (submodule_eq_lem_226.ge ⟨matrix_linear_iff_lem_1224.1 (submodule_eq_lem_226.le b).1, mvpoly_poly_eq_lem_1986⟩) c1)) (submodule_eq_zero_lem_6.le (finrank_submodule_le_lem_24 (submodule_eq_zero_lem_40 w'.1)
      (matrix_linear_mem_lem_2098 polynomial_rings_not_lem_24 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 w'.1))) bot_le (by omega) (submodule_eq_lem_226.ge ⟨matrix_linear_iff_lem_1224.1 (submodule_eq_lem_226.le b).2, polynomial_rings_eq_lem_4406⟩) c2)),
    show matrixLinearDef_962 (MatrixLinearNs806.card_abs_prod_le_lem e' (B.e ∘ .inl) id) (matrixLinearDef_962 (e' ∘ .inl) (matrix_det_eq_lem B l.1) ⊓ matrixLinearDef_962 (e' ∘ .inr) l.2) = mvpoly_poly_le_of_submodule_lem l from Submodule.ext fun b => by
      show (b ∘ MatrixLinearNs806.card_abs_prod_le_lem e' (B.e ∘ .inl) id) ∘ (e' ∘ .inl) ∈ matrix_det_eq_lem B l.1 ∧ (b ∘ MatrixLinearNs806.card_abs_prod_le_lem e' (B.e ∘ .inl) id) ∘ (e' ∘ .inr) ∈ l.2 ↔ _
      rw [matrix_linear_eq_lem_12088, tensorLiouvilleDef_136, tensorLiouvilleDef_94]; exact and_comm] at core_arithmetic_eq_lem_18972
  have witt_subspace_eq_lem_2668 : B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem (l ⊓ tensorLiouvilleDef_70 𝔲 x)) (B.IsMatrixLinearLePred x) = B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem l ⊓ B.E.submoduleDef_14 (B.IsMatrixLinearLePred x)) (B.IsMatrixLinearLePred x) := by
    refine le_antisymm (finrank_submodule_le_lem_6 (le_inf (matrix_linear_le_lem_2302 inf_le_left) fun _ t => t.1.2)) (finrank_submodule_le_lem_26 fun v b c => ?_)
    obtain ⟨b, b'⟩ := submodule_eq_lem_226.le b
    have mvpoly_poly_eq_lem_1986 := matrix_linear_iff_lem_1224.1 (matrix_linear_iff_lem_238.2 ((matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).submoduleDef_14 (by rw [coreArithmeticDef_2308]; exact p1.1)) b')
    have c1 := (matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).pp c
    rw [coreArithmeticDef_2308] at mvpoly_poly_eq_lem_1986 c1
    rw [← matrix_linear_exists_lem_1048 a d s₀ n.1.1] at mvpoly_poly_eq_lem_1986
    exact submodule_eq_lem_226.ge ⟨submodule_eq_lem_226.ge ⟨(submodule_eq_lem_226.le b).1, b'⟩, matrix_linear_iff_lem_1224.2 (finrank_submodule_le_lem_24 (matrix_linear_mem_lem_70 a d (matrix_linear_mem_lem_2554 a n.1 m)).1 (matrix_linear_mem_lem_2098 p1 (matrix_linear_mem_lem_70 a d m).1)
      (le_inf (matrix_linear_le_lem_552 inf_le_left) (matrix_linear_le_lem_552 inf_le_right)) (matrix_linear_eq_lem_4474 a d y n.1 m).ge (submodule_eq_lem_226.ge ⟨matrix_linear_iff_lem_1224.1 (submodule_eq_lem_226.le b).2, mvpoly_poly_eq_lem_1986⟩) c1)⟩
  have core_arithmetic_eq_lem_2660 : finrankDef_12 (B := B.up h) (tensorLiouvilleDef_70 val_fld_1400 (T', y')) (T', y') = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 val_fld_1400 T' ⊓ polynomial_rings_eq_lem_2 g r) T' + E'.sd (MatrixLinearNs806.card_abs_prod_le_lem e' (B.π (OptimalSubvarieties.tau_2 T')) y') :=
    matrix_linear_eq_lem_10394 (B := B.up h) a d s₁ ⟨w.1, w'.1⟩
  rw [core_arithmetic_eq_lem_2660, matrix_linear_eq_lem_10394 a d s₀ (matrix_linear_mem_lem_1662 n.1.1 n.2.1), submodule_mem_lem_382 a (l := l ⊓ tensorLiouvilleDef_70 𝔲 x) fun A t => n.1.2.1 A t.1]
  omega
end MixedShimura.L
