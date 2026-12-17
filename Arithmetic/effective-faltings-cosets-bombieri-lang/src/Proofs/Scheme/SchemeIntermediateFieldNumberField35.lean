import Proofs.NumberField.NumberFieldFinrankIdeal6
import Proofs.NumberField.NumberFieldPlacePolyEq11
import Proofs.Matrix.MatrixDetLinearMapNeZero2
import Proofs.Scheme.SchemeNumberFieldMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly56
import Proofs.NumberField.NumberFieldMvpolyMatrixLe23
import Proofs.NumberField.NumberFieldMatrixDet25

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Height

def AuxNs4488 (B : ℝ) (z : ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure aux_sym_280 (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : auxDef_5114 (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  aux_sym_5808 : AuxNs628 Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = aux_sym_1429 l
  exponent : ∀ l, map (k • aux_sym_1429 l) = 0
  conjugate : ∀ σ : Γ, ∃ F, AuxNs4011 Ω 1 F ∧
    (∀ l, map l = 0 → aux_decl_655 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 →
      action σ (map a) = map (U a) ∧
      σ.1 (matrixComplexDef_110 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (complexExpDef_7 (16 * auxDef_850 a b)) = complexExpDef_7 (16 * auxDef_850
          (U a) (U b))

namespace aux_sym_280

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : aux_sym_280 g k C Γ)

def AuxNs431 (F : auxDef_5114 (Fin g) → ℂ) : Prop :=
  AuxNs4011 X.Ω 1 F ∧ ∀ l, X.map l = 0 → aux_decl_655 1 (16 • l) F = F

def AuxNs2408 (σ : Γ) (F F' : auxDef_5114 (Fin g) → ℂ) : Prop :=
  ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def aux_decl_183 (b : auxDef_246 (Fin g) (16 * k)) : auxDef_5114 (Fin g) → ℂ :=
  if AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 b) then aux_decl_655 1 (auxDef_9866 b)
    (matrixComplexDef_110 X.Ω) else 0

structure AuxNs55 (M B : ℕ) (ω : ℂ) : Prop where
  low : AuxNs4488 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure AuxNs5471 (M B : ℕ) (F : auxDef_5114 (Fin g) → ℂ) : Prop where
  aux_sym_4310 : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → AuxNs4488 B (F x)

structure AuxNs3886 {ι : Type} (ψ : ι → auxDef_5114 (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.AuxNs431 (ψ i)
  aux_sym_2455 : ∀ σ i, X.AuxNs2408 σ (ψ i) (ψ i)
  aux_sym_2770 : ∀ b, X.aux_decl_183 b ∈ Submodule.span ℂ (Set.range ψ)

structure AuxNs6188 {ι : Type} [Fintype ι] (ψ : ι → auxDef_5114 (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : AuxNs1173 f Λ
  mem_iff : ∀ a, matrixComplexDef_131 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (matrixComplexDef_131 X.Ω a) = c • fun i => ψ i (16 • a)

end aux_sym_280

def AuxNs4899.AuxNs151 {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g k : ℕ}
    (F : AuxNs4899 A e g)
    (X : aux_sym_280 g k (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787))) (ringHomSubgroupDef (e '' K))) :
      Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ matrixComplexDef_131 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).schemeRingHomDef = CategoryTheory.CategoryStruct.comp
      (schemeRingHomDef_6 (σ.1 : ℂ →+* ℂ)) P.schemeRingHomDef

end AuxNs4304

end

namespace AuxNs4304

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open aux_sym_4157 aux_sym_5167.AuxNs919 in
private theorem finrank_iff_of_number_field_lem {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem of_number_field_lem_71 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* ℂ)
    (j : L →+* ℂ) :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y =>
      (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem AuxNs4488.aux_lem_5438 (h : AuxNs4488 B z) (h' : AuxNs4488 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := of_number_field_lem_71 i j
  rw [finrank_iff_of_number_field_lem] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y,
    finrank_iff_of_number_field_lem.2 ((aux_sym_5167.AuxNs919.aux_eq_lem_6672 φ x).trans_le hx),
    finrank_iff_of_number_field_lem.2 ((aux_sym_5167.AuxNs919.aux_eq_lem_6672 ψ y).trans_le hy)⟩

theorem AuxNs4488.mono (h : AuxNs4488 B z) (hB : B ≤ B') : AuxNs4488 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem AuxNs4488.map (h : AuxNs4488 B z) (σ : RingAut ℂ) : AuxNs4488 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem AuxNs4488.aux_lem_21 (h : AuxNs4488 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem AuxNs4488.aux_le_lem_4823 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K}
    (h : AuxNs4488 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := of_number_field_lem_71 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [finrank_iff_of_number_field_lem] at hy ⊢
  rwa [← aux_sym_5167.AuxNs919.aux_eq_lem_6672 φ, hxy, aux_sym_5167.AuxNs919.aux_eq_lem_6672]

theorem AuxNs4488.mul (h : AuxNs4488 B z) (h' : AuxNs4488 B' w) : AuxNs4488 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.aux_lem_5438 h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem AuxNs4488.add (h : AuxNs4488 B z) (h' : AuxNs4488 B' w) : AuxNs4488 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.aux_lem_5438 h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem aux_lem_14188 (t : ℕ) : AuxNs4488 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t,
    finrank_iff_of_number_field_lem.2 (aux_sym_5167.AuxNs919.aux_lem_21960 t)⟩

theorem AuxNs4488.aux_decl_100 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, AuxNs4488 B (z j)) : AuxNs4488 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem AuxNs4488.aux_sym_39 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, AuxNs4488 B (z j)) :
    AuxNs4488 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using aux_lem_14188 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem AuxNs4488.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j,
    AuxNs4488 B (ω j))
    (h' : ∀ j, AuxNs4488 B' (z j)) : AuxNs4488 (aux_decl_888 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : AuxNs4488 (B * B + B') (ω j ^ i * z j) := by
    have p := AuxNs4488.aux_decl_100 (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (AuxNs4488.aux_sym_39 term).mono ?_
  rw [aux_decl_888]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem finrank_card_le_of_number_field_lem_2 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ}
    {x : ι → K}
    (h : ∀ l, AuxNs4488 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := AuxNs401.sum_le_lem_412 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (logHeight₁_eq_logHeight _).symm.trans_le (h l).aux_le_lem_4823

end AuxNs4304

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326
namespace AuxNs4304

open CategoryTheory

variable {K : intermediateFieldDef_13} [NumberField K] {A A' : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g k : ℕ}
    {ι : Type}

section
open Matrix

omit [NumberField K] in
theorem AuxNs4899.aux_lem_16274 (F : AuxNs4899 A e g) (F' : AuxNs4899 A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : AuxNs257 g =>
    (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

theorem AuxNs5872.aux_eq_lem_43 {P : Matrix (Fin g) (AuxNs257 g) ℂ} {j : Matrix (AuxNs257 g) (AuxNs257 g) ℝ}
    (p : AuxNs5872 P j)
    {c : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i =>
    ((1 : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
theorem AuxNs4899.aux_lem_913 (F : AuxNs4899 A e g) (N : ℕ+) (m : AuxNs257 g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (AuxNs3789.ringHomDef_94 A e rfl : algHomDef_172 A →+ _) :=
    injective_of_ring_hom_lem_10 (AuxNs4048.auxDef_3296 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem AuxNs128.aux_lem_19266 (h : AuxNs128) (F : AuxNs4899 A e g) (F' : AuxNs4899 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : auxDef_1946 K) (P : algHomDef_172 A) (P' : algHomDef_172 A') z w,
      IsOfFinAddOrder P → AuxNs3789.ringHomDef_94 A e rfl P = F.exp z →
      AuxNs3789.ringHomDef_94 A' e rfl P' = F'.exp (T z) →
        AuxNs3789.ringHomDef_94 A e rfl (s • P) = F.exp w →
        AuxNs3789.ringHomDef_94 A' e rfl (s • P') = F'.exp (T w)) :
    AuxNs6453 A A' := by
  obtain ⟨a, ha⟩ := F.aux_lem_16274 F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.aux_lem_16274 F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.fld_501.aux_eq_lem_43 ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul
      (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc,
        ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_complex_iff_lem F.fld_501 F'.fld_501).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_of_number_field_lem_3 F' linear
  have value : ∀ q, AuxNs3789.ringHomDef_94 A' e rfl (φ (F.torsion q)) = F'.exp
    (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) :=
          (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (AuxNs3789.ringHomDef_94 A' e rfl : algHomDef_172 A' →+ _) :=
    injective_of_ring_hom_lem_10 (AuxNs4048.auxDef_3296 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (AuxNs4899.aux_iff_lem_2012 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
        (m i : ZMod N)) i)
      have hs := (F.fld_491 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.aux_lem_913 N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

theorem eq_of_scheme_lem_63 {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X)
    (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : auxDef_7241 P (f ⁻¹ᵁ U) (f.app U s) = auxDef_7241 (P ≫ f) U s := by
  unfold auxDef_7241
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : AuxNs6103 Y ι) (f : X ≅ Y)

instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

noncomputable def AuxNs6103.aux_sym_254 : AuxNs6103 X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  aux_sym_6992 j := by rw [c.aux_sym_6992, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [eq_of_scheme_lem_63, eq_of_scheme_lem_63, eq_of_scheme_lem_63]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [eq_of_scheme_lem_63]
    exact hp R e (P ≫ f.hom) hP

theorem AuxNs6103.iff_of_scheme_lem_21 {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι →
    R) :
    (c.aux_sym_254 f).AuxNs2941 P x ↔ c.AuxNs2941 (P ≫ f.hom.left) x := by
  simp only [AuxNs6103.AuxNs2941, AuxNs6103.aux_sym_254, eq_of_scheme_lem_63]
  rfl

end

omit [NumberField K] in
theorem AuxNs5695.aux_lem_7345 {H : ℕ} {p : K → Prop} (h : AuxNs5695 H p A')
    (i : AuxNs6453 A A') :
    AuxNs5695 H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : algHomDef_172 A, (φ P).schemeRingHomDef = P.schemeRingHomDef ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.aux_sym_254 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.iff_of_scheme_lem_21, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.iff_of_scheme_lem_21 f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.aux_sym_4280 ≫ f.inv), (c.iff_of_scheme_lem_21 f _ y).2 ?_⟩
    have : P.schemeRingHomDef = ((P.aux_sym_4280 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open CategoryTheory AlgebraicGeometry

variable {K : intermediateFieldDef_13} [NumberField K] {A A' : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g k : ℕ}
    {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : aux_sym_280 g k C Γ}
  {ψ : ι → auxDef_5114 (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem aux_sym_280.AuxNs6188.tor (h : X.AuxNs6188 ψ f Λ)
    (aux_sym_4310 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
      AuxNs1904 e Λ f := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => AuxNs92.eq_of_ring_hom_complex_lem_75 e
    (aux_sym_4310 i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem aux_sym_280.AuxNs6188.aux_sym_114 (h : X.AuxNs6188 ψ f Λ) (s : X.AuxNs3886 ψ) {σ : Γ} {n : ℕ}
    (n₀ : n ≠ 0) {a a' : auxDef_5114 (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
      complexDef_228 f σ.1 (matrixComplexDef_131 X.Ω a) (matrixComplexDef_131 X.Ω a') := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (matrixComplexDef_131 X.Ω (n • b')) (matrixComplexDef_131 X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul,
      sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.aux_sym_2455 σ i n b b' n₀ (by
      rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem aux_sym_280.AuxNs6188.aux_exists_lem_590 (h : X.AuxNs6188 ψ f Λ) (s : X.AuxNs3886 ψ)
    (tor : AuxNs1904 e Λ f) (σ : Γ) :
    ∃ φ, complexDef_164 (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_lem_10 e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧
    X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine AuxNs4048.exists_of_complex_lem_38 tor (fun x => (hγ x).symm) (fun z n n₀ m =>
    ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.aux_sym_114 s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.aux_sym_114 s n₀ ha ha', h.aux_sym_114 s n₀ hb hb', h.aux_sym_114 s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem aux_lem_5303 [Fintype ι] (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128)
    {F : AuxNs4899 A e g}
    {X : aux_sym_280 g k _ _} (cover : F.AuxNs151 X) {ψ : ι → auxDef_5114 (Fin g) →
      ℂ} {f Λ} (s : X.AuxNs3886 ψ) (h : X.AuxNs6188 ψ f Λ)
    (aux_sym_4310 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : SchemeStruct7 K) (c : AuxNs6103 A'.X ι), AuxNs6453 A A' ∧
      (∀ y : ι → aux_sym_7787, (e ∘ y = fun i => ψ i 0) →
        c.AuxNs2941 (0 : algHomDef_172 A').schemeRingHomDef y) ∧
      ∀ y : ι → aux_sym_7787, (∃ P : algHomDef_172 A', c.AuxNs2941 P.schemeRingHomDef y) ↔ y ≠ 0 ∧ ∃ z,
        ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) aux_sym_4310
  obtain ⟨B, c, u, hu⟩ := tor.alg_hom_exists_of_complex_lem K fun σ hσ =>
    h.aux_exists_lem_590 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : auxDef_10826 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_complex_eq_lem_4 tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.complex_eq_of_alg_hom_lem_2 tor (w := F'.exp) ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (matrixComplexDef_131 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → aux_sym_7787) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : auxDef_4766 B, c.AuxNs3792 Q.schemeRingHomDef y ∧ AuxNs5425.ringHomDef_94 B e rfl Q = u z :=
        fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ :=
      AuxNs1505.AuxNs3792.aux_sym_188 c (algebraMap K aux_sym_7787) e (P := (u z).aux_sym_4280)
      ((hu.co z).iff_of_scheme_lem_14.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, AuxNs5425.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    linear.aux_lem_19266 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z =>
      ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_17 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.complex_iff_lem_42 (g := γ) hσ (hQ'.trans ha') _).2 (h.aux_sym_114 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (AuxNs3789.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change schemeRingHomDef_6 (σ : ℂ →+* ℂ) ≫ schemeRingHomDef_6 e ≫ Q.schemeRingHomDef = schemeRingHomDef_6 e ≫ schemeRingHomDef_6
      (γ.1 : aux_sym_7787 →+* aux_sym_7787) ≫ Q.schemeRingHomDef
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (schemeRingHomDef_6 · ≫ Q.schemeRingHomDef) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 :=
      injective_of_ring_hom_complex_lem_3 B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (AuxNs5425.ringHomDef_94 B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).iff_of_scheme_lem_14.1 (AuxNs1505.AuxNs3792.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by
      simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end AuxNs4304

end
