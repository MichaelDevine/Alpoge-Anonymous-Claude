import Mathlib
import Proofs.Galois.GaloisNumberFieldMatrix41
import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.MvPolynomial.MvpolyPolyMatrixLe29

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix

section h_step_43770
variable {n : ℕ}

def auxDef_5005 : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

def auxDef_13578 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : aux_sym_3583 n ℝ) : aux_sym_3583 n ℚ := fun i => auxDef_5005.repr (z i) k

theorem aux_eq_zero_lem_746 (k : Module.Free.ChooseBasisIndex ℚ ℝ) : auxDef_13578 k (0 : aux_sym_3583 n ℝ) = 0 := by
  funext i; simp [auxDef_13578]

theorem aux_eq_lem_10271 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : aux_sym_3583 n ℝ) : auxDef_13578 k (-z) = -auxDef_13578 k z := by
  funext i; simp [auxDef_13578]

theorem aux_eq_lem_2336 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (M : aux_sym_5046 n ℚ) (z : aux_sym_3583 n ℝ) :
    auxDef_13578 k (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) = M *ᵥ auxDef_13578 k z := by
  funext i
  simp only [auxDef_13578, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem aux_mem_lem_2183 {U : aux_sym_5898 n} {z : aux_sym_3583 n ℝ} (hz : z ∈ aux_sym_4713 U) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    auxDef_13578 k z ∈ U := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose u hu hcu using fun l => (g l).2
  have e : auxDef_13578 k (∑ l, f l • (g l : aux_sym_3583 n ℝ)) = ∑ l, (auxDef_5005.repr (f l) k) • u l := by
    funext i
    simp only [auxDef_13578, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hcu l]
    simp only [aux_sym_8218]
    rw [show f l * ((u l i : ℚ) : ℝ) = (u l i) • f l by rw [Rat.smul_def, mul_comm], map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact U.sum_mem fun l _ => U.smul_mem _ (hu l)

theorem aux_mem_lem_1451 {U : aux_sym_5898 n} {z : aux_sym_3583 n ℝ} (h : ∀ k, auxDef_13578 k z ∈ U) : z ∈ aux_sym_4713 U := by
  classical
  let F := Finset.univ.biUnion fun i => (auxDef_5005.repr (z i)).support
  have hz : z = ∑ k ∈ F, auxDef_5005 k • aux_sym_8218 (auxDef_13578 k z) := by
    funext i
    have e := auxDef_5005.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (auxDef_5005.repr (z i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (auxDef_5005 k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, aux_sym_8218, auxDef_13578, smul_eq_mul, Rat.smul_def]
    ring
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h k, rfl⟩)

theorem aux_eq_lem_16013 (L : MatrixSumStruct n) (a : aux_sym_3583 n ℚ) : ad L ℝ (aux_sym_8218 a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, aux_sym_8218, Matrix.sum_apply]

theorem aux_eq_lem_2831 (L : MatrixSumStruct n) (y : aux_sym_3583 n ℝ) (a : aux_sym_3583 n ℚ) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    auxDef_13578 k (ad L ℝ y *ᵥ aux_sym_8218 a) = ad L ℚ (auxDef_13578 k y) *ᵥ a := by
  rw [aux_sym_6671.L.aux_eq_lem_10312 y (aux_sym_8218 a), aux_eq_lem_16013, aux_eq_lem_10271, aux_eq_lem_2336, ← aux_sym_6671.L.aux_eq_lem_10312 (auxDef_13578 k y) a]

theorem aux_ne_zero_lem_1128 {e : aux_sym_3583 n ℚ} (h : e ≠ 0) : aux_sym_8218 e ≠ 0 := fun h0 => h (funext fun i => by
  have := congrFun h0 i; simpa [aux_sym_8218] using this)

theorem aux_eq_lem_13807 (L : MatrixSumStruct n) (e v : aux_sym_3583 n ℚ) :
    aux_sym_8218 e ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_8218 v = ((e ⬝ᵥ aux_sym_9261 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [aux_sym_8218, dotProduct, Matrix.mulVec, aux_sym_9261]

theorem aux_lt_lem_176 (v : aux_sym_3583 n ℚ) : ∃ (d : ℕ) (a : aux_sym_3583 n ℤ), 0 < d ∧ aux_sym_7755 a = (d : ℚ) • v := by
  classical
  refine ⟨∏ i, (v i).den, fun i => (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (v i).den_pos
  · funext i
    have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    show (((((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num : ℤ) : ℚ) = ((∏ j, (v j).den : ℕ) : ℚ) * v i
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← Rat.mul_den_eq_num]
    field_simp

theorem aux_exists_lem_131 (V : aux_sym_5898 n) : ∃ B : ℕ, aux_sym_2902.AuxNs4273 V B := by
  classical
  let bV := Module.finBasis ℚ V
  choose d a hd ha using fun j => aux_lt_lem_176 ((bV j : V) : aux_sym_3583 n ℚ)
  let B : ℕ := (Finset.univ : Finset (Fin (Module.finrank ℚ V) × Fin n)).sup fun p => (a p.1 p.2).natAbs
  have hB : ∀ j i, |a j i| ≤ (B : ℤ) := fun j i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun p : Fin (Module.finrank ℚ V) × Fin n => (a p.1 p.2).natAbs)
      (Finset.mem_univ (j, i))
  refine ⟨B, fun w hw => ?_⟩
  have hmem : ∀ j, ((bV j : V) : aux_sym_3583 n ℚ) ∈
      Submodule.span ℚ {x ∈ V | ∃ a', x = aux_sym_7755 a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} := by
    intro j
    have hcz : aux_sym_7755 (a j) ∈ V := by rw [ha j]; exact V.smul_mem _ (bV j).2
    have aux_sym_7472 : aux_sym_7755 (a j) ∈ Submodule.span ℚ {x ∈ V | ∃ a', x = aux_sym_7755 a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} :=
      Submodule.subset_span ⟨hcz, a j, rfl, hB j⟩
    have e : ((bV j : V) : aux_sym_3583 n ℚ) = ((d j : ℚ))⁻¹ • aux_sym_7755 (a j) := by
      rw [ha j, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hd j).ne'), one_smul]
    rw [e]; exact Submodule.smul_mem _ _ aux_sym_7472
  have hw' := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
end h_step_43770

section h_step_6572
variable (D : AuxStruct54)

def comapIInfDef (U : aux_sym_5898 D.n) : aux_sym_5898 D.n := ⨅ b ∈ U, U.comap (-(ad D.L ℚ b)).mulVecLin

theorem aux_iff_lem_1900 {U : aux_sym_5898 D.n} {a : aux_sym_3583 D.n ℚ} : a ∈ comapIInfDef D U ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U := by
  simp only [comapIInfDef, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact forall₂_congr fun b _ => by rw [← aux_sym_6671.L.aux_eq_lem_10312 a b]

theorem aux_lem_6046 {U : aux_sym_5898 D.n} (hU : D.Sub U) : D.Sub (comapIInfDef D U) := by
  intro a ha a' ha'
  rw [aux_iff_lem_1900] at ha ha' ⊢
  intro b hb
  rw [aux_sym_6671.L.aux_eq_lem_5927, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact U.sub_mem (ha _ (ha' b hb)) (ha' _ (ha b hb))

theorem aux_le_lem_2376 {U : aux_sym_5898 D.n} (hU : D.Sub U) : U ≤ comapIInfDef D U := fun a ha =>
  (aux_iff_lem_1900 D).2 fun b hb => hU a ha b hb

theorem aux_sym_4810 {U : aux_sym_5898 D.n} {c : aux_sym_3583 D.n ℚ} : c ∈ D.aux_sym_5619 U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ c = 0 := by
  simp [AuxStruct54.aux_sym_5619, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem aux_le_lem_2423 (U : aux_sym_5898 D.n) : D.aux_sym_5619 U ≤ comapIInfDef D U := fun c hc => (aux_iff_lem_1900 D).2 fun b hb => by
  rw [aux_sym_6671.L.aux_eq_lem_10312 c b, (aux_sym_4810 D).1 hc b hb, neg_zero]; exact U.zero_mem

def linearMapDef_13 (t : aux_sym_3583 D.n ℚ) : aux_sym_5898 D.n := LinearMap.ker (ad D.L ℚ t).mulVecLin

theorem aux_iff_lem_585 {t w : aux_sym_3583 D.n ℚ} : w ∈ linearMapDef_13 D t ↔ ad D.L ℚ t *ᵥ w = 0 := by
  simp [linearMapDef_13, Matrix.mulVecLin_apply]

def linearMapIInfDef (A : aux_sym_5898 D.n) : aux_sym_5898 D.n := A ⊓ ⨅ c ∈ A, LinearMap.ker (ad D.L ℚ c).mulVecLin

theorem aux_iff_lem_326 {A : aux_sym_5898 D.n} {a : aux_sym_3583 D.n ℚ} : a ∈ linearMapIInfDef D A ↔ a ∈ A ∧ ∀ c ∈ A, ad D.L ℚ c *ᵥ a = 0 := by
  simp [linearMapIInfDef, Submodule.mem_inf, Submodule.mem_iInf, Matrix.mulVecLin_apply]
end h_step_6572

section h_step_33104
variable {D : AuxStruct54} (V : aux_sym_5898 D.n)

def finrankDef_47 : ℕ := Module.finrank ℚ (aux_sym_3583 D.n ℚ ⧸ V)
def auxDef_6580 : Module.Basis (Fin (finrankDef_47 V)) ℚ (aux_sym_3583 D.n ℚ ⧸ V) := Module.finBasis ℚ _
def submoduleDef_5 (j : Fin (finrankDef_47 V)) : aux_sym_3583 D.n ℚ := Classical.choose (Submodule.Quotient.mk_surjective V (auxDef_6580 V j))
theorem submodule_eq_lem_9 (j : Fin (finrankDef_47 V)) : Submodule.Quotient.mk (submoduleDef_5 V j) = auxDef_6580 V j :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective V (auxDef_6580 V j))
def linearMapDef_101 : aux_sym_3583 D.n ℚ →ₗ[ℚ] (Fin (finrankDef_47 V) → ℚ) := (auxDef_6580 V).equivFun.toLinearMap ∘ₗ V.mkQ
def linearMapSumDef_3 : (Fin (finrankDef_47 V) → ℚ) →ₗ[ℚ] aux_sym_3583 D.n ℚ :=
  ∑ j, (LinearMap.proj j : (Fin (finrankDef_47 V) → ℚ) →ₗ[ℚ] ℚ).smulRight (submoduleDef_5 V j)

theorem aux_iff_lem_971 {w : aux_sym_3583 D.n ℚ} : linearMapDef_101 V w = 0 ↔ w ∈ V := by
  simp only [linearMapDef_101, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem aux_eq_lem_3750 (c : Fin (finrankDef_47 V) → ℚ) : linearMapDef_101 V (linearMapSumDef_3 V c) = c := by
  have : V.mkQ (linearMapSumDef_3 V c) = (auxDef_6580 V).equivFun.symm c := by
    simp only [linearMapSumDef_3, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, Submodule.mkQ_apply, submodule_eq_lem_9, Module.Basis.equivFun_symm_apply]
  simp only [linearMapDef_101, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
    LinearEquiv.apply_symm_apply]

def matrixLinearMapDef_4 (a : aux_sym_3583 D.n ℚ) : Matrix (Fin (finrankDef_47 V)) (Fin (finrankDef_47 V)) ℚ :=
  LinearMap.toMatrix' (linearMapDef_101 V) * ad D.L ℚ a * LinearMap.toMatrix' (linearMapSumDef_3 V)

theorem aux_eq_lem_2215 (a : aux_sym_3583 D.n ℚ) (c : Fin (finrankDef_47 V) → ℚ) :
    matrixLinearMapDef_4 V a *ᵥ c = linearMapDef_101 V (ad D.L ℚ a *ᵥ linearMapSumDef_3 V c) := by
  simp only [matrixLinearMapDef_4, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

theorem mem_of_det_lem (hS : D.Sub V) {t : aux_sym_3583 D.n ℚ} (ht : t ∈ V) (h : (matrixLinearMapDef_4 V t).det ≠ 0) {w : aux_sym_3583 D.n ℚ}
    (hw : ad D.L ℚ t *ᵥ w = 0) : w ∈ V := by
  have aux_sym_6589 : w - linearMapSumDef_3 V (linearMapDef_101 V w) ∈ V := (aux_iff_lem_971 V).1 (by rw [map_sub, aux_eq_lem_3750, sub_self])
  have h1 : matrixLinearMapDef_4 V t *ᵥ linearMapDef_101 V w = 0 := by
    rw [aux_eq_lem_2215, aux_iff_lem_971]
    have e : ad D.L ℚ t *ᵥ linearMapSumDef_3 V (linearMapDef_101 V w) = -(ad D.L ℚ t *ᵥ (w - linearMapSumDef_3 V (linearMapDef_101 V w))) := by
      rw [Matrix.mulVec_sub, hw, zero_sub, neg_neg]
    rw [e]; exact V.neg_mem (hS t ht _ aux_sym_6589)
  exact (aux_iff_lem_971 V).1 (Matrix.eq_zero_of_mulVec_eq_zero h h1)

theorem det_ne_zero_lem_34 {a : aux_sym_3583 D.n ℚ} (hc : ∀ w, ad D.L ℚ a *ᵥ w ∈ V → w ∈ V) : (matrixLinearMapDef_4 V a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, h_step_54585⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [aux_eq_lem_2215, aux_iff_lem_971] at h_step_54585
  have := (aux_iff_lem_971 V).2 (hc _ h_step_54585)
  rw [aux_eq_lem_3750] at this
  exact hc0 this

def mvpolyMatrixLinearMapDef_5 : Matrix (Fin (finrankDef_47 V)) (Fin (finrankDef_47 V)) (MvPolynomial (Fin D.n) ℚ) :=
  Matrix.map (LinearMap.toMatrix' (linearMapDef_101 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ) *
    ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ) *
    Matrix.map (LinearMap.toMatrix' (linearMapSumDef_3 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ)

def mvpolyDetDef : MvPolynomial (Fin D.n) ℚ := (mvpolyMatrixLinearMapDef_5 V).det

theorem mvpoly_det_eq_lem_4 (a : aux_sym_3583 D.n ℚ) : MvPolynomial.eval a (mvpolyDetDef V) = (matrixLinearMapDef_4 V a).det := by
  have e1 : Matrix.map (Matrix.map (LinearMap.toMatrix' (linearMapDef_101 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (linearMapDef_101 V) := by ext i j; simp
  have aux_sym_7858 : Matrix.map (Matrix.map (LinearMap.toMatrix' (linearMapSumDef_3 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (linearMapSumDef_3 V) := by ext i j; simp
  have e2 : Matrix.map (ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = ad D.L ℚ a := by
    ext i j; simp [ad, Matrix.sum_apply]
  rw [mvpolyDetDef, RingHom.map_det, RingHom.mapMatrix_apply, mvpolyMatrixLinearMapDef_5, Matrix.map_mul, Matrix.map_mul, e1, e2, aux_sym_7858]
  rfl
end h_step_33104

section h_step_1884
variable {D : AuxStruct54}

theorem aux_eq_zero_lem_1264 {V : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_8060 D.L)
    (h_step_26124 : ∀ z ∈ aux_sym_4713 V, ad D.L ℝ y *ᵥ z ∈ aux_sym_4713 V) (e : aux_sym_3583 D.n ℚ) (he : e ∈ V)
    (h : ∀ v ∈ V, e ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v = 0) : e = 0 := by
  by_contra h0
  let φ : aux_sym_3583 D.n ℝ →ₗ[ℝ] ℝ := Matrix.toBilin' (aux_sym_9261 D.L ℝ) (aux_sym_8218 e)
  have hφ : ∀ z, φ z = aux_sym_8218 e ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z := fun z => Matrix.toBilin'_apply' _ _ _
  have aux_sym_5181 : aux_sym_4713 V ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, aux_eq_lem_13807, h v aux_sym_6589, Rat.cast_zero])
  have hz : aux_sym_8218 e ∈ aux_sym_4713 V := Submodule.subset_span ⟨e, he, rfl⟩
  have h2 := h_step_26124 _ (h_step_26124 _ hz)
  have hθ : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ aux_sym_8218 e ∈ aux_sym_4713 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (aux_sym_4713 V).add_mem hz ((aux_sym_4713 V).smul_mem _ h2)
  have hpos := hy.2.dotProduct_mulVec_pos (aux_ne_zero_lem_1128 h0)
  have h3 : φ ((1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ aux_sym_8218 e) = 0 := aux_sym_5181 hθ
  rw [hφ] at h3
  have hs : star (aux_sym_8218 e) = aux_sym_8218 e := star_trivial _
  rw [hs, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h3, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem aux_mem_lem_1418 {V : aux_sym_5898 D.n} (hS : D.Sub V) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_8060 D.L)
    (h_step_26124 : ∀ z ∈ aux_sym_4713 V, ad D.L ℝ y *ᵥ z ∈ aux_sym_4713 V) {a : aux_sym_3583 D.n ℚ} (ha : a ∈ V)
    (hz : ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ V) (w : aux_sym_3583 D.n ℚ) (hw : ad D.L ℚ a *ᵥ w ∈ V) : w ∈ V := by
  let B : LinearMap.BilinForm ℚ (aux_sym_3583 D.n ℚ) := Matrix.toBilin' (aux_sym_9261 D.L ℚ)
  have hB : ∀ u v, B u v = u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v := fun u v => Matrix.toBilin'_apply' _ u v
  have refl : B.IsRefl := fun u v h => by rw [hB] at h ⊢; rwa [aux_sym_6671.L.aux_eq_lem_3627]
  have h_step_41153 : (B.restrict V).Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (aux_eq_zero_lem_1264 hy h_step_26124 x x.2 fun v aux_sym_6589 => ?_),
      fun x hx => Subtype.ext (aux_eq_zero_lem_1264 hy h_step_26124 x x.2 fun v aux_sym_6589 => ?_)⟩
    · have := hx ⟨v, aux_sym_6589⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      exact this
    · have := hx ⟨v, aux_sym_6589⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      rw [aux_sym_6671.L.aux_eq_lem_3627]; exact this
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl h_step_41153
  have hw' : w ∈ V ⊔ B.orthogonal V := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨v, aux_sym_6589, u, hu, rfl⟩ := Submodule.mem_sup.1 hw'
  have hu' : ∀ e ∈ V, e ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ u = 0 := fun e he => by
    rw [← hB]; exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hu e he
  have h1 : ad D.L ℚ a *ᵥ u ∈ V := by
    have e : ad D.L ℚ a *ᵥ u = ad D.L ℚ a *ᵥ (v + u) - ad D.L ℚ a *ᵥ v := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]
    rw [e]; exact V.sub_mem hw (hS a ha v aux_sym_6589)
  have h2 : ad D.L ℚ a *ᵥ u ∈ B.orthogonal V := (LinearMap.BilinForm.mem_orthogonal_iff).2 fun e he => by
    rw [hB]
    have := aux_sym_6671.L.aux_eq_lem_8861 (L := D.L) a e u
    rw [hu' _ (hS a ha e he)] at this
    linarith
  have h3 : ad D.L ℚ a *ᵥ u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨h1, h2⟩
    exact (Submodule.mem_bot ℚ).1 this
  have h4 : u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hz u h3, hu⟩
    exact (Submodule.mem_bot ℚ).1 this
  rw [h4, add_zero]; exact aux_sym_6589
end h_step_1884

theorem aux_lem_29500 : auxDef_11148 := by
  intro D U y hN h_step_7053
  obtain ⟨h_step_44705, hUS, hUy⟩ := hN
  obtain ⟨a₀, h_step_33363, ha₀⟩ := h_step_7053
  have h_step_20369 : D.Sub (comapIInfDef D U) := aux_lem_6046 D hUS
  have hUV : U ≤ comapIInfDef D U := aux_le_lem_2376 D hUS
  have h_step_48792 : ∀ k, auxDef_13578 k y ∈ comapIInfDef D U := fun k => (aux_iff_lem_1900 D).2 fun b hb => by
    rw [← aux_eq_lem_2831]; exact aux_mem_lem_2183 (hUy b hb) k
  have hyV : y ∈ aux_sym_4713 (comapIInfDef D U) := aux_mem_lem_1451 h_step_48792
  have h_step_2230 : ∀ a ∈ comapIInfDef D U, ad D.L ℝ y *ᵥ aux_sym_8218 a ∈ aux_sym_4713 (comapIInfDef D U) := fun a ha => aux_mem_lem_1451 fun k => by
    rw [aux_eq_lem_2831]; exact h_step_20369 _ (h_step_48792 k) _ ha
  have h_step_26124 : ∀ z ∈ aux_sym_4713 (comapIInfDef D U), ad D.L ℝ y *ᵥ z ∈ aux_sym_4713 (comapIInfDef D U) := fun z hz => by
    have : aux_sym_4713 (comapIInfDef D U) ≤ (aux_sym_4713 (comapIInfDef D U)).comap (ad D.L ℝ y).mulVecLin := Submodule.span_le.2 (by
      rintro _ ⟨v, aux_sym_6589, rfl⟩; exact h_step_2230 v aux_sym_6589)
    exact this hz
  have h_step_44478 : D.aux_sym_5787 (comapIInfDef D U) y := ⟨h_step_44705, h_step_20369, h_step_2230⟩
  have h_step_20605 : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h_step_44705
  have h_step_4951 : a₀ ∈ comapIInfDef D U := hUV h_step_33363
  have hz₀ : ∀ b, ad D.L ℚ a₀ *ᵥ b = 0 → b ∈ comapIInfDef D U := fun b hb =>
    sup_le hUV (aux_le_lem_2423 D U) (ha₀ b hb)
  have aux_sym_6395 : (matrixLinearMapDef_4 (comapIInfDef D U) a₀).det ≠ 0 := det_ne_zero_lem_34 _ (aux_mem_lem_1418 h_step_20369 h_step_20605 h_step_26124 h_step_4951 hz₀)
  obtain ⟨B, hB⟩ := aux_exists_lem_131 (comapIInfDef D U)
  obtain ⟨c, hc⟩ := aux_sym_6671.aux_sym_2639.aux_sym_4937.aux_sym_8198 D
  obtain ⟨t, x, h_step_32246, h_step_49331, h_step_26073, -⟩ := hc (comapIInfDef D U) y B (mvpolyDetDef (comapIInfDef D U)).totalDegree
    (mvpolyDetDef (comapIInfDef D U)) h_step_44478 hB le_rfl ⟨a₀, h_step_4951, by rw [mvpoly_det_eq_lem_4]; exact aux_sym_6395⟩
  rw [mvpoly_det_eq_lem_4] at h_step_26073
  obtain ⟨htV, h_step_49331⟩ := h_step_49331
  have h_step_47329 : linearMapDef_13 D (aux_sym_7755 t) ≤ comapIInfDef D U := fun w hw =>
    mem_of_det_lem _ h_step_20369 htV h_step_26073 ((aux_iff_lem_585 D).1 hw)
  have h_step_13344 : aux_sym_7755 t ∈ linearMapIInfDef D (linearMapDef_13 D (aux_sym_7755 t)) := (aux_iff_lem_326 D).2 ⟨(aux_iff_lem_585 D).2 (aux_sym_6671.L.aux_sym_6513 _),
    fun c hc => by rw [aux_sym_6671.L.aux_eq_lem_10312 c (aux_sym_7755 t), (aux_iff_lem_585 D).1 hc, neg_zero]⟩
  have h_step_48475 : x ∈ aux_sym_4713 (linearMapIInfDef D (linearMapDef_13 D (aux_sym_7755 t))) := aux_mem_lem_1451 fun k => (aux_iff_lem_326 D).2
    ⟨(aux_iff_lem_585 D).2 (by
      rw [aux_sym_6671.L.aux_eq_lem_10312 (aux_sym_7755 t) (auxDef_13578 k x), ← aux_eq_lem_2831, h_step_49331 _ htV (aux_sym_6671.L.aux_sym_6513 _), aux_eq_zero_lem_746, neg_zero]),
    fun c hc => by
      rw [aux_sym_6671.L.aux_eq_lem_10312 c (auxDef_13578 k x), ← aux_eq_lem_2831, h_step_49331 c (h_step_47329 hc) (by
        rw [aux_sym_6671.L.aux_eq_lem_10312 c (aux_sym_7755 t), (aux_iff_lem_585 D).1 hc, neg_zero]), aux_eq_zero_lem_746, neg_zero]⟩
  obtain ⟨T, ⟨hZT, h_step_23198, h_step_21175⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := ℚ) (M := aux_sym_3583 D.n ℚ)).2
    inferInstance {A : aux_sym_5898 D.n | linearMapIInfDef D (linearMapDef_13 D (aux_sym_7755 t)) ≤ A ∧ A ≤ linearMapDef_13 D (aux_sym_7755 t) ∧
      ∀ a ∈ A, ∀ b ∈ A, ad D.L ℚ a *ᵥ b = 0}
    ⟨linearMapIInfDef D (linearMapDef_13 D (aux_sym_7755 t)), le_rfl, inf_le_left, fun a ha b hb => by
      rw [aux_sym_6671.L.aux_eq_lem_10312 a b, ((aux_iff_lem_326 D).1 ha).2 b ((aux_iff_lem_326 D).1 hb).1, neg_zero]⟩
  have aux_sym_4296 : D.aux_sym_5619 T = T := by
    apply le_antisymm
    · intro c hc
      rw [aux_sym_4810] at hc
      have h_step_52226 : c ∈ linearMapDef_13 D (aux_sym_7755 t) := (aux_iff_lem_585 D).2 (hc _ (hZT h_step_13344))
      by_contra h_step_14040
      refine hmax (T ⊔ Submodule.span ℚ {c}) ⟨le_sup_of_le_left hZT,
        sup_le h_step_23198 ((Submodule.span_singleton_le_iff_mem _ _).2 h_step_52226), ?_⟩
        (lt_of_le_of_ne le_sup_left fun h => h_step_14040 (by
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
      intro a ha b hb
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
      obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hq'
      simp only [aux_sym_6671.L.aux_sym_5935, aux_sym_6671.L.aux_sym_8511, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, h_step_21175 p hp p' hp', hc p hp, aux_sym_6671.L.aux_sym_6513, aux_sym_6671.L.aux_eq_lem_10312 c p', hc p' hp', neg_zero,
        smul_zero, add_zero]
    · intro a ha; rw [aux_sym_4810]; exact fun x hx => h_step_21175 x hx a ha
  refine ⟨comapIInfDef D U, x, T, ⟨h_step_44705, h_step_20369, hyV⟩, fun a ha b hb => (aux_iff_lem_1900 D).1 ha b hb, h_step_32246,
    ⟨h_step_32246.1, fun a ha b hb => by rw [h_step_21175 a ha b hb]; exact T.zero_mem,
      Submodule.span_mono (Set.image_mono (f := aux_sym_8218) (SetLike.coe_subset_coe.2 hZT)) h_step_48475⟩, aux_sym_4296, h_step_23198.trans h_step_47329⟩

end aux_sym_6671.E7
