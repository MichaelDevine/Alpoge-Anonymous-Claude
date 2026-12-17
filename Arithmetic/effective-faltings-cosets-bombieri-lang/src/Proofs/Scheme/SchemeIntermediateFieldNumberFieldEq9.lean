import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe7
import Proofs.Scheme.SchemeIntermediateFieldNumberField35
import Proofs.NumberField.NumberFieldMatrixDetExists
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe34

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ}

open CategoryTheory in
theorem complex_eq_lem_703 [NumberField K] {A : AuxNs4790 K}
    {j : auxDef_5114 (Fin g) →+ AuxNs4048.ringHomAlgHomComplexDef_26 A e} (t : AuxNs4048.AuxNs4145 A Ω j) :
    ∃ φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ (AuxNs4048.ringHomAlgHomComplexDef_26 A e),
      AuxNs446.AuxNs3308 Ω j φ ∧
      (∀ σ P, (φ σ P).schemeRingHomDef = schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ P.schemeRingHomDef) ∧
        ∀ (σ : RingAut ℂ) (γ : auxDef_8156 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → AuxNs446.linearMapComplexDef_48 j φ B σ →
          complexDef_198 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs5425.ringHomDef_94 A (i := algebraMap K auxDef_6726) e rfl
  have inj : Function.Injective io := injective_of_ring_hom_lem_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : AuxNs4048.ringHomAlgHomComplexDef_26 A e} (q : n • y = 0) : ∃ P, io P = y :=
    eq_of_ring_hom_alg_hom_lem_34
      (aux_lem_12413 aux_lem_20477) rfl z q
  have fx (σ : ringHomSubgroupDef_2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ (AuxNs4048.ringHomAlgHomComplexDef_26 A e) :=
    { toFun σ := (AuxNs4048.ringHomComplexDef_41 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 (RingHom.id ℂ) ≫ P.schemeRingHomDef = _
        simp [schemeRingHomDef_28])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeRingHomDef =
          schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 (τ.1 : ℂ →+* ℂ) ≫ P.schemeRingHomDef
        simp [schemeRingHomDef_28]) }
  have aux_sym_8265 (σ : ringHomSubgroupDef_2 (e '' K)) (ν : auxDef_8156 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs5425.ext (by
    change schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 e ≫ _ =
      schemeRingHomDef_28 e ≫ schemeRingHomDef_28 (ν.1 : auxDef_6726 →+* auxDef_6726) ≫ _
    rw [← Category.assoc, ← Category.assoc, eq_of_ring_hom_lem_136, eq_of_ring_hom_lem_136]
    congr 2
    exact RingHom.ext q)
  have ga : AuxNs446.AuxNs3308 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finset_eq_lem_153 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_22 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.of_complex_lem_9 (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have aux_sym_4243 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨AuxNs446.aux_mem_lem_1513 aux_sym_4243, by
        rw [← ha, ← ha']; exact aux_sym_8265 _ γ hσ P⟩ ⟨AuxNs446.aux_mem_lem_1513 aux_sym_4243, by
          rw [← hb, ← hb']; exact aux_sym_8265 _ γ hσ Q⟩

theorem eq_of_matrix_lem_431 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ AuxNs1836} {c : AuxNs1836}
    {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : AuxNs3118 r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ,
      R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine AuxNs1836.aux_lem_266 (((isUnit_transpose _).2 hr).mul_left_cancel
    (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → AuxNs1836) = 16 • E.map (↑) from map_nsmul
    (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem linear_map_complex_ne_zero_of_exp_lem {A : SchemeStruct7 K} {F : AuxNs4899 A e g} {χ E}
    (hχ : AuxNs947 χ)
    (inv : ∀ s, AuxNs3118 (F.law s) (χ s) E E) {j : auxDef_5114 (Fin g) →+ AuxNs4048.ringHomAlgHomComplexDef_26
      (AuxNs4048.auxDef_3296 A) e} {φ} (ga : AuxNs446.AuxNs3308 Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : auxDef_8156 K) B, (∀ z, σ (e z) = e (γ.1 z)) →
      AuxNs446.linearMapComplexDef_48 j φ B σ →
      complexDef_198 j γ σ fun a b => B a b) {T : (AuxNs257 g → ℝ) →ₗ[ℝ] auxDef_5114 (Fin g)}
        (aux_sym_1139 : Function.Surjective T)
    (h_step_23378 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : AuxNs257 g → ℤ,
      j (T fun i => m i) = 0)
    (hsym : ∀ x y, auxDef_850 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : ringHomSubgroupDef_2 (e '' K)) :
    ∃ G, AuxNs4011 Ω 1 G ∧ (∀ l, j l = 0 → aux_decl_655 1 (16 • l) G = G) ∧ ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        φ σ (j a) = j (U a) ∧
        σ.1 (matrixComplexDef_110 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (complexExpDef_7 (16 * auxDef_850 a b)) = complexExpDef_7 (16 * auxDef_850
            (U a) (U b)) := by
  have aux_sym_4243 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := eq_of_ring_hom_complex_lem_22 e aux_sym_4243
  obtain ⟨B, G, int, aux_sym_5811, law⟩ := AuxNs446.linear_map_complex_ne_zero_lem ga aux_sym_4243
  have pair := key σ.1 s B hσ (AuxNs446.of_linear_map_lem_9 aux_sym_4243 int fun n n0 =>
    (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
      toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : AuxNs257 g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have aux_sym_1626 : of D = 16 • E := eq_of_matrix_lem_431 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (matrix_eq_of_linear_map_complex_lem (s := ⟨s.1, s.2⟩) hχ hσ h_step_23378 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * auxDef_850 a b := by
    obtain ⟨x, rfl⟩ := aux_sym_1139 a
    obtain ⟨y, rfl⟩ := aux_sym_1139 b
    rw [hD, hsym, aux_sym_1626, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (aux_sym_5811 eq).1, (aux_sym_5811 eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem AuxNs4899.aux_lem_19667 [NumberField K] {A : SchemeStruct7 K} (F : AuxNs4899 A e g)
    {χ E k}
    (hχ : AuxNs947 χ) (hE : AuxNs1974 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, AuxNs3118 (F.law s) (χ s) E E) : ∃ X : aux_sym_280 g k _ _, F.AuxNs151 X := by
  obtain ⟨Ω, N, C, h_step_54887, hN, hP, hC⟩ := matrix_det_ne_zero_lem_33 F.fld_501 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_step_47143 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_step_54887.complex_eq_lem_496
  let T : (AuxNs257 g → ℝ) →ₗ[ℝ] auxDef_5114 (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ matrixComplexDef_131 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, matrixComplexDef_131]
    congr 3 <;> exact funext fun i => by simp [T, complexDef_592, mulVec, dotProduct]
  have h_step_6662 (m : AuxNs257 g → ℤ) :
    T (fun i => m i) = aux_sym_1429 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, aux_sym_1429, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : auxDef_5114 (Fin g) →+ AuxNs4048.ringHomAlgHomComplexDef_26 (AuxNs4048.auxDef_3296 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ matrixComplexDef_131 Ω a) := by rw [← hper]; rfl
  have h_step_23378 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : AuxNs257 g → ℤ) : j (T fun i => m i) = 0 := (h_step_23378 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : AuxNs4048.AuxNs4145 (AuxNs4048.auxDef_3296 A) Ω j := ⟨F.dim_eq, h_step_54887, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact aux_iff_lem_1042.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_step_6662 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_step_47143, fun l hl => by
      obtain ⟨l, rfl⟩ := aux_iff_lem_1042.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_step_6662, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show aux_sym_1429 _ = C.det • aux_sym_1429 l by
        ext <;> simp [aux_sym_1429], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, hN, hj⟩
  have hsym (x y) : auxDef_850 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, auxDef_850, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have aux_sym_1139 : Function.Surjective T :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_step_47143)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := complex_eq_lem_703 t
  have exp (l) : j (k • aux_sym_1429 l) = 0 := by
    obtain ⟨E', h_step_42058⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero h_step_47143).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, h_step_42058, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_step_6662, mulVec_mulVec, q, smul_mulVec, one_mulVec,
      show aux_sym_1429 _ = k • aux_sym_1429 l by ext <;> simp [aux_sym_1429]] at this
  have aux_sym_10313 := linear_map_complex_ne_zero_of_exp_lem hχ inv ga key aux_sym_1139 h_step_23378 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, h_step_54887, k₀, t.surjective, fun a z => aux_iff_lem_1042.1 (t.ker.1 z), exp,
    aux_sym_10313⟩, ⟨N, hN, hj⟩, mor⟩

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5247
    aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open Matrix Module NumberField Height

theorem complex_le_of_number_field_finrank_lem {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ}
    (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, AuxNs4488 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x,
        σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := ring_hom_complex_le_of_finrank_lem hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl,
    (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((aux_sym_5167.AuxNs919.log_le_of_ring_hom_complex_lem_2 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_,
      fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem eq_of_ring_hom_complex_lem_83 (e : auxDef_6726 →+* ℂ) (σ : RingAut ℂ) :
    ∃ γ : RingAut auxDef_6726, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ auxDef_6726 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ auxDef_6726 := IsAlgClosure.normal ℚ auxDef_6726
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal auxDef_6726).toRingEquiv, τ.restrictNormal_commutes auxDef_6726⟩

variable {K : intermediateFieldDef_80} {A : SchemeStruct7 K} {e : auxDef_6726 →+* ℂ} {g k N M : ℕ}

theorem AuxNs4899.aux_lem_28189 (F : AuxNs4899 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : algHomDef_172 A, N • P = 0 ∧ AuxNs3789.ringHomDef_94 A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.exp_fld_19.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_,
    (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.fld_491 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : AuxNs257 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem AuxNs4899.aux_eq_zero_lem_2061 [NumberField K] (F : AuxNs4899 A e g) {X : aux_sym_280 g k _ _}
    (c : F.AuxNs151 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p → auxDef_2373 A w) :
    ∃ (L : intermediateFieldDef_80) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (AuxNs5712.auxDef_5311 D * (n * n.factorial + n + 1)) ∧
        ∀ σ : ringHomSubgroupDef (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := aux_lem_23560 aux_lem_20477
    (AuxNs4048.auxDef_3296 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ :=
    AuxNs5712.number_field_finrank_iff_of_finset_lem (DistribMulAction.toAddMonoidEnd (auxDef_8156 K)
    (auxDef_4766 (AuxNs4048.auxDef_3296 A))) fin
    ((aux_lem_20477 _ (AuxNs4048.auxDef_3296 A) _ N₀).2.le.trans
      (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (finset_eq_lem_53 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := aux_lem_15662 K n
  refine ⟨L, ‹_›, deg, le_of_log_lem_11 hK size (ideal_log_le_of_finrank_lem_2 deg S fun w hw hf γ i =>
    (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.aux_lem_28189 N₀ hy
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_83 e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : auxDef_1946 K) • P =
    P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine AuxNs3789.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (schemeRingHomDef_6 e) P.schemeRingHomDef) =
    CategoryTheory.CategoryStruct.comp (schemeRingHomDef_6 e)
      (CategoryTheory.CategoryStruct.comp (schemeRingHomDef_6 (γ : auxDef_6726 →+* auxDef_6726))
        P.schemeRingHomDef)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : auxDef_6726 →+* auxDef_6726) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem aux_sym_280.aux_sym_1519 {C : Type} [AddCommGroup C] {Γ} (X : aux_sym_280 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.aux_decl_183 b x = 0 ∨ ∃ (n : ℤ) (r : auxDef_246 (Fin g) M),
      X.aux_decl_183 b x = complexExpDef_7 (1 / M ^ 2) ^ n * aux_sym_1156 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = aux_decl_185 M l := by
    rw [aux_decl_185, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold aux_sym_280.aux_decl_183
  split_ifs
  · exact .inr (aux_eq_lem_15779 X.aux_sym_5808 _ b ▸ eq_of_matrix_complex_lem_154 X.aux_sym_5808 M₀ d l b)
  · exact .inl rfl

theorem aux_sym_280.le_of_number_field_lem_109 {C : Type} [AddCommGroup C] {Γ} (X : aux_sym_280 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (aux_sym_1156 M X.Ω b₀)⁻¹ * X.aux_decl_183 a x = z.i y ∧
      logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  rw [eq] at hκ
  rcases X.aux_sym_1519 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← eq_of_complex_lem_295,
      eq_of_complex_lem_233 (t := 0) 1 (by push_cast; field_simp; ring), aux_eq_lem_15405])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ aux_sym_6518, mul_left_comm,
      inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (aux_le_lem_8101 _ _ _)

theorem aux_sym_280.aux_lem_7124 {C : Type} [AddCommGroup C] {Γ} (X : aux_sym_280 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {c ε θ} (aux_sym_5355 : MatrixRingHomComplexStruct e X.Ω c ε θ) {b₀} (n₀ : aux_sym_1156 M X.Ω b₀ ≠ 0) (a) {m : ℕ}
      (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((aux_sym_1156 M X.Ω b₀)⁻¹ • X.aux_decl_183 a) x) := by
  have alg (y : auxDef_6726) : IsAlgebraic ℚ (e y) :=
    ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have aux_sym_5344 (j : ℕ) (r : auxDef_246 (Fin g) j) : aux_sym_1156 j X.Ω r = c * e (θ (auxDef_8180 r)) :=
    .trans (congrArg (matrixComplexDef_110 X.Ω) (by
      ext <;> simp [auxDef_9866, aux_sym_10426,
        auxDef_8180])) (aux_sym_5355.aux_sym_5344 (auxDef_8180 r))
  have root (j : ℕ) : complexExpDef_7 (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) :=
    ((aux_sym_5355.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.aux_sym_1519 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [aux_sym_5344] at n₀
  rw [v, aux_sym_5344 M, aux_sym_5344 (M * m), root, mul_left_comm, inv_mul_eq_div,
    mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

end AuxNs4304

end
