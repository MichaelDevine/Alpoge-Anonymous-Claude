import Proofs.Matrix.MatrixDetLinearMapEq12
import Proofs.NumberField.NumberFieldMatrixDet14

namespace AuxNs4304

open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K aux_sym_9917 aux_sym_9917.J aux_sym_9917.J.aux_sym_7615 aux_sym_4240 aux_sym_4240.aux_sym_7528
open MatrixLinearMapNs2 (aux_sym_151 aux_mem_lem_2119 aux_sym_6682)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AuxStruct297} {e : aux_sym_4014 →+* ℂ}

open CategoryTheory in
theorem complex_eq_lem_703 [NumberField K] {A : AuxNs4256 K} {j : V (Fin g) →+ AuxStruct232 A e} (t : aux_sym_1065 A Ω j) :
    ∃ φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (AuxStruct232 A e), J.aux_sym_10526 Ω j φ ∧
      (∀ σ P, (φ σ P).aux_decl_92 = AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92) ∧ ∀ (σ : RingAut ℂ) (γ : AuxNs181 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → aux_sym_7730 j φ B σ → complexDef_198 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs372.aux_sym_3628.map A (i := algebraMap K aux_sym_4014) e rfl
  have inj : Function.Injective io := AuxNs372.injective_of_ring_hom_lem_3 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : AuxStruct232 A e} (q : n • y = 0) : ∃ P, io P = y :=
    AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (AuxNs372.aux_lem_16877 aux_sym_199) rfl z q
  have fx (σ : AuxNs1944.aux_sym_34 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (AuxStruct232 A e) :=
    { toFun σ := (aux_sym_4629 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 (RingHom.id ℂ) ≫ P.aux_decl_92 = _
        simp [AuxNs372.schemeRingHomDef_27])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.aux_decl_92 =
          AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 (τ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92
        simp [AuxNs372.schemeRingHomDef_27]) }
  have aux_sym_8265 (σ : AuxNs1944.aux_sym_34 (e '' K)) (ν : AuxNs181 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs372.aux_sym_3628.ext (by
    change AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 e ≫ _ =
      AuxNs372.schemeRingHomDef_27 e ≫ AuxNs372.schemeRingHomDef_27 (ν.1 : aux_sym_4014 →+* aux_sym_4014) ≫ _
    rw [← Category.assoc, ← Category.assoc, AuxNs372.AuxNs335.aux_eq_lem_7905, AuxNs372.AuxNs335.aux_eq_lem_7905]
    congr 2
    exact RingHom.ext q)
  have ga : J.aux_sym_10526 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.aux_sym_1139 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := AuxNs372.aux_lem_8912 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_51 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.aux_decl_295 (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have aux_sym_4243 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨aux_sym_7615.aux_decl_371 aux_sym_4243, by rw [← ha, ← ha']; exact aux_sym_8265 _ γ hσ P⟩ ⟨aux_sym_7615.aux_decl_371 aux_sym_4243, by rw [← hb, ← hb']; exact aux_sym_8265 _ γ hσ Q⟩

theorem eq_of_matrix_lem_431 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ AuxNs1836} {c : AuxNs1836} {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : AuxNs3118 r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ, R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine AuxNs1836.aux_lem_266 (((isUnit_transpose _).2 hr).mul_left_cancel (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → AuxNs1836) = 16 • E.map (↑) from map_nsmul (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem linear_map_complex_ne_zero_of_exp_lem {A : SchemeGaloisNs.AuxNs4256 K} {F : AuxNs4899 A e g} {χ E} (hχ : AuxNs947 χ)
    (inv : ∀ s, AuxNs3118 (F.law s) (χ s) E E) {j : V (Fin g) →+ AuxStruct232 (aux_sym_3836 A) e} {φ} (ga : J.aux_sym_10526 Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : AuxNs181 K) B, (∀ z, σ (e z) = e (γ.1 z)) → aux_sym_7730 j φ B σ →
      complexDef_198 j γ σ fun a b => B a b) {T : (AuxNs257 g → ℝ) →ₗ[ℝ] V (Fin g)} (aux_sym_1139 : Function.Surjective T)
    (h_step_23378 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : AuxNs257 g → ℤ, j (T fun i => m i) = 0)
    (hsym : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : AuxNs1944.aux_sym_34 (e '' K)) :
    ∃ G, aux_sym_8435 Ω 1 G ∧ (∀ l, j l = 0 → aux_sym_79 1 (16 • l) G = G) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 → φ σ (j a) = j (U a) ∧
        σ.1 (aux_sym_4578 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have aux_sym_4243 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := eq_of_ring_hom_complex_lem_51 e aux_sym_4243
  obtain ⟨B, G, int, aux_sym_5811, law⟩ := aux_sym_7615.conj ga aux_sym_4243
  have pair := key σ.1 s B hσ (aux_sym_7615.of_linear_map_lem_2 aux_sym_4243 int fun n n0 => (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : AuxNs257 g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have aux_sym_1626 : of D = 16 • E := eq_of_matrix_lem_431 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (matrix_eq_of_linear_map_complex_lem (s := ⟨s.1, s.2⟩) hχ hσ h_step_23378 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * sym a b := by
    obtain ⟨x, rfl⟩ := aux_sym_1139 a
    obtain ⟨y, rfl⟩ := aux_sym_1139 b
    rw [hD, hsym, aux_sym_1626, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (aux_sym_5811 eq).1, (aux_sym_5811 eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem AuxNs4899.aux_lem_19667 [NumberField K] {A : SchemeGaloisNs.AuxNs4256 K} (F : AuxNs4899 A e g) {χ E k}
    (hχ : AuxNs947 χ) (hE : AuxNs1974 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, AuxNs3118 (F.law s) (χ s) E E) : ∃ X : aux_sym_280 g k _ _, F.AuxNs151 X := by
  obtain ⟨Ω, N, C, h_step_54887, hN, hP, hC⟩ := matrix_det_ne_zero_lem_33 F.fld_501 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_step_47143 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_step_54887.aux_lem_29120
  let T : (AuxNs257 g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ aux_sym_5201 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, aux_sym_5201]
    congr 3 <;> exact funext fun i => by simp [T, aux_sym_822, mulVec, dotProduct]
  have h_step_6662 (m : AuxNs257 g → ℤ) : T (fun i => m i) = aux_sym_5846 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, aux_sym_5846, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ AuxStruct232 (aux_sym_3836 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ aux_sym_5201 Ω a) := by rw [← hper]; rfl
  have h_step_23378 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : AuxNs257 g → ℤ) : j (T fun i => m i) = 0 := (h_step_23378 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : aux_sym_1065 (aux_sym_3836 A) Ω j := ⟨F.dim_eq, h_step_54887, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact aux_iff_lem_303.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_step_6662 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_step_47143, fun l hl => by
      obtain ⟨l, rfl⟩ := aux_iff_lem_303.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_step_6662, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show aux_sym_5846 _ = C.det • aux_sym_5846 l by
        ext <;> simp [aux_sym_5846], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have aux_sym_1139 : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_step_47143)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := complex_eq_lem_703 t
  have exp (l) : j (k • aux_sym_5846 l) = 0 := by
    obtain ⟨E', h_step_42058⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero h_step_47143).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, h_step_42058, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_step_6662, mulVec_mulVec, q, smul_mulVec, one_mulVec, show aux_sym_5846 _ = k • aux_sym_5846 l by ext <;> simp [aux_sym_5846]] at this
  have aux_sym_10313 := linear_map_complex_ne_zero_of_exp_lem hχ inv ga key aux_sym_1139 h_step_23378 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, h_step_54887, k₀, t.aux_sym_1139, fun a z => aux_iff_lem_303.1 (t.ker.1 z), exp, aux_sym_10313⟩, ⟨N, hN, hj⟩, mor⟩

end AuxNs4304
