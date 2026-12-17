import Mathlib.Data.Rat.Star
import Proofs.MvPolynomial.MvpolyMatrixLinearMapNeZero7
import Proofs.Matrix.MatrixDetFinrankMem2

section
open aux_sym_4781.AuxNs3047
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))} {ϑ : (Fin g → ℂ) → auxDef_246 (Fin g) 4 → ℂ}

noncomputable def matrixLinearMapComplexDef_21 (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (matrixComplexDef_46 H a b).im) (fun _ _ _ => by
    simp [matrixComplexDef_46, mulVec_add])
    (fun _ _ _ => by simp [matrixComplexDef_46, mulVec_smul]) (fun _ _ _ => by
      simp [matrixComplexDef_46]) fun _ _ _ => by simp [matrixComplexDef_46]

theorem eq_of_complex_lem_1040 (h : AuxNs1818 Ω σ Λ (auxDef_12532 g) G)
    (t : AuxNs904 Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (auxDef_6720 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, matrixLinearMapComplexDef_21 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (aux_lem_5580 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.eq_zero_of_complex_lem h.aux_sym_5846 fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v aux_sym_6589 => ?_)), a2⟩
  obtain ⟨L, l1, aux_sym_1247⟩ := ring_hom_complex_iff_lem_11 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from aux_sym_6589, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : auxDef_6720 4 Ω a = σ.symm (c * c₀⁻¹) • auxDef_6720 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.aux_eq_lem_5758,
      h.sg.aux_eq_lem_5758, smul_smul,
      ← eq_inv_smul_iff₀ (ne_zero_of_complex_lem_14 _), smul_smul] at e
    have := (aux_sym_1247.inj _ _).1 ⟨_, e⟩
    rw [show matrixComplexDef_131 Ω 0 = 0 by
      ext; simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.aux_sym_5846.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem aux_eq_lem_16161 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem eq_of_linear_map_complex_lem_24 (h : AuxNs1818 Ω σ Λ (auxDef_12532 g) G) {n : ℕ}
    (hn : n ≠ 0) {U : auxDef_5114 (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ auxDef_12532 g → (U a, a) ∈ G) : (∀ l ∈ auxDef_12532 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ auxDef_12532 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ auxDef_12532 g := by
    simpa [aux_eq_lem_16161 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, aux_eq_lem_16161 hn, map_nsmul, add_sub_cancel]

theorem aux_eq_lem_2093 {l l' : auxDef_5114 (Fin g)} (h : l ∈ auxDef_12532 g)
    (h' : l' ∈ auxDef_12532 g) : ∃ k : ℤ, auxDef_850 l l' = k := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_1952.1 h
  obtain ⟨l', rfl⟩ := aux_iff_lem_1952.1 h'
  exact ⟨_, aux_eq_lem_11825 _ _⟩

theorem aux_iff_lem_1661 {t : ℝ} : complexExpDef_7 (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [complexExpDef_7, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem iff_of_linear_map_complex_lem_2 {p : ℕ} (hp : p ≠ 0) {U : auxDef_5114 (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ auxDef_12532 g → ∀ b, (16 * p) • b ∈ auxDef_12532 g →
      σ (complexExpDef_7 (16 * auxDef_850 a b)) = complexExpDef_7 (matrixLinearMapComplexDef_21 H (U a) (U b))) {l l'}
        (h : l ∈ auxDef_12532 g) (h' : l' ∈ auxDef_12532 g) :
    (∃ k : ℤ, auxDef_850 l l' = p * k) ↔ ∃ k : ℤ,
      matrixLinearMapComplexDef_21 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, aux_eq_lem_16161 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, aux_eq_lem_16161 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, aux_eq_lem_8181, aux_eq_lem_14144,
    smul_eq_mul] at this
  replace this :
    σ (complexExpDef_7 (2 * (auxDef_850 l l' / p : ℝ))) = complexExpDef_7
    (2 * (matrixLinearMapComplexDef_21 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := aux_iff_lem_1661.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans aux_iff_lem_1661)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem aux_eq_lem_2065 {p : ℕ} {l : auxDef_5114 (Fin g)} (h : l ∈ auxDef_12532 g)
    (k : ∀ l' ∈ auxDef_12532 g, ∃ k : ℤ, auxDef_850 l l' = p * k) :
      ∃ l' ∈ auxDef_12532 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := aux_iff_lem_1952.1 h
  choose a ha using fun i => k _ (aux_iff_lem_1952.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (aux_iff_lem_1952.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [aux_eq_lem_11825] at ha hb
  refine ⟨_, aux_iff_lem_1952.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [aux_sym_1429] using ha i
  · simpa [aux_sym_1429] using hb i

theorem complex_exp_of_deriv_lem_2 (s : AuxNs628 Ω) (h : H.IsHermitian)
    (k : ∀ a b, matrixLinearMapComplexDef_21 H (N *ᵥ matrixComplexDef_131 Ω a) (N *ᵥ matrixComplexDef_131 Ω b) = 16 * auxDef_850
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : AuxNs4011 Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      matrixComplexDef_46 H (N *ᵥ matrixComplexDef_131 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ matrixComplexDef_131 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ matrixComplexDef_131 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, matrixComplexDef_46 (Nᴴ * H * N) z y = matrixComplexDef_46 H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [matrixComplexDef_46, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ :=
    complex_deriv_eq_lem_62 s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : matrixComplexDef_131 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • matrixComplexDef_131 Ω a := hP ▸ map_smul P _ _
  have e2 : complexDef_592 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • complexDef_592 a.1 := by
    ext; simp [complexDef_592]
  simp only [← e1, aux_sym_1492, e, complexExpDef_7, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem complex_exp_lem_20 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * matrixComplexDef_46 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (matrixComplexDef_46 H z l + matrixComplexDef_46 H l l / 2)) =
    complexExpDef_7 (matrixLinearMapComplexDef_21 H z l) * Complex.exp (-(Real.pi / 2) * matrixComplexDef_46 H z z) := by
  rw [complexExpDef_7, ← Complex.exp_add, ← Complex.exp_add, eq_of_complex_lem_606, complex_eq_lem_406 h z l]
  congr 1
  have := Complex.sub_conj (matrixComplexDef_46 H z l)
  push_cast at this
  change _ = _ * ((matrixComplexDef_46 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def matrixLinearMapComplexDef_24 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : auxDef_5114 (Fin g) → ℂ) (n : ℕ)
    (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) : Prop :=
  (∀ l ∈ auxDef_12532 g, U l ∈ auxDef_12532 g) ∧ (∀ x ∈ auxDef_12532 g, ∃ l ∈ auxDef_12532 g,
    ∃ y ∈ auxDef_12532 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ auxDef_12532 g → σ (matrixComplexDef_110 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ auxDef_12532 g →
        σ (complexExpDef_7 (auxDef_850 a b)) = complexExpDef_7 (auxDef_850 (U a) (U b))

theorem complex_ne_zero_lem_20 (s : AuxNs628 Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : auxDef_5114 (Fin g) → ℂ)
    (Γ : AddSubgroup (auxDef_5114 (Fin g) × auxDef_5114 (Fin g))), AuxNs628 Ω' ∧
      AuxNs4011 Ω' 1 F ∧
    (∀ l ∈ auxDef_12532 g, ∀ x, F (x + 4 • l) = complexExpDef_7 (4 * auxDef_850 x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ auxDef_12532 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), matrixLinearMapComplexDef_24 Ω σ (d • F) n U ∧ ∀ a, n • a ∈ auxDef_12532 g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_of_complex_lem_29 s σ
  obtain ⟨H, ϑ, t, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h.matrix_linear_map_ne_zero_lem_3
  obtain ⟨pd, it⟩ := eq_of_complex_lem_1040 h t aux_sym_1492
  have sc : ∀ z y, (matrixComplexDef_46 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * matrixLinearMapComplexDef_21 H z y :=
    fun z y => by
    simp [matrixComplexDef_46, matrixLinearMapComplexDef_21, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := matrix_det_ne_zero_lem_43 h.aux_sym_5846
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := aux_sym_4257 (16 * 1) (by omega)
      obtain ⟨u1, aux_sym_8753⟩ := eq_of_linear_map_complex_lem_24 h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := aux_sym_8753 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', aux_sym_6438, e⟩ := aux_sym_8753 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' aux_sym_6438
      obtain ⟨k, hk⟩ :=
        (iff_of_linear_map_complex_lem_2 one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using aux_eq_lem_2093 a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := aux_sym_9087 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := aux_sym_4257 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, aux_sym_8753⟩ := eq_of_linear_map_complex_lem_24 h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := aux_sym_8753 l hl
    obtain ⟨a', a3, rfl⟩ := aux_eq_lem_2065 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (iff_of_linear_map_complex_lem_2 hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.complex_eq_lem_496
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : auxDef_5114 (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ matrixComplexDef_131 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    matrixLinearMapComplexDef_21 H (N *ᵥ matrixComplexDef_131 Ω' a) (N *ᵥ matrixComplexDef_131 Ω' b) = 16 * auxDef_850 a b :=
    fun a b => by
    rw [aux_sym_5404, sc]
    ring
  have ho := complex_exp_of_deriv_lem_2 s' t.aux_sym_8293 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 aux_sym_8407 aux_sym_6691
  have four : ∀ x : auxDef_5114 (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact aux_eq_lem_16161 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => aux_sym_8407 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, aux_sym_1323 _ (aux_sym_6691 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      complex_exp_lem_20 t.aux_sym_8293, c1, aux_eq_lem_8181, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := aux_sym_4257 (4 * n) (by omega)
  obtain ⟨u1, aux_sym_8753⟩ := eq_of_linear_map_complex_lem_24 h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ auxDef_12532 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ auxDef_12532 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => aux_sym_8407 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, aux_sym_2778, e⟩ := aux_sym_8753 _ (aux_sym_6691 x hx)
    exact ⟨l, l1, Ψ.symm y, aux_sym_8407 _ (by simpa using aux_sym_2778), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [auxDef_6720, aux_decl_655, show auxDef_9866 (0 : auxDef_246 (Fin g) 4) = 0 by
      ext <;> simp [auxDef_9866], smul_smul] at this
    simpa [auxDef_850, aux_eq_lem_15405, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = complexExpDef_7 (matrixLinearMapComplexDef_21 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, aux_eq_lem_8181, aux_eq_lem_14144] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end aux_sym_4781.AuxNs5210.AuxNs446

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldDef_80}
  {e : auxDef_6726 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (auxDef_5114 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : auxDef_5114 (Fin g) → ℂ}

theorem aux_ne_zero_lem_483 {a : auxDef_5114 (Fin g)} (h : auxDef_3480 a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ auxDef_12532 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, aux_iff_lem_1952.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem complex_ne_zero_lem_46 (s : AuxNs628 Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : auxDef_5114 (Fin g) → ℂ), AuxNs628 Ω' ∧
    AuxNs4011 Ω' 1 F ∧ (∀ l ∈ auxDef_12532 g, ∀ x,
      F (x + 4 • l) = complexExpDef_7 (4 * auxDef_850 x l) * F x) ∧
    (∃ x, auxDef_3480 x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, matrixLinearMapComplexDef_24 Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := complex_ne_zero_lem_20 s σ
  obtain ⟨a, a1, a2⟩ :=
    aux_lem_19598.exists_mem_open
    (isOpen_ne_fun s.aux_lem_17611.continuous_lem_6
    (continuous_const (y := 0))) (Function.ne_iff.1 s.aux_ne_zero_lem_116)
  obtain ⟨m, m0, hm⟩ := aux_ne_zero_lem_483 a1
  have aux_sym_1403 : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ auxDef_12532 g → (k * n) • a ∈ auxDef_12532 g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, aux_sym_8753⟩, aux_sym_10939⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (aux_sym_8753 a (by rw [mul_comm]; exact aux_sym_1403 _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (aux_iff_lem_1952.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, aux_sym_5719⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (aux_eq_lem_16161 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (aux_sym_5719 c (aux_sym_1403 n hm)) (aux_sym_10939 c hm))
  have e1 := (v3 ((4 * m) • c) (aux_sym_1403 n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := aux_eq_lem_2093 (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), eq_of_complex_lem_233 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_8181] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, aux_eq_lem_14144, hi]
      push_cast
      ring), aux_eq_lem_15405, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have aux_sym_6072 : ∀ {a}, n • a ∈ auxDef_12532 g → (n * (m * (4 * m))) • a ∈ auxDef_12532 g := fun e => by
    rw [mul_comm]
    exact aux_sym_1403 _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (aux_sym_6072 ha)).1, fun b hb =>
    (v3 a (aux_sym_6072 ha)).2 b (aux_sym_6072 hb)⟩⟩
  obtain ⟨l, aux_sym_8407, y, aux_sym_6691, e⟩ := v2 x hx
  exact ⟨l, aux_sym_8407, _, nsmul_mem aux_sym_6691 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem complex_eq_lem_163 (s : AuxNs628 Ω) (p : ∀ l ∈ auxDef_12532 g,
    ∀ x, F (x + 4 • l) = complexExpDef_7 (4 * auxDef_850 x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : matrixLinearMapComplexDef_24 Ω σ F n U) {b} (hb : b ∈ auxDef_12532 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ auxDef_12532 g → aux_decl_655 1 b F x = ε * F x := by
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := aux_sym_8753 b hb
  obtain ⟨k, rfl⟩ := aux_iff_lem_1952.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, aux_sym_6438, e⟩ := aux_sym_8753 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (aux_eq_lem_16161 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.complex_eq_lem_72 k) a)
  rw [aux_decl_655, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (aux_sym_10939 a a3).1,
    (aux_sym_10939 _ (nsmul_mem a1 n)).2 a a3, (aux_sym_10939 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have aux_sym_1112 := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (aux_sym_1429 k) = β, U a = y, n • l₂ = l₃ at c1 m aux_sym_1112 ⊢
  obtain ⟨i, hi⟩ := aux_eq_lem_2093 m aux_sym_6438
  obtain ⟨j, hj⟩ := aux_eq_lem_2093 m aux_sym_1112
  obtain ⟨o, ho⟩ := aux_eq_lem_2093 aux_sym_1112 aux_sym_6438
  rw [aux_decl_655, add_add_add_comm, ← smul_add, p _ (add_mem aux_sym_6438 aux_sym_1112), p _ aux_sym_6438,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
  congr 1
  refine eq_of_complex_lem_233 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_10640, aux_eq_lem_11614,
    aux_eq_lem_8181,
    aux_eq_lem_14144, hi, hj, ho, aux_eq_lem_15463 (a := l₃) (b := y)]
  push_cast
  ring

theorem linear_map_ne_zero_of_complex_lem (h : AuxNs628 Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, AuxNs628 Ω' ∧ matrixComplexDef_203 Ω' (auxDef_6338 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g), (∀ l ∈ auxDef_6338 _,
      U l ∈ auxDef_6338 _) ∧ ∀ a, N • a ∈ auxDef_6338 _ →
      σ (matrixComplexDef_110 Ω (aux_sym_10426 a)) = F (aux_sym_10426 (U a)) ∧
        ∀ b, N • b ∈ auxDef_6338 _ →
          σ (complexExpDef_7 (auxDef_2073 a b : ℚ)) = complexExpDef_7 (auxDef_2073 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, aux_sym_9368⟩, k⟩ := complex_ne_zero_lem_46 h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := aux_ne_zero_lem_483 x1
    refine ⟨aux_decl_655 1 (aux_sym_10426 b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        complex_eq_lem_163 h p m0 hU (aux_iff_lem_853.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ aux_sym_9368]
    · refine Continuous.ext_on aux_lem_19598 (h1.aux_decl_655 s _).continuous_lem_6
        (h1.smul _).continuous_lem_6
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := aux_ne_zero_lem_483 hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := complex_eq_lem_163 h p (by
        positivity) hU (aux_iff_lem_853.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ aux_sym_9368]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, aux_sym_8753⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := linear_map_eq_lem_19 u1
    have e : ∀ a b : auxDef_12653 (Fin g),
      ((auxDef_2073 a b : ℚ) : ℂ) = (auxDef_850 (aux_sym_10426 a) (aux_sym_10426 b) : ℝ) :=
      fun a b => by
      simp [auxDef_850, auxDef_2073, aux_sym_10426, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (aux_sym_8753 _ (aux_iff_lem_647.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (aux_sym_8753 _ (aux_iff_lem_647.2 ha)).2 _ (aux_iff_lem_647.2 hb)]⟩⟩

theorem aux_lem_15547 {c E θ} {Φ : auxDef_8156 M →* AddMonoid.End
    (auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g))} (h : MatrixRingHomComplexStruct e Ω c E θ)
    (hc : c ≠ 0) (k : FinsetStruct6 E θ Φ)
    (u : ∃ m, ∀ g : auxDef_8156 M, ringHomPrimeDef_2 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    LinearMapRingHomComplexStruct E θ Φ := by
  refine ⟨fun r hr => AuxNs2352.aux_lem_51 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.aux_sym_5344] using aux_lem_9821 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable auxDef_6726 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ auxDef_6726).trans (by simp))
  obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_lem_10 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, aux_sym_2616⟩ := linear_map_ne_zero_of_complex_lem h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (aux_sym_2616 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.aux_sym_5344, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end aux_sym_4781.AuxNs5210.AuxNs446

end
