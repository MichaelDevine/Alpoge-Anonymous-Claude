import Proofs.Matrix.MatrixLinearMapRingHomIff
import Proofs.MvPolynomial.MvpolyMatrixLinearMapNeZero5
import Proofs.Matrix.MatrixDetFinrankDefs
import Proofs.Scheme.SchemeGaloisIntermediateFieldExists

namespace aux_sym_9917.J

open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K Filter Topology aux_sym_6445
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → aux_sym_6119 (Fin g) 4 → ℂ}

noncomputable def matrixLinearMapComplexDef_26 (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (aux_sym_106 H a b).im) (fun _ _ _ => by simp [aux_sym_106, mulVec_add])
    (fun _ _ _ => by simp [aux_sym_106, mulVec_smul]) (fun _ _ _ => by simp [aux_sym_106]) fun _ _ _ => by simp [aux_sym_106]

theorem eq_of_complex_lem_325 (h : aux_sym_2711 Ω σ Λ (aux_sym_5109 g) G) (t : aux_sym_3548 Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (aux_sym_317 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, matrixLinearMapComplexDef_26 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (aux_lem_33308 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.aux_sym_233 h.aux_sym_5846 fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v aux_sym_6589 => ?_)), a2⟩
  obtain ⟨L, l1, aux_sym_1247⟩ := ring_hom_complex_iff_lem_7 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from aux_sym_6589, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : aux_sym_317 4 Ω a = σ.symm (c * c₀⁻¹) • aux_sym_317 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.aux_eq_lem_3278, h.sg.aux_eq_lem_3278, smul_smul, ← eq_inv_smul_iff₀ (aux_ne_zero_lem_866 _), smul_smul] at e
    have := (aux_sym_1247.inj _ _).1 ⟨_, e⟩
    rw [show aux_sym_5201 Ω 0 = 0 by ext; simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.aux_sym_5846.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem aux_eq_lem_15454 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem eq_of_linear_map_complex_lem_20 (h : aux_sym_2711 Ω σ Λ (aux_sym_5109 g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ aux_sym_5109 g → (U a, a) ∈ G) : (∀ l ∈ aux_sym_5109 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ aux_sym_5109 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ aux_sym_5109 g := by
    simpa [aux_eq_lem_15454 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, aux_eq_lem_15454 hn, map_nsmul, add_sub_cancel]

theorem aux_eq_lem_10124 {l l' : V (Fin g)} (h : l ∈ aux_sym_5109 g) (h' : l' ∈ aux_sym_5109 g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := MatrixLinearMapNs2.aux_sym_9014.1 h
  obtain ⟨l', rfl⟩ := MatrixLinearMapNs2.aux_sym_9014.1 h'
  exact ⟨_, aux_eq_lem_5543 _ _⟩

theorem aux_iff_lem_833 {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem iff_of_linear_map_complex_lem_3 {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ aux_sym_5109 g → ∀ b, (16 * p) • b ∈ aux_sym_5109 g →
      σ (ex (16 * sym a b)) = ex (matrixLinearMapComplexDef_26 H (U a) (U b))) {l l'} (h : l ∈ aux_sym_5109 g) (h' : l' ∈ aux_sym_5109 g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, matrixLinearMapComplexDef_26 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, aux_eq_lem_15454 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, aux_eq_lem_15454 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, aux_eq_lem_6377, aux_eq_lem_9227, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (matrixLinearMapComplexDef_26 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := aux_iff_lem_833.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans aux_iff_lem_833)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem aux_eq_lem_693 {p : ℕ} {l : V (Fin g)} (h : l ∈ aux_sym_5109 g)
    (k : ∀ l' ∈ aux_sym_5109 g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ aux_sym_5109 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := MatrixLinearMapNs2.aux_sym_9014.1 h
  choose a ha using fun i => k _ (MatrixLinearMapNs2.aux_sym_9014.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (MatrixLinearMapNs2.aux_sym_9014.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [aux_eq_lem_5543] at ha hb
  refine ⟨_, MatrixLinearMapNs2.aux_sym_9014.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [aux_sym_5846] using ha i
  · simpa [aux_sym_5846] using hb i

theorem complex_exp_of_deriv_lem (s : aux_sym_4990 Ω) (h : H.IsHermitian)
    (k : ∀ a b, matrixLinearMapComplexDef_26 H (N *ᵥ aux_sym_5201 Ω a) (N *ᵥ aux_sym_5201 Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : aux_sym_8435 Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      aux_sym_106 H (N *ᵥ aux_sym_5201 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ aux_sym_5201 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ aux_sym_5201 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, aux_sym_106 (Nᴴ * H * N) z y = aux_sym_106 H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [aux_sym_106, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := MvpolyMatrixNs57.aux_sym_5811 s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : aux_sym_5201 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • aux_sym_5201 Ω a := hP ▸ map_smul P _ _
  have e2 : aux_sym_822 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • aux_sym_822 a.1 := by ext; simp [aux_sym_822]
  simp only [← e1, aux_sym_1492, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem complex_exp_lem_21 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * aux_sym_106 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (aux_sym_106 H z l + aux_sym_106 H l l / 2)) =
    ex (matrixLinearMapComplexDef_26 H z l) * Complex.exp (-(Real.pi / 2) * aux_sym_106 H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, MvpolyMatrixNs57.eq_of_complex_lem_586, MvpolyMatrixNs57.complex_eq_lem_631 h z l]
  congr 1
  have := Complex.sub_conj (aux_sym_106 H z l)
  push_cast at this
  change _ = _ * ((aux_sym_106 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def matrixLinearMapComplexDef_3 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ aux_sym_5109 g, U l ∈ aux_sym_5109 g) ∧ (∀ x ∈ aux_sym_5109 g, ∃ l ∈ aux_sym_5109 g, ∃ y ∈ aux_sym_5109 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ aux_sym_5109 g → σ (aux_sym_4578 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ aux_sym_5109 g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem complex_ne_zero_lem_33 (s : aux_sym_4990 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), aux_sym_4990 Ω' ∧ aux_sym_8435 Ω' 1 F ∧
    (∀ l ∈ aux_sym_5109 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ aux_sym_5109 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), matrixLinearMapComplexDef_3 Ω σ (d • F) n U ∧ ∀ a, n • a ∈ aux_sym_5109 g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_of_complex_lem_47 s σ
  obtain ⟨H, ϑ, t, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h.aux_sym_1413
  obtain ⟨pd, it⟩ := eq_of_complex_lem_325 h t aux_sym_1492
  have sc : ∀ z y, (aux_sym_106 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * matrixLinearMapComplexDef_26 H z y := fun z y => by
    simp [aux_sym_106, matrixLinearMapComplexDef_26, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := matrix_det_ne_zero_lem_39 h.aux_sym_5846
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := aux_sym_4257 (16 * 1) (by omega)
      obtain ⟨u1, aux_sym_8753⟩ := eq_of_linear_map_complex_lem_20 h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := aux_sym_8753 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', aux_sym_6438, e⟩ := aux_sym_8753 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' aux_sym_6438
      obtain ⟨k, hk⟩ := (iff_of_linear_map_complex_lem_3 one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using aux_eq_lem_10124 a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := aux_sym_9087 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := aux_sym_4257 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, aux_sym_8753⟩ := eq_of_linear_map_complex_lem_20 h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := aux_sym_8753 l hl
    obtain ⟨a', a3, rfl⟩ := aux_eq_lem_693 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (iff_of_linear_map_complex_lem_3 hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.aux_lem_29120
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ aux_sym_5201 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, matrixLinearMapComplexDef_26 H (N *ᵥ aux_sym_5201 Ω' a) (N *ᵥ aux_sym_5201 Ω' b) = 16 * sym a b := fun a b => by
    rw [aux_sym_5404, sc]
    ring
  have ho := complex_exp_of_deriv_lem s' t.aux_sym_8293 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 aux_sym_8407 aux_sym_6691
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact aux_eq_lem_15454 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => aux_sym_8407 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, aux_sym_1323 _ (aux_sym_6691 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      complex_exp_lem_21 t.aux_sym_8293, c1, aux_eq_lem_6377, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := aux_sym_4257 (4 * n) (by omega)
  obtain ⟨u1, aux_sym_8753⟩ := eq_of_linear_map_complex_lem_20 h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ aux_sym_5109 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ aux_sym_5109 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => aux_sym_8407 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, aux_sym_2778, e⟩ := aux_sym_8753 _ (aux_sym_6691 x hx)
    exact ⟨l, l1, Ψ.symm y, aux_sym_8407 _ (by simpa using aux_sym_2778), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [AuxNs2092.K.aux_sym_317, aux_sym_79, show aux_sym_283 (0 : aux_sym_6119 (Fin g) 4) = 0 by ext <;> simp [aux_sym_283], smul_smul] at this
    simpa [sym, aux_eq_lem_5043, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (matrixLinearMapComplexDef_26 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, aux_eq_lem_6377, aux_eq_lem_9227] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end aux_sym_9917.J
