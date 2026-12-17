import Proofs.Polynomial.PolyMatrixDetEq46
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyExists6
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (aux_sym_11009)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560 aux_sym_364)
open aux_sym_10665.P (aux_decl_406 E aux_sym_4150)
open N (AuxNs120 complexDef_122)
open Z.aux_sym_4567 (aux_lem_24750 aux_lem_4067 aux_sym_6450 aux_eq_lem_9659 aux_lem_27576 aux_eq_lem_5421)
open scoped ComplexOrder

theorem small {β : ℂ} (i : IsIntegral ℤ β) (h : ∀ σ : ℂ ≃+* ℂ, ‖σ β‖ < 1) : β = 0 := by
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have r : ∀ b, b ∈ ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots ↔ Polynomial.aeval b (minpoly ℤ β) = 0 := fun b => by
    rw [Polynomial.mem_roots m.ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ((r β).2 (minpoly.aeval ℤ β))
  have k := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic m)
  have l : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) t (fun a b p q => (norm_mul a b).trans_le (mul_le_one₀ p (norm_nonneg _) q))
    norm_one.le fun b hb => by
      obtain ⟨s, rfl⟩ := aux_sym_6671.H.AuxNs6496.ring_hom_complex_eq_of_poly_lem_4 i ((r b).1 (e ▸ Multiset.mem_cons_of_mem hb))
      simpa using (h s.symm).le
  rw [e, Multiset.prod_cons, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Polynomial.coeff_map, eq_intCast,
    norm_intCast] at k
  have z : (minpoly ℤ β).coeff 0 = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast k.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (h (.refl ℂ))))
  obtain ⟨s, e⟩ := aux_sym_6671.H.AuxNs6496.ring_hom_complex_eq_of_poly_lem_4 i (b := 0) (by rw [← Polynomial.coeff_zero_eq_aeval_zero', z, map_zero])
  rw [← e, map_zero]
theorem aux_lem_21968 {n : ℕ} {P A A' : aux_sym_5046 n ℂ} (p : P * P = P) (a : P * A * P = A * P) (d : (aux_decl_406 P A).det = 1) (e : A' * A = 1) :
    P * A' * P = A' * P := by
  have k : A' * P = P * (aux_decl_406 P A)⁻¹ := by
    have := congrArg (A' * P * ·) (mul_nonsing_inv (aux_decl_406 P A) (d ▸ isUnit_one))
    simp only [← mul_assoc, mul_one] at this
    rw [← this, mul_assoc A', aux_decl_406, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, p, a, mul_one, sub_self, add_zero, ← mul_assoc, e, one_mul]
  rw [mul_assoc, k, ← mul_assoc, p]
theorem proj {n : ℕ} (V : Submodule ℂ (aux_sym_3583 n ℂ)) : ∃ P : aux_sym_5046 n ℂ, (∀ v, P *ᵥ v = v ↔ v ∈ V) ∧
    ∀ T : aux_sym_5046 n ℂ, (∀ v ∈ V, T *ᵥ v ∈ V) → P * T * P = T * P := by
  obtain ⟨r, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have a : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v ∈ V := fun v => by rw [LinearMap.toMatrix'_mulVec]; exact (r v).2
  have b : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v = v := fun v m => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)
  exact ⟨_, fun v => ⟨fun k => k ▸ a v, b v⟩, fun T t => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b _ (t _ (a v))])⟩

variable {H D : AuxStruct54} {z : aux_sym_3583 D.n ℝ} {q : ℝ} {x y : aux_sym_3583 H.n ℝ} {a b : ℕ} {c : aux_sym_5046 D.n ℝ} {g' : aux_sym_5046 H.n ℝ} {γ : aux_sym_5527 D.n}
theorem aux_lem_23592 (r : aux_sym_4497 D c) : aux_sym_9407 D D c 0 1 := ⟨fun x => (r.1.2 x).symm, by rw [aux_eq_zero_lem_1359, zero_mul], fun y m => by simpa using r.2 y m,
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det c).2 r.1.1), by rw [one_smul, (aux_lem_20006 r).aux_sym_9261]⟩
theorem aux_sym_303 (r : aux_sym_4497 D c) (f : c *ᵥ D.y₀ = D.y₀) {μ : ℂ} {v : aux_sym_3583 D.n ℂ} (v0 : v ≠ 0) (e : c.map ofReal *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have p := (aux_sym_5219 (show (D.aux_sym_6532 D.y₀).PosDef from D.mem.2)).dotProduct_mulVec_pos v0
  have k : cᵀ * D.aux_sym_6532 D.y₀ * c = D.aux_sym_6532 D.y₀ := by
    have := aux_sym_10665.P.aux_eq_lem_12043 r.1 D.y₀
    rw [f] at this
    rw [this, ← mul_assoc, ← transpose_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ r.1.1, nonsing_inv_mul _ r.1.1, transpose_one,
      one_mul, ← this]
  have t : star (μ • v) ⬝ᵥ (D.aux_sym_6532 D.y₀).map ofReal *ᵥ μ • v = star v ⬝ᵥ (D.aux_sym_6532 D.y₀).map ofReal *ᵥ v := by
    rw [← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show (c.map ofReal)ᴴ = cᵀ.map ofReal from
      Matrix.ext fun _ _ => conj_ofReal _, ← aux_eq_lem_11993, ← aux_eq_lem_11993, k]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ p.ne'] at t
  have := congrArg norm t
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg μ]
theorem aux_sym_162 (m : γ ∈ D.aux_sym_5807 3) : ∃ B : aux_sym_5046 D.n ℤ, γ.1 = 1 + (3 : ℤ) • B := by
  choose B e using (((aux_lem_8125 D 3).1 γ).1 m).2
  exact ⟨of B, eq_add_of_sub_eq' (Matrix.ext fun i j => (e i j).trans (by simp))⟩
theorem aux_decl_517 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : aux_sym_9407 H D φ z q) (cn : auxDef_10560) (k : aux_sym_8323) : ∃ u ∈ H.aux_sym_4913, (fun y => (u y)⁻¹) ∈ H.aux_sym_4913 ∧
    ∀ x ∈ H.X, u x ≠ 0 ∧ ‖u x‖ ^ 2 * aux_decl_156 (aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)) (φ *ᵥ x + z) = aux_decl_156 D (φ *ᵥ x + z) ∧ ∀ g y, AuxNs120 D g →
      complexDef_122 D g (φ *ᵥ x + z) (φ *ᵥ y + z) → u y * D.aux_sym_9256 g (φ *ᵥ x + z) = (aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)).aux_sym_9256 g (φ *ᵥ x + z) * u x := by
  obtain ⟨G, G', r, r', e, f⟩ := aux_eq_lem_9659 (h.mem _ aux_sym_4150)
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ (φ *ᵥ H.y₀ + z) := by rw [← f, i.symm.aux_sym_73]
  have j : ∀ M x, (aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)).aux_sym_9256 M x = D.aux_sym_9256 (i.aux_sym_4629 M) (G' *ᵥ x) := fun M x =>
    (i.aux_sym_9256 (m := aux_sym_10665.P.aux_sym_283 (h.mem _ aux_sym_4150)) (m' := D.mem) f' M x).symm
  have j' : ∀ x, aux_sym_6806 D (G' *ᵥ x) = i.aux_sym_4629 (aux_sym_6806 (aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)) x) := i.aux_sym_6806 (m := aux_sym_10665.P.aux_sym_283 (h.mem _ aux_sym_4150)) (m' := D.mem) f'
  have o : ∀ x ∈ D.X, ∀ M, (aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)).aux_sym_9256 M x * aux_sym_10170 D G' x = D.aux_sym_9256 (G'.map ofReal * M) x := fun x m M => by
    rw [j, ← eq_of_complex_lem_163 r' m, i.aux_lem_11961, mul_assoc, aux_eq_lem_5421 e, mul_one]
  have aux_sym_9003 : ∀ x ∈ D.X, (aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)).aux_sym_9256 (G.map ofReal) x * aux_sym_10170 D G' x = 1 := fun x m => by
    rw [o x m, i.aux_sym_4538, aux_sym_10665.P.aux_eq_lem_13875 cn m]
  refine ⟨fun y => aux_sym_10170 D G' (φ *ᵥ y + z), h.aux_sym_4913 k (aux_sym_10665.P.mem_of_complex_lem_2 cn (G'.map ofReal)), aux_sym_10665.P.aux_sym_9876
    (h.aux_sym_8370.aux_sym_4913 k (aux_sym_10665.P.mem_of_complex_lem_2 (D := aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)) cn (G.map ofReal)))
    fun y m => inv_eq_of_mul_eq_one_left (aux_sym_9003 _ (h.mem y m)), fun x m => ⟨right_ne_zero_of_mul_eq_one (aux_sym_9003 _ (h.mem x m)), ?_,
      fun g y p t => ?_⟩⟩
  · rw [← aux_eq_lem_15060 r' (h.mem x m), aux_sym_10665.aux_decl_156, aux_sym_10665.aux_decl_156, j, j']
  · rw [o _ (h.mem x m), ((cn D).1 _ p _ (h.mem x m) _ t).2.1]
    rfl
theorem aux_sym_6144 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} (h : aux_sym_9407 H D (aux_sym_4062 φ) z q) (cn : auxDef_10560) (bs : D.y₀ = aux_sym_4062 φ *ᵥ H.y₀ + z) (aux_sym_1303 : b * q = a)
    (m : γ ∈ D.aux_sym_5807 3) (m' : g' ∈ aux_sym_11009 H) (i : aux_sym_7426 ℝ γ * aux_sym_4062 φ = aux_sym_4062 φ * g' ∧ aux_sym_7426 ℝ γ *ᵥ z = z) {n : ℕ} (l : D.n ≤ n) (hy : y ∈ H.X) :
    aux_sym_10170 D (aux_sym_7426 ℝ γ) (aux_sym_4062 φ *ᵥ y + z) ^ (b * n.factorial) = aux_sym_10170 H g' y ^ (a * n.factorial) := by
  classical
  obtain ⟨g, L⟩ := h.lift cn bs aux_sym_1303 m'
  obtain ⟨B, hB⟩ := aux_sym_162 m
  have u := L.aux_sym_5026.1.1.1
  have r := aux_sym_6450 (aux_lem_27576 (((aux_lem_8125 D 3).1 γ).1 m).1) (aux_sym_10665.P.aux_lem_2217 L.aux_sym_5026.1)
  have c1 : aux_sym_7426 ℝ γ * g⁻¹ * aux_sym_4062 φ = aux_sym_4062 φ * (1 : aux_sym_5046 H.n ℝ) ∧ (aux_sym_7426 ℝ γ * g⁻¹) *ᵥ z = z := ⟨mul_nonsing_inv g' L.aux_sym_5026.2.1.1 ▸
    aux_lem_7356 i.1 (aux_lem_28311 L.aux_sym_5892.1 u L.aux_sym_5026.2.1.1), by rw [← L.aux_sym_5892.2, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ u, i.2, L.aux_sym_5892.2]⟩
  have c0 := nonsing_inv_mul_cancel_right g (aux_sym_7426 ℝ γ) u
  have aux_sym_4544 := aux_eq_lem_11993 (aux_sym_7426 ℝ γ) g⁻¹
  generalize aux_sym_7426 ℝ γ * g⁻¹ = c at r c1 c0 aux_sym_4544
  have c2 : c *ᵥ D.y₀ = D.y₀ := by rw [bs, aux_decl_833 c1, one_mulVec]
  have aux_sym_10146 : ∀ Z, c.map ofReal *ᵥ (aux_sym_4062 φ).map ofReal *ᵥ Z = (aux_sym_4062 φ).map ofReal *ᵥ Z := fun Z => by
    rw [mulVec_mulVec, ← aux_eq_lem_11993, c1.1, Matrix.mul_one]
  have aux_sym_10046 := (congrArg (Matrix.map · ofReal) c0).symm.trans (aux_eq_lem_11993 c g)
  generalize hG : (aux_sym_7426 ℝ γ).map ofReal = G at aux_sym_10046 aux_sym_4544
  have aux_sym_8244 : G = 1 + (3 : ℂ) • B.map (Int.castRingHom ℂ) := hG ▸ Matrix.ext fun i j => by simp [aux_sym_7426, hB, one_apply, apply_ite, -zsmul_eq_mul]
  have d1 : ∀ P, AuxNs3073 D ((aux_sym_4062 φ).map ofReal) P → P * G * P = G * P → ‖(aux_decl_406 P G).det‖ = 1 := fun P p s => by
    have t := aux_lem_21968 p.1 (L.st P p).1 (L.st P p).2 (aux_eq_lem_5421 (nonsing_inv_mul g u))
    rw [aux_sym_10046, det_eq_lem_33 p.1 (L.st P p).1, (L.st P p).2, mul_one, ← mem_sphere_zero_iff_norm]
    exact aux_lem_26642 (Submonoid.unitSphere ℂ) p.1 (by rw [aux_sym_4544, mul_assoc, mul_assoc, ← t]; simp only [← mul_assoc, s])
      fun μ v v0 e => mem_sphere_zero_iff_norm.2 (aux_sym_303 r c2 v0 e)
  have d2 : ∀ P, AuxNs3073 D ((aux_sym_4062 φ).map ofReal) P → P * G * P = G * P → (aux_decl_406 P G).det = 1 := fun P p s => by
    obtain ⟨β, i, e⟩ := aux_lem_26642
      { carrier := {μ | ∃ β, IsIntegral ℤ β ∧ μ = 1 + 3 * β}
        one_mem' := ⟨0, isIntegral_zero, by ring⟩
        mul_mem' := fun ⟨β, i, e⟩ ⟨β', i', e'⟩ => ⟨_, (i.add i').add ((i.mul i').nsmul 3), by rw [e, e']; ring⟩ } p.1 s
      fun μ v v0 e => ⟨(μ - 1) / 3, ⟨_, B.charpoly_monic, by
        have := aux_sym_196.2 ⟨v, v0, show B.map (Int.castRingHom ℂ) *ᵥ v = ((μ - 1) / 3) • v by
          rw [aux_sym_8244, add_mulVec, one_mulVec, smul_mulVec] at e
          linear_combination (norm := module) (3⁻¹ : ℂ) • e⟩
        rw [charpoly_map] at this
        exact (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots this)⟩, by ring⟩
    rw [e, small i fun σ => ?_, mul_zero, add_zero]
    have s1 : σ.mapMatrix G = G := hG ▸ Matrix.ext fun i j => by simp [aux_sym_7426]
    have := d1 (σ.mapMatrix P) ⟨by rw [← map_mul, p.1], fun Z => by
      have t : σ.mapMatrix (ad D.L ℂ ((aux_sym_4062 φ).map ofReal *ᵥ (σ.symm ∘ Z))) = ad D.L ℂ ((aux_sym_4062 φ).map ofReal *ᵥ Z) :=
        Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mulVec, dotProduct, aux_sym_4062]
      rw [← t, ← map_mul, ← map_mul, p.2, map_mul]⟩ (by rw [← s1, ← map_mul, ← map_mul, s, map_mul])
    rw [← s1, aux_decl_406, ← map_one σ.mapMatrix, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← RingEquiv.map_det, ← aux_decl_406, e, map_add, map_one,
      map_mul, map_ofNat] at this
    have t := norm_sub_le (1 + 3 * σ β) 1
    rw [this, add_sub_cancel_left, norm_mul, norm_one, Complex.norm_ofNat] at t
    linarith
  have d3 : (aux_decl_406 (D.aux_sym_68 D.y₀) (c.map ofReal)).det ^ n.factorial = 1 :=
    aux_lem_26642 (MonoidHom.mker (powMonoidHom n.factorial)) (aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150) (by
      have := (aux_lem_23592 r).aux_sym_68 D.y₀
      rw [add_zero, c2] at this
      rw [this, mul_assoc, aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150]) fun μ v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj (LinearMap.eqLocus (c.map ofReal).mulVecLin (μ • LinearMap.id))
      replace p2 : ∀ T, T * c.map ofReal = c.map ofReal * T → P * T * P = T * P := fun T t => p2 T fun w (k : _ = μ • w) =>
        show c.map ofReal *ᵥ T *ᵥ w = μ • T *ᵥ w by rw [← aux_sym_6373 t, ← mulVec_smul, ← k]; rfl
      have p : AuxNs3073 D ((aux_sym_4062 φ).map ofReal) P := ⟨by simpa using p2 1, fun Z => p2 _ (by rw [← ((aux_lem_23592 r).complex_eq_zero_lem_24 _).1, aux_sym_10146])⟩
      have s := p2 _ rfl
      have t := d2 P p (by rw [aux_sym_10046, mul_assoc, mul_assoc, ← (L.st P p).1]; simp only [← mul_assoc, s])
      rw [aux_sym_10046, det_eq_lem_33 p.1 (L.st P p).1, (L.st P p).2, mul_one, det_eq_prod_roots_charpoly, Multiset.prod_eq_pow_single μ
        fun ν d k => (ne_zero_of_complex_lem_56 p.1 s k).resolve_right fun ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ => d (smul_left_injective ℂ aux_sym_6643 (aux_sym_2416.symm.trans ((p1 w).1 aux_sym_3055)))] at t
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Multiset.count_pos.2 (aux_sym_196.2 ⟨v, v0, show aux_decl_406 P (c.map ofReal) *ᵥ v = μ • v by
        rw [aux_decl_406, s, add_mulVec, sub_mulVec, ← mulVec_mulVec, (p1 v).2 e, one_mulVec, sub_self, add_zero, e]⟩))
        ((Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans (by simpa using l)))
      exact show μ ^ _ = 1 by rw [hk, pow_mul, t, one_pow]
  have aux_sym_2778 := L.aux_sym_5026.2.2 y hy
  rw [aux_sym_10170, hG, aux_sym_10046, eq_of_complex_lem_163 L.aux_sym_5026.1 (h.mem y hy), mul_pow, pow_mul (aux_sym_10170 _ _ _), L.j y hy, ← pow_mul, aux_decl_833 L.aux_sym_5892, aux_sym_10665.P.eq_of_complex_lem_1033,
    aux_sym_10665.P.aux_eq_lem_3567 (N := c.map ofReal) (by
      have := (aux_sym_10665.P.aux_sym_7565 aux_lem_6194 aux_lem_11768 (h.mem _ aux_sym_2778)).2.2
      rw [E, congrArg D.co bs, h.co aux_sym_4150 aux_sym_2778] at this ⊢
      rw [← (aux_lem_23592 r).e2, aux_sym_10146, ← mul_assoc, this]), pow_mul', d3, one_pow, one_mul]
end aux_sym_6671.aux_sym_6529.aux_sym_6270
