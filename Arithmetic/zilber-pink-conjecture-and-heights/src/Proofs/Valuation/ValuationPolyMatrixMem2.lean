import Proofs.Valuation.ValuationMatrixDetIff
import Proofs.Polynomial.PolyMatrixDet92
import Proofs.Polynomial.PolyMatrixDetEq49
import Proofs.Polynomial.PolyMatrixIdealEq2
import Proofs.Matrix.MatrixSubmoduleLinearMap60
import Proofs.Matrix.MatrixSubring

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix Polynomial aux_sym_5566
open AuxNs2424 (AuxNs6111)
section
variable {n : ℕ} {Lt : MatrixSumStruct n} {F : Type} [Field F] [CharZero F]
theorem mem_of_poly_submodule_lem {h : aux_sym_3583 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) (N : Submodule F (aux_sym_3583 n F))
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → x ∈ N) (x : aux_sym_3583 n F) : x ∈ N := by
  obtain ⟨t, z⟩ := z
  refine AuxNs2718.aux_decl_369 (L := Lt) (s := t) (O := {h}) (fun a m => ?_) (fun a m b m' => ?_) N
    (fun χ x w => k _ x (w h (Finset.mem_singleton_self h))) x
  · rw [Finset.mem_singleton.1 m, AuxNs2718.aux_sym_8743, ← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Lagrange.nodal_eq,
      Polynomial.map_prod]
    simp
  · rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m', L.aux_sym_6513]
    simp
theorem aux_eq_lem_5356 {h : aux_sym_3583 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) {A B : aux_sym_5046 n F}
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → A *ᵥ x = B *ᵥ x) : A = B :=
  mulVec_injective (funext (mem_of_poly_submodule_lem z (LinearMap.eqLocus A.mulVecLin B.mulVecLin) k))
theorem aux_lem_11789 (u : (aux_sym_9261 Lt ℚ).det ≠ 0) {y : aux_sym_5046 n F} (a : Lie.AuxNs120 Lt y) {z : aux_sym_3583 n F} (c : Commute y (ad Lt F z)) : y *ᵥ z = z :=
  sub_eq_zero.1 (aux_sym_5531.aux_lem_24962 (det_ne_zero_lem_53 u) (by rw [L.aux_sym_6328, a.1.mul_right_cancel ((a.2 z).symm.trans c.eq), sub_self]))
theorem aux_eq_zero_lem_1707 {E y : aux_sym_5046 n F} (d : Fin n → ℤ) (h : (diagonal fun a => (d a : F)) * E - E * (diagonal fun a => (d a : F)) = (2 : F) • E)
    (A : ∀ x (k : ℤ), k < 0 → Commute x E → (diagonal fun a => (d a : F)) * x - x * (diagonal fun a => (d a : F)) = (k : F) • x → x = 0)
    (c : Commute y E) (a b) (lt : d a < d b) : y a b = 0 := by
  have h1 : ∀ a b, E a b = 0 ∨ d a = d b + 2 := fun a b => or_iff_not_imp_left.2 fun z => by
    have := congrFun (congrFun h a) b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (E a b), ← sub_mul] at this
    exact_mod_cast eq_add_of_sub_eq' (mul_right_cancel₀ z this)
  have := A (.of fun i j => if d i - d j = d a - d b then y i j else 0) _ (sub_neg.2 lt) (Matrix.ext fun i j => by
    have e := congrFun (congrFun c.eq i) j
    simp only [Matrix.mul_apply, of_apply] at e ⊢
    by_cases f : d i - d j = d a - d b + 2
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e.trans (Finset.sum_congr rfl fun l _ => ?_))
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), zero_mul]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), mul_zero]) (Matrix.ext fun i j => by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
    split_ifs with f
    · rw [← f, Int.cast_sub, smul_eq_mul]
      ring
    · simp)
  simpa using congrFun (congrFun this a) b
theorem aux_lem_18091 (A : Subring F) {m : ℕ} (h0 : m ≠ 0) (h : (m : F)⁻¹ ∈ A) : IsUnit (m : A) :=
  IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)))
omit [CharZero F] in
theorem of_ring_hom_lem_149 {F' : Type} [Field F'] (f : F →+* F') {g : aux_sym_5046 n F} (h : Lie.AuxNs120 Lt (g.map f)) : Lie.AuxNs120 Lt g := by
  have e : ∀ x, (ad Lt F x).map f = ad Lt F' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  refine ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h.1).ne_zero ?_),
    fun x => Matrix.map_injective f.injective ?_⟩
  · exact (f.map_det g).symm.trans (by rw [z, map_zero])
  · simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ x) = g.map f *ᵥ f ∘ x from funext (RingHom.map_mulVec f g _)]
    exact h.2 _
omit [CharZero F] in
theorem aux_sym_8373.map {F' : Type} [Field F'] (f : F →+* F') {g : aux_sym_5046 n F} (h : aux_sym_8373 g) : aux_sym_8373 (g.map f) := by
  refine (Separable.map (f := f) h).of_dvd (minpoly.dvd _ _ ?_)
  rw [show g.map f = f.mapMatrix g from rfl, ← map_aeval_eq_aeval_map (RingHom.ext fun a => (diagonal_map (map_zero f)).symm),
    minpoly.aeval, map_zero]
variable {l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {Λ : aux_sym_5566.AuxStruct24 l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : aux_sym_5046 n F}
omit [CharZero F] in
theorem aux_lem_12506 (d : Fin n → F) : AuxNs6441 H ν (diagonal d) := aux_iff_lem_1697.2 (blockTriangular_diagonal d)
theorem aux_lem_23147 (σ : Std H) {A : Subring F} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) (h : g ∈ aux_sym_10408 H Λ A ρ) : AuxNs6441 H ν g :=
  fun i j a => ((aux_sym_10533 σ F).aux_le_lem_4187 (C := ⟨⟨{v | 0 ≤ v ⬝ᵥ ν}, fun {x y} (a : 0 ≤ x ⬝ᵥ ν) (b : 0 ≤ y ⬝ᵥ ν) =>
    show 0 ≤ (x + y) ⬝ᵥ ν by rw [add_dotProduct]; exact add_nonneg a b⟩,
    (zero_dotProduct ν).ge⟩) (fun i _ b => r i b.2) h).2 i j fun b => a.not_ge (sub_nonneg.1 (LE.le.trans_eq b (sub_dotProduct _ _ ν)))
theorem aux_ne_zero_lem_29 (δ : aux_sym_10.AuxNs1249 H O.toSubring) (a : Lie.AuxNs120 H.L g) (aux_sym_1793 : ¬ aux_sym_8373 g) : ∃ k ∈ G H ⊤ O.toSubring, ∃ ν, ∃ z ≠ 0,
    (∀ y, Commute y g → AuxNs6441 H ν (k * y * k⁻¹)) ∧ (∀ i, (k *ᵥ z) i ≠ 0 → 0 < H.wt i ⬝ᵥ ν) ∧
    ∀ y, Lie.AuxNs120 H.L y → Commute y g → y *ᵥ z = z := by
  have σ := δ.aux_sym_8325
  have u := (aux_sym_10533 σ ℚ).aux_sym_9261.ne_zero
  obtain ⟨s, z, h, aux_sym_7167, aux_sym_4350, -, -, -, -, aux_sym_725, aux_sym_5151, h_step_51152⟩ := poly_exp_eq_zero_of_det_lem u a
  obtain ⟨_, -, nil⟩ := aux_lem_11731 _ _ H σ
  obtain ⟨k, aux_sym_5336, ν, aux_sym_5555⟩ := nil ⊤ F h (eq_top_iff.2 fun x _ => mem_of_poly_submodule_lem aux_sym_7167 _ (fun i x b =>
    Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 b)) x)
  rw [aux_sym_8422 two_ne_zero.isUnit] at aux_sym_5336
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  obtain ⟨v, v1, t, t1, k₀, aux_sym_3657, e⟩ := δ.aux_sym_5282 (fun a b _ => r1 a b) aux_sym_5336
  obtain ⟨-, aux_sym_7635, aux_sym_4725⟩ := aux_lem_26682 σ aux_sym_5336
  have hm := ((aux_sym_10533 σ F).aux_lem_22736 aux_sym_5336).2
  have f : AuxNs6441 H ν (v * t) := (aux_lem_23147 σ r2 v1).mul (let ⟨d, b⟩ := aux_eq_lem_6182 t1; b ▸ aux_lem_12506 d)
  have aux_sym_1952 : IsUnit (v * t) := isUnit_of_mul_isUnit_left (e ▸ of_subring_lem_10 σ aux_sym_5336)
  have e0 : k₀ = (v * t)⁻¹ * k := by rw [e, ← Matrix.mul_assoc, (aux_lem_13553 aux_sym_1952).2, Matrix.one_mul]
  have e1 : ad H.L F (k *ᵥ h) *ᵥ k *ᵥ z = (2 : F) • k *ᵥ z := by rw [← L.aux_sym_10576.aux_sym_1028 hm, aux_sym_4350, mulVec_smul]
  have e2 : ∀ x, aux_sym_4629 aux_sym_4725 aux_sym_7635 (ad H.L F (k *ᵥ x)) = ad H.L F x := fun x => by
    rw [show aux_sym_4629 aux_sym_4725 aux_sym_7635 _ = k⁻¹ * _ * k from rfl, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, aux_sym_4725, Matrix.one_mul]
  refine ⟨k₀, aux_sym_3657, ν, z, mt aux_sym_725 aux_sym_1793, fun y c => ?_, fun i b => ?_, fun y b c => aux_lem_11789 u b (aux_sym_5151 y c)⟩
  · rw [show k₀⁻¹ = k⁻¹ * (v * t) from inv_eq_left_inv (by rw [Matrix.mul_assoc, ← e, aux_sym_4725]), e0, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ k, Matrix.mul_assoc _ _ k⁻¹]
    refine ((f.aux_decl_130 aux_sym_1952).mul (aux_eq_zero_lem_1707 (E := ad H.L F (k *ᵥ z)) _ (by rw [← aux_sym_5555, ← L.aux_eq_lem_5927, e1, L.aux_sym_8511]) (fun x c c0 b d => ?_)
      (L.aux_sym_10576.aux_eq_lem_13733 hm aux_sym_7635 z ▸ (aux_sym_5151 y c).map (aux_sym_4629 aux_sym_7635 aux_sym_4725)))).mul f
    have := h_step_51152 (aux_sym_4629 aux_sym_4725 aux_sym_7635 x) c c0 (e2 z ▸ b.map _) (by
      rw [← e2 h, ← map_mul, ← map_mul, ← map_sub, aux_sym_5555, d, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])
    rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← aux_sym_7635, Matrix.mul_assoc k, ← Matrix.mul_assoc _ k, Matrix.mul_assoc k,
      show k⁻¹ * x * k = 0 from this, Matrix.mul_zero, Matrix.zero_mul]
  · rw [e0, ← mulVec_mulVec, mulVec, dotProduct] at b
    obtain ⟨j, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have := congrFun e1 j
    rw [aux_sym_5555, mulVec_diagonal] at this
    have h2 : H.wt j ⬝ᵥ ν = 2 := by exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul b) this
    have := mt (f.aux_decl_130 aux_sym_1952 i j) (left_ne_zero_of_mul b)
    omega
theorem aux_sym_9896 (δ : aux_sym_10.AuxNs1249 H O.toSubring) (h : ϖ.1 ∈ O.toSubring) (a : g ∈ G H Λ O.toSubring) (f : AuxNs6441 H ν g) :
    H.aux_sym_9569 ν ϖ * g * H.aux_sym_9569 (-ν) ϖ ∈ G H Λ O.toSubring := δ.int
  (mul_mem (mul_mem (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _)) (aux_lem_22657 le_rfl le_top a)) (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _))) fun i j => by
    rw [aux_sym_7836.AuxNs4060.aux_sym_9569, aux_sym_7836.AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul]
    by_cases b : H.wt i ⬝ᵥ ν < H.wt j ⬝ᵥ ν
    · rw [f i j b, mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      exact mul_mem (aux_sym_10.aux_mem_lem_2558 h (by rw [dotProduct_neg]; omega)) (aux_mem_lem_2079 δ.two a i j)
theorem aux_sym_8017 {A : Subring F} [IsLocalRing A] (γ : aux_sym_8465 H A) (δ : aux_sym_10.AuxNs1249 H A) (h : ϖ.1 ∈ A)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : AuxNs6111 H Λ A ϖ μ g) :
    ∃ μ', aux_sym_5566.aux_sym_8668 H Λ μ μ' ∧ ∃ k ∈ G H Λ A, AuxNs6441 H ν k ∧ ∃ k' ∈ G H Λ A, g = k * H.aux_sym_9569 μ' ϖ * k' := by
  obtain ⟨_, aux_sym_5270, k', aux_sym_5555, rfl⟩ := hg
  obtain ⟨k, aux_sym_5336, rfl⟩ := aux_sym_10.aux_lem_1765 γ.two aux_sym_5270
  obtain ⟨ρ, r1, r2, -⟩ := γ.aux_sym_8325.refine ν
  obtain ⟨η, e1, e2, -⟩ := γ.aux_sym_8325.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, aux_sym_7098⟩, y, aux_sym_2778, v, v1, y2, rfl⟩ := γ.local_ring_eq_lem_17 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) aux_sym_5336
  obtain ⟨μ', hμ⟩ := aux_sym_10.aux_decl_343 w μ
  obtain ⟨-, z, aux_sym_7014, aux_sym_619⟩ := aux_iff_lem_405.1 (mul_mem (Submonoid.mem_comap.1 (γ.aux_decl_255 δ (IsLocalRing.residue A) (M := (AuxNs6851 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (aux_sym_1708 A.subtype γ.two i c ▸ aux_mem_lem_2770 a b c.2 (by
      have := mul_mem (aux_sym_10.aux_mem_lem_2558 h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => aux_le_lem_7036 (aux_sym_10.aux_sym_5801 γ.two (aux_lem_7219 a))) aux_sym_2778 y2)) (aux_le_lem_2775 h e2 (aux_sym_10.aux_mem_lem_1301 γ.two v1)))
  refine ⟨μ', ⟨_, aux_sym_7098, hμ⟩, _, aux_lem_27901 (aux_sym_10.aux_mem_lem_1301 γ.two u1), aux_lem_23147 γ.aux_sym_8325 r2 (aux_sym_10.aux_mem_lem_1301 γ.two u1), _,
    mul_mem (mul_mem (aux_sym_10.aux_sym_5801 γ.two s1) aux_sym_7014) aux_sym_5555, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), aux_sym_619, ← mul_assoc, mul_assoc _ _ (H.aux_sym_9569 μ ϖ),
    (of_ring_hom_lem_12 A.subtype s2).aux_sym_9569 hμ]
  simp only [mul_assoc]
theorem aux_lem_24932 (γ : aux_sym_8465 H O.toSubring) (δ : aux_sym_10.AuxNs1249 H O.toSubring) (d : idealDef O ϖ) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1)
    (w : AuxNs6111 H Λ O.toSubring ϖ μ g) (f : AuxNs6441 H ν g) : AuxNs6111 H Λ O.toSubring ϖ μ (H.aux_sym_9569 ν ϖ * g * H.aux_sym_9569 (-ν) ϖ) := by
  obtain ⟨-, h, d⟩ := d
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨μ', c, k, aux_sym_5336, aux_sym_5555, k', aux_sym_3657, rfl⟩ := aux_sym_8017 γ δ h (fun a b => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (d.le b)
    exact (Units.inv_mul_cancel_left ϖ r.1).symm ▸ r.2) m ν w
  obtain ⟨s, s1, s2⟩ := γ.eq_of_subring_lem_8 c
  have f' := AuxNs6441.mul (g := H.aux_sym_9569 (-μ') ϖ) (aux_lem_12506 _) ((aux_sym_5555.aux_decl_130 (of_subring_lem_10 γ.aux_sym_8325 aux_sym_5336)).mul f)
  rw [← Matrix.mul_assoc k⁻¹, ← Matrix.mul_assoc k⁻¹, (aux_lem_26682 γ.aux_sym_8325 aux_sym_5336).2.2, Matrix.one_mul, ← Matrix.mul_assoc, aux_eq_lem_9752,
    Matrix.one_mul] at f'
  refine ⟨_, mul_mem (aux_sym_9896 δ h aux_sym_5336 aux_sym_5555) s1, _, mul_mem (aux_lem_26682 γ.aux_sym_8325 s1).1 (aux_sym_9896 δ h aux_sym_3657 f'), ?_⟩
  rw [Matrix.mul_assoc _ s, s2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s, (aux_lem_26682 γ.aux_sym_8325 s1).2.1, Matrix.one_mul, ← Matrix.mul_assoc _ (H.aux_sym_9569 μ' ϖ) (H.aux_sym_9569 ν ϖ * _), aux_lem_19528,
    ← Matrix.mul_assoc _ (H.aux_sym_9569 ν ϖ), aux_lem_19528, neg_add_cancel_comm]
end
theorem Loc.S.aux_sym_35 {p n : ℕ} {e : Loc p} {M : aux_sym_5046 n e.K} (s : e.S M) {w : aux_sym_3583 n e.K} (h : M *ᵥ w = w) : w = 0 := funext fun i => by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (w k)) ⟨i, Finset.mem_univ i⟩
  by_contra h0
  have h2 : 0 < e.w.V.valuation (w k) := ((Valuation.pos_iff _).2 fun z => h0 (Subtype.ext z)).trans_le (hk i (Finset.mem_univ _))
  refine (congrArg (fun x : e.K => e.w.V.valuation x) (congrFun h k)).not_lt ?_
  rw [mulVec, dotProduct, AddSubmonoidClass.coe_finset_sum]
  exact Valuation.map_sum_lt _ h2.ne' fun l _ => (e.w.V.valuation.map_mul _ _).trans_lt
    ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.aux_sym_117.2 (s k l))))
def auxDef_2314 : Prop := auxDef_3532 fun e _ => ∀ x b j : aux_sym_5046 e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.aux_sym_7894 ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ aux_sym_8373 x → ∃ h : ℕ → aux_sym_5046 e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.aux_sym_7894 ⊤ e.μ b (h i) ∧ e.AuxNs4741 (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.AuxNs4741 (h i) (g * h i')
theorem aux_lem_62 (aux_sym_7314 : auxDef_6781) : auxDef_2314 := fun s => by
  obtain ⟨c, c0, aux_sym_9587⟩ := s.hH.1.aux_sym_9587
  refine ⟨c, c0, fun p e aux_sym_4847 hc x b j x1 aux_sym_9368 aux_sym_6691 aux_sym_4350 aux_sym_5404 aux_sym_725 aux_sym_7898 aux_sym_7167 aux_sym_1793 => ?_⟩
  subst aux_sym_4847
  have σ := e.hH.1
  have aux_sym_3308 := (aux_sym_7314.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := aux_sym_3308.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : aux_sym_5046 e.s.N e.K, y.map e.σ = y → ∃ y₀ : aux_sym_5046 e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : aux_sym_5046 e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.aux_sym_344 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := aux_sym_9587 c le_rfl _ (aux_lem_18091 e.W.toSubring c.factorial_ne_zero ((e.aux_sym_3482 _).2 u))
  obtain ⟨x, rfl⟩ := up x aux_sym_9368
  obtain ⟨k₀, aux_sym_5270, ν, z, z0, p1, p2, aux_sym_838⟩ := aux_ne_zero_lem_29 (O := e.W.comap F.subtype) (aux_sym_9587 c le_rfl _ (aux_lem_18091
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.aux_sym_3482 _).2 u))).2 (of_ring_hom_lem_149 _ ((aux_sym_10533 σ _).aux_lem_22736 x1)) (mt (aux_sym_8373.map _) aux_sym_1793)
  have aux_sym_5336 : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := mem_of_ring_hom_lem_11 two_ne_zero.isUnit _ (fun _ h => h) aux_sym_5270
  have aux_sym_5555 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have aux_sym_1323 : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      AuxNs6441 e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (of_subring_lem_10 σ aux_sym_5270), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have aux_sym_1492 : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at aux_sym_5336 aux_sym_5555 aux_sym_1323 aux_sym_1492
  obtain ⟨i0, aux_sym_7635, aux_sym_4725⟩ := aux_lem_26682 σ aux_sym_5336
  have aux_sym_1850 : ∀ ν, k⁻¹ * e.H.aux_sym_9569 (-ν) e.ϖ * (e.H.aux_sym_9569 ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, aux_eq_lem_9752, Matrix.one_mul, aux_sym_4725]
  have hσ : ∀ ν, (k⁻¹ * e.H.aux_sym_9569 ν e.ϖ).map e.σ = k⁻¹ * e.H.aux_sym_9569 ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (of_subring_lem_10 σ aux_sym_5336) e.σ.toRingHom).trans (congrArg _ aux_sym_5555)) ((aux_sym_10593 e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.aux_sym_9569 (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (aux_lem_22657 le_rfl le_top i0) (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _)), ?_⟩,
    ⟨_, aux_sym_9896 δ hϖ (mul_mem (mul_mem aux_sym_5336 aux_sym_7167) i0) (aux_sym_1323 i j aux_sym_4350 aux_sym_725), ?_⟩, fun i' lt g g1 g2 aux_sym_8244 ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := aux_sym_7898
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := aux_lem_24932 (μ := e.μ) γ δ aux_sym_3308 (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem aux_sym_5336 a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (aux_sym_1323 i b aux_sym_6691 aux_sym_5404)
    rw [hσ, inv_eq_right_inv (aux_sym_1850 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← aux_sym_1850 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [aux_sym_838 g (of_ring_hom_lem_149 _ ((aux_sym_10533 σ _).aux_lem_22736 g1)) (cm aux_sym_8244)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.aux_sym_9569 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.aux_sym_9569 (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, aux_sym_7836.AuxNs4060.aux_sym_9569, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (aux_sym_1492 a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.aux_sym_35 (Loc.S.mul (aux_mem_lem_2079 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.aux_sym_117.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.aux_sym_9569 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (aux_sym_1850 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), aux_sym_1850, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← aux_sym_1850 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]

end aux_sym_6671.aux_sym_4504
