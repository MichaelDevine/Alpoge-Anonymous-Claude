import Proofs.Matrix.MatrixTraceSubmoduleLt3
import Proofs.IntermediateField.IntermediateFieldMatrixDetEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix Complex aux_sym_6671.Lie aux_sym_6671.L aux_sym_6671.Top aux_sym_6671.Top.U
open scoped ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : aux_sym_6424} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Finset (Fin r → ℤ)} {ϖ : Fin r → ℤ}

theorem aux_sym_1184 (d : A.det ≠ 0) (aux_sym_2926 : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) : s.card ≤ 3 ^ r :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1) (fun m => ϖ - m ᵥ* A)
    (fun m a => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (aux_sym_2926 m a i)))) fun a _ b _ e =>
      sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).trans_eq (by simp)
theorem prod_iff_of_complex_lem (a : ∀ m, m ∈ s ↔ aux_decl_482 A ϖ m) (aux_sym_2926 : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) (o : 0 ∈ s) {c : Fin r → ℂ} (c0 : ∀ i, c i ≠ 0)
    (y : s → ℂ) : (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * c i = y m) ↔
      y = fun m => ∏ i, (c i)⁻¹ ^ m.1 i := by
  have k : ∀ (m : Fin r → ℤ) j, (∏ i, (c i)⁻¹ ^ (m + Pi.single j 1 : Fin r → ℤ) i) * c j = ∏ i, (c i)⁻¹ ^ m i := fun m j => by
    simp only [Pi.add_apply, zpow_add₀ (inv_ne_zero (c0 _)), Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single (f := fun i => (c i)⁻¹ ^ (Pi.single j 1 : Fin r → ℤ) i) j
      (fun i _ d => by rw [Pi.single_eq_of_ne d, zpow_zero]) (by simp), Pi.single_eq_same, zpow_one, inv_mul_cancel_right₀ (c0 j)]
  refine ⟨fun ⟨u, v⟩ => funext fun ⟨m, b⟩ => ?_, by rintro rfl; exact ⟨by simp, fun m m' i e => by simp only [e, k]⟩⟩
  have w := (a m).1 b
  induction w with
  | z => exact u.trans (by simp)
  | s m i w ih =>
    have q := (a m).2 w
    have t := abs_le.1 (aux_sym_2926 m q i)
    generalize (ϖ - m ᵥ* A) i = x at b t
    obtain rfl | rfl | rfl : x = 1 ∨ x = 0 ∨ x = -1 := by omega
    · exact mul_right_cancel₀ (c0 i) ((v ⟨m, q⟩ ⟨_, b⟩ i rfl).trans ((ih q).trans (k m i).symm))
    · simpa only [Pi.single_zero, add_zero] using ih q
    · have e : m = m + Pi.single i (-1) + Pi.single i 1 := by rw [Pi.single_neg, neg_add_cancel_right]
      exact (v ⟨_, b⟩ ⟨m, q⟩ i e).symm.trans ((congrArg (· * c i) ((ih q).trans
        (congrArg (fun m : Fin r → ℤ => ∏ i, (c i)⁻¹ ^ m i) e))).trans (k _ i))
theorem complex_finset_iff_lem (P : AuxNs2409 L J E A ⊤) (aux_sym_5952 : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E) (aux_sym_1303 : Ab A (Set.range P.μ)) :
    ∃ (s : Finset (Fin r → ℤ)) (o : 0 ∈ s), s.card ≤ 3 ^ r ∧ ∃ Q : aux_sym_96 L J E s,
      (∀ i, Q.ρ (P.e i) = aux_sym_9407 s i ∧ Q.ρ (P.f i) = (aux_sym_9407 s i)ᵀ) ∧
      (∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → Q.ρ x = 0) ∧ ∀ y : s → ℂ,
        (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * -P.c i = y m) ↔ y = Q.h := by
  have : LieAlgebra.IsKilling ℂ (G L) := aux_lem_29580 L ℂ aux_sym_5952
  obtain ⟨ϖ, ⟨aux_sym_6643, w⟩, aux_sym_8248⟩ := aux_sym_1303
  have d := det_ne_zero_lem_42 P.aux_sym_1814.1
  have t := P.aux_sym_1814.1.two
  obtain ⟨s, a, aux_sym_8801, aux_sym_2926⟩ := aux_lem_23118 d w
  have r' := aux_lem_9844 t P.aux_sym_1814.1.neg aux_sym_8801 aux_sym_2926
  have top := aux_sym_4373.top P aux_sym_5952 cm
  obtain ⟨sf, aux_sym_1168⟩ : _ ∧ AuxNs297 (L := G L) A P.e P.f := aux_sym_4373.aux_sym_1168 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := aux_sym_1168.matrix_linear_map_eq_zero_of_det_lem d t ne r' aux_eq_lem_1928 top
  have o := (a 0).2 .z
  have ne' : ∀ i, aux_sym_9407 s i ≠ 0 := fun i => (P.aux_sym_1814.1.con {i | aux_sym_9407 s i ≠ 0} ((Function.ne_iff.1 aux_sym_6643).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (complex_eq_lem_700 t aux_sym_8801 aux_sym_2926 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have aux_sym_6829 : ∀ i p q, aux_sym_9407 s i p q ∈ E := fun i p q => by rw [aux_sym_9407, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, o, aux_sym_1184 d aux_sym_2926, ⟨ρ, _, lie, aux_sym_1558 (L := G L) top lie val z, mem_of_matrix_linear_map_lem ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (aux_sym_6829 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (aux_sym_6829 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (aux_sym_4373.aux_sym_9789 P cm i))) _, ?_⟩, aux_sym_3752 (linearMapComplexDef_34 L) aux_sym_5353 aux_eq_lem_9080 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => aux_eq_zero_lem_300 aux_sym_5952 (ext_of_mulVec_single fun l => (aux_sym_4373.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, val, z,
    prod_iff_of_complex_lem a aux_sym_2926 o fun i => neg_ne_zero.2 (sf i).1⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [aux_sym_1028, aux_sym_211, u, v, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : aux_sym_3583 n ℂ) := congrArg (fun w : aux_sym_3583 n ℂ => σ ∘ w)
      (aux_decl_255 (L := G L) top lie val aux_sym_1168 r' d t ne ne' (b σ.symm) i).1
    rwa [complex_eq_lem_65, aux_eq_lem_7625, aux_decl_149] at this
  obtain ⟨q, hq⟩ := aux_decl_431 (L := G L) (x := σ.symm ∘ aux_sym_135 J) lie val z aux_sym_1168 d (complex_eq_lem_700 t aux_sym_8801 aux_sym_2926) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(complex_eq_lem_194 (P.aux_sym_4448 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (complex_eq_lem_194 (aux_sym_4373.aux_sym_106 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := aux_eq_lem_9399 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (aux_sym_8248 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (aux_sym_4373.aux_sym_178 P aux_sym_5952 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((aux_sym_4373.aux_sym_1168 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, sum_prod_eq_of_finset_lem, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem aux_eq_lem_4576 (P : AuxNs2409 L J E A ⊤) (aux_sym_5952 : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E) {ρ ρ' : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (l : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (l' : ∀ x y, ρ' (ad L ℂ x *ᵥ y) = ρ' x * ρ' y - ρ' y * ρ' x)
    (v : ∀ i, ρ (P.e i) = ρ' (P.e i) ∧ ρ (P.f i) = ρ' (P.f i))
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → ρ x = ρ' x) (x) : ρ x = ρ' x :=
  have k : ∀ y x, ρ y = ρ' y → ρ x = ρ' x → ρ (ad L ℂ y *ᵥ x) = ρ' (ad L ℂ y *ᵥ x) := fun y x a b => by rw [l, l', a, b]
  all (L := G L) (aux_sym_4373.top P aux_sym_5952 cm) (LinearMap.eqLocus ρ ρ') z v (fun i x a => ⟨k _ x (v i).1 a, k _ x (v i).2 a⟩) x
theorem aux_sym_96.matrix_eq_lem_316 (R : aux_sym_96 L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ Q : aux_sym_96 L J E τ, (Q.h = fun j => R.h (o j).1) ∧
      ∀ x, Q.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o := by
  obtain ⟨Φ, u, a, b, c⟩ := matrix_trace_eq_zero_of_intermediate_field_lem (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.aux_sym_6188 k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, rfl, fun x => u _⟩
  · have := congrArg Φ (R.aux_sym_3752 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.aux_sym_4448 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩
theorem linear_map_eq_lem_13 {V : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V) (a : ∀ x y, B x y = -B y x)
    (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) (b₀ : Module.Basis (Fin n) ℚ V) {d : ℚ} (d0 : d ≠ 0)
    (c : Fin n × Fin n × Fin n → ℤ) (hc : ∀ p, (c p : ℚ) = d * b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1) :
    ∃ (L : MatrixSumStruct n) (e : V ≃ₗ[ℚ] aux_sym_3583 n ℚ), (∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y) ∧ (∀ i k j, L.c i k j = c (i, k, j)) ∧
      ∀ k, e.symm (Pi.single k 1) = d • b₀ k := by
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] aux_sym_5046 n ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have aux_sym_6589 : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => hc (i, k, j)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_, fun _ _ _ => rfl, fun k => by rw [← hb]; simp [Pi.single_apply]⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_6589, aux_sym_6589, aux_sym_6589, aux_sym_6589, aux_sym_6589, ← map_sub, j]
  · rw [← aux_sym_6589, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]
open aux_sym_6671.LT.M.aux_sym_96
theorem aux_sym_96.matrix_complex_ne_zero_of_linear_map_lem {D : AuxStruct54} (R : aux_sym_96 D.L D.y₀ E (Fin (r + 1))) (cm : aux_sym_3590 E) (aux_sym_6612 : 0 < r) (z : D.y₀ ≠ 0) (e : M.aux_sym_6786 E R.h ≃ₗ[ℚ] aux_sym_3583 n ℚ)
    (he : ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) : ∃ (α : Matrix (Fin n) (Fin D.n) ℚ) (pt : aux_sym_4062 α *ᵥ D.y₀ ∈ aux_sym_8060 L),
      aux_sym_10258 D ⟨n, L, _, pt⟩ α 0 ∧ ∃ P : AuxNs2409 L (aux_sym_4062 α *ᵥ D.y₀) E (CartanMatrix.A r) ⊤, (P.aux_sym_142 ∧ ∃ σ, P.μ σ ≠ 0) ∧
        ∃ R' : aux_sym_96 L (aux_sym_4062 α *ᵥ D.y₀) E (Fin (r + 1)), R'.h = R.h ∧ R'.ρ = aux_sym_10836 e ∧ (∀ x, R'.ρ (aux_sym_3042 ℂ α *ᵥ x) = R.ρ x) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.aux_sym_7508 := by
  have := cm.1
  obtain ⟨K⟩ := aux_nonempty_lem_69 E
  have v1 : ∀ {n} (k : Fin n), aux_sym_10744 ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [aux_sym_10744, Pi.single_apply, apply_ite]
  let g : aux_sym_3583 D.n ℚ →ₗ[ℚ] M.aux_sym_6786 E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.aux_sym_6786 E R.h).toSubmodule fun x => show R.ρ (aux_sym_10744 ℂ x) ∈ M.aux_sym_6786 E R.h from ⟨fun p q => by
      rw [sum_eq_lem_186, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.aux_sym_6188 k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.aux_sym_3752 (aux_sym_10744 ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (aux_sym_10744 ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have aux_sym_2211 : aux_sym_10518 D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← aux_sym_2247, ← aux_eq_lem_13835, R.lie, Ring.lie_def]
  have k : ∀ x, aux_sym_10836 e (aux_sym_3042 ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [sum_eq_lem_186 R.ρ]
    refine (sum_eq_lem_186 (aux_sym_10836 e ∘ₗ (aux_sym_3042 ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, aux_sym_2247, a]
    exact (aux_eq_lem_3076 e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : aux_sym_135 (aux_sym_4062 α *ᵥ D.y₀) = aux_sym_3042 ℂ α *ᵥ aux_sym_135 D.y₀ := (eq_of_matrix_lem_759 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : aux_sym_96 L (aux_sym_4062 α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨aux_sym_10836 e, R.h, aux_sym_4242 _ fun i j => by
      have := aux_eq_lem_3076 e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, aux_eq_lem_8107, Rat.cast_intCast])),
    fun x => (trace_eq_zero_of_complex_lem_2 e x).1, fun l p q => by
      rw [aux_sym_10836, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (trace_eq_zero_of_complex_lem_2 e x).2,
    eq_zero_of_ring_hom_complex_lem_10 e K, fun σ => by rw [j, aux_sym_178, k]; exact R.aux_sym_4448 σ⟩
  have s := fun M => ring_hom_complex_eq_zero_of_matrix_lem e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.aux_sym_284 (M := M)
  have aux_sym_625 : ∀ p q, p ≠ q → ∃ x : aux_sym_3583 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.aux_sym_7508 := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.aux_sym_283 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (aux_sym_135 x) fun σ => aux_sym_5205 (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := aux_sym_625 p q d
    rw [← b, ← R'.lie, ← aux_eq_lem_7625 σ w, ← complex_eq_lem_65, complex_eq_lem_106, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, aux_decl_149, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.aux_sym_6069 cm aux_sym_6612 aux_sym_625 fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.eq_zero_of_complex_lem_115 ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨α, pt, of_matrix_lem_348 aux_lem_25823 aux_sym_2211 i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), P,
    ⟨hP.1, aux_ne_zero_lem_798 P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (aux_sym_135 D.y₀) fun σ => ?_) l))⟩, R', rfl, rfl, k, hP.2⟩
  rw [← k, ← aux_sym_178, ← j, u, show aux_sym_135 (0 : aux_sym_3583 n ℝ) = 0 from funext fun _ => ofReal_zero, aux_decl_149, map_zero]

end aux_sym_6671.LT.M
