import Proofs.Matrix.MatrixComplexFilterIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (AuxNs38)
open aux_sym_298.aux_sym_9507 (aux_mem_lem_2691 eq_of_complex_lem_411 eq_of_complex_lem_819 aux_eq_lem_10497 aux_eq_lem_4368 complex_eq_lem_656)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n N N' N'' : ℕ} {c : AuxNs165 μ n} {y : aux_sym_3583 D.n ℝ} {A B R : Type} [CommRing A] [CommRing B]
  [CommRing R]

theorem eq_of_mvpoly_matrix_lem_3 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') R)
    (Q : MvPolynomial (Fin N) A) : aux_sym_6682 φ' h (aux_sym_6682 φ g Q) = aux_sym_6682 (φ'.comp φ) (g.map φ' * h) Q := by
  refine (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom _ _) _ _ Q).trans (congrArg₂ (MvPolynomial.eval₂ · · Q)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _) ?_)
  rw [aux_eq_lem_2050, Matrix.map_mul, ← mulVec_mulVec]
  exact congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_C _ _ _) (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
theorem aux_eq_lem_3015 (φ : A →+* B) (Q : MvPolynomial (Fin N) A) : aux_sym_6682 φ 1 Q = MvPolynomial.map φ Q := by
  rw [aux_sym_6682, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, MvPolynomial.map_eq_eval₂Hom_C_comp]; rfl
theorem mvpoly_eq_of_matrix_ring_hom_lem_2 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    MvPolynomial.map φ' (aux_sym_6682 φ g Q) = aux_sym_6682 (φ'.comp φ) (g.map φ') Q := by rw [← aux_eq_lem_3015, eq_of_mvpoly_matrix_lem_3, Matrix.mul_one]
theorem aux_eq_lem_12757 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') B) (Q : MvPolynomial (Fin N) A) :
    aux_sym_6682 φ (g * h) Q = aux_sym_6682 (.id B) h (aux_sym_6682 φ g Q) := (eq_of_mvpoly_matrix_lem_3 φ (.id B) g h Q).symm
theorem eq_of_ring_hom_lem_52 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    aux_sym_6682 (.id B) g (MvPolynomial.map φ Q) = aux_sym_6682 φ g Q := by rw [← aux_eq_lem_3015, ← aux_eq_lem_12757, Matrix.one_mul]
theorem eq_of_matrix_complex_lem_110 {m : ℕ} {S : Matrix (Fin N) (Fin m) ℂ} {T : Matrix (Fin N') (Fin m) ℂ} (h : ∀ x, S *ᵥ x = 0 ↔ T *ᵥ x = 0) :
    S.rank = T.rank := add_right_cancel (S.mulVecLin.finrank_range_add_finrank_ker.trans
  ((Submodule.ext h : LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ▸ T.mulVecLin.finrank_range_add_finrank_ker.symm))
theorem aux_lem_2414 {E : Matrix (Fin N) (Fin D.n) ℂ} {X : Matrix (Fin D.n) (Fin N) ℂ} {S : Matrix (Fin N') (Fin D.n) ℂ} (e : E * X = 1)
    (h : ∀ x, E *ᵥ x = 0 → S *ᵥ x = 0) : S * X * E = S := ext_iff_mulVec.2 fun x => by
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
  exact h _ (by rw [mulVec_sub, mulVec_mulVec, e, one_mulVec, sub_self])
theorem aux_decl_336 {F : Type} [CommRing F] {m : ℕ} {ι : Type} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (e : E * X = 1)
    {S T : Matrix ι (Fin N) F} (h : S * E = T * E) : S = T := by
  simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * X) h
theorem aux_lem_22298 {a b : aux_sym_5046 N B} (h : IsUnit (a * b)) : IsUnit a :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (det_mul a b ▸ (isUnit_iff_isUnit_det _).1 h))
theorem aux_sym_5106 (hy : y ∈ D.X) {s : ℂ} (hs : s * s = -1) {q : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 y *ᵥ q = s • q) : ad D.L ℂ q ^ 3 = 0 :=
  ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact aux_sym_298.aux_sym_9507.aux_sym_9490 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) hs (aux_sym_298.aux_sym_9507.aux_sym_8728 (aux_mem_lem_2691 hy)) (aux_sym_298.aux_sym_9507.shift e) x

section
variable {P : aux_sym_6279 A N n} {φ : A →+* μ.M} {𝓔 : Matrix (Fin N) (Fin D.n) μ.M} (ok : P.AuxNs149) (re : Real c P φ 𝓔)
include ok re
theorem aux_mem_lem_2680 (U : AddSubmonoid (aux_sym_3583 D.n μ.M)) (s : ∀ a, ∀ r ∈ U, φ a • r ∈ U) (h : ∀ w b, c.row w b ∈ U) (i : Fin N) :
    𝓔 i ∈ U := by
  obtain ⟨k, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  choose w b p using fun j => (r j).2
  refine (congrArg (· ∈ U) ?_).mp (U.sum_mem (t := univ) fun j _ => s (z j) _ (h (w j) (b j)))
  simp only [← eq_of_ring_hom_list_lem_2 re, ← smul_vecMul, ← sum_vecMul]
  refine (congrArg (· ᵥ* 𝓔) (funext fun l => ?_)).trans (single_one_vecMul i 𝓔)
  simpa [p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem aux_eq_lem_6491 {u v : aux_sym_3583 D.n μ.M} (h : ∀ w b, c.row w b ⬝ᵥ u = c.row w b ⬝ᵥ v) : 𝓔 *ᵥ u = 𝓔 *ᵥ v := funext fun i =>
  aux_mem_lem_2680 ok re ⟨⟨{r | r ⬝ᵥ u = r ⬝ᵥ v}, fun a b => by simp only [Set.mem_setOf_eq, add_dotProduct] at *; rw [a, b]⟩, by simp⟩
    (fun _ _ a => (smul_dotProduct _ _ _).trans ((congrArg _ a).trans (smul_dotProduct _ _ _).symm)) h i
theorem eq_zero_of_matrix_lem_30 {Y : Matrix (Fin D.n) (Fin N) μ.M} (e : 𝓔 * Y = 1) : (∀ b, c.row [] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = 0) ∧
    ∀ i b, c.row [i] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = if i = b then -1 else 0 := by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  simp only [← eq_of_ring_hom_list_lem_2 re, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← φ.map_dotProduct, ok.aux_sym_1211]
  refine ⟨fun b => ?_, fun i b => by split_ifs <;> simp⟩
  have a := congrArg (· *ᵥ Y *ᵥ (φ ∘ P.h)) (re.lie.2 (Y *ᵥ (φ ∘ P.h)))
  simp only [← mulVec_mulVec, show ∀ x, ad D.L μ.M x *ᵥ x = 0 from fun x => funext fun k =>
    CharZero.eq_neg_self_iff.1 (congrFun (aux_eq_lem_10312 x x) k), mulVec_zero] at a
  have g := congrArg (fun M => φ ∘ (M *ᵥ P.h)) ok.aux_sym_8744.2
  simp only [mulVec_mulVec _ 𝓔, e, one_mulVec, aux_sym_6279.ad] at a
  simp only [← mulVec_mulVec, aux_eq_lem_2050 φ P.l (_ *ᵥ _), aux_eq_lem_2050 φ (aux_decl_296 _ _), eq_of_ring_hom_lem_58, ← a, mulVec_zero, neg_mulVec] at g
  exact neg_eq_zero.1 ((map_neg φ _).symm.trans (congrFun g b).symm)
end
theorem lift (hy : y ∈ D.X) {ι κ : Type} {S : Matrix ι κ μ.M} {S'} (h : AuxNs3395 μ y S S') {ε : μ.O y →ₐ[ℂ] ℂ} (e : ∀ a, ε a = μ.val y a) :
    ∃ S₁ : Matrix ι κ (μ.O y), S₁.map (μ.O y).val.toRingHom = S ∧ S₁.map ε.toRingHom = S' :=
  ⟨of fun i j => ⟨_, (h i j).1⟩, rfl, Matrix.ext fun i j => (e _).trans (h i j).2⟩

theorem aux_sym_4794 (ch : aux_sym_6671.N.aux_sym_8136) (aux_sym_1524 : aux_sym_6671.N.auxDef_11238) (aux_sym_7230 : auxDef_1437) : auxDef_9268 :=
    fun D s l H ν 𝒬 E₀ sh ⟨_, ⟨rk, aux_sym_7933, aux_sym_5270, aux_sym_6612, _⟩, aux_sym_6713⟩ K μ c A _ P φ 𝓔 y ε ok re r v => by
  have hy := r.1
  obtain ⟨⟨h_step_17664, aux_sym_1850⟩, -, aux_sym_5959⟩ := sh.inv
  replace aux_sym_1850 := fun g => (aux_sym_1850 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h_step_17664.factorial_ne_zero)⟩ g).1
  rw [← sh.aux_sym_8325.1] at aux_sym_1850 aux_sym_5959
  have o : ∀ i k, 𝓔 i k ∈ μ.O y := aux_mem_lem_2680 ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩, fun _ => zero_mem _⟩
    (fun a _ b k => mul_mem (v a).1 (b k)) (aux_sym_7001 r)
  have ev : AuxNs3395 μ y 𝓔 (𝓔.map (μ.val y)) := fun i k => ⟨o i k, rfl⟩
  refine ⟨o, ?_⟩
  generalize 𝓔.map (μ.val y) = V at ev
  have mv := fun (z : aux_sym_3583 D.n ℂ) i => aux_sym_9184.aux_decl_262 hy (ev i) fun k => aux_sym_9184.const hy (z k)
  have lm : ∀ z, V * ad D.L ℂ z = P.ad ε (V *ᵥ z) * V := fun z => Matrix.ext fun i j =>
    (ev.mul hy (AuxNs3395.ad hy fun k => aux_sym_9184.const hy (z k)) i j).2.symm.trans ((congrArg (fun M => μ.val y (M i j)) (re.lie.2 _)).trans
      ((AuxNs3395.aux_decl_296 hy (fun _ _ _ => v _) (mv z)).mul hy ev i j).2)
  have aux_sym_8154 : ∀ w b, μ.val y ∘ c.row w b = (ε ∘ P.aux_sym_3864 w b) ᵥ* V := fun w b => eq_of_ring_hom_list_lem_2 re w b ▸ funext fun k =>
    (aux_sym_9184.aux_decl_262 hy (fun i => v _) fun i => ev i k).2
  have aux_sym_9048 : ∀ x, V *ᵥ x = 0 ↔ aux_sym_2312 D x := fun x => ⟨fun h => (((aux_sym_7230 D K μ _ c).2 y r).1 x).2.2.1 fun w b _ => by
    rw [aux_sym_8154, ← dotProduct_mulVec, h, dotProduct_zero], fun h => funext fun i => (mv x i).2.symm.trans ((congrArg _ (congrFun
      ((aux_eq_lem_6491 ok re fun w b => ((aux_sym_7230 D K μ _ c).1 x h w b).trans (dotProduct_zero _).symm).trans (mulVec_zero _)) i)).trans
        (aux_sym_9184.aux_sym_256 hy).2)⟩
  obtain ⟨Y, hY⟩ := matrix_eq_lem_2 ((eq_of_matrix_complex_lem_110 fun x => (aux_sym_9048 x).trans (aux_sym_5270 x).symm).trans rk)
  obtain ⟨X, hX⟩ := matrix_eq_lem_2 rk
  obtain ⟨aux_sym_856, hM⟩ := matrix_eq_lem_2 re.lie.1
  have aux_sym_10603 : ∀ w b z, aux_sym_9184 μ y (c.row w b ⬝ᵥ aux_sym_856 *ᵥ (φ ∘ P.h)) z → (μ.val y ∘ c.row w b) ⬝ᵥ Y *ᵥ (ε ∘ P.h) = z := fun w b z e => by
    rw [← eq_of_ring_hom_list_lem_2 re, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec] at e
    rw [aux_sym_8154, ← dotProduct_mulVec, mulVec_mulVec, hY, one_mulVec]
    exact (aux_sym_9184.aux_decl_262 hy (fun i => v _) fun i => v _).2.symm.trans e.2
  obtain ⟨p, p1, -, -, -, aux_sym_7726⟩ := aux_sym_2202 aux_sym_1524 aux_sym_7230 r (fun b => aux_sym_10603 _ _ _ ((eq_zero_of_matrix_lem_30 ok re hM).1 b ▸ aux_sym_9184.aux_sym_256 hy)) fun i b => aux_sym_10603 _ _ _ (by
    rw [(eq_zero_of_matrix_lem_30 ok re hM).2]; split_ifs; exacts [(aux_sym_9184.aux_sym_62 hy).aux_sym_191 hy, aux_sym_9184.aux_sym_256 hy])
  rw [← aux_sym_9048, mulVec_sub, mulVec_mulVec, hY, one_mulVec, sub_eq_zero] at aux_sym_7726
  have aux_sym_6829 := aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 hy
  have aux_sym_10462 : V * X * E₀ = V := aux_lem_2414 hX fun x h => (aux_sym_9048 x).2 ((aux_sym_5270 x).1 h)
  refine ⟨?_, fun g gi => ?_⟩
  · have ex : ∀ Z, ad D.L ℂ Z ^ 3 = 0 → Lie.aux_sym_1440 s.L (E₀ *ᵥ Z) * E₀ = E₀ * D.e2 Z ∧ Lie.aux_sym_1440 s.L (E₀ *ᵥ Z) ∈ aux_sym_5566.G H ⊤ ⊤ := fun Z z =>
      ⟨by simp only [Lie.aux_sym_1440, AuxStruct54.e2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, sq, ← Matrix.mul_assoc E₀, aux_sym_7933, Matrix.mul_assoc (ad s.L ℂ _)], aux_sym_5959 _ (aux_decl_336 hX (by
          simpa only [pow_three, ← Matrix.mul_assoc E₀, aux_sym_7933, Matrix.mul_assoc (ad s.L ℂ _), Matrix.mul_zero, Matrix.zero_mul]
            using congrArg (E₀ * ·) z))⟩
    have t := (aux_sym_10665.P.aux_sym_7565 ch aux_sym_1524 hy).2.1.2
    have e1 : D.aux_sym_905 D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y := (((ch D).1 _ aux_sym_10665.P.aux_sym_4150).2 y hy).1 ▸ eq_of_complex_lem_819 D.mem _
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ : ∃ q, D.aux_sym_905 y *ᵥ q = I • q ∧ aux_sym_10665.P.E D y *ᵥ (-I • aux_sym_135 D.y₀) = -I • aux_sym_135 y + p - q :=
      ⟨p - I • (aux_sym_135 y - aux_sym_10665.P.E D y *ᵥ aux_sym_135 D.y₀), by rw [mulVec_sub, p1, mulVec_smul, ← t, eq_of_complex_lem_411 (aux_mem_lem_2691 hy), smul_sub I p],
        by rw [mulVec_smul]; module⟩
    obtain ⟨a1, a2⟩ := ex (-D.co D.y₀ y) (aux_sym_5106 aux_sym_10665.P.aux_sym_4150 aux_sym_298.aux_sym_9507.aux_sym_1400 (by rw [mulVec_neg, e1, smul_neg]))
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := ex q (aux_sym_5106 hy I_mul_I aux_sym_1323)
    have m := mul_mem a2 aux_sym_6691
    have z : (Lie.aux_sym_1440 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.aux_sym_1440 s.L (E₀ *ᵥ q) * E₀) *ᵥ (-I • aux_sym_135 y + p) = E₀ *ᵥ (-I • aux_sym_135 D.y₀) := by
      have z0 : ∀ u, D.aux_sym_905 y *ᵥ u = I • u → ad D.L ℂ q *ᵥ u = 0 := fun u e => by
        rw [← aux_eq_lem_10497 e, mulVec_mulVec, aux_sym_10665.P.aux_sym_1303 hy aux_sym_1323, zero_mulVec]
      have aux_sym_7014 : ad D.L ℂ q *ᵥ (-I • aux_sym_135 y + p) = -q := by
        rw [mulVec_add, z0 p p1, add_zero, mulVec_smul, aux_eq_lem_10312, show ad D.L ℂ (aux_sym_135 y) *ᵥ q = _ from aux_sym_1323, neg_smul_neg, smul_smul,
          I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, aux_sym_8407, ← Matrix.mul_assoc, a1, ← mulVec_mulVec, ← mulVec_mulVec, show D.e2 q *ᵥ _ = _ from Eq.trans (by
        rw [AuxStruct54.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, aux_sym_7014, mulVec_neg, z0 q aux_sym_1323, neg_zero,
          smul_zero, add_zero, sub_eq_add_neg]) aux_sym_1492.symm, mulVec_mulVec _ (D.e2 _), aux_sym_298.aux_sym_9507.aux_eq_lem_2314 D.mem e1, one_mulVec]
    generalize Lie.aux_sym_1440 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.aux_sym_1440 s.L (E₀ *ᵥ q) = k at m z
    obtain ⟨u, aux_sym_3262⟩ := ((aux_sym_1850 k).1 m).1
    have aux_sym_10943 : k * E₀ * Y * V = k * E₀ := aux_lem_2414 hY fun x h => by rw [← mulVec_mulVec, (aux_sym_5270 x).2 ((aux_sym_9048 x).1 h), mulVec_zero]
    have aux_sym_6360 : ∀ x, k * E₀ * Y * P.ad ε (V *ᵥ x) = ad s.L ℂ ((k * E₀) *ᵥ x) * (k * E₀ * Y) := fun x => aux_decl_336 hY (by
      rw [Matrix.mul_assoc _ _ V, ← lm, ← Matrix.mul_assoc, Matrix.mul_assoc (ad _ _ _), aux_sym_10943, Matrix.mul_assoc, aux_sym_7933,
        ← Matrix.mul_assoc, aux_sym_3262, mulVec_mulVec, Matrix.mul_assoc])
    refine ⟨k * E₀ * Y, k, m, ⟨aux_lem_22298 (b := V * X) (by
      rwa [← Matrix.mul_assoc, aux_sym_10943, Matrix.mul_assoc, hX, mul_one]), fun x => ?_, ?_⟩, aux_sym_10943⟩
    · simpa only [mulVec_mulVec, hY, one_mulVec] using aux_sym_6360 (Y *ᵥ x)
    · rw [aux_sym_7726, aux_sym_6360, z, aux_decl_336 hX ((aux_sym_7933 _).symm.trans (((congrArg _ (aux_sym_8511 _ _))).trans aux_sym_6713))]
  have u := (isUnit_iff_isUnit_det _).1 gi.1
  have lE : ∀ x, g * V * ad D.L ℂ x = ad s.L ℂ ((g * V) *ᵥ x) * (g * V) := fun x => by
    rw [Matrix.mul_assoc, lm, ← Matrix.mul_assoc, gi.2.1, mulVec_mulVec, Matrix.mul_assoc]
  have aux_sym_549 : ∀ x, (g * V) *ᵥ x = 0 ↔ aux_sym_2312 D x := fun x => by
    rw [← aux_sym_9048, ← mulVec_mulVec]; exact ⟨eq_zero_of_mulVec_eq_zero u.ne_zero, fun h => by rw [h, mulVec_zero]⟩
  have aux_sym_3303 := lE (-I • aux_sym_135 y + p)
  rw [← mulVec_mulVec, ← aux_sym_7726, aux_eq_lem_10701 gi] at aux_sym_3303
  have aux_sym_7699 : g * V * (Y * g⁻¹) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hY, one_mul, mul_nonsing_inv _ u]
  have aux_sym_4936 : g * V * X * E₀ = g * V := by rw [Matrix.mul_assoc g, Matrix.mul_assoc g, aux_sym_10462]
  refine ⟨?_, fun t => ?_⟩
  · generalize g * V = E at lE aux_sym_549 aux_sym_3303 aux_sym_7699
    have aux_sym_5381 : ∀ (E : Matrix (Fin s.N) (Fin D.n) ℂ) y, y ∈ D.X → (∀ x, E *ᵥ x = 0 ↔ aux_sym_2312 D x) → (E * D.aux_sym_68 y).rank = (D.aux_sym_68 y).rank :=
      fun E y m k => eq_of_matrix_complex_lem_110 fun x => by
        rw [← mulVec_mulVec, k]
        exact ⟨fun h => (smul_eq_zero_iff_right I_ne_zero).1 ((eq_of_complex_lem_411 (aux_mem_lem_2691 m) x).symm.trans (h y m)),
          fun h => h ▸ fun _ _ => mulVec_zero _⟩
    have aux_sym_5312 : ∀ a x, E a ⬝ᵥ ad D.L ℂ (-I • aux_sym_135 y + p) *ᵥ x = (((s.w a : ℕ) : ℂ) - 1) * (E a ⬝ᵥ x) := fun a x =>
      (congrFun (mulVec_mulVec x E _) a).trans (by rw [aux_sym_3303, ← mulVec_mulVec, aux_sym_5325, mulVec_diagonal]; rfl)
    have aux_sym_2416 : ∀ a x, s.w a ≠ 2 → D.aux_sym_905 y *ᵥ x = I • x → E a ⬝ᵥ x = 0 := fun a x h e => aux_sym_4381 (s := s) (two_ne_zero.isUnit)
      (Fin.lt_last_iff_ne_last.2 h) (by
        have := aux_sym_5312 a x
        rw [aux_sym_5935, add_mulVec, ← aux_eq_lem_10497 e, mulVec_mulVec _ (ad _ _ p), aux_sym_10665.P.aux_sym_1303 hy p1, zero_mulVec, add_zero, aux_eq_lem_10497 e, aux_sym_8511,
          smul_mulVec, show ad D.L ℂ (aux_sym_135 y) *ᵥ x = _ from e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
        rw [Fin.val_last, Nat.cast_two]; linear_combination this)
    refine ⟨eq_of_matrix_lem_921 aux_sym_7699, lE, aux_sym_549, ?_, fun a => ⟨fun h => dotProduct_eq_zero _ fun x => by
      rw [← dotProduct_mulVec, aux_sym_2416 a _ h (eq_of_complex_lem_411 (aux_mem_lem_2691 hy) x)], fun h => dotProduct_eq _ _ fun x => ?_⟩⟩
    · rw [aux_sym_5381 E y hy aux_sym_549, ← aux_sym_6612, aux_sym_5381 E₀ _ aux_sym_10665.P.aux_sym_4150 aux_sym_5270]
      exact le_antisymm ((congrArg rank ((mul_nonsing_inv_cancel_left _ _ aux_sym_6829.u).symm.trans (congrArg _ aux_sym_6829.b.symm))).trans_le
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))) ((congrArg rank ((nonsing_inv_mul_cancel_left _ _ aux_sym_6829.u).symm.trans
          (congrArg _ aux_sym_6829.a.symm))).trans_le ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
    · have a0 : ad D.L ℂ (aux_sym_135 y) *ᵥ (x - D.pm y *ᵥ x - D.aux_sym_68 y *ᵥ x) = 0 := by
        simp only [aux_eq_lem_4368, complex_eq_lem_656, AuxStruct54.aux_sym_905, mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, aux_sym_298.aux_sym_9507.aux_sym_8728 (aux_mem_lem_2691 hy)]
        module
      have aux_sym_6544 : s.w a ≠ 2 := by simp [h]
      have := aux_sym_5312 a (x - D.pm y *ᵥ x - D.aux_sym_68 y *ᵥ x)
      rw [aux_sym_5935, add_mulVec, aux_sym_8511, smul_mulVec, a0, smul_zero, zero_add, aux_sym_2416 a _ aux_sym_6544 ((aux_sym_298.aux_sym_9507.shift p1 _).trans (by
        rw [a0, mulVec_zero, zero_add])), dotProduct_sub, dotProduct_sub, aux_sym_2416 a _ aux_sym_6544 (eq_of_complex_lem_411 (aux_mem_lem_2691 hy) x), h] at this
      rw [← dotProduct_mulVec]
      simp only [Fin.val_zero, Nat.cast_zero] at this
      linear_combination -this
  have tV : ∀ Q ∈ 𝒬, aux_sym_6682 ε V (P.τ Q) = aux_sym_6682 (Int.castRingHom ℂ) E₀ Q := fun Q m => by
    obtain ⟨η, e⟩ := (μ.hom y hy).1
    obtain ⟨S, s1, s2⟩ := lift hy ev e
    obtain ⟨T, t1, t2⟩ := lift hy (AuxNs3395.const hy E₀) e
    have := congrArg (MvPolynomial.map η.toRingHom) (MvPolynomial.map_injective (μ.O y).val.toRingHom Subtype.val_injective
      (a₁ := aux_sym_6682 (φ.codRestrict (μ.O y) fun a => (v a).1) S (P.τ Q)) (a₂ := aux_sym_6682 (Int.castRingHom _) T Q) (by
        rw [mvpoly_eq_of_matrix_ring_hom_lem_2, mvpoly_eq_of_matrix_ring_hom_lem_2, s1, t1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact t Q m))
    rwa [mvpoly_eq_of_matrix_ring_hom_lem_2, mvpoly_eq_of_matrix_ring_hom_lem_2, s2, t2, RingHom.ext_int (RingHom.comp _ (Int.castRingHom _)) (Int.castRingHom _),
      show η.toRingHom.comp _ = ε from RingHom.ext fun a => (e _).trans (v a).2] at this
  refine ⟨fun i => ⟨g * V * X, (aux_sym_1850 _).2 ⟨⟨.of_mul_eq_one (E₀ * (Y * g⁻¹)) (by rw [← Matrix.mul_assoc, aux_sym_4936, aux_sym_7699]), fun x => aux_decl_336 hX ?_⟩,
    fun Q m => by rw [aux_eq_lem_12757, aux_eq_lem_12757, i.2 Q m, eq_of_ring_hom_lem_52, tV Q m, ← aux_eq_lem_12757, hX, aux_eq_lem_3015]⟩, aux_sym_4936.symm⟩, fun ⟨k, m, e⟩ => ⟨gi, fun Q a => by
      rw [← mul_one g, ← hY, ← Matrix.mul_assoc, e, aux_eq_lem_12757, aux_eq_lem_12757, ((aux_sym_1850 k).1 m).2 Q a, eq_of_ring_hom_lem_52, ← tV Q a, ← aux_eq_lem_12757, hY, aux_eq_lem_3015]⟩⟩
  have := aux_sym_7933 (X *ᵥ x)
  rw [mulVec_mulVec, hX, one_mulVec] at this
  rw [Matrix.mul_assoc _ _ E₀, ← this, ← Matrix.mul_assoc, aux_sym_4936, lE, Matrix.mul_assoc (ad _ _ _), aux_sym_4936, mulVec_mulVec]

end aux_sym_6671.aux_sym_7961.P
