import Proofs.General.AuxLemmas639

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module

namespace aux_sym_5167.AuxNs5216.NumberFieldPlaceNs36

section Point

variable {K F : Type} [Field K] [Field F]

theorem aux_sym_6400 (z : AuxStruct13 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

theorem aux_lem_530 (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (z.A.add_mem hx hy)]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem aux_lem_585 (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (z.A.mul_mem hx hy)]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]
  exact map_one z.φ

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem alg_hom_mem_lem (z : AuxStruct13 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) (a : k) :
    algebraMap k K a ∈ z.A := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact z.A.zero_mem
  · by_contra h
    have aux_sym_6589 := hk a
    simp only [AuxStruct13.val, h, ↓reduceDIte] at aux_sym_6589
    exact ha ((map_eq_zero_iff _ (algebraMap k F).injective).mp aux_sym_6589.symm)

theorem aeval_eq_lem_158 {σ : Type} (z : AuxStruct13 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (x : σ → K) (hx : ∀ i, x i ∈ z.A) (P : MvPolynomial σ k) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval (fun i => z.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨alg_hom_mem_lem z hk a, hk a⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hP.1 hQ.1, by rw [aux_lem_530 z hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨z.A.mul_mem hP.1 (hx i), by rw [aux_lem_585 z hP.1 (hx i), hP.2]⟩

end Point

theorem aeval_eq_lem_68 {k σ S : Type} [Field k] [CommRing S] [Algebra k S] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (r : S) (x : σ → S) : aeval (r • x) P = r ^ n * aeval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K} (Δ : AuxNs4000 Y)
  {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem iff_of_place_lem_5 (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) (w : FinitePlace F) :
    Δ.numberFieldPlaceIdealDef_5 (r • y) w ↔ Δ.numberFieldPlaceIdealDef_5 y w := by
  have hw : 0 < w r := FinitePlace.pos_iff.mpr hr
  have key : ∀ j, (⨆ l, w (aeval (r • y) (Δ.eqn j l))) / (⨆ b, w ((r • y) b)) ^ Δ.deg j =
      (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j := by
    intro j
    have h1 : ∀ l, w (aeval (r • y) (Δ.eqn j l)) = w r ^ Δ.deg j * w (aeval y (Δ.eqn j l)) :=
        fun l => by
      rw [aeval_eq_lem_68 (Δ.homogeneous j l), map_mul, map_pow]
    have h2 : ∀ b, w ((r • y) b) = w r * w (y b) := fun b => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [h1, h2]
    rw [← Real.mul_iSup_of_nonneg (pow_nonneg hw.le _), ← Real.mul_iSup_of_nonneg hw.le, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [AuxNs4000.numberFieldPlaceIdealDef_5, key]

theorem aux_eq_lem_11797 (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) :
    Δ.auxDef_3628 (r • y) = Δ.auxDef_3628 y := by
  unfold AuxNs4000.auxDef_3628
  congr 1
  funext w
  rw [iff_of_place_lem_5 Δ y hr w]

theorem aux_le_lem_2652 (y : Fin (Y.M + 1) → F) : 0 ≤ Δ.auxDef_3628 y :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

end aux_sym_5167.AuxNs5216.NumberFieldPlaceNs36

namespace aux_sym_5167.AuxNs5216

open NumberFieldPlaceNs36

theorem aux_lem_2514 : auxDef_4344 := by
  intro hap h_step_21953 k K _ _ _ _ Y Δ p m e τ f q c h_step_23817 hq ε hε
  by_cases hc : c = 0
  · refine ⟨1, 0, isHomogeneous_one _ _, by simp, fun d => ⟨0, fun F _ _ _ _ y hy _ => ?_⟩⟩
    have h0 : (fun i => aeval y (q i)) = 0 :=
      funext fun i => hy.2 (q i) e (hq i).1 (by rw [(hq i).2, hc, zero_mul])
    rw [h0, Height.logHeight_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (aux_le_lem_2652 Δ y)
  classical
  obtain ⟨G₀, hG₀⟩ := hap k K Y Δ p m τ f h_step_23817 ε hε
  obtain ⟨G, g, h_step_52989, h_step_42222, hG⟩ := h_step_21953 k K Y (G₀ ∪ {c, c⁻¹} ∪ Finset.univ.image f)
  refine ⟨G, g, h_step_52989, h_step_42222, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d
  refine ⟨C, fun F _ _ _ hd y hy h_step_55440 => ?_⟩
  obtain ⟨z, h_step_36618, aux_sym_6646, hzx⟩ := hG F y hy h_step_55440
  have h_step_54585 : c ∈ z.A := h_step_36618 c (by simp)
  have h_step_18314 : c⁻¹ ∈ z.A := h_step_36618 _ (by simp)
  have hfA : ∀ i, f i ∈ z.A := fun i => h_step_36618 _ (by simp)
  have hxA : ∀ i, Y.x i ∈ z.A := fun i => (hzx i).1
  set t := y 0
  have h_step_17688 : y = t • fun i => z.val (Y.x i) := funext fun i => (hzx i).2
  have aux_sym_9449 : t ≠ 0 := by
    intro h0
    apply hy.1
    rw [h_step_17688, h0, zero_smul]
  have aux_sym_1439 : z.val c ≠ 0 := by
    intro h
    have aux_sym_6589 := aux_lem_585 z h_step_54585 h_step_18314
    rw [mul_inv_cancel₀ hc, aux_lem_319, h, zero_mul] at aux_sym_6589
    exact one_ne_zero aux_sym_6589
  have h_step_31961 : (fun i => aeval y (q i)) = (t ^ e * z.val c) • fun i => z.val (f i) := by
    funext i
    rw [h_step_17688, aeval_eq_lem_68 (hq i).1, ← (aeval_eq_lem_158 z aux_sym_6646 Y.x hxA (q i)).2, (hq i).2,
      aux_lem_585 z h_step_54585 (hfA i), Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h_step_31961, Height.logHeight_smul_eq_logHeight _ (mul_ne_zero (pow_ne_zero _ aux_sym_9449) aux_sym_1439), h_step_17688,
    aux_eq_lem_11797 Δ _ aux_sym_9449]
  exact hC F hd z (fun a ha => h_step_36618 a (by simp [ha])) aux_sym_6646

end aux_sym_5167.AuxNs5216
