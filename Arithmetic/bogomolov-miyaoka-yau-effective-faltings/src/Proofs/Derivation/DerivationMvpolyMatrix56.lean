module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.Derivation.DerivationMatrixDetNeZero2
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs958

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_lem_27179 (X : AuxStruct121) {g g' : ℕ} (h : g ≤ g') (hX : X.AuxNs32 g) : X.AuxNs32 g' := by
  have hX' : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h,
    ⟨fun j => aux_sym_10705 h (hX'.size.1 j), fun l => aux_sym_10705 h (hX'.size.2.1 l),
      fun i => aux_sym_10705 h (hX'.size.2.2 i)⟩⟩

private theorem aux_lem_15335 (X : AuxStruct121) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.AuxNs1374 g e J) : X.AuxNs1374 g' e' J := by
  obtain ⟨hS, ⟨hT₁, hT₂⟩, ⟨hL₁, hL₂⟩, hG⟩ := hX
  have aux_sym_5952 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hL₁
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) aux_sym_5952
  refine ⟨aux_lem_27179 X hg hS, ⟨fun l => (hT₁ l).trans hgg, fun i => (hT₂ i).trans hgg⟩,
    ⟨le_trans (by exact_mod_cast he) hL₁, fun k => ?_⟩, fun f hf => hG f (aux_sym_10705 he hf)⟩
  rcases le_or_gt 0 (ht (X.z.val (X.c k))) with h0 | h0
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) h0) (hL₂ k)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le) aux_sym_5952

private def auxDef_5365 (X : AuxStruct121) (hy : AlgebraicIndependent ℚ X.y) : AuxNs1828 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hy }

private theorem det_eq_of_derivation_matrix_lem_2 {K : Type} [Field K] [CharZero K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (v : Fin r → Derivation ℚ K K) (b : Fin r) (x : K) :
    aux_decl_119 A⁻¹ v b x = (A.det)⁻¹ * (A.updateCol b fun c => v c x).det := by
  rw [sum_eq_of_derivation_matrix_lem_3, Matrix.inv_def, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

private theorem of_derivation_matrix_lem_5 {G : ℕ → ℕ} (hS : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (E : AuxNs1828) {r h : ℕ}
    (A : Matrix (Fin r) (Fin r) E.K) (v : Fin r → Derivation ℚ E.K E.K) (b : Fin r) (x : E.K) (hr : r ≤ h)
    (hA : ∀ c d, aux_sym_9536 h E.y (A c d)) (hx : ∀ c, aux_sym_9536 h E.y (v c x)) :
    aux_sym_9536 (G^[3] h) E.y (aux_decl_119 A⁻¹ v b x) := by
  classical
  rw [det_eq_of_derivation_matrix_lem_2]
  have hcard : Fintype.card (Fin r) ≤ h := by simpa using hr
  have aux_sym_6395 : aux_sym_9536 (G h) E.y A.det := (hS.2.1 E h (Fin r)).2 A hcard hA
  have h_step_28212 : aux_sym_9536 (G h) E.y (A.updateCol b fun c => v c x).det := by
    refine (hS.2.1 E h (Fin r)).2 _ hcard fun c d => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hx c
    · exact hA c d
  have hinv : aux_sym_9536 (G (G h)) E.y (A.det)⁻¹ := (hS.1 E (G h) _ _ aux_sym_6395 aux_sym_6395).2.2.2.1
  have h_step_43832 : aux_sym_9536 (G (G h)) E.y (A.updateCol b fun c => v c x).det :=
    aux_sym_10705 (hG.aux_sym_117 (G h)).le h_step_28212
  exact (hS.1 E (G (G h)) _ _ hinv h_step_43832).2.1

theorem aux_lem_24466 : auxDef_2877 := by
  intro expansion G G' hL hS hV hD X r g e v J aux_sym_1561 hR aux_sym_6589
  classical
  obtain ⟨⟨hκ, hli, aux_sym_2965⟩, h_step_42392⟩ := aux_sym_6589
  have h_step_48755 : aux_sym_8606 G := hL.1
  have hXs : X.AuxNs32 g := hR.1
  have h_step_55342 : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hXs
  let E : AuxNs1828 := auxDef_5365 X h_step_55342.indep
  have hr : r ≤ g := by
    have h1 := (hD X g (Fin r) v hXs ⟨hκ, hli, aux_sym_2965⟩).1
    have h2 := h_step_55342.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_step_35907 : AuxNs5957.AuxNs1177 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let D : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have h_step_34158 : ∀ y, D y = ∑ a, x a * v a y := fun y => by
      simp only [D, sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul]
    have h_step_12634 : ∀ y ∈ X.κ, D y = 0 := fun y hy => by
      rw [h_step_34158]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hD0 : D = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis h_step_35907 D h_step_12634]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [h_step_34158, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hD0 a
  obtain ⟨f, hf⟩ := det_ne_zero_of_matrix_lem_3 M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have h_step_32240 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [h_step_32240, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  have h_step_7694 : ∀ c d, aux_sym_9536 g X.y (A c d) := fun c d => aux_sym_2965 c (f d)
  let v' := aux_decl_119 A⁻¹ v
  have h_step_11367 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [sum_eq_of_derivation_matrix_lem_3]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have h_step_36023 : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul, h_step_11367, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_step_26873 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    submodule_eq_of_derivation_matrix_lem A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have aux_sym_6647 : ∀ D ∈ Submodule.span X.K (Set.range v'), (∀ b, D (X.T (f b)) = 0) → D = 0 := by
    intro D hD hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hD
    have hβ : β = 0 := funext fun b => (h_step_36023 β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    h_step_26873 ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_step_14939 : aux_decl_119 A v' = v := by
    rw [eq_of_derivation_matrix_lem_3, Matrix.mul_nonsing_inv A hA, eq_of_derivation_lem_169]
  refine ⟨v', ⟨fun a x hx => ?_, ?_, fun a i => ?_⟩, h_step_26873, fun a b => aux_sym_6647 _ ?_ fun d => ?_, ?_⟩
  · rw [sum_eq_of_derivation_matrix_lem_3]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro β hβ b
    rw [← h_step_36023 β b, hβ, Derivation.zero_apply]
  · have h3 : aux_sym_9536 (G^[3] g) X.y (v' a (X.T i)) :=
      of_derivation_matrix_lem_5 hS h_step_48755 E A v a (X.T i) hr h_step_7694 fun c => aux_sym_2965 c i
    exact aux_sym_10705 (hL.le (i := 3) le_rfl (by norm_num)) h3
  · rw [h_step_26873]
    exact submodule_mem_of_derivation_lem v h_step_42392 (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, h_step_11367, h_step_11367]
    split_ifs <;> simp
  · intro E₀ Φ Λ hΦ h_step_54498
    obtain ⟨e₀, he₀, hs⟩ := h_step_54498
    have hgen := hR.2.2.2
    have h_step_23409 : ∀ x, aux_sym_9536 (G^[6] e) X.y x → x ∈ X.z.A := fun x hx =>
      hgen x (aux_sym_10705 (hL.le (i := 6) le_rfl (by norm_num)) hx)
    have h_step_51612 : ∀ c d, A c d ∈ X.z.A := fun c d =>
      h_step_23409 _ (aux_sym_10705 (aux_sym_1561.trans (h_step_48755.aux_sym_582 6 e)) (h_step_7694 c d))
    have h_step_41253 : aux_sym_9536 (G g) X.y A.det :=
      (hS.2.1 E g (Fin r)).2 A (by simpa using hr) h_step_7694
    have h_step_4125 : X.AuxNs1374 (G g) (G (G g)) J :=
      aux_lem_15335 X (h_step_48755.aux_sym_117 g).le (hL.le (x := G (G g)) (i := 2) (b := e)
        (h_step_48755.aux_sym_3857 (i := 2) (j := 2) le_rfl aux_sym_1561) (by norm_num)) hR
    have h_step_7558 : X.z.val A.det ≠ 0 := ((hV X (G g) J).2 h_step_4125 A.det h_step_41253).1 hA.ne_zero
    have hXe : X.AuxNs32 e := aux_lem_27179 X aux_sym_1561 hXs
    have h_step_31574 : X.AuxNs670 e v := ⟨hκ, hli, fun a i => aux_sym_10705 aux_sym_1561 (aux_sym_2965 a i)⟩
    have hq : ∀ x ∈ Φ, ∀ b, v' b x / x ∈ X.z.A := by
      intro x hx b
      have hxe : aux_sym_9536 e X.y x := hΦ.1.2 x hx
      have hvx : ∀ c, aux_sym_9536 (G e) X.y (v c x) := fun c => (hD X e (Fin r) v hXe h_step_31574).2.1 c x hxe
      have hle : e ≤ G e := (h_step_48755.aux_sym_117 e).le
      have h3 : aux_sym_9536 (G^[3] (G e)) X.y (v' b x) :=
        of_derivation_matrix_lem_5 hS h_step_48755 E A v b x (hr.trans (aux_sym_1561.trans hle))
          (fun c d => aux_sym_10705 (aux_sym_1561.trans hle) (h_step_7694 c d)) hvx
      have h4 : e ≤ G^[3] (G e) := h_step_48755.aux_sym_582 4 e
      have h_step_48036 := (hS.1 E (G^[3] (G e)) _ _ (aux_sym_10705 h4 hxe) (aux_sym_10705 h4 hxe)).2.2.2.1
      have h_step_54981 := aux_sym_10705 (h_step_48755.aux_sym_117 _).le h3
      have aux_sym_10106 := (hS.1 E (G (G^[3] (G e))) _ _ h_step_54981 h_step_48036).2.1
      rw [div_eq_mul_inv]
      refine h_step_23409 _ (aux_sym_10705 ?_ aux_sym_10106)
      simp only [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply G]
      exact le_rfl
    have aux_sym_10077 : ∀ x ∈ Φ, X.row v x = (A.map X.z.val) *ᵥ X.row v' x := by
      intro x hx
      funext c
      have hvc : v c x / x = ∑ b, A c b * (v' b x / x) := by
        rw [← h_step_14939, sum_eq_of_derivation_matrix_lem_3, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      simp only [AuxStruct121.row, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hvc, aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.sum_lem_4 X.z _ _ fun b _ => X.z.A.mul_mem (h_step_51612 c b) (hq x hx b)]
      exact Finset.sum_congr rfl fun b _ =>
        aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_585 X.z (h_step_51612 c b) (hq x hx b)
    refine ⟨e₀ * A.map X.z.val, ?_, fun w x hx hw a => ?_⟩
    · rw [det_mul, ← aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.det_eq_of_matrix_lem_29 X.z A h_step_51612]
      exact mul_ne_zero he₀ h_step_7558
    · rw [← Matrix.mulVec_mulVec, ← aux_sym_10077 x hx]
      exact hs w x hx hw a

end aux_sym_5167.V.AuxNs1934.AuxNs5464
