module
public import Proofs.MvPolynomial.MvpolyMatrixDet63
public import Proofs.Matrix.MatrixDetLinIndepEq4
public import Proofs.MvPolynomial.MvpolyFinsetAeval2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype

variable {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {τ : Type} [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ}
  (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

def aux_sym_10784 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => mvpolyDef_287 𝓗 a₀ (col b).1 (I a) (col b).2).det

theorem aeval_lem_20 {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (I : Fin k → 𝓗.E) :
    aeval (auxDef_14064 x v) (aux_sym_10784 𝓗 a₀ col I) =
      aux_sym_4365 (fun e (q : τ × 𝓗.E) => 𝓗.aux_sym_71 x a₀ (v q.1) e q.2) col I := by
  have h := RingHom.map_det (aeval (auxDef_14064 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] S).toRingHom
    (Matrix.of fun a b => mvpolyDef_287 𝓗 a₀ (col b).1 (I a) (col b).2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [aux_sym_10784, h, aux_sym_4365]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, aeval_lem_63]

theorem matrix_det_eq_lem_61 {K : Type} [CommRing K] (x : 𝒞.θ ⊕ 𝒞.η → K) (v : τ → 𝒞.θ ⊕ 𝒞.η → K)
    (I : Fin k → 𝓗.E) : aeval (auxDef_14064 x v) (mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
      (matrixDetDef_16 (fun j q => aeval (auxDef_14064 x v) (auxDef_11667 𝓗 a₀ E₀ j q)) col σ)
      (fun i j => 𝓗.aux_sym_167 x E₀ (I i) j) a (σ b)).det := by
  have h := RingHom.map_det (aeval (auxDef_14064 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom
    (Matrix.of fun a b => Sum.elim (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ)
      (fun i => aux_sym_4650 𝓗 E₀ (I i)) a (σ b))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvpolyMatrixDetDef_3, h]
  congr 1
  ext a b
  rcases a with i | i
  · simp [RingHom.mapMatrix_apply, aeval_lem_60]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, aux_sym_4650,
      aux_sym_3661.aux_sym_167, RingHom.coe_coe, aeval_rename]
    rfl

theorem of_derivation_aeval_lem_2 {K : Type} [Field K] [CharZero K] (w : 𝒞.θ ⊕ 𝒞.η → K) (hw : ∀ G ∈ 𝒞.I, aeval w G = 0)
    (D : Derivation ℚ K K) : aux_sym_3661.AuxNs410 𝒞 w fun l => D (w l) := by
  intro G hG
  have h := aux_sym_5167.V.AuxNs417.AuxNs100.aeval_eq_of_derivation_lem_3 D w G
  rw [hw G hG, map_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq τ] in
theorem card_le_lem_174 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s : ℕ} [Fintype τ] (hs : card (𝒞.θ ⊕ 𝒞.η) ≤ s)
    (hτ : card τ ≤ s) : card (Base 𝒞 τ) ≤ G^[2] s := by
  rw [Fintype.card_sum, Fintype.card_prod]
  exact hG.aux_sym_266 (i := 1) (hs.trans (hG.aux_sym_582 1 s)) (hG.aux_sym_351 (i := 0) hτ hs)

theorem card_le_lem_397 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s : ℕ} (hS : 𝓗.AuxNs302 s) (hk : k ≤ g) :
    card (AuxNs105 𝓗 k) ≤ G^[5] s := by
  obtain ⟨hθ, -, hΦ, hE, hg, -⟩ := aux_lem_451 hS
  have hr : g - k ≤ s := (Nat.sub_le g k).trans hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
  have h1 : (g - k) * g ≤ G^[1] s := hG.aux_sym_351 (i := 0) hr hg
  have h2 : card 𝓗.E ^ k ≤ G^[1] s := hG.aux_sym_32 (i := 0) hE (hk.trans hg)
  have h3 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
    hG.aux_sym_351 (i := 1) (hG.aux_sym_32 (i := 0) hE hg) (hΦ.trans (hG.aux_sym_582 1 s))
  have h4 : card 𝒞.θ + 1 ≤ G^[2] s :=
    hG.up (i := 1) (by have := hG.aux_sym_117 s; rw [Function.iterate_one]; omega) (by norm_num)
  have aux_sym_10106 : card 𝓗.E ^ k + (card 𝓗.E ^ g * card 𝒞.Φ + (card 𝒞.θ + 1)) ≤ G^[4] s :=
    hG.aux_sym_266 (hG.up h2 (by norm_num)) (hG.aux_sym_266 h3 h4)
  exact hG.aux_sym_266 (hG.up h1 (by norm_num)) aux_sym_10106

theorem aux_lem_21829 (hSK : matrixDetSumDef_3) (aux_sym_2352 : mvpolyAevalDef_24) : AuxNs6531 := by
  intro h_step_46499 G G' hL hT h_step_10613 s g b k 𝒞 𝓗 E _ _ F _ _ w a₀ T aux_sym_1508 x v E₀ col hS h_step_4500 hbs h_step_3204 hF h_step_17875 h_step_27529 hD h_step_40416
    h_step_55664
  intro π
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨h_step_22263, h_step_50180, -, -, -, -, h_step_49297, h_step_3627, h_step_51424, -⟩ := hT.1.1
  obtain ⟨hθs, h_step_50033, hΦs, h_step_47734, hgs, h_step_50939⟩ := aux_lem_451 hS
  have h_step_52148 : card E.τ ≤ s := h_step_17875.aux_sym_425.1
  set W₀ : Base 𝒞 E.τ → E.K := auxDef_14064 w fun t l => aux_sym_1508 t (w l) with h_step_44149
  set X₀ : Base 𝒞 E.τ → F := auxDef_14064 x v with h_step_36059
  have hspec : AuxNs3351 W₀ X₀ := h_step_17875.aux_sym_3745
  have h_step_31574 : ∀ t, w (.inl (T t)) = E.y t := fun t => congrFun h_step_17875.free t
  set P := aeval w (𝓗.D E₀) with h_step_45036
  set A : Fin g → E.τ × 𝓗.E → E.K := fun j q => aeval W₀ (auxDef_11667 𝓗 a₀ E₀ j q) with h_step_53407
  set C : 𝓗.E → Fin g → E.K := fun e j => 𝓗.aux_sym_167 w E₀ e j with h_step_29206
  obtain ⟨-, hL2, -, aux_sym_2854⟩ := h_step_4500 E.K w h_step_27529
  have hA : ∀ j q, A j q = 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 q.1 (w l)) (E₀ j) q.2 :=
    fun j q => aeval_lem_63 𝓗 w _ a₀ q.1 (E₀ j) q.2
  have h_step_16059 : ∀ e (q : E.τ × 𝓗.E), 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 q.1 (w l)) e q.2 = P⁻¹ * ∑ j, C e j * A j q := by
    intro e q
    rw [eq_inv_mul_iff_mul_eq₀ hD]
    simp only [hA, h_step_29206]
    exact (aux_sym_2854 _ (of_derivation_aeval_lem_2 w h_step_27529.1 (aux_sym_1508 q.1)) a₀ e q.2).2.2 E₀
  have hdiag : ∀ i j, C (E₀ i) j = if i = j then P else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simp [h_step_29206, aux_sym_3661.aux_sym_167, h_step_45036]
    · exact hL2 E₀ i j h
  have h_step_40775 : auxDef_13659 (fun e q => P⁻¹ * ∑ j, C e j * A j q) col := by
    have h : (fun e q => P⁻¹ * ∑ j, C e j * A j q) =
        fun e (q : E.τ × 𝓗.E) => 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 q.1 (w l)) e q.2 :=
      funext fun e => funext fun q => (h_step_16059 e q).symm
    rw [h]
    exact h_step_55664
  obtain ⟨hk, σ, hμ, aux_sym_5181, aux_sym_8526⟩ := hSK E.K (E.τ × 𝓗.E) 𝓗.E g k A C E₀ P col hD hdiag h_step_40775
  have hG' : ∀ n ≤ 99, G^[n] s ≤ G' s := fun n hn => (hG.aux_sym_3857 hn le_rfl).trans (hL.2 s)
  have h_step_46467 : G (G^[11] s) = G^[12] s := (Function.iterate_succ_apply' G 11 s).symm
  have h_step_32982 : ∀ c : 𝒞.θ, ∃ Q : MvPolynomial (Option E.τ) ℤ, aux_sym_388 (G s) Q ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) Q = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none Q) ≠ 0 :=
    fun c => h_step_49297 E s (w (.inl c)) (h_step_17875.aux_sym_425.2.2 (.inl c))
  choose aux_sym_8100 h_step_21686 h_step_1958 h_step_31506 using h_step_32982
  obtain ⟨α, hα⟩ := h_step_27529.2
  obtain ⟨f, hf⟩ := h_step_40416
  have hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hα.ne_zero hf) hD
  have hμ' : aeval W₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) ≠ 0 := by
    have h : aeval W₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) = (matrixDef_87 A col σ).det := det_aeval_eq_lem 𝓗 a₀ E₀ col σ W₀
    rw [h]
    exact hμ
  have h_step_42838 : ∀ i q, ∑ j, aeval W₀ (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j) *
      aeval W₀ (auxDef_11667 𝓗 a₀ E₀ j q) = 0 := by
    intro i q
    have h : ∀ j, aeval W₀ (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j) = matrixDetDef_16 A col σ i j :=
      fun j => aeval_lem_60 𝓗 a₀ E₀ col σ W₀ i j
    simp only [h]
    exact aux_sym_5181 i q
  set w₁ := aevalDef_12 𝓗 a₀ E₀ col σ T aux_sym_8100 α f W₀ with hw₁
  have hden : ∀ j, aeval W₀ (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j) ≠ 0 := by
    rintro (⟨i, j⟩ | I | q | c | u)
    · exact hμ'
    · simp only [mvpolyOptionDef_23, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ hμ') (pow_ne_zero _ ?_)
      rw [aeval_rename]
      exact hD
    · simp [mvpolyOptionDef_23]
    · simp only [mvpolyOptionDef_23]
      rw [aeval_rename]
      have hF : (W₀ ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact h_step_31574 t
      rw [hF]
      exact h_step_31506 c
    · simp only [mvpolyOptionDef_23]
      rw [aeval_rename]
      exact hunit
  have hbase : ∀ l, aux_sym_9536 (G^[2] s) E.y (W₀ l) := by
    rintro (l | ⟨t, l⟩)
    · exact aux_sym_10705 (h_step_17875.aux_sym_425.2.2 l) (hG.aux_sym_582 2 s)
    · have aux_sym_2511 : E.AuxStruct302 (G s) fun i => aux_sym_1508 t (E.y i) := by
        refine ⟨h_step_52148.trans (hG.aux_sym_582 1 s), h_step_52148.trans (hG.aux_sym_582 1 s), fun i => ?_⟩
        have h := (h_step_22263 E s _ _ (h_step_17875.aux_sym_425.2.2 l) (h_step_17875.aux_sym_425.2.2 l)).2.2.2.2.2 (if t = i then 1 else 0)
          (by split_ifs <;> simp [Nat.one_le_two_pow])
        show aux_sym_9536 (G s) E.y (aux_sym_1508 t (E.y i))
        rw [h_step_17875.dual]
        split_ifs at h ⊢ <;> simpa using h
      exact h_step_3627 E (G s) (aux_sym_1508 t) (w l) aux_sym_2511 (aux_sym_10705 (h_step_17875.aux_sym_425.2.2 l) (hG.aux_sym_582 1 s))
  have h_step_8038 : ∀ l, aux_sym_9536 (G^[10] s) E.y (w₁ l) := by
    rintro (l | j)
    · exact aux_sym_10705 (hbase l) (hG.aux_sym_3857 (by norm_num) le_rfl)
    · have h := (h_step_50180 E (G^[9] s) (Base 𝒞 E.τ)).1 W₀ (w₁ (.inr j))
        (fun l => aux_sym_10705 (hbase l) (hG.aux_sym_3857 (by norm_num) le_rfl))
        ⟨mvpolyDef_139 𝓗 a₀ E₀ col σ j, mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j, aux_lem_5768 hG hS a₀ E₀ col σ hk j,
          aux_lem_10308 hG hS a₀ E₀ col σ T aux_sym_8100 α f hk h_step_21686 j, hden j, by
            simp only [hw₁, aevalDef_12, Sum.elim_inr]
            field_simp [hden j]⟩
      rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
      exact h
  set aux_sym_2849 : E.τ → Base 𝒞 E.τ := fun t => .inl (.inl (T t)) with h_step_44532
  have h_step_4636 : W₀ ∘ aux_sym_2849 = E.y := funext h_step_31574
  set aux_sym_8159 := mvpolyDetDef_2 𝓗 a₀ E₀ col σ * rename Sum.inl (𝓗.D E₀) * ∏ j, mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j
    with h_step_11415
  have h_step_37174 : aux_sym_388 (G^[11] s) aux_sym_8159 := by
    have h1 : aux_sym_388 (G^[4] s + s + (Finset.univ : Finset (AuxNs105 𝓗 k)).card * G^[9] s) aux_sym_8159 :=
      aux_lem_8754 (aux_lem_8754 (aux_lem_23892 hG hS a₀ E₀ col σ hk) (aux_sym_10023 (hS.aux_sym_4531.2.1 E₀) _))
        (prod_of_mvpoly_lem_2 Finset.univ _ fun j _ => aux_lem_10308 hG hS a₀ E₀ col σ T aux_sym_8100 α f hk h_step_21686 j)
    refine aux_sym_6714 h1 ?_
    rw [Finset.card_univ]
    have hc := card_le_lem_397 𝓗 hG hS hk
    have h2 : card (AuxNs105 𝓗 k) * G^[9] s ≤ G^[10] s := hG.aux_sym_351 (hG.up hc (by norm_num)) le_rfl
    have h3 : G^[4] s + s ≤ G^[10] s := hG.up (hG.aux_sym_266 (i := 4) le_rfl (hG.aux_sym_582 4 s)) (by norm_num)
    exact hG.aux_sym_266 h3 h2
  have aux_sym_8602 : aeval W₀ aux_sym_8159 ≠ 0 := by
    rw [h_step_11415, map_mul, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hμ' ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hden j)
    rw [aeval_rename]
    exact hD
  obtain ⟨H, h_step_8519, h_step_14151, h_step_21811⟩ := h_step_51424 E (G^[11] s) (Base 𝒞 E.τ) W₀ aux_sym_2849 aux_sym_8159 h_step_4636
    (fun l => aux_sym_10705 (hbase l) (hG.aux_sym_3857 (by norm_num) le_rfl)) h_step_37174 aux_sym_8602
  by_cases hx : aeval X₀ aux_sym_8159 = 0
  · left
    refine ⟨H, h_step_8519, aux_sym_6714 h_step_14151 ?_, h_step_21811 F X₀ hspec hx⟩
    rw [h_step_46467]
    exact hG' 12 (by norm_num)
  have hx' : aeval X₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) * aeval X₀ (rename Sum.inl (𝓗.D E₀)) *
      ∏ j, aeval X₀ (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j) ≠ 0 := by
    have h := hx
    rw [h_step_11415, map_mul, map_mul, map_prod] at h
    exact h
  have h_step_17567 : aeval X₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx')
  have hPx : aeval x (𝓗.D E₀) ≠ 0 := by
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hx')
    rw [aeval_rename] at h
    exact h
  have h_step_34494 : ∀ j, aeval X₀ (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx') j (Finset.mem_univ j)
  have hWx : aeval x (𝒞.W f) ≠ 0 := by
    have h := h_step_34494 (.inr (.inr (.inr (.inr ()))))
    change aeval X₀ (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) ≠ 0 at h
    rw [aeval_rename, map_mul, map_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  set x' : Base 𝒞 E.τ ⊕ AuxNs105 𝓗 k → F :=
    Sum.elim X₀ fun j => aeval X₀ (mvpolyDef_139 𝓗 a₀ E₀ col σ j) / aeval X₀ (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j) with h_step_35762
  have h_step_26869 : AuxNs3351 w₁ x' :=
    aux_sym_2352 (Base 𝒞 E.τ) (AuxNs105 𝓗 k) E.K F W₀ X₀ (mvpolyDef_139 𝓗 a₀ E₀ col σ) (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f) hspec hden h_step_34494
  have h_step_17587 : (Matrix.of fun a b => ∑ j, C (E₀ (σ (.inr a))) j * A j (col b)) = P • matrixDef_87 A col σ := by
    ext a b
    simp [hdiag, matrixDef_87]
  have hN₀ : (Matrix.of fun a b => Sum.elim (matrixDetDef_16 A col σ) (fun i => C (E₀ (σ (.inr i)))) a (σ b)).det =
      (matrixDef_87 A col σ).det ^ (g - k) * P ^ k := by
    have h := aux_sym_8526 (E₀ ∘ σ ∘ .inr)
    simp only [Function.comp_apply] at h
    rw [h_step_17587, det_smul, Fintype.card_fin] at h
    apply mul_left_cancel₀ hμ
    rw [← h]
    ring
  have h_step_29382 : ∀ I, aeval W₀ (mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) =
      (Matrix.of fun a b => Sum.elim (matrixDetDef_16 A col σ) (fun i => C (I i)) a (σ b)).det :=
    fun I => matrix_det_eq_lem_61 𝓗 a₀ E₀ col σ w (fun t l => aux_sym_1508 t (w l)) I
  have h_step_42658 : aeval W₀ (rename Sum.inl (𝓗.D E₀)) = P := by
    rw [aeval_rename]
    rfl
  have h_step_16591 : aeval W₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) = (matrixDef_87 A col σ).det :=
    det_aeval_eq_lem 𝓗 a₀ E₀ col σ W₀
  let Λ := aux_sym_2772 𝓗 E w aux_sym_1508 a₀ E₀ col σ T aux_sym_8100 α f h_step_27529 h_step_17875.one h_step_31574 h_step_17875.dual hD hμ' h_step_42838 hunit
    fun c => ⟨h_step_1958 c, h_step_31506 c⟩
  have aux_sym_10652 := h_step_46499 𝒞 g (g - k) k b s 𝓗 σ (Base 𝒞 E.τ ⊕ AuxNs105 𝓗 k) E.K E.τ w₁ Λ h_step_4500 h_step_3204
  have h_step_29119 : Λ.u = fun I => (.inr (.inr (.inl I)) : Base 𝒞 E.τ ⊕ AuxNs105 𝓗 k) := rfl
  have h_step_30955 : ∀ j, w₁ (.inr j) = aeval W₀ (mvpolyDef_139 𝓗 a₀ E₀ col σ j) / aeval W₀ (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j) :=
    fun j => rfl
  have hu : w₁ ∘ Λ.u ≠ 0 := by
    intro h
    have h0 : w₁ (Λ.u (E₀ ∘ σ ∘ .inr)) = 0 := congrFun h (E₀ ∘ σ ∘ .inr)
    rw [h_step_29119] at h0
    dsimp only at h0
    rw [h_step_30955] at h0
    change aeval W₀ (rename Sum.inl (𝓗.D E₀) * mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ (E₀ ∘ σ ∘ .inr)) /
      aeval W₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_pow, h_step_42658, h_step_16591, h_step_29382] at h0
    simp only [Function.comp_apply] at h0
    rw [hN₀] at h0
    have aux_sym_8036 : (matrixDef_87 A col σ).det ^ (g - k) * P ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hD)
    rw [mul_div_assoc, div_self aux_sym_8036, mul_one] at h0
    exact hD h0
  have aux_sym_6589 : w₁ ∘ Λ.target ≠ 0 := by
    intro h
    have h0 := congrFun h (E₀, f)
    change aeval W₀ (rename Sum.inl (𝓗.D E₀ * 𝒞.W f ^ (g - k))) / aeval W₀ 1 = 0 at h0
    rw [map_one, div_one, aeval_rename, map_mul, map_pow] at h0
    exact mul_ne_zero hD (pow_ne_zero _ hf) h0
  have h_step_219 : card (𝒞.θ ⊕ 𝒞.η) ≤ s := by
    have h := hS.aux_sym_9480
    omega
  have aux_sym_10797 : E.AuxStruct302 (G^[11] s) w₁ := by
    refine ⟨h_step_52148.trans (hG.aux_sym_582 11 s), ?_, fun l => aux_sym_10705 (h_step_8038 l) (hG.aux_sym_3857 (by norm_num) le_rfl)⟩
    rw [Fintype.card_sum]
    have aux_sym_10106 : card (Base 𝒞 E.τ) + card (AuxNs105 𝓗 k) ≤ G^[6] s :=
      hG.aux_sym_266 (hG.up (card_le_lem_174 hG h_step_219 h_step_52148) (by norm_num : 2 ≤ 5)) (card_le_lem_397 𝓗 hG hS hk)
    exact hG.up aux_sym_10106 (by norm_num : 6 ≤ 11)
  have h_step_45758 : card 𝒞.θ + card (Fin k → 𝓗.E) + card ((Fin g → 𝓗.E) × 𝒞.Φ) + (g - k) * (𝒞.k₁ + 1) +
      (g - k) * b ≤ G^[11] s := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hr : g - k ≤ s := (Nat.sub_le g k).trans hgs
    have h1 : card 𝓗.E ^ k ≤ G^[2] s := hG.up (hG.aux_sym_32 (i := 0) h_step_47734 (hk.trans hgs)) (by norm_num)
    have h2 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
      hG.aux_sym_351 (i := 1) (hG.aux_sym_32 (i := 0) h_step_47734 hgs) (hΦs.trans (hG.aux_sym_582 1 s))
    have h3 : (g - k) * (𝒞.k₁ + 1) ≤ G^[2] s :=
      hG.aux_sym_351 (i := 1) (hr.trans (hG.aux_sym_582 1 s)) (by have := hG.aux_sym_117 s; rw [Function.iterate_one]; omega)
    have h4 : (g - k) * b ≤ G^[2] s := hG.up (hG.aux_sym_351 (i := 0) hr hbs) (by norm_num)
    have h0 : card 𝒞.θ ≤ G^[2] s := hθs.trans (hG.aux_sym_582 2 s)
    have s1 : card 𝒞.θ + card 𝓗.E ^ k ≤ G^[3] s := hG.aux_sym_266 h0 h1
    have s2 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[4] s :=
      hG.aux_sym_266 s1 (hG.up h2 (by norm_num : 2 ≤ 3))
    have aux_sym_7098 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) ≤ G^[5] s :=
      hG.aux_sym_266 s2 (hG.up h3 (by norm_num : 2 ≤ 4))
    have aux_sym_9858 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) + (g - k) * b ≤
        G^[6] s := hG.aux_sym_266 aux_sym_7098 (hG.up h4 (by norm_num : 2 ≤ 5))
    exact hG.up aux_sym_9858 (by norm_num : 6 ≤ 11)
  have h_step_38632 := h_step_10613 E (G^[11] s) ((g - k) * (𝒞.k₁ + 1)) ((g - k) * b) (Base 𝒞 E.τ ⊕ AuxNs105 𝓗 k) 𝒞.θ (Fin k → 𝓗.E)
    ((Fin g → 𝓗.E) × 𝒞.Φ) w₁ (Λ.point ∘ .inl) Λ.u Λ.target T aux_sym_10797 h_step_45758 (funext h_step_31574) ⟨a₀, h_step_17875.one⟩ hu aux_sym_6589
    (aux_lem_6484 aux_sym_10652 (hG.aux_sym_582 11 s)) F x' (hF.trans (hG.aux_sym_582 11 s)) h_step_26869
  rcases h_step_38632 with hex | hineq
  · left
    refine aux_lem_7501 hex ?_
    rw [h_step_46467]
    exact hG' 12 (by norm_num)
  right
  have h_step_29116 : x' ∘ (Λ.point ∘ Sum.inl) = x ∘ Sum.inl := rfl
  have aux_sym_1552 : x' ∘ Λ.target = fun q : (Fin g → 𝓗.E) × 𝒞.Φ =>
      (fun E' => aeval x (𝓗.D E')) q.1 * ((fun f' => aeval x (𝒞.W f')) ^ (g - k)) q.2 := by
    funext q
    change aeval X₀ (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval X₀ 1 = _
    rw [map_one, div_one, aeval_rename, map_mul, map_pow]
    rfl
  have h_step_43411 : aeval X₀ (rename Sum.inl (𝓗.D E₀)) = aeval x (𝓗.D E₀) := by
    rw [aeval_rename]
    rfl
  have h_step_54074 : ∀ I, x' (Λ.u I) = aeval x (𝓗.D E₀) / aeval X₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) * π I := by
    intro I
    have h_step_14749 : aeval W₀ (rename Sum.inl (𝓗.D E₀) ^ k * mvpolyDetDef_2 𝓗 a₀ E₀ col σ ^ (g - k) *
        aux_sym_10784 𝓗 a₀ col I - mvpolyDetDef_2 𝓗 a₀ E₀ col σ * mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) = 0 := by
      have aux_sym_7858 : aeval W₀ (aux_sym_10784 𝓗 a₀ col I) =
          P⁻¹ ^ k * (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det := by
        have h' : aeval W₀ (aux_sym_10784 𝓗 a₀ col I) = aux_sym_4365 (fun e (q : E.τ × 𝓗.E) =>
            𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 q.1 (w l)) e q.2) col I :=
          aeval_lem_20 𝓗 a₀ col w (fun t l => aux_sym_1508 t (w l)) I
        rw [h']
        show (Matrix.of fun i j => 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 (col j).1 (w l)) (I i) (col j).2).det = _
        have hm : (Matrix.of fun i j => 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 (col j).1 (w l)) (I i) (col j).2) =
            P⁻¹ • Matrix.of fun a b => ∑ j, C (I a) j * A j (col b) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact h_step_16059 (I a) (col b)
        rw [hm, det_smul, Fintype.card_fin]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, h_step_42658, h_step_16591, aux_sym_7858, h_step_29382, ← aux_sym_8526 I, sub_eq_zero]
      have h_step_13890 : P ^ k * P⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
      linear_combination ((matrixDef_87 A col σ).det ^ (g - k) *
        (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det) * h_step_13890
    have hrel := hspec _ h_step_14749
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, h_step_43411] at hrel
    have h_step_17681 : aeval X₀ (aux_sym_10784 𝓗 a₀ col I) = π I := aeval_lem_20 𝓗 a₀ col x v I
    rw [h_step_17681] at hrel
    have hN' : aeval X₀ (mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) = aeval x (𝓗.D E₀) ^ k *
        aeval X₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) ^ (g - k) * π I / aeval X₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) := by
      rw [eq_div_iff h_step_17567, hrel]
      ring
    change aeval X₀ (rename Sum.inl (𝓗.D E₀) * mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) /
      aeval X₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = _
    rw [map_mul, map_mul, map_pow, map_pow, h_step_43411, hN']
    field_simp <;> ring
  have h_step_54979 : logHeight (x' ∘ Λ.u) = logHeight π := by
    have h : x' ∘ Λ.u = (aeval x (𝓗.D E₀) / aeval X₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ)) • π := funext fun I => h_step_54074 I
    rw [h, logHeight_smul_eq_logHeight _ (div_ne_zero hPx h_step_17567)]
  have h_step_8625 : logHeight (x' ∘ Λ.target) = logHeight (fun E' => aeval x (𝓗.D E')) +
      ((g - k : ℕ) : ℝ) * logHeight (fun f' => aeval x (𝒞.W f')) := by
    rw [aux_sym_1552, logHeight_fun_mul_eq (x := fun E' => aeval x (𝓗.D E')) (y := (fun f' => aeval x (𝒞.W f')) ^ (g - k))
      (fun h => hPx (congrFun h E₀)) (fun h => pow_ne_zero (g - k) hWx (congrFun h f)), logHeight_pow]
  rw [h_step_8625, h_step_54979, h_step_29116] at hineq
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hnum : 0 ≤ logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)| := by
    have := logHeight_nonneg π
    have := logHeight_nonneg (x ∘ Sum.inl)
    linarith
  have aux_sym_2075 : (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((G^[11] s : ℕ) + 1 : ℝ) ≤
      (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((s : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    have := hG.aux_sym_582 11 s
    exact_mod_cast Nat.add_le_add_right this 1
  have hC : ((G (G^[11] s) : ℕ) : ℝ) ≤ (G' s : ℝ) := by
    rw [h_step_46467]
    exact_mod_cast hG' 12 (by norm_num)
  have hcast : ((g - k : ℕ) : ℝ) = (g : ℝ) - k := Nat.cast_sub hk
  rw [Nat.cast_mul, hcast] at hineq
  push_cast at hineq
  linarith [hineq, aux_sym_2075, hC]

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

public theorem aux_lem_27764 : AuxNs6531 :=
  AuxNs6531.aux_lem_21829 AuxNs6531.aux_lem_6874 AuxNs6531.aux_lem_33153

end aux_sym_5167.aux_sym_6953.AuxNs6656
