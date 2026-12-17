import Proofs.NumberField.NumberFieldMatrixDet30
import Proofs.NumberField.NumberFieldMvpolyPolyIff3

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

theorem eq_of_complex_continuous_lem_15 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V →
    ℂ} (hc : Continuous c)
    (h0 : ∀ a, c a ≠ 0) {β β' : V → ℂ} (hβ : Continuous β) (hβ' : Continuous β') {l l' : V}
    (h : ∀ a, c (a + l) = Complex.exp (β a) * c a) (h' : ∀ a,
      c (a + l') = Complex.exp (β' a) * c a) :
    β l' - β 0 = β' l - β' 0 := by
  obtain ⟨φ, -, hφ⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨c a, h0 a⟩, hc.subtype_mk _⟩ : C(V, {z : ℂ // z ≠ 0})) 0 _
    (Subtype.ext (Complex.exp_log (h0 0)))).exists
  have e : ∀ a, Complex.exp (φ a) = c a := fun a => congrArg Subtype.val (congrFun hφ a)
  have key : ∀ {β : V → ℂ} {l : V}, Continuous β → (∀ a, c (a + l) = Complex.exp (β a) * c a) →
      ∀ a, φ (a + l) - φ a - β a = φ (0 + l) - φ 0 - β 0 := fun {β l} hβ h a => by
    have one : ∀ a, Complex.exp (φ (a + l) - φ a - β a) = 1 := fun a => by
      rw [Complex.exp_sub, Complex.exp_sub, e, e, h, mul_div_cancel_right₀ _ (h0 a),
        div_self (Complex.exp_ne_zero _)]
    exact Complex.isCoveringMap_exp.const_of_comp (g := fun a => φ (a + l) - φ a - β a) (by
      fun_prop)
      (fun a a' => Subtype.ext ((one a).trans (one a').symm)) a 0
  have e₁ := key hβ h l'
  have e₂ := key hβ' h' l
  rw [zero_add] at e₁ e₂
  rw [add_comm] at e₂
  linear_combination e₂ - e₁

theorem continuous_of_complex_lem_6 {X ι : Type} [TopologicalSpace X] {f f' : X → ι → ℂ} {c : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (h0 : ∀ a, f' a ≠ 0) (h : ∀ a, f a = c a • f' a) :
      Continuous c := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 a)
  have h1 : Continuous fun x => f' x i := (continuous_apply i).comp hf'
  refine (((continuous_apply i).comp hf).continuousAt.div h1.continuousAt hi).congr ?_
  filter_upwards [h1.continuousAt.eventually_ne hi] with x hx
  simp only [Pi.div_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ _ hx

private theorem eq_of_matrix_complex_lem_179 {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}
    (h : AuxNs628 Ω) (h' : AuxNs628 Ω') (S : auxDef_5114 (Fin g) →L[ℝ] auxDef_5114
    (Fin g))
    (hS : ∀ l, ∃ u, S (aux_sym_1429 l) = aux_sym_1429 u) (k : ∀ a, ∃ c : ℂ,
      auxDef_6720 2 Ω a = c • auxDef_6720 2 Ω' (S a))
    (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
      auxDef_850 (S (aux_sym_1429 l)) (S (aux_sym_1429 l')) = auxDef_850 (aux_sym_1429 l)
      (aux_sym_1429 l') := by
  choose c hc using k
  have cont : ∀ {W : Matrix (Fin g) (Fin g) ℂ}, AuxNs628 W →
    Continuous (auxDef_6720 2 W) := fun hW =>
    continuous_pi fun b => (AuxNs4011.aux_decl_655 hW hW.aux_lem_17611
      (auxDef_9866 b)).continuous_lem_6.comp (continuous_const_smul _)
  have ne := h'.aux_ne_zero_lem_59 even_two two_ne_zero
  have h0 : ∀ a, c a ≠ 0 := fun a e => h.aux_ne_zero_lem_59 even_two two_ne_zero a (by
    rw [hc, e, zero_smul])
  let β : (Fin g → ℤ) × (Fin g → ℤ) → auxDef_5114 (Fin g) → ℂ := fun l a =>
    Real.pi * Complex.I * ((2 : ℕ) ^ 2 * auxDef_850 a (aux_sym_1429 l) -
      (2 : ℕ) ^ 2 * auxDef_850 (S a) (S (aux_sym_1429 l)))
  have hβ : ∀ l, Continuous (β l) := fun l => by
    simp only [β, auxDef_850]
    fun_prop
  have mult : ∀ l a, c (a + aux_sym_1429 l) = Complex.exp (β l a) * c a := fun l a => by
    obtain ⟨u, hu⟩ := hS l
    have e := hc (a + aux_sym_1429 l)
    rw [map_add, hu, h.aux_eq_lem_14488 even_two,
      h'.aux_eq_lem_14488 even_two, hc, smul_smul, smul_smul] at e
    have e' := smul_left_injective ℂ (ne _) e
    simp only [β, hu, mul_sub, Complex.exp_sub]
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact e'.symm
  have key := eq_of_complex_continuous_lem_15 (continuous_of_complex_lem_6 (cont h) ((cont h').comp S.continuous) (fun a =>
    ne _) hc) h0
    (hβ l) (hβ l') (mult l) (mult l')
  have zero : ∀ a : auxDef_5114 (Fin g), auxDef_850 0 a = 0 := fun a => by simp [auxDef_850]
  simp only [β, map_zero, zero, aux_eq_lem_3594 (aux_sym_1429 l) (aux_sym_1429 l'),
    aux_eq_lem_3594 (S (aux_sym_1429 l)) (S (aux_sym_1429 l'))] at key
  have p : (Real.pi : ℂ) * Complex.I * 8 ≠ 0 := by simp [Real.pi_ne_zero]
  refine Complex.ofReal_injective (mul_left_cancel₀ p ?_)
  push_cast at key
  linear_combination key

private theorem complex_eq_of_matrix_lem_14 (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ) :
    matrixComplexDef_84 Ω *ᵥ (fun i => (v i : ℂ)) = matrixComplexDef_131 Ω (aux_sym_1429 (v ∘ Sum.inl,
      v ∘ Sum.inr)) := by
  funext i
  simp [matrixComplexDef_131, aux_sym_1429, complexDef_592, mulVec, dotProduct, one_apply]

private theorem aux_eq_lem_1750 (v w : Fin g ⊕ Fin g → ℤ) :
    auxDef_850 (aux_sym_1429 (v ∘ Sum.inl, v ∘ Sum.inr)) (aux_sym_1429 (w ∘ Sum.inl,
      w ∘ Sum.inr)) = (-(v ⬝ᵥ J (Fin g) ℤ *ᵥ w) : ℤ) := by
  rw [aux_lem_4236, J, fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, sub_eq_neg_add]

theorem matrix_complex_eq_of_number_field_lem {M : ℕ} {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L)
    (M₀ : M ≠ 0)
    (hM : auxDef_8533 g ∣ M) {Ω' : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs628 Ω') {c : ℂ}
    (k : aux_sym_1156 M z.Ω = c • aux_sym_1156 M Ω') : ∃ (T : Matrix (Fin g) (Fin g) ℂ) (U : Matrix _ _ ℤ),
      T * matrixComplexDef_84 z.Ω = matrixComplexDef_84 Ω' * U.map ((↑) : ℤ → ℂ) ∧
        Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  obtain ⟨T, hT, aux_sym_6589⟩ := linear_map_complex_iff_of_number_field_lem_2 z M₀ hM h k
  obtain ⟨P, hP⟩ := z.aux_sym_5808.complex_eq_lem_496
  obtain ⟨P', hP'⟩ := h.complex_eq_lem_496
  let S : auxDef_5114 (Fin g) →L[ℝ] auxDef_5114 (Fin g) := P'.symm.toContinuousLinearMap ∘L
    (T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L P.toContinuousLinearMap
  have hS : ∀ a, matrixComplexDef_131 Ω' (S a) = T (matrixComplexDef_131 z.Ω a) := fun a => by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have image : ∀ v : Fin g ⊕ Fin g → ℤ, ∃ u : Fin g ⊕ Fin g → ℤ,
      S (aux_sym_1429 (v ∘ Sum.inl, v ∘ Sum.inr)) = aux_sym_1429 (u ∘ Sum.inl, u ∘ Sum.inr) :=
        fun v => by
    obtain ⟨u, hu⟩ := (hT (matrixComplexDef_84 z.Ω *ᵥ fun i => (v i : ℂ))).2 ⟨v, rfl⟩
    refine ⟨u, P'.injective ?_⟩
    rw [hP', hS, ← complex_eq_of_matrix_lem_14, ← complex_eq_of_matrix_lem_14]
    exact hu.symm
  have form := eq_of_matrix_complex_lem_179 z.aux_sym_5808 h S (fun l =>
    (image (Sum.elim l.1 l.2)).elim fun u hu => ⟨_, hu⟩) fun a => by
    obtain ⟨c, hc⟩ := aux_sym_6589 (matrixComplexDef_131 z.Ω a)
    rw [z.aux_sym_5808.aux_eq_lem_5758,
      h.aux_eq_lem_5758, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ne_zero_of_complex_lem_14 _)]⟩
  choose u hu using fun k => image (Pi.single k 1)
  refine ⟨LinearMap.toMatrix' T.toLinearMap, of fun i k => u k i, ?_, ?_⟩
  · ext i k
    have e := hS (aux_sym_1429 (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr))
    rw [hu, ← complex_eq_of_matrix_lem_14, ← complex_eq_of_matrix_lem_14, ← LinearEquiv.coe_coe,
      ← LinearMap.toMatrix'_mulVec,
      mulVec_mulVec] at e
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using (congrFun e i).symm
  · ext k k'
    have e := form (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr) (Pi.single k' 1 ∘ Sum.inl,
      Pi.single k' 1 ∘ Sum.inr)
    rw [hu, hu, aux_eq_lem_1750, aux_eq_lem_1750, Int.cast_inj, neg_inj,
      mulVec_single_one,
      single_one_dotProduct] at e
    rw [Matrix.mul_assoc]
    exact e

end AuxNs4304
