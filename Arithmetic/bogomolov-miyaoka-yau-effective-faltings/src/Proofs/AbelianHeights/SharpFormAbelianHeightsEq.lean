import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.CoreArithmetic.CoreArithmeticNs1378SumEqSupp
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)

namespace AbelianHeightsNs548

private theorem abelian_heights_eq_lem_468 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := artin_galois_mem_lem_24 z hx hi
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem deriv_sum_eq_of_mvpoly_poly_lem_2 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem abelian_heights_le_lem_1100 (a : ℕ) : 1 ≤ sumDef_256 a 2 ∧ sumDef_256 a 2 + sumDef_256 a 2 + 1 ≤ sumDef_256 a 3 := by
  unfold sumDef_256
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith

private theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem abelian_heights_prop_lem_288 {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.SchemesCurvesNs180 a X L k) (hL : L ≤ L') (hc : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H coeff_ne_zero_of_val_lem hS => hH H coeff_ne_zero_of_val_lem ⟨hS.1.trans (polynomial_rings_le_lem_1326 hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (polynomial_rings_le_lem_1326 hc))

private theorem matrix_linear_eq_lem_8170 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : abelianHeightsDef_608 D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold abelianHeightsDef_608
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

end AbelianHeightsNs548

open AbelianHeightsNs548 in
theorem abelian_heights_eq_lem_2066 : AbelianHeightsNs548 := by
  intro hPL h_step_hyp_21180 h_finrank_le_hyp_46 h_step_hyp_33998 e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨norm_le_lem_26, hc3⟩ := abelian_heights_le_lem_1100 a
  have hsa : 𝒢.s ≤ a := hR.1
  have h_le_hyp_668 : 𝒢.SchemesCurvesNs180 a 2 L 2 :=
    abelian_heights_prop_lem_288 hR le_rfl (by have := abelian_heights_le_lem_308 a (show 2 ≤ 3 by norm_num); omega)
  have h_step_hyp_14068 : 𝒢.SchemesCurvesNs180 a 2 L 0 := abelian_heights_prop_lem_288 hR le_rfl (by simp only [polynomial_rings_eq_lem_1754]; omega)
  have h_step_hyp_42246 : 𝒢.SchemesCurvesNs180 a 2 (L + sumDef_256 a 2) 2 := abelian_heights_prop_lem_288 hR (by omega) (by omega)
  have h_step_hyp_56502 : 𝒢.SchemesCurvesNs180 a 2 (L + sumDef_256 a 2 + sumDef_256 a 2) 0 :=
    abelian_heights_prop_lem_288 hR (by omega) (by simp only [polynomial_rings_eq_lem_1754]; omega)
  have h_finrank_le_hyp_88 := h_step_hyp_21180 F 𝒢 a 2 L
  have h_step_hyp_18004 : ∀ i, 𝒢.MatrixLinearNs2330 2 L (𝒢.T i) := (h_finrank_le_hyp_88.2.1 le_rfl).2
  have h_step_hyp_27566 : ∀ s i, 𝒢.MatrixLinearNs2330 2 L (𝒢.D s (𝒢.T i)) := (h_finrank_le_hyp_88.2.1 le_rfl).1.2
  have h_mem_hyp_672 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have h_step_hyp_21104 : ∀ s (f : 𝒢.K), 𝒢.MatrixLinearNs2330 2 L f → 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2) (𝒢.D s f) :=
    fun s f hf => h_finrank_le_hyp_88.2.2.2.2.2.1 f (𝒢.D s) h_le_hyp_668 hf (h_step_hyp_27566 s)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, ConvexMeasurePermNs 2 (size (L + sumDef_256 a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (h_step_hyp_33998 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u h_le_hyp_668 𝒢.basis.1 h_step_hyp_18004 (hreg u u.2) fun d hd => ?_
    rw [h_finrank_le_hyp_88.2.2.1 d]
    simp [hd]
  choose P h_step_hyp_43896 h_step_hyp_29596 h_step_hyp_15804 using matrix_linear_eq_of_mvpoly_poly_lem_444
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact h_mem_hyp_672 t
  have zmodDef_48 : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (mvpoly_poly_mem_lem_304 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, contradiction_of_plaquette_and_expander_routing P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (contradiction_of_plaquette_and_expander_routing P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have h_step_hyp_26528 : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (contradiction_of_plaquette_and_expander_routing P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have witt_subspace_eq_zero_lem_174 : 𝒢.z.val 0 = 0 := artin_galois_eq_zero_lem_6 𝒢.z
  have htan : Tangent2 (contradiction_of_plaquette_and_expander_routing P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, zmodDef_48, h_step_hyp_29596, witt_subspace_eq_zero_lem_174]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (contradiction_of_plaquette_and_expander_routing P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, h_step_hyp_26528 i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact h_step_hyp_15804 i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [h_step_hyp_26528 l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (contradiction_of_plaquette_and_expander_routing P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (contradiction_of_plaquette_and_expander_routing P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, zmodDef_48]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := deriv_sum_eq_of_mvpoly_poly_lem_2 (𝒢.D s) g (P l)
      rw [h_step_hyp_29596 l, map_zero, Fintype.sum_option] at hchain
      have h_step_hyp_57440 : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, h_step_hyp_57440, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (mvpoly_poly_mem_lem_304 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (mvpoly_poly_mem_lem_304 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (h_step_hyp_21104 s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [witt_subspace_eq_zero_lem_174, artin_galois_mem_lem_22 𝒢.z (mul_mem hA1 hDA) hA2, artin_galois_mem_lem_24 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(h_step_hyp_43896 l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (h_step_hyp_43896 l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | h_eq_hyp_1326
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U h_step_hyp_12744 h_le_hyp_2596 h_step_hyp_57728 using hfr
  have h_eq_hyp_322 : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), abelianHeightsDef_608 𝒢.D u ≠ 0 →
      matrixDetDef_4 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (abelianHeightsDef_608 𝒢.D u) ∧
        matrixDetDef_4 x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu matrix_eq_zero_lem_168
    have h_step_hyp_44142 : ∀ i, 𝒢.MatrixLinearNs2330 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply matrix_eq_zero_lem_168
      unfold abelianHeightsDef_608
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.MatrixLinearNs2330 2 (L + 1) (u i)⁻¹ := fun i => (h_finrank_le_hyp_88.2.2.2.2.1 (u i) h_step_hyp_14068 (h_step_hyp_44142 i)).2
    have h_step_hyp_8582 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (h_finrank_le_hyp_88.2.2.2.2.1 (u i) h_step_hyp_14068 (h_step_hyp_44142 i)).1 (hu0 i)
    have h_step_hyp_36800 : ∀ b i, 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2) (𝒢.D b (u i)) := fun b i => h_step_hyp_21104 b _ (h_step_hyp_44142 i)
    have h_mem_hyp_444 : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_step_hyp_36800 b i).1 (hinv i).1
    have heq : matrixDetDef_4 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (abelianHeightsDef_608 𝒢.D u) := by
      unfold matrixDetDef_4 abelianHeightsDef_608
      rw [(det_mem_of_matrix_lem_30 𝒢.z _ h_mem_hyp_444).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [artin_galois_mem_lem_24 𝒢.z (h_step_hyp_36800 b i).1 (hinv i).1, abelian_heights_eq_lem_468 𝒢.z (h_step_hyp_44142 i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have diff_det_eq_of_matrix_lem_6 := (h_finrank_le_hyp_46 F 𝒢 a 2 (L + sumDef_256 a 2) h_step_hyp_42246).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => h_step_hyp_36800 b i
    have hJ' := matrix_eq_zero_lem_168
    rw [matrix_linear_eq_lem_8170] at hJ'
    have h_matrix_det_eq_zero_hyp : 𝒢.z.val M.det ≠ 0 :=
      ((h_step_hyp_21180 F 𝒢 a 2 (L + sumDef_256 a 2 + sumDef_256 a 2)).2.2.2.2.1 _ h_step_hyp_56502 diff_det_eq_of_matrix_lem_6.1).1 (left_ne_zero_of_mul hJ')
    have mvpoly_poly_tot_deg_le_lem_206 := prod_mem_lem_162 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, matrix_linear_eq_lem_8170, artin_galois_mem_lem_24 𝒢.z diff_det_eq_of_matrix_lem_6.1.1 mvpoly_poly_tot_deg_le_lem_206.1, mvpoly_poly_tot_deg_le_lem_206.2]
    refine mul_ne_zero h_matrix_det_eq_zero_hyp (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [abelian_heights_eq_lem_468 𝒢.z (h_step_hyp_44142 i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (h_step_hyp_8582 i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // matrixDetDef_4 x v I ≠ 0}
  let c : Place F → B := fun w => ⟨fun t => .inr ⟨U w t, h_step_hyp_12744 w t⟩, (h_eq_hyp_322 (U w) (h_step_hyp_12744 w) (h_le_hyp_2596 w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold matrixDetDef_4
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := CoreArithmeticNs1378.finrank_log_le_of_supp_lem hPL (fun I : B => matrixDetDef_4 x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := h_step_hyp_57728 w
      rw [← (h_eq_hyp_322 (U w) (h_step_hyp_12744 w) (h_le_hyp_2596 w)).1] at h
      exact h
  have hF := h_eq_hyp_1326 (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have matrix_eq_lem_1888 : infPlaceFinPlaceDef_4 (fun I : B => matrixDetDef_4 x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith

end Arithmetic2.V.SharpForm
