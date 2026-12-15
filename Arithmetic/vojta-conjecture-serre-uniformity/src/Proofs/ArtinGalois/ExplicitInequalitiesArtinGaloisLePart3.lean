import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.ArtinGalois.CoreArithmeticNs3310PointCombinatoricsGraphLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open NumberField Height MvPolynomial Module AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsPointNs4
open Fintype (card)

namespace ArtinGaloisNs2356

theorem artin_galois_le_lem_2866 (hT : FinrankLogStruct6) {G G' : ℕ → ℕ} (h_step_hyp_40434 : Lift G G') (F : Type) [Field F]
    [NumberField F] (g : ℕ) : 1 + artinGaloisDef_10 (G (G (G (G g)))) F ≤ artinGaloisDef_10 (G' g) F := by
  obtain ⟨-, hmono, IsSumExistsPred28, -, hmul⟩ := hT F
  have hG : CoreArithmeticNs3170 G := h_step_hyp_40434.1
  have hb : 1 ≤ G (G (G (G g))) := le_trans (by omega) (polynomial_rings_le_lem_1586 hG (G (G (G g))))
  have h1 : (1 : ℝ) ≤ artinGaloisDef_10 (G (G (G (G g)))) F :=
    le_trans (by exact_mod_cast hb) (IsSumExistsPred28 _)
  have h2 : ((2 : ℕ) : ℝ) * artinGaloisDef_10 (G (G (G (G g)))) F ≤ artinGaloisDef_10 (2 * G (G (G (G g)))) F := hmul _ 2
  have h3 : 2 * G (G (G (G g))) ≤ G' g :=
    (abelian_heights_le_lem_890 hG _).trans (mvpoly_poly_le_lem_240 h_step_hyp_40434 (by norm_num : 5 ≤ 99) g)
  have h4 := hmono _ _ h3
  push_cast at h2
  linarith

end ArtinGaloisNs2356

open ArtinGaloisNs2356 in
theorem artin_galois_eq_lem_2486 : ArtinGaloisNs2356 := by
  intro h_step_hyp_32638 G G' h_step_hyp_40434 hL hR hF g P T B _ u h_le_hyp_15198 h_step_hyp_15350 hB hu matrix_eq_zero_lem_168
  classical
  obtain ⟨h_step_hyp_25158, h_eq_hyp_4808, -, -, -, -, h_step_hyp_55670, h_step_hyp_4118, -⟩ := hL
  have hG : CoreArithmeticNs3170 G := h_step_hyp_40434.1
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  have hx : ∀ b, AlgOfSize g E.y (P.x b) := h_le_hyp_15198.2.2.1
  have hT : Function.Injective T := h_le_hyp_15198.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := h_le_hyp_15198.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := h_le_hyp_15198.1; omega
  have hg2 : g + 2 ≤ G g := polynomial_rings_le_lem_1586 hG g
  have h_le_hyp_7930 : G g + 2 ≤ G (G g) := polynomial_rings_le_lem_1586 hG (G g)
  have h_le_hyp_6990 : G (G g) + 2 ≤ G (G (G g)) := polynomial_rings_le_lem_1586 hG (G (G g))
  have h_le_hyp_5636 : G (G (G g)) + 2 ≤ G (G (G (G g))) := polynomial_rings_le_lem_1586 hG (G (G (G g)))
  have h_step_hyp_39884 : ∀ β i, AlgOfSize (G g) E.y (u β i) := fun β i =>
    (h_eq_hyp_4808 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    matrix_eq_zero_lem_168 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_ne_zero_hyp_604 h_step_hyp_9322 using fun p : B × Fin P.n => h_step_hyp_55670 E (G g) (u p.1 p.2) (h_step_hyp_39884 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have h_step_hyp_57360 : ∀ p, ξ ∘ mvpolyPolyDerivDef_2 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (mvpolyPolyDerivDef_2 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, h_step_hyp_57360]
    exact h_ne_zero_hyp_604 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := abs_le_lem_204 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_step_hyp_8448 : ∀ l, AlgOfSize (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG g) (hx (T t))
    · exact h_step_hyp_39884 p.1 p.2
  obtain ⟨h_step_hyp_52834, h_step_hyp_40970, h_eq_hyp_7622⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_step_hyp_8448 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.adjoin_x]
      exact IntermediateField.mem_top)

  have val_fld_4420 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → AlgOfSize (G^[k] g) E.y f → AlgOfSize (G' g) E.y f :=
    fun hk hf => artin_galois_prop_lem_3028 (mvpoly_poly_le_lem_240 h_step_hyp_40434 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, AlgOfSize k E.y f → AlgOfSize (G k) E.y f⁻¹ :=
    fun hf => (h_step_hyp_25158 E _ _ _ hf hf).2.2.2.1
  have h_step_hyp_12012 : ∀ s (p : B × Fin P.n), AlgOfSize (G (G (G g))) E.y (P.deriv_sum_eq_of_coeff_lem s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize (G (G g)) E.y (m : P.K) := fun m hm =>
      (h_step_hyp_25158 E _ _ _ (h_step_hyp_39884 p.1 p.2) (h_step_hyp_39884 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine h_step_hyp_4118 E (G (G g)) (P.deriv_sum_eq_of_coeff_lem s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG _) (h_step_hyp_39884 p.1 p.2))
    show AlgOfSize (G (G g)) E.y (P.deriv_sum_eq_of_coeff_lem s (P.x (T l)))
    rw [h_step_hyp_15350 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_exists_hyp_344 : ∀ β, AlgOfSize (G^[6] g) E.y (P.matrixDetDef_90 (u β))⁻¹ := by
    intro β
    have h_step_hyp_1538 : ∀ i j, AlgOfSize (G (G (G (G g)))) E.y (P.deriv_sum_eq_of_coeff_lem j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (h_step_hyp_25158 E _ _ _ (h_step_hyp_12012 j (β, i))
        (artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG _) (hInv (h_step_hyp_39884 β i)))).2.1
    have diff_det_eq_of_matrix_lem_6 := (h_eq_hyp_4808 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_step_hyp_1538
    exact hInv diff_det_eq_of_matrix_lem_6
  have h_lt_hyp_898 : ∀ p : B × Fin P.n, AlgOfSize (G^[5] g) E.y (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((h_eq_hyp_4808 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ mvpolyPolyDerivDef_2 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, witt_subspace_prop_of_mvpoly_poly_lem_190 (abelian_heights_le_lem_890 hG _) (deriv_prop_of_mvpoly_poly_lem_30 (hQb p) none),
        mvpoly_poly_eq_lem_34 _, by simp, by simp⟩)
    rw [h_step_hyp_57360]
    cases o with
    | none => exact artin_galois_prop_lem_3028 ((combinatorics_graph_le_lem_1332 hG _).trans (combinatorics_graph_le_lem_1332 hG _)) (h_step_hyp_39884 p.1 p.2)
    | some t => exact artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let PolynomialRingsNs606 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let CoreArithmeticNs2568 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.deriv_sum_eq_of_coeff_lem q.1 (u q.2.1 q.2.2)
  let ArtinGaloisNs896 := Finset.univ.image fun β => (P.matrixDetDef_90 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p)))⁻¹
  refine ⟨h_step_hyp_52834 ∪ Finset.univ.image ξ ∪ PolynomialRingsNs606 ∪ CoreArithmeticNs2568 ∪ ArtinGaloisNs896 ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_step_hyp_40970.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have matrix_linear_eq_lem_12938 : PolynomialRingsNs606.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have combinatoricsGraphDef_634 : CoreArithmeticNs2568.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact abs_le_lem_204 hG (by omega) (by omega))
    have combinatoricsGraphDef_290 : ArtinGaloisNs896.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have polynomial_rings_prop_lem_1164 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_step_hyp_52834 ∪ Finset.univ.image ξ ∪ PolynomialRingsNs606 ∪ CoreArithmeticNs2568 ∪ ArtinGaloisNs896 ∪ E6).card ≤
        h_step_hyp_52834.card + (Finset.univ.image ξ).card + PolynomialRingsNs606.card + CoreArithmeticNs2568.card + ArtinGaloisNs896.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have core_arithmetic_eq_lem_23628 : 6 * G (G g) ≤ G (G (G g)) := abs_le_lem_204 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := mvpoly_poly_le_lem_240 h_step_hyp_40434 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, PolynomialRingsNs606, CoreArithmeticNs2568, ArtinGaloisNs896, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact val_fld_4420 (k := 2) (by norm_num) (h_step_hyp_40970.2 f hf)
    · exact val_fld_4420 (k := 1) (by norm_num) (h_step_hyp_8448 l)
    · exact val_fld_4420 (k := 2) (by norm_num) (hInv (h_step_hyp_39884 p.1 p.2))
    · exact val_fld_4420 (k := 3) (by norm_num) (h_step_hyp_12012 q.1 q.2)
    · exact val_fld_4420 (by norm_num) (h_exists_hyp_344 β)
    · exact val_fld_4420 (by norm_num) (h_lt_hyp_898 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_step_hyp_52834 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ PolynomialRingsNs606 ∨ f ∈ CoreArithmeticNs2568 ∨ f ∈ ArtinGaloisNs896 ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_mem_hyp_3902 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_step_hyp_62490 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_step_hyp_61984 : ∀ s l, P.deriv_sum_eq_of_coeff_lem s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.deriv_sum_eq_of_coeff_lem s (P.x (T t)) ∈ z.A
      rw [h_step_hyp_15350 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_inj_hyp_84 : ∀ β, (P.matrixDetDef_90 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_le_hyp_8790 : ∀ p, (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_eq_hyp_7032 : ∀ p, z.val (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (abs_ne_zero_lem z (mvpoly_poly_mem_lem_304 z (ξ ∘ mvpolyPolyDerivDef_2 p) (fun o => h_mem_hyp_3902 _) _).1 (h_le_hyp_8790 p) (by rw [h_step_hyp_57360]; exact h_step_hyp_9322 p)).1
  have htan := abelian_heights_prop_of_mvpoly_poly_lem_20 (fun s => P.deriv_sum_eq_of_coeff_lem s) ξ ρ hρ (fun s t => h_step_hyp_15350 t s) z h_mem_hyp_3902 h_step_hyp_61984
    (matrix_det_ne_zero_of_mvpoly_poly_lem ξ Q z h_mem_hyp_3902 h_eq_hyp_7032)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ p, Bounded2 (G (G (G g))) (ρ p) := fun p =>
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 (mvpoly_poly_inj_le_lem_10 p) (witt_subspace_prop_of_mvpoly_poly_lem_190 (combinatorics_graph_le_lem_1332 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) supp_coeff_le_of_mvpoly_poly_lem_80 F _ _ htan with hex | hineq
  · exact Or.inl (abelian_heights_prop_lem_178 (mvpoly_poly_le_lem_240 h_step_hyp_40434 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.matrixDetDef_90 (u β)) ∈ z.A ∧ matrixDetDef_4 (fun l => z.val (ξ l))
      (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))) (I β) = z.val (P.matrixDetDef_90 (u β)) := fun β =>
    matrix_det_mem_lem_16 (fun s => P.deriv_sum_eq_of_coeff_lem s) ξ z (I β) (fun t => hu0 β t) (fun t => h_mem_hyp_3902 _) (fun t => h_step_hyp_62490 (β, t))
      (fun s t => h_step_hyp_61984 s _)
  have coeff_ne_zero_of_val_lem : ∀ β, matrixDetDef_4 (fun l => z.val (ξ l)) (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (abs_ne_zero_lem z (hfr β).1 (h_inj_hyp_84 β) (matrix_eq_zero_lem_168 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => coeff_ne_zero_of_val_lem (a w)) (fun w => coeff_ne_zero_of_val_lem (b w))
  have heq : infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b =
      infPlaceFinPlaceDef_4 (matrixDetDef_4 (fun l => z.val (ξ l)) (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.matrixDetDef_90 (u β))) =
        fun β => matrixDetDef_4 (fun l => z.val (ξ l)) (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (abelian_heights_le_lem_162 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := log_height_finrank_sum_le_lem_2 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, tensor_liouville_eq_zero_lem_2]) (G (G g)) g (G (G (G g)))
    (fun l => h_eq_hyp_7622 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  have h_step_hyp_7972 := artin_galois_le_lem_2866 h_step_hyp_32638 h_step_hyp_40434 F g
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left h_step_hyp_7972 core_arithmetic_exists_lem_828
  rw [mul_add, mul_one] at hdt
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
