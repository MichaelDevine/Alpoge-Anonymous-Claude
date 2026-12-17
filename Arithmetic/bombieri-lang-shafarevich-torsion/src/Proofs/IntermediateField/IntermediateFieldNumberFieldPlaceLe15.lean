import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq16
import Proofs.NumberField.NumberFieldTraceFinrankEq2
import Proofs.NumberField.NumberFieldPlaceMvpolyLe25
set_option autoImplicit false

namespace AuxNs3345.AuxNs2719
open Matrix NumberField MvPolynomial aux_sym_10583 AuxNs AuxNs3482 Height Sum aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 AuxNs6005.AuxNs1258
export AuxNs6005.AuxNs1258 (aux_sym_1508 aux_decl_558 aux_sym_6360 aux_sym_3266 aux_sym_2756 aux_sym_10347 aux_sym_3409 aux_sym_10261 aux_sym_8738)
open Fintype (card)
open Module (finrank)
open aux_sym_10004 (aux_sym_2211 aux_eq_lem_6960 aux_sym_295)
noncomputable section
attribute [local irreducible] T
theorem le_of_number_field_lem_71 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_10004.numberFieldLogDef_14 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem aux_sym_95 {F : Type} [Field F] [NumberField F] {Δ : ℝ} (h : finrank ℚ F + aux_sym_10004.numberFieldLogDef_14 F ≤ Δ) : 1 ≤ Δ :=
  (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos) (le_of_number_field_lem_71 F)).trans h
theorem aux_sym_6495 : auxDef_2625 := fun E₀ _ _ j K g Δ d l h => by
  let A := j.toRatAlgHom.fieldRange
  let k : K.F →+* aux_sym_7787 := algebraMap K.F aux_sym_7787
  have : FiniteDimensional ℚ A := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ k.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField k.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField ↥(k.toRatAlgHom.fieldRange ⊔ A) := {}
  have m : ∀ a, k a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_left (b := A) ⟨a, rfl⟩
  have m' : ∀ a, j a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_right (b := A) ⟨a, rfl⟩
  letI : Algebra K.F ↥(k.toRatAlgHom.fieldRange ⊔ A) := (k.codRestrict _ m).toAlgebra
  obtain ⟨a, b⟩ := NumberFieldTraceNs2.aux_lem_6962 (K := K.F) (j.codRestrict _ m') (top_unique ((aux_decl_213 k A fun _ => rfl).ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩))))
  have G : ∀ j, Le j (T 0 g) g := fun _ => .aux_decl_256 (aux_le_lem_4708 0 g)
  have c : g * g + g ≤ T 2 g := aux_decl_769 2 0 (((G 0).mul (G 0)).add (G 1))
  exact ⟨⟨k.toRatAlgHom.fieldRange ⊔ A, inferInstance⟩, m', fun x hx => m ⟨x, hx⟩, (NumberFieldTraceNs2.aux_sym_378 a b d l (le_of_number_field_lem_71 K.F) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (zero_le_one.trans (aux_sym_95 h)))⟩
theorem poly_coeff_ne_zero_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {g b N : ℕ} {a : F} (d : (minpoly ℚ a).natDegree ≤ g) (aux_sym_3389 : 0 < b) (i : IsIntegral ℤ (N * a))
    (h : ∀ v : InfinitePlace F, v (N * a) ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval (N * a) P = 0 ∧ Polynomial.aeval (N * a) P.derivative ≠ 0 := by
  obtain ⟨A, _, _, f, z, r, e⟩ : ∃ (A : Type) (_ : Field A) (_ : NumberField A) (f : A →+* F) (z : A), finrank ℚ A ≤ g ∧ f z = a :=
    ⟨IntermediateField.adjoin ℚ {a}, inferInstance, inferInstance, algebraMap _ F, IntermediateField.AdjoinSimple.gen ℚ a,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).trans_le d, rfl⟩
  replace e : N * a = f.toIntAlgHom (N * z) := by rw [map_mul, map_natCast, ← e]; rfl
  rw [e] at i h ⊢
  letI := f.toAlgebra
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_decl_558 (z := N * z) r aux_sym_3389 ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 i) fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
    exact h w
  exact ⟨P, p1, p2, by rw [Polynomial.aeval_algHom_apply, aux_sym_838, map_zero], by
    rw [Polynomial.aeval_algHom_apply]; exact (map_ne_zero_iff _ f.injective).2 aux_sym_2364⟩
theorem aux_decl_774 : numberFieldMvpolyDetDef := fun E Λ B _ _ _ _ n g mu y u H Δ N c dl d aux_sym_3759 aux_sym_4506 hm bu H0 hy ne v j aux_sym_6589 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 aux_sym_3759
  have aux_sym_8466 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have aux_sym_10539 : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, aux_sym_8466, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 aux_sym_838 aux_sym_2364 using fun l => poly_coeff_ne_zero_of_number_field_lem_2 (d l) (mul_pos aux_sym_3759 aux_sym_3759) (hm l).1 (aux_sym_10539 l)
  obtain ⟨𝓔, hE, aux_sym_9137⟩ := aux_sym_8738 g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .aux_decl_256 (aux_sym_8093 0 h)
  obtain ⟨ρ, aux_sym_6612, r1, t, r2, aux_sym_1252⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, aux_sym_388 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => aux_sym_2756 (aux_sym_10261 (aux_sym_3409 (aux_sym_10347 (g := g) (aux_sym_4506.trans Nat.lt_two_pow_self.le))
      ((aux_sym_3452 _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (aux_decl_769 4 0 ((((G 0 aux_sym_4506).mul (G 0 aux_sym_4506)).add ((G 0 le_rfl).add (.aux_sym_373 (a := 4)))).mul (.mono ((G 0 le_rfl).add (.aux_sym_373 (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ aux_sym_838 l), _, fun l => mul_ne_zero (aux_sym_2364 l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [aux_sym_1508, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at aux_sym_6589 hj
  obtain rfl : (fun b => matrixDetDef_2 (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((aux_sym_9137 (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact aux_decl_769 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => aux_sym_2756 (aux_sym_6612 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨aux_sym_2756 (bu _ _) (aux_le_lem_4708 4 g), aux_sym_10347 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [aux_sym_1252, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, aux_sym_1252]⟩
    (fun k => by simp [aux_sym_6589]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, aux_sym_1323, aux_sym_1492⟩ => ne ⟨Q, q0, aux_sym_2756 aux_sym_1323 (aux_decl_548 hE), by rwa [hx] at aux_sym_1492⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := aux_sym_295 E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := AuxNs6005.AuxNs1258.aux_sym_158 (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos aux_sym_3759 aux_sym_3759) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [aux_sym_8466, aux_sym_3759, n1]⟩, (), by simpa using aux_sym_10539 l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using le_of_number_field_place_lem_7 p N⟩, (), by simpa using aux_sym_3266 p (hm l).1⟩
    rw [aux_eq_lem_6960 _ n0, aux_sym_2211.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (aux_sym_6360 (Nat.cast_pos.2 (mul_pos aux_sym_3759 aux_sym_3759))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .aux_decl_256 (aux_sym_8093 18 h)
    aux_decl_769 5 18 (((a 3 aux_sym_4506).mul (a 3 aux_sym_4506)).add (((Le.aux_decl_256 hE).mul (Le.aux_decl_256 hE).aux_lem_357).mul .aux_sym_373))
  have D1 := aux_sym_95 dl
  have h3 : ((N * N : ℕ) : ℝ) + (𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 : ℕ) * Δ ≤ (T 30 g : ℕ) * Δ :=
    (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) D1) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_add _ _).ge.trans (Nat.cast_le.2 h2)) (zero_le_one.trans D1)))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((AuxNs3482.B.AuxNs3591.aux_sym_7575 _).trans (mul_le_mul_of_nonneg_left
    dl (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl h3)) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((aux_sym_8093 4 cs).trans (Nat.le_succ _)))
end
end AuxNs3345.AuxNs2719
