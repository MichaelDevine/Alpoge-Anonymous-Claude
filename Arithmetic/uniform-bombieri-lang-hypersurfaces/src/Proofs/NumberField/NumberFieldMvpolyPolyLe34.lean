import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq16
import Proofs.MvPolynomial.MvpolyPolySubmonoid
set_option autoImplicit false

noncomputable section
namespace AuxNs6474
open AuxNs5292 aux_sym_1217.aux_sym_7037 Height MvPolynomial
namespace aux_sym_4554
section
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ) {g : ℕ} {P : MvPolynomial κ ℤ}
theorem aux_sym_1801 (h : aux_sym_388 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ 2 ^ g * aux_sym_4537 w v ^ g :=
  (aux_sym_5830 w v P).trans (mul_le_mul (by exact_mod_cast h.2) (pow_le_pow_right₀ (aux_le_lem_6081 w v) h.1)
    (pow_nonneg (zero_le_one.trans (aux_le_lem_6081 w v)) _) (by positivity))
theorem aux_sym_10752 (n : IsNonarchimedean v) (h : aux_sym_388 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ aux_sym_4537 w v ^ g :=
  (aux_sym_2598 w v n P).trans (pow_le_pow_right₀ (aux_le_lem_6081 w v) h.1)
end
variable (K : aux_sym_10583.aux_sym_349) {κ : Type} [Fintype κ]
theorem aux_sym_4551 : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.2 (by have := K.fin; exact Module.finrank_pos)
theorem finrank_eq_lem_25 : (totalWeight K.F : ℝ) = Module.finrank ℚ K.F := congrArg Nat.cast (NumberField.totalWeight_eq_finrank K.F)
theorem aux_sym_3308 {a : K.F} {w : κ → K.F} {k e : ℕ} (h : logHeight₁ a ≤ k * totalWeight K.F + e * ∑ l, logHeight₁ (w l)) :
    aux_decl_69 a ≤ k + e * ∑ l, aux_decl_69 (w l) := by
  simp only [aux_sym_6541.finrank_eq_lem_77 K]
  rw [← Finset.sum_div, div_le_iff₀ (aux_sym_4551 K), add_mul, mul_assoc, div_mul_cancel₀ _ (aux_sym_4551 K).ne', ← finrank_eq_lem_25]
  exact h
theorem add (a b : K.F) : aux_decl_69 (a + b : K.F) ≤ aux_decl_69 a + aux_decl_69 b + 1 := by
  have := div_le_div_of_nonneg_right (logHeight₁_add_le a b) (aux_sym_4551 K).le
  rw [add_div, add_div, ← aux_sym_6541.finrank_eq_lem_77 K, ← aux_sym_6541.finrank_eq_lem_77 K, ← aux_sym_6541.finrank_eq_lem_77 K, finrank_eq_lem_25, mul_div_cancel_left₀ _ (aux_sym_4551 K).ne'] at this
  linarith [Real.log_two_lt_d9]
omit [Fintype κ] in
theorem aux_sym_79 (w : κ → K.F) : (aeval fun l => (w l : aux_sym_4014) : MvPolynomial κ ℤ →ₐ[ℤ] aux_sym_4014).toRingHom =
    (algebraMap K.F aux_sym_4014).comp (eval₂Hom (Int.castRingHom K.F) w) :=
  ringHom_ext' (Subsingleton.elim _ _) fun l =>
    (aeval_X (R := ℤ) (fun l => (w l : aux_sym_4014)) l).trans (congrArg (algebraMap K.F aux_sym_4014) (eval₂_X (Int.castRingHom K.F) w l)).symm
theorem lift (a : aux_sym_4014) (w : κ → aux_sym_4014) : ∃ (K : aux_sym_10583.aux_sym_349) (a' : K.F) (w' : κ → K.F), a = a' ∧ w = fun l => (w' l : aux_sym_4014) :=
  ⟨.gen fun o : Option κ => o.elim a w, ⟨a, aux_sym_10583.aux_sym_349.aux_sym_6336 (fun o : Option κ => o.elim a w) none⟩,
    fun l => ⟨w l, aux_sym_10583.aux_sym_349.aux_sym_6336 (fun o : Option κ => o.elim a w) (some l)⟩, rfl, rfl⟩
end aux_sym_4554
open aux_sym_4554
theorem aux_lem_17594 : aux_sym_6091 := by
  refine ⟨fun a b => ⟨aux_sym_10583.aux_le_lem_7207 _, ?_, aux_sym_6541.aux_le_lem_2448 a b, aux_sym_6541.aux_eq_lem_4408 a⟩, fun κ _ g w => ⟨fun P hP => ?_, fun P a hP h0 ha => ?_⟩⟩
  · exact aux_sym_4554.add (.gen ![a, b]) ⟨a, aux_sym_10583.aux_sym_349.aux_sym_6336 ![a, b] 0⟩ ⟨b, aux_sym_10583.aux_sym_349.aux_sym_6336 ![a, b] 1⟩
  · obtain ⟨K, -, w, -, rfl⟩ := aux_sym_4554.lift 0 w
    have := aux_sym_3308 K (aux_sym_110 w one_ne_zero (eval₂ (Int.castRingHom K.F) w P) g g (fun v => by
      rw [map_one, one_mul]
      exact max_le (aux_sym_1801 w v hP) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (aux_le_lem_6081 w v)))) fun v n => by
      rw [map_one, one_mul]
      exact max_le (aux_sym_10752 w v n hP) (one_le_pow₀ (aux_le_lem_6081 w v)))
    exact (congrArg aux_decl_69 (RingHom.congr_fun (aux_sym_4554.aux_sym_79 K w) P)).trans_le (this.trans_eq (by ring))
  · obtain ⟨K, a, w, rfl, rfl⟩ := aux_sym_4554.lift a w
    rw [aux_sym_4554.aux_sym_79 K w] at h0 ha
    have p0 : P.map (eval₂Hom (Int.castRingHom K.F) w) ≠ 0 := fun e => h0 (by rw [← Polynomial.map_map, e, Polynomial.map_zero])
    have pa : (P.map (eval₂Hom (Int.castRingHom K.F) w)).eval a = 0 := (map_eq_zero (algebraMap K.F aux_sym_4014)).1 (by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      exact ha)
    have dg : (P.map (eval₂Hom (Int.castRingHom K.F) w)).natDegree ≤ 2 ^ g :=
      (Polynomial.natDegree_map_le.trans hP.1).trans Nat.lt_two_pow_self.le
    have := aux_sym_3308 K (aux_sym_110 w (Polynomial.leadingCoeff_ne_zero.2 p0) a g (g + g) (fun v => by
      rw [pow_add, mul_assoc]
      refine aux_sym_196 v pa (one_le_pow₀ one_le_two) (fun i => ?_) fun f C c h => (aux_lem_7928 v _ f h).trans (mul_le_mul_of_nonneg_right ?_ c)
      · rw [Polynomial.coeff_map]
        exact aux_sym_1801 w v (hP.2 i)
      · rw [Finset.card_range]
        exact_mod_cast dg) fun v n => by
      refine (aux_sym_196 v pa le_rfl (fun i => ?_) fun f C c h => (aux_sym_6700 v n _ f c h).trans_eq (one_mul C).symm).trans_eq (one_mul _)
      rw [Polynomial.coeff_map]
      exact aux_sym_10752 w v n (hP.2 i))
    have s : 0 ≤ ∑ l, aux_decl_69 (w l) := Finset.sum_nonneg fun l _ => aux_sym_10583.aux_le_lem_7207 _
    have t := mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) s
    rw [Nat.cast_add] at this
    beta_reduce
    nlinarith
end AuxNs6474
