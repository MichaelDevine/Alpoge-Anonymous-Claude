import Proofs.NumberField.NumberFieldPlaceValuationNeZero2
import Proofs.NumberField.NumberFieldPolyFinrankLe33

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open NumberField Filter Topology Height MvPolynomial

def AuxNs2885 (S : AuxNs2700) : (∀ m, S.k m) →+* S.G where
  toFun := S.aux_sym_7426
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem aux_lem_26503 {S : AuxNs2700} {x y : ∀ m, S.k m} : AuxNs2885 S x = AuxNs2885 S y ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = y m :=
  Germ.coe_eq.trans ⟨fun h => h.mono fun _ e => Subtype.ext e, fun h => h.mono fun _ e => congrArg Subtype.val e⟩
theorem eventually_iff_lem_26 {S : AuxNs2700} {x : ∀ m, S.k m} : AuxNs2885 S x = 0 ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = 0 := aux_lem_26503 (y := 0)
theorem eventually_filter_ne_zero_lem_3 {S : AuxNs2700} {x : ∀ m, S.k m} (h : AuxNs2885 S x ≠ 0) : ∀ᶠ m in (S.𝒰 : Filter ℕ), x m ≠ 0 :=
  Ultrafilter.eventually_not.2 fun e => h (eventually_iff_lem_26.2 e)
theorem aeval_eq_of_mvpoly_lem_242 {S : AuxNs2700} {ι : Type} (x : ι → ∀ m, S.k m) (f : MvPolynomial ι ℤ) :
    AuxNs2885 S (fun m => aeval (x · m) f) = aeval (fun l => AuxNs2885 S (x l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (AuxNs2885 S) a
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]; rfl
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    rw [← hp]; rfl

theorem aux_lem_10093 (h0 : auxDef_6) (aux_sym_9137 : auxDef_1251) : intermediateFieldDerivationMatrixDef_3 := by
  intro S k₀ ν β _ _ κ _ ρ a n ξ δ h_step_9706 x e aux_sym_8494 w aux_sym_3011 hO aux_sym_7125 hδ hW aux_sym_6643 hl ε ε0
  classical
  have : CharZero S.G := charZero_of_injective_ringHom
    ((Germ.coeRingHom (S.𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).injective
  obtain ⟨r, I, c, aux_sym_3549, hi, ha⟩ := aux_decl_200 k₀ _ aux_sym_7125
  choose y aux_sym_2778 y2 using fun i => aux_sym_3011 (aux_sym_3549 i)
  let X : (Fin ρ ⊕ Fin r) ⊕ ν → ∀ m, S.k m := Sum.elim (Sum.elim (ξ ∘ I) y) ξ
  have aux_sym_4936 : (fun l => AuxNs2885 S (X l)) ∘ Sum.inl = Sum.elim ((fun j => S.aux_sym_7426 (ξ j)) ∘ I) c :=
    funext (Sum.rec (fun _ => rfl) fun i => (aux_sym_2778 i).symm)
  rw [← aux_sym_4936] at hi ha
  obtain ⟨P, hP⟩ := eqns (fun l => AuxNs2885 S (X l)) hi ha
  obtain ⟨C₀, C0, hC⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, S.ht (X l) m ≤ C₀ := by
    have b : ∀ j, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (ξ j) m ≤ C := fun j => by
      obtain ⟨z, C, e, h⟩ := hO j
      exact ⟨C, by filter_upwards [aux_lem_26503.1 e, h] with m e h; simpa only [AuxNs2700.ht, e] using h⟩
    have : ∀ l, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (X l) m ≤ C :=
      Sum.rec (Sum.rec (fun l => b (I l)) fun i => ⟨1, (y2 i).eventually (eventually_le_nhds one_pos)⟩) b
    choose C hC using this
    exact ⟨|∑ l, C l| + 1, by positivity, (eventually_all.2 hC).mono fun m h =>
      (Finset.sum_le_sum fun l _ => h l).trans ((le_abs_self _).trans (by linarith))⟩
  obtain ⟨η, aux_sym_5940, hη⟩ : ∃ η : ℝ, 0 < η ∧ (a + 1) * (η * C₀) = ε / 2 := ⟨ε / 2 / (a + 1) / C₀, by positivity, by field_simp⟩
  obtain ⟨𝓗, C, fin, z0, aux_sym_9137⟩ := aux_sym_9137 _ _ P η aux_sym_5940
  have lim := (((S.aux_sym_7269.const_mul C).add (aux_sym_6643.add ((tendsto_finsetSum Finset.univ fun i _ => y2 i).const_mul 2))).const_mul
    (a : ℝ)).add (small S (a * (ρ + r) + n))
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at lim
  have ch : ∀ i j, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, h_step_9706 i (I l) m * aeval (X · m) (pderiv (.inl (.inl l)) (P j)) +
      h_step_9706 i j m * aeval (X · m) (pderiv (.inr j) (P j)) = 0 := fun i j => by
    have h := aux_decl_49 (δ i) (fun l => AuxNs2885 S (X l)) (P j)
    have k : ∀ l, δ i (AuxNs2885 S (X (.inl (.inr l)))) = 0 := fun l =>
      (congrArg (δ i) (aux_sym_2778 l).symm).trans ((δ i).map_algebraMap ⟨_, aux_sym_3549 l⟩)
    have aux_sym_5336 : ∀ l, δ i (AuxNs2885 S (X (.inl (.inl l)))) = AuxNs2885 S (h_step_9706 i (I l)) := fun l => hδ i (I l)
    have aux_sym_5555 : δ i (AuxNs2885 S (X (.inr j))) = AuxNs2885 S (h_step_9706 i j) := hδ i j
    rw [(hP j).1, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_eq_single j
      (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero]) (by simp)] at h
    simp only [k, aux_sym_5336, aux_sym_5555, zero_mul, Finset.sum_const_zero, add_zero, ← aeval_eq_of_mvpoly_lem_242, ← map_mul, ← map_sum, ← map_add] at h
    exact (eventually_iff_lem_26.1 h.symm).mono fun m hm => by simpa using hm
  have aux_sym_1700 : ∀ H ∈ 𝓗, ∀ᶠ m in (S.𝒰 : Filter ℕ), aeval (fun l => X (.inl l) m) H ≠ 0 := fun H hH =>
    eventually_filter_ne_zero_lem_3 (x := fun m => aeval (fun l => X (.inl l) m) H) (by
      rw [aeval_eq_of_mvpoly_lem_242 (fun l => X (.inl l)) H]
      exact (aux_sym_9078.aux_sym_3096.aux_lem_1971 hi).aux_sym_82 (by rintro rfl; exact z0 hH))
  filter_upwards [hl, hC, lim.eventually (eventually_le_nhds (half_pos ε0)), eventually_all.2 fun i => eventually_all.2 (ch i),
    (eventually_all_finite fin).2 aux_sym_1700, eventually_all.2 fun j => eventually_iff_lem_26.1 ((aeval_eq_of_mvpoly_lem_242 X (P j)).trans (hP j).1),
    eventually_all.2 fun j => eventually_filter_ne_zero_lem_3 ((aeval_eq_of_mvpoly_lem_242 X _).trans_ne (hP j).2.1)] with m ⟨x0, hl⟩ hC lim ch aux_sym_1700 p0 p1
  have := S.aux_sym_1319 m
  let V : Fin ρ ⊕ Fin r → (Fin ρ ⊕ Fin r) ⊕ ν → S.k m := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun j =>
    -aeval (X · m) (pderiv (.inl s) (P j)) / aeval (X · m) (pderiv (.inr j) (P j))
  obtain ⟨A, B, A1, aux_sym_10729, g⟩ := aux_sym_7617 (X · m) V (fun _ _ => rfl) (fun i j => h_step_9706 i j m) (Matrix.of fun i l => h_step_9706 i (I l) m)
    (fun i j => by
      simp only [V, Sum.elim_inr, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
      exact eq_div_of_mul_eq (p1 j) (eq_neg_of_add_eq_zero_right (ch i j))) (x m) e a n (hW m) x0 hl
  have q := (aux_sym_9137 (S.k m) (X · m) V ⟨p0, by
    rw [show (Matrix.of fun i j => aeval (X · m) (pderiv (.inr j) (P i))) =
      Matrix.diagonal fun j => aeval (X · m) (pderiv (.inr j) (P j)) from Matrix.ext fun i j => by
        by_cases h : i = j
        · rw [h, Matrix.diagonal_apply_eq, Matrix.of_apply]
        · rw [Matrix.diagonal_apply_ne _ h, Matrix.of_apply, (hP i).2.2 j (Ne.symm h), map_zero], Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => p1 j, fun _ _ => rfl, fun s j => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero])
        (by simp)]
      simp only [V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [div_mul_cancel₀ _ (p1 j), add_neg_cancel]⟩).resolve_left (fun ⟨H, a, b⟩ => aux_sym_1700 H a b) A B A1 aux_sym_10729
  have d0 : (0 : ℝ) < Module.finrank ℚ (S.k m) := one_pos.trans_le (aux_sym_295 S m)
  have h1 := S.pos m
  have aux_sym_2 : ∀ b, complexDef_631 (fun i => (x m b i : ℂ)) = logHeight (x m b) / Module.finrank ℚ (S.k m) := fun b =>
    ((h0.1 _ _).1 _ ⟨S.k m, this, x m b, 1, one_ne_zero, x0 b, fun i => (one_mul _).symm,
      (div_mul_cancel₀ _ d0.ne').symm⟩).1
  simp only [aux_sym_2, ← mul_div_assoc, ← Finset.sum_div]
  simp only [AuxNs2700.ht, ← Finset.sum_div] at hC lim
  change _ ≤ a * (_ + _ + 2 * ∑ c, logHeight₁ (y c m)) + _ at g
  change _ ≤ _ + _ * (C * (finrankLogDef_3 (S.k m) + _)) at q
  rw [div_le_iff₀ h1, div_le_iff₀ d0] at hC
  rw [div_le_iff₀ d0]
  generalize (Module.finrank ℚ (S.k m) : ℝ) = d at *
  have aux_sym_1247 : a * (d * (C * (finrankLogDef_3 (S.k m) + d)) + w m * d + 2 * ∑ c, logHeight₁ (y c m)) + (a * (ρ + r) + n) * d ≤
      ε / 2 * (S.h m * d) := le_of_eq_of_le (by field_simp; ring) (mul_le_mul_of_nonneg_right lim (mul_pos h1 d0).le)
  have aux_sym_2187 := mul_le_mul_of_nonneg_left (q.trans (add_le_add_left (mul_le_mul_of_nonneg_left hC aux_sym_5940.le) _))
    (Nat.cast_nonneg (α := ℝ) a)
  have aux_sym_3490 : 0 ≤ η * C₀ * (S.h m * d) := by positivity
  have aux_sym_10256 := congrArg (· * (S.h m * d)) hη
  beta_reduce at aux_sym_10256
  linarith

end aux_sym_2832.aux_sym_7288.K
