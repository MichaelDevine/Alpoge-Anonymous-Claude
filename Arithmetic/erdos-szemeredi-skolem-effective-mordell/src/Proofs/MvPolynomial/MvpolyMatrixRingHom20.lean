import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixLinearMap2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.MvPolynomial.MvpolyMatrixRingHomDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K aux_sym_1701 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}
namespace aux_sym_4814

section
open MvPolynomial MvpolyMatrixNs4

theorem aux_lem_8369 {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : aux_sym_9092 (Fin g) → k} (h : AuxNs5024 r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : AuxNs2836 r θ) : MvpolyEvalProdStruct2 r (aux_sym_10744 (r ^ 2) e θ) := by
  have aux_sym_6612 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 aux_sym_6612
  have h_step_29664 : ∀ a (b : aux_sym_6119 (Fin g) (r ^ 2)), aux_sym_10744 (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (aux_sym_9366 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have aux_sym_3308 : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have aux_sym_6568 : ∀ b : aux_sym_6119 (Fin g) (r ^ 2), -aux_sym_9366 (-b) - aux_sym_9366 b ∈ AuxStruct291 (Fin g) := fun b => by
    choose f hf using aux_sym_3308
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact aux_iff_lem_550.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => aux_ne_zero_lem_1144 h (aux_sym_6568 b)
  have aux_sym_8466 : ∀ a (b : aux_sym_6119 (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (aux_sym_9366 b) =
      u (-b) * aux_sym_10744 (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_step_29664, ← hu, neg_neg, ← aux_eq_lem_11060 h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have aux_sym_4713 : ∀ B : aux_sym_9092 (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := aux_iff_lem_550.1 (aux_lem_23187 aux_sym_8407)
    obtain ⟨i, h1, -⟩ := aux_lem_30983 m0 hz
    obtain ⟨v, -, aux_sym_6589⟩ := aux_ne_zero_lem_1144 h h1
    have := aux_sym_6589 (r ^ 2 • a)
    rw [← h_step_29664, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (aux_ne_zero_lem_626 h _) aux_sym_6691 this
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := hs (aux_sym_9366 i - aux_sym_9366 j + ∑ s, aux_sym_9366 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → aux_sym_9092 (Fin g) := Function.update (fun _ => c) o (aux_sym_9366 i - aux_sym_9366 j + ∑ s, aux_sym_9366 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using aux_sym_6691
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := aux_sym_4782 h aux_sym_6612 h₀ cd
      (Sum.elim (fun _ => aux_sym_9366 j) (Sum.elim (fun _ => -aux_sym_9366 i) (Sum.elim γ fun s => -aux_sym_9366 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact aux_mem_lem_1292 m0 j
        · exact smul_neg (r ^ 2) (aux_sym_9366 i) ▸ neg_mem (aux_mem_lem_1292 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (aux_mem_lem_1292 m0 i) (aux_mem_lem_1292 m0 j))
              (sum_mem fun s _ => aux_mem_lem_1292 m0 _)) (aux_lem_23187 aux_sym_8407)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact aux_lem_23187 c1
        · exact smul_neg (r ^ 2) (aux_sym_9366 (l s)) ▸ neg_mem (aux_mem_lem_1292 m0 _))
      (by
        convert add_mem aux_sym_8407 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (aux_sym_9366 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, aux_sym_4713]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, aux_eq_lem_11060 h,
        Pi.zero_apply, aux_lem_70 h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, aux_sym_8466, ← h_step_29664] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open aux_sym_6445

theorem aux_eq_lem_11672 (m : ℕ) (a : aux_sym_9092 (Fin g)) :
    aux_sym_10744 m (fun t => ex t) (fun a => aux_sym_4578 Ω (aux_sym_152 a)) a = aux_sym_317 m Ω (aux_sym_152 a) := by
  funext b
  simp only [aux_sym_10744, AuxNs2092.K.aux_sym_317, aux_sym_79]
  congr 2
  · simp [aux_sym_4960, sym, aux_sym_9366, aux_sym_283, aux_sym_152, dotProduct]
  · ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]

theorem aux_sym_9014 {a : V (Fin g)} : a ∈ aux_sym_5109 g ↔ ∃ l, a = aux_sym_5846 l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, aux_eq_zero_lem_1117.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (aux_lem_8507 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [aux_sym_5846]⟩

theorem inj (h : aux_sym_4990 Ω) {a a' : V (Fin g)} {c : ℂ} (k : aux_sym_317 4 Ω a = c • aux_sym_317 4 Ω a') :
    ∃ l, a = a' + aux_sym_5846 l := by
  have k₁ : ∀ x, aux_sym_79 1 ((4 : ℝ)⁻¹ • aux_sym_5846 x) (aux_sym_4578 Ω) ((4 : ℝ) • a) =
      c * aux_sym_79 1 ((4 : ℝ)⁻¹ • aux_sym_5846 x) (aux_sym_4578 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := aux_sym_27 (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show aux_sym_6445.up (0 : aux_sym_6119 (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := eq_of_complex_lem_1000 1 (aux_sym_283 r) (aux_sym_5846 l) (aux_sym_4578 Ω)
    rw [h.complex_eq_lem_402, aux_eq_lem_401, show aux_sym_283 r + aux_sym_5846 l = (4 : ℝ)⁻¹ • aux_sym_5846 x by
      rw [hl, aux_lem_8507, aux_eq_lem_10001, smul_add, Int.cast_natCast, aux_sym_10726]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have aux_sym_7858 : aux_sym_79 1 (aux_sym_283 r) (aux_sym_4578 Ω) ((4 : ℝ) • a) = c * aux_sym_79 1 (aux_sym_283 r) (aux_sym_4578 Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (aux_ne_zero_lem_866 _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, aux_sym_7858, mul_left_comm]
  have k₂ : ∀ x a i, aux_sym_317 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • aux_sym_5846 x) i =
      ex (sym (aux_sym_283 i) ((4 : ℝ)⁻¹ • aux_sym_5846 x) : ℝ) * ex (-sym (aux_sym_5846 x) a : ℝ) *
        aux_sym_79 1 ((4 : ℝ)⁻¹ • aux_sym_5846 (x + (2 : ℤ) • aux_sym_6445.up i)) (aux_sym_4578 Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [AuxNs2092.K.aux_sym_317, aux_sym_79, aux_sym_79, aux_sym_10726, aux_lem_8507, aux_eq_lem_10001, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162]
    congr 2
    · simp only [smul_add, smul_smul, aux_eq_lem_12285, aux_eq_lem_11325, aux_eq_lem_6377, aux_eq_lem_9227]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (aux_sym_5846 x) a : ℝ) • aux_sym_317 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • aux_sym_5846 x) =
      (c * ex (sym (aux_sym_5846 x) a' : ℝ)) • aux_sym_317 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • aux_sym_5846 x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← aux_lem_32162]; simp [aux_eq_lem_5043]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (aux_sym_283 i) ((4 : ℝ)⁻¹ • aux_sym_5846 x) : ℝ) * c *
      aux_sym_79 1 ((4 : ℝ)⁻¹ • aux_sym_5846 (x + (2 : ℤ) • aux_sym_6445.up i)) (aux_sym_4578 Ω) ((4 : ℝ) • a')) *
        (z (sym (aux_sym_5846 x) a) - z (sym (aux_sym_5846 x) a'))
  obtain ⟨l, hl⟩ := h.aux_lem_494 ((eq_inv_smul_iff₀ (aux_ne_zero_lem_866 _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [aux_eq_zero_lem_1117, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • aux_sym_5846 l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (aux_sym_5846 x) a' : ℝ) * ex (8 * sym a' (aux_sym_5846 l) : ℝ) *
      ex (sym (aux_sym_5846 x) (aux_sym_5846 l) : ℝ) = c * ex (sym (aux_sym_5846 x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.aux_eq_lem_8871 even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.aux_ne_zero_lem_1108 even_two two_ne_zero _) this)
    simp only [← aux_lem_32162, aux_eq_lem_12285, aux_eq_lem_11325, aux_eq_lem_6377, aux_eq_lem_9227]
    congr 1
    push_cast
    ring
  have h_step_22847 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [aux_eq_zero_lem_1117, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, aux_eq_lem_5043,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (aux_ne_zero_lem_866 _) (aux_ne_zero_lem_866 _))] at e1
    obtain ⟨z, hz⟩ := eq_of_complex_lem_481 (r := sym (aux_sym_5846 x) (aux_sym_5846 l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [aux_eq_lem_5543, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => h_step_22847 (0, -Pi.single i 1)
  choose q hq using fun i => h_step_22847 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [aux_sym_5846, hp, hq]

end aux_sym_4814

open aux_sym_4814

theorem aux_lem_33308 (h : aux_sym_4990 Ω) : MvpolyEvalProdStruct2 2 (aux_sym_317 4 Ω) := by
  refine ⟨h.aux_ne_zero_lem_1108 (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (aux_lem_8369 (aux_lem_20576 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.aux_ne_zero_lem_1108 even_two two_ne_zero (aux_sym_152 ((2 : ℚ)⁻¹ • a)))
    rw [← aux_eq_lem_11672, aux_sym_10744, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, MvpolyMatrixNs4.aux_mem_lem_1292 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => aux_sym_317 4 Ω a b := fun b =>
    (h.aux_sym_5811.aux_sym_79 h _).continuous_lem_6.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (aux_lem_20540.prod aux_lem_20540).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (aux_sym_317 4 Ω x.1) (aux_sym_317 4 Ω x.2)) P =
      aux_sym_317 4 Ω (x.1 + x.2) i * aux_sym_317 4 Ω (x.1 - x.2) i' * ∏ t, aux_sym_317 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := AuxNs4764.aux_eq_lem_13947 hx
    obtain ⟨y, rfl⟩ := AuxNs4764.aux_eq_lem_13947 hy
    have := p2 x y
    simp only [aux_eq_lem_11672] at this
    rwa [show aux_sym_152 (x + y) = aux_sym_152 x + aux_sym_152 y by ext <;> simp [aux_sym_152],
      show aux_sym_152 (x - y) = aux_sym_152 x - aux_sym_152 y by ext <;> simp [aux_sym_152]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem ring_hom_complex_iff_lem_7 (h : aux_sym_4990 Ω) : ∃ Λ, (∀ a, aux_sym_5201 Ω a ∈ Λ ↔ a ∈ aux_sym_5109 g) ∧
    aux_sym_5356 (RingHom.id ℂ) Λ (aux_sym_7047 4 Ω) := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := compact_eq_lem_3 (n := Fin g)
  have aux_sym_3724 : ∀ m, Differentiable ℂ (aux_sym_7047 m Ω) := fun m => differentiableOn_univ.1
    (complex_of_matrix_deriv_lem_6 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (aux_sym_5109 g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ aux_sym_5109 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, aux_sym_3724 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, aux_sym_5336.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, aux_eq_lem_13165 h]
    exact smul_ne_zero (inv_ne_zero (ne_zero_of_complex_lem_37 _)) (h.aux_ne_zero_lem_1108 (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, aux_sym_9014, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.aux_eq_lem_3278, k, aux_eq_lem_13165 h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, aux_eq_lem_13165 h, h.aux_eq_lem_8871 (by decide), h.aux_eq_lem_3278, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, aux_sym_283 (D b) = aux_sym_283 b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, aux_sym_7047 2 Ω ((2 : ℂ) • z) = fun b => aux_sym_7047 4 Ω z (D b) := fun z => funext fun b => by
      simp only [aux_sym_7047, e1, smul_smul]
      norm_num
    have d1 := ((aux_sym_3724 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (aux_sym_3724 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => aux_sym_7047 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.eq_zero_of_complex_deriv_lem_17 (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := aux_sym_5555 a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact aux_sym_9014.2 ⟨l, rfl⟩⟩

end aux_sym_2950.T
