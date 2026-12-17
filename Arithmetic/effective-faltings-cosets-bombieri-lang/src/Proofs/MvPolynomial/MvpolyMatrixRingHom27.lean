import Proofs.MvPolynomial.MvpolyMatrixSubmodule42
import Proofs.Scheme.SchemeMvpolyMatrix2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule44
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq14

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs3047

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {B : AuxNs4790 M}
    {w : B.X ⟶ B.X}
  {j : auxDef_5114 (Fin g) →+ AuxNs5425 B (e.comp (algebraMap M auxDef_6726))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem aux_lem_24855 {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : auxDef_12653 (Fin g) →
    k} (h : AuxNs2352 r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : auxDef_5806 r θ) :
      MvpolyEvalProdStruct r (auxDef_12635 (r ^ 2) e θ) := by
  have aux_sym_6612 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 aux_sym_6612
  have h_step_29664 : ∀ a (b : auxDef_246 (Fin g) (r ^ 2)), auxDef_12635 (r ^ 2) e θ a b = auxDef_8238 e θ
    (r ^ 2 • a) (auxDef_8180 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have aux_sym_3308 : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have aux_sym_6568 : ∀ b : auxDef_246 (Fin g) (r ^ 2),
    -auxDef_8180 (-b) - auxDef_8180 b ∈ auxDef_6338 (Fin g) := fun b => by
    choose f hf using aux_sym_3308
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact aux_iff_lem_1884.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => aux_ne_zero_lem_996 h (aux_sym_6568 b)
  have aux_sym_8466 : ∀ a (b : auxDef_246 (Fin g) (r ^ 2)),
    auxDef_8238 e θ (-(r ^ 2 • a)) (auxDef_8180 b) =
      u (-b) * auxDef_12635 (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_step_29664, ← hu, neg_neg, ← aux_eq_lem_5484 h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have aux_sym_4713 : ∀ B : auxDef_12653 (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := aux_iff_lem_1884.1 (aux_mem_lem_1795 aux_sym_8407)
    obtain ⟨i, h1, -⟩ := aux_eq_lem_13156 m0 hz
    obtain ⟨v, -, aux_sym_6589⟩ := aux_ne_zero_lem_996 h h1
    have := aux_sym_6589 (r ^ 2 • a)
    rw [← h_step_29664, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (aux_ne_zero_lem_113 h _) aux_sym_6691 this
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ :=
      hs (auxDef_8180 i - auxDef_8180 j + ∑ s, auxDef_8180 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → auxDef_12653 (Fin g) :=
      Function.update (fun _ => c) o (auxDef_8180 i - auxDef_8180 j + ∑ s,
      auxDef_8180 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using aux_sym_6691
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := sum_prod_eq_of_card_lem_2 h aux_sym_6612 h₀ cd
      (Sum.elim (fun _ => auxDef_8180 j) (Sum.elim (fun _ =>
        -auxDef_8180 i) (Sum.elim γ fun s => -auxDef_8180 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact aux_mem_lem_1873 m0 j
        · exact smul_neg (r ^ 2) (auxDef_8180 i) ▸ neg_mem
            (aux_mem_lem_1873 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (aux_mem_lem_1873 m0 i)
              (aux_mem_lem_1873 m0 j))
              (sum_mem fun s _ => aux_mem_lem_1873 m0 _))
                (aux_mem_lem_1795 aux_sym_8407)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact aux_mem_lem_1795 c1
        · exact smul_neg (r ^ 2) (auxDef_8180 (l s)) ▸ neg_mem
            (aux_mem_lem_1873 m0 _))
      (by
        convert add_mem aux_sym_8407 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (auxDef_8180 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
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
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        aux_eq_lem_5484 h,
        Pi.zero_apply, aux_eq_lem_3905 h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, aux_sym_8466, ← h_step_29664] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem aux_eq_lem_6559 (m : ℕ) (a : auxDef_12653 (Fin g)) :
    auxDef_12635 m (fun t => complexExpDef_7 t) (fun a =>
      matrixComplexDef_110 Ω (aux_sym_10426 a)) a = auxDef_6720 m Ω (aux_sym_10426 a) := by
  funext b
  simp only [auxDef_12635, auxDef_6720, aux_decl_655]
  congr 2
  · simp [auxDef_2073, auxDef_850, auxDef_8180, auxDef_9866, aux_sym_10426,
      dotProduct]
  · ext <;> simp [aux_sym_10426, auxDef_8180, auxDef_9866]

theorem aux_sym_10967 {a : auxDef_5114 (Fin g)} :
    a ∈ auxDef_12532 g ↔ ∃ l, a = aux_sym_1429 l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, aux_eq_zero_lem_1519.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (aux_eq_lem_5877 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [aux_sym_1429]⟩

private theorem eq_of_complex_lem_262 (h : AuxNs628 Ω)
    {a a' : auxDef_5114 (Fin g)} {c : ℂ} (k : auxDef_6720 4 Ω a = c • auxDef_6720 4 Ω a') :
    ∃ l, a = a' + aux_sym_1429 l := by
  have k₁ : ∀ x, aux_decl_655 1 ((4 : ℝ)⁻¹ • aux_sym_1429 x) (matrixComplexDef_110 Ω) ((4 : ℝ) • a) =
      c * aux_decl_655 1 ((4 : ℝ)⁻¹ • aux_sym_1429 x) (matrixComplexDef_110 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := aux_eq_lem_2996 (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show auxDef_12637 (0 : auxDef_246 (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := eq_of_complex_lem_118 1 (auxDef_9866 r) (aux_sym_1429 l) (matrixComplexDef_110 Ω)
    rw [h.complex_eq_lem_72, eq_of_complex_lem_14,
      show auxDef_9866 r + aux_sym_1429 l = (4 : ℝ)⁻¹ • aux_sym_1429 x by
      rw [hl, aux_eq_lem_5877, aux_eq_lem_14980, smul_add, Int.cast_natCast,
        aux_eq_lem_14743]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have aux_sym_7858 : aux_decl_655 1 (auxDef_9866 r) (matrixComplexDef_110 Ω)
      ((4 : ℝ) • a) = c * aux_decl_655 1 (auxDef_9866 r) (matrixComplexDef_110 Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (ne_zero_of_complex_lem_14 _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, aux_sym_7858, mul_left_comm]
  have k₂ : ∀ x a i, auxDef_6720 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • aux_sym_1429 x) i =
      complexExpDef_7 (auxDef_850 (auxDef_9866 i) ((4 : ℝ)⁻¹ • aux_sym_1429 x) : ℝ) * complexExpDef_7
        (-auxDef_850 (aux_sym_1429 x) a : ℝ) *
        aux_decl_655 1 ((4 : ℝ)⁻¹ • aux_sym_1429 (x + (2 : ℤ) • auxDef_12637 i)) (matrixComplexDef_110 Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [auxDef_6720, aux_decl_655, aux_decl_655, aux_eq_lem_14743,
      aux_eq_lem_5877, aux_eq_lem_14980, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
    congr 2
    · simp only [smul_add, smul_smul, aux_eq_lem_10640, aux_eq_lem_11614,
        aux_eq_lem_8181, aux_eq_lem_14144]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, complexExpDef_7 (auxDef_850 (aux_sym_1429 x) a : ℝ) • auxDef_6720 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • aux_sym_1429 x) =
      (c * complexExpDef_7 (auxDef_850 (aux_sym_1429 x) a' : ℝ)) • auxDef_6720 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • aux_sym_1429 x) := fun x => by
    have z : ∀ t : ℝ, complexExpDef_7 t * complexExpDef_7 (-t : ℝ) = 1 :=
      fun t => by rw [← eq_of_complex_lem_1045]; simp [aux_eq_lem_15405]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (complexExpDef_7 (auxDef_850 (auxDef_9866 i)
      ((4 : ℝ)⁻¹ • aux_sym_1429 x) : ℝ) * c *
      aux_decl_655 1 ((4 : ℝ)⁻¹ • aux_sym_1429 (x + (2 : ℤ) • auxDef_12637 i)) (matrixComplexDef_110 Ω)
        ((4 : ℝ) • a')) *
        (z (auxDef_850 (aux_sym_1429 x) a) - z (auxDef_850 (aux_sym_1429 x) a'))
  obtain ⟨l, hl⟩ :=
    h.eq_of_complex_lem_28 ((eq_inv_smul_iff₀ (ne_zero_of_complex_lem_14 _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [aux_eq_zero_lem_1519, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • aux_sym_1429 l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, complexExpDef_7 (auxDef_850 (aux_sym_1429 x) a' : ℝ) * complexExpDef_7 (8 * auxDef_850 a'
    (aux_sym_1429 l) : ℝ) *
      complexExpDef_7 (auxDef_850 (aux_sym_1429 x) (aux_sym_1429 l) : ℝ) = c * complexExpDef_7
        (auxDef_850 (aux_sym_1429 x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.aux_eq_lem_14488 even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.aux_ne_zero_lem_59 even_two two_ne_zero _) this)
    simp only [← eq_of_complex_lem_1045, aux_eq_lem_10640, aux_eq_lem_11614,
      aux_eq_lem_8181, aux_eq_lem_14144]
    congr 1
    push_cast
    ring
  have h_step_22847 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [aux_eq_zero_lem_1519, show ∀ y : auxDef_5114 (Fin g), auxDef_850 0 y = 0 by
      simp [auxDef_850], Complex.ofReal_zero, aux_eq_lem_15405,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (complexExpDef_7 _),
      mul_eq_left₀ (mul_ne_zero (ne_zero_of_complex_lem_14 _) (ne_zero_of_complex_lem_14 _))] at e1
    obtain ⟨z, hz⟩ :=
      eq_of_complex_lem_823 (r := auxDef_850 (aux_sym_1429 x)
      (aux_sym_1429 l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [aux_eq_lem_11825, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => h_step_22847 (0, -Pi.single i 1)
  choose q hq using fun i => h_step_22847 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [aux_sym_1429, hp, hq]

end

theorem aux_lem_5580 (h : AuxNs628 Ω) :
    MvpolyEvalProdStruct 2 (auxDef_6720 4 Ω) := by
  refine ⟨h.aux_ne_zero_lem_59 (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (aux_lem_24855 (aux_lem_9821 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.aux_ne_zero_lem_59 even_two two_ne_zero (aux_sym_10426 ((2 : ℚ)⁻¹ • a)))
    rw [← aux_eq_lem_6559, auxDef_12635, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, aux_mem_lem_1873 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => auxDef_6720 4 Ω a b := fun b =>
    (h.aux_lem_17611.aux_decl_655 h _).continuous_lem_6.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (aux_lem_19598.prod aux_lem_19598).induction
    (P := fun x : auxDef_5114 _ × auxDef_5114 _ =>
    MvPolynomial.eval (Sum.elim (auxDef_6720 4 Ω x.1) (auxDef_6720 4 Ω x.2)) P =
      auxDef_6720 4 Ω (x.1 + x.2) i * auxDef_6720 4 Ω (x.1 - x.2) i' * ∏ t,
        auxDef_6720 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := aux_eq_lem_14696 hx
    obtain ⟨y, rfl⟩ := aux_eq_lem_14696 hy
    have := p2 x y
    simp only [aux_eq_lem_6559] at this
    rwa [show aux_sym_10426 (x + y) = aux_sym_10426 x + aux_sym_10426 y by ext <;> simp [aux_sym_10426],
      show aux_sym_10426 (x - y) = aux_sym_10426 x - aux_sym_10426 y by
        ext <;> simp [aux_sym_10426]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem ring_hom_complex_iff_lem_11 (h : AuxNs628 Ω) :
    ∃ Λ, (∀ a, matrixComplexDef_131 Ω a ∈ Λ ↔ a ∈ auxDef_12532 g) ∧
    AuxNs6490 (RingHom.id ℂ) Λ (matrixComplexDef_132 4 Ω) := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := compact_eq_lem_4 (n := Fin g)
  have aux_sym_3724 : ∀ m, Differentiable ℂ (matrixComplexDef_132 m Ω) := fun m => differentiableOn_univ.1
    (complex_of_matrix_deriv_lem_3 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (auxDef_12532 g).map (P : auxDef_5114 (Fin g) →+ Fin g → ℂ) ↔
    a ∈ auxDef_12532 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : auxDef_5114 (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, aux_sym_3724 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, aux_sym_5336.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, aux_lem_10374 h]
    exact smul_ne_zero (inv_ne_zero (ne_zero_of_complex_lem_14 _)) (h.aux_ne_zero_lem_59 (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, aux_sym_10967, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := eq_of_complex_lem_262 h (a := a) (a' := b) (by
        rw [h.aux_eq_lem_5758, k, aux_lem_10374 h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, aux_lem_10374 h,
        h.aux_eq_lem_14488   (by
          decide), h.aux_eq_lem_5758, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, auxDef_9866 (D b) = auxDef_9866 b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, matrixComplexDef_132 2 Ω ((2 : ℂ) • z) = fun b =>
      matrixComplexDef_132 4 Ω z (D b) := fun z => funext fun b => by
      simp only [matrixComplexDef_132, e1, smul_smul]
      norm_num
    have d1 := ((aux_sym_3724 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (aux_sym_3724 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => matrixComplexDef_132 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.eq_zero_of_complex_deriv_lem_20 (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := aux_sym_5555 a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact aux_sym_10967.2 ⟨l, rfl⟩⟩

end aux_sym_4781.AuxNs3047

end

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs3047

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {B : AuxNs4790 M}
    {w : B.X ⟶ B.X}
  {j : auxDef_5114 (Fin g) →+ AuxNs5425 B (e.comp (algebraMap M auxDef_6726))} {σ : RingAut ℂ}

theorem aux_lem_23202 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : auxDef_12653 (Fin g) → k} (h : AuxNs2352 r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : auxDef_5806 r θ) :
      MvpolyEvalProdStruct r (auxDef_12635 (r ^ 2) E θ) := aux_lem_24855 h hr h₀ hs

end aux_sym_4781.AuxNs3047

end
