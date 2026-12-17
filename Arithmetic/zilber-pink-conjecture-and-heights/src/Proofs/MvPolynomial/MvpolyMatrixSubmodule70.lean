import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.MvPolynomial.MvpolyMatrixSubgroupLe
import Proofs.Matrix.MatrixSubmoduleFinsetLe5
import Proofs.General.AuxLemmas1497

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.MvpolyMatrixNs13
open aux_sym_6671 Matrix aux_sym_6671.L MvPolynomial aux_sym_4729.K aux_sym_4729.AuxNs4961 aux_sym_4729.AuxNs4685 aux_sym_4729.aux_sym_6445.AuxNs2161
open aux_sym_9078 (AuxNs196 aux_sym_6975 aux_sym_6119 aux_sym_5591 aux_sym_345 toR matrixDef_73 aux_sym_9136 aux_sym_5808)
open aux_sym_6445 (aux_sym_1633 aux_sym_1951 aux_lem_31347)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_sym_5190)
attribute [local irreducible] aux_sym_4729.A
variable {g R : ℕ} {D : AuxStruct54}
theorem aux_sym_6077 (aux_sym_1716 : auxDef_2683) {ρ π} (s : aux_sym_2902.linearMapSumDef_7 (g := g) D ρ π) (aux_sym_8675 : aux_sym_6058 R) (nR : D.n ≤ R) (aux_sym_533 : g ≤ R) (h1 : ∀ i, AuxNs4330 R (ρ (Pi.single i 1)))
    {τ} (m : τ ∈ aux_sym_5808 g) (c : aux_sym_1951 D R (π τ)) : aux_sym_3296 τ (A 30 R) := by
  obtain ⟨⟨hy, cm⟩, al⟩ := c
  choose K aux_sym_5336 using fun i => (s.2.2.1 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [aux_sym_7755, e]⟩
  have aux_sym_5555 : ∀ i p q, |K i p q| ≤ R := fun i p q => by simpa [aux_sym_5336, aux_sym_345] using (aux_lem_24355 (h1 i p q)).2
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : A 12 R ≤ A 12 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (aux_sym_6975 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact AuxNs4961.ad aux_sym_8675 (aux_sym_151 aux_sym_533) (aux_sym_151 aux_sym_533)
  let U : Set (AuxNs196 g ℤ) := {M | (∃ x ∈ D.aux_decl_364 (π τ), aux_sym_345 M = ρ x) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have aux_sym_1126 : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, e⟩, -⟩ M' ⟨⟨x', u', e'⟩, -⟩
    refine aux_sym_9078.aux_sym_7320.T.aux_sym_5009 ?_
    rw [aux_sym_9078.aux_sym_7320.T.aux_sym_2869, aux_sym_9078.aux_sym_7320.T.aux_sym_2869, e, e', ← sub_eq_zero, ← s.2.2.2.1, aux_iff_lem_1823.1 (aux_sym_2902.aux_sym_6501.aux_iff_lem_443.1 cm u') x u, map_zero]
  have sp : aux_sym_9078.aux_sym_822 τ ∈ Submodule.span ℝ ((fun M : AuxNs196 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : AuxNs196 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    rw [s.2.2.2.2.2 τ m]
    refine W.smul_mem _ ((aux_lem_31391 (W := W.comap (Fintype.linearCombination ℝ fun i => toR (ρ (Pi.single i 1))))).2 (fun x u => ?_)
      (aux_lem_32166 hy).2.2)
    have := aux_sym_2902.aux_sym_5562.aux_sym_294 (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (ρ (Pi.single i 1))))
      (aux_sym_1716 D R _ aux_sym_8675 nR al cm) (fun a u l => e ▸ Submodule.subset_span ⟨of fun p q => ∑ i, a i * K i p q, ⟨⟨_, u, by
        rw [pi_eq_sum_univ' (aux_sym_7755 a), map_sum]
        ext p q
        simp only [map_smul, aux_sym_5336]
        simp [aux_sym_345, aux_sym_7755, Matrix.sum_apply]⟩, fun p q => (aux_lem_13917 fun i => aux_le_lem_2118 (l i) (aux_sym_5555 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675))⟩,
          Matrix.ext fun p q => by simp [Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_5336, aux_sym_7755, toR, aux_sym_345, Rat.smul_def]⟩) u
    rw [Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [aux_sym_8218, Rat.cast_smul_eq_qsmul]
    exact this
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  exact ⟨m, U, fun M u => ⟨aux_sym_1126 M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (aux_sym_9078.aux_sym_7320.T.aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 (aux_sym_1126 M' u' M u)).trans (aux_sym_9078.aux_sym_7320.T.aux_eq_lem_13430 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((aux_lem_13917 fun p => aux_le_lem_8213 (aux_le_lem_8213 (aux_le_lem_8213 j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675)))⟩, sp⟩
theorem eval_mem_of_mvpoly_complex_lem_4 {κ : Type} {Λ k j} {s : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ i, (s · i) ∈ submoduleSubgroupComplexDef_3 Λ k) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    (fun y => eval (s y) P) ∈ submoduleSubgroupComplexDef_3 Λ (k * j) := ⟨AuxStruct23.mvpoly_eval_mem_of_complex_lem_3 (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((aux_sym_2832.aux_lem_5346 p _ (s y)).trans (by rw [pow_mul]))⟩
theorem complex_prod_of_card_lem {σ τ : Type} [Fintype σ] [Fintype τ] {m : ℕ} (B : aux_sym_6058 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l₁ : m ≤ R)
    (l' : Fintype.card (τ × (Fin m → σ)) ≤ R) {Z : (τ × (Fin m → σ) → ℂ) → Prop} (z : aux_sym_7604 R Z) :
    aux_sym_7604 (A 1 (A 1 (A 1 R))) fun p : (σ → ℂ) × (τ → ℂ) => Z fun i => p.2 i.1 * ∏ l, p.1 (i.2 l) := by
  have n := aux_sym_8313.le.trans l
  have q : aux_sym_7951 ℂ (A 1 (A 1 R)) fun (p : (σ → ℂ) × (τ → ℂ)) (i : τ × (Fin m → σ)) => p.2 i.1 * ∏ l, p.1 (i.2 l) := fun i => by
    refine ⟨X (Sum.inr (i.1.1, ())) * ∏ l, X (Sum.inl (i.1.2 l, ())), AuxNs924.aux_sym_2248 (AuxNs924.aux_lem_8308 (aux_sym_151 n) (AuxNs924.aux_sym_10128 (P.aux_sym_105 (aux_sym_7269 B)) _)
      (AuxNs924.aux_sym_2248 (AuxNs924.prod_mem_lem_28 n ((Finset.card_fin m).trans_le l₁) fun _ _ => AuxNs924.aux_sym_10128 (P.aux_sym_105 B) _) (AuxNs924.aux_le_lem_5047 B)) (P.aux_sym_105 (aux_sym_7269 B)))
        (AuxNs924.aux_le_lem_5047 (aux_sym_7269 B)), fun p => ?_⟩
    simp only [ev, map_mul, map_prod, eval_X]
    rfl
  exact aux_lem_31347 (P.aux_lem_12417 (aux_sym_151 (aux_sym_151 n)) (aux_sym_151 (aux_sym_151 (aux_sym_1897.le.trans l'))) (P.aux_sym_105 (aux_sym_7269 (aux_sym_7269 B))) q (aux_lem_31347 z (aux_sym_151 (aux_sym_151 le_rfl)))) (AuxNs924.aux_le_lem_5047 (aux_sym_7269 (aux_sym_7269 B)))
theorem aux_sym_373 {F : ℕ → ℕ} (aux_sym_10862 : AuxStruct114 F) (aux_sym_8675 : aux_sym_6058 R) {σ : Type} [Fintype σ] {k i w r m : ℕ} (_ : k ≤ R) (_ : i ≤ R) (_ : w ≤ R)
    (c : Fintype.card σ ≤ R) (_ : r ≤ R) (_ : m ≤ R) : ∃ d, 1 + (k * i + w * (i * 1)) = d ∧ d ≤ F R ∧ (w + k) * d ≤ F R ∧
      Fintype.card σ + Fintype.card (Fin r) ≤ F R ∧ Fintype.card (Fin r × (Fin m → σ)) ≤ F R := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  generalize Fintype.card σ = c at *
  refine ⟨_, rfl, le_trans ?_ (aux_sym_10862.le R), le_trans ?_ (aux_sym_10862.le R), le_trans ?_ (aux_sym_10862.le R), le_trans ?_ (aux_sym_10862.le R)⟩ <;>
  repeat' first | exact aux_sym_151 ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675
theorem aux_lem_12295 (go : AuxNs893.auxDef_9242) (lv : aux_sym_6671.F.aux_sym_3085) (ho : AuxStruct23.complexContinuousNormDef_2) (nu : AuxStruct23.AuxNs1720) (cl : aux_sym_6445.auxDef_6581) : AuxNs5875.H.auxDef_11784 := by
  intro aux_sym_9104 _ _ aux_sym_1716 _ aux_sym_6211 aux_sym_10103 F S aux_sym_10862 nm aux_sym_7115 val g D ρ π s M R h_step_23250 aux_sym_3783 aux_sym_533 sd h1
  obtain ⟨⟨aux_sym_1573, -⟩, hT⟩ := (go g M (h_step_23250.mono (by decide) le_rfl)).pure
  have aux_sym_2908 : AuxNs34 M R := ⟨h_step_23250.1, h_step_23250.aux_lem_104 (by norm_num) (aux_sym_3620.aux_sym_8093 8 (by omega)), aux_sym_1573.le.1.trans aux_sym_3783⟩
  obtain ⟨Λ, k, m, H, t, h_step_23700, km, ht, H0, aux_sym_9191⟩ := aux_sym_9104 g D ρ π s M _ R aux_sym_1573.aux_sym_5190 aux_sym_2908.2.1 sd.1 aux_sym_533 aux_sym_2908.2.2 sd.2.1.1
  obtain ⟨rr, ⟨w, aux_sym_3055, ⟨𝒯, b, -⟩, aux_sym_6643, aux_sym_1305, -, full⟩, -⟩ := nm.nm D M R sd aux_sym_2908
  obtain ⟨e, e1, aux_sym_5344⟩ := aux_sym_6211 g M _ aux_sym_1573 hT
  replace val : aux_sym_6445.Val F D R ((S.C D).θ M) := val D M R sd aux_sym_2908
  generalize (S.C D).θ M = θ at *
  have Q := (aux_sym_7115 D R sd).1
  have aux_sym_2187 := (aux_sym_5190 (D := D) aux_sym_2908.1 aux_sym_2908.2.1).1
  have aux_sym_4494 : Λ.relIndex (D.aux_sym_5807 M) ≠ 0 := fun e => h_step_23700.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right aux_sym_2187 e)
  have u := aux_sym_10656 aux_sym_10862
  have aux_sym_7635 := aux_sym_624 aux_sym_10862 ((Subgroup.relIndex_le_of_le_right aux_sym_2187 h_step_23700.2.1.ne').trans h_step_23700.2.2)
  have aux_sym_5336 := aux_sym_624 aux_sym_10862 (le_self_add.trans km)
  have m1 := aux_sym_624 aux_sym_10862 (le_add_self.trans km)
  have c1 : Fintype.card (aux_sym_6119 g M) ≤ F R := (show _ = M ^ (2 * g) by simp [two_mul]).trans_le (aux_sym_1573.le.2.trans (aux_sym_3783.trans (u R)))
  obtain ⟨d, hd, aux_sym_5663, aux_sym_6133, c2, aux_sym_10146⟩ := aux_sym_373 aux_sym_10862 (sd.1.trans (u R)) aux_sym_5336 aux_sym_7635 aux_sym_3055 c1 rr m1
  have aux_sym_8753 : F (F R) ≤ F^[4] R := (u _).trans (u _)
  have u0 : R ≤ F (F R) := (u _).trans (u _)
  have aux_sym_8675 : aux_sym_6058 (F^[4] R) := sd.1.trans (u0.trans aux_sym_8753)
  have n0 : ∀ y ∈ D.X, (fun I : Fin m → aux_sym_6119 g M => H y * ∏ l, aux_sym_9136 M (t y) (I l)) ≠ 0 := fun y o z => by
    obtain ⟨j, P, aux_sym_3336, p, n, -⟩ := aux_sym_9191.aux_sym_8427 y o
    exact n (by simpa [z, aux_sym_3336.ne'] using aux_sym_2832.aux_lem_5346 p 0 0)
  have f1 : ∀ i : _ × (Fin m → aux_sym_6119 g M), (fun y => θ y i.1 * (H y * ∏ l, aux_sym_9136 M (t y) (i.2 l))) ∈ submoduleSubgroupComplexDef_3 Λ (w + k) := fun i =>
    ⟨mul_mem (s := AuxStruct23.aux_sym_5355 D) (aux_sym_1305 _).1 (aux_sym_9191.aux_sym_4243.2.2.2.2 _).1, fun γ o y v => (congrArg₂ (· * ·) ((aux_sym_1305 _).2 γ (aux_sym_9191.aux_sym_4243.2.2.2.1.1 o) y v)
      ((aux_sym_9191.aux_sym_4243.2.2.2.2 _).2 γ o y v)).trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩
  refine ⟨_, aux_lem_31347 (complex_prod_of_card_lem (aux_sym_7269 (aux_sym_7269 aux_sym_8675)) (aux_sym_151 (aux_sym_151 (c2.trans aux_sym_8753))) (aux_sym_151 (aux_sym_151 (m1.trans ((u _).trans aux_sym_8753)))) (aux_sym_151 (aux_sym_151 (aux_sym_10146.trans aux_sym_8753)))
    (cl _ _ {y | aux_sym_1951 D (F (F (F R))) y} (fun y i => θ y i.1 * (H y * ∏ l, aux_sym_9136 M (t y) (i.2 l))) d (A 37 (F^[4] R)) (aux_sym_7269 aux_sym_8675) (aux_sym_151 (aux_sym_10146.trans aux_sym_8753))
      (aux_sym_151 (aux_sym_5663.trans aux_sym_8753)) fun y c => ?_)) (aux_sym_249 aux_sym_10862 (i := 4) (j := 41) (by rw [aux_eq_lem_6854, aux_eq_lem_6854, aux_eq_lem_6854, aux_eq_lem_6854])), ?_⟩
  · refine aux_eq_lem_6854 (j := 1) (k := 36) ▸ of_complex_lem_681 (aux_sym_7269 aux_sym_8675) ((val _ (u0.trans (u _)) y c).mono (aux_sym_151 le_rfl)) ⟨n0 y c.1.1, ?_⟩
    obtain ⟨τ, o, rfl⟩ := s.2.2.2.2.1.2.2 c.1.1
    have z := u0.trans aux_sym_8753
    obtain ⟨K, aux_sym_5336, aux_sym_5555, -, a, a0, aux_sym_3657⟩ := aux_sym_5344 _ _ (aux_sym_6077 aux_sym_1716 s aux_sym_8675 (sd.2.1.1.trans z) (aux_sym_533.trans z) (fun i => aux_lem_33514 (h1 i) z) o (c.mono (u _)))
    have v := aux_sym_9569 (j := 31) aux_sym_8675 (AuxNs4961.ad (j := 30) (b := 2) aux_sym_8675 le_rfl (aux_sym_2745 aux_sym_8675 (by decide))) (up (e1.trans (aux_sym_6445.aux_lem_23026 30 (aux_sym_3783.trans z))))
    refine ⟨a ^ m / H (π τ), div_ne_zero (pow_ne_zero _ a0) (H0 _ c.1.1), fun I => ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ c.1.1), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact AuxNs924.aux_sym_8505 (AuxNs924.prod_lem_103 ((Finset.card_fin m).trans_le (aux_sym_151 (aux_sym_151 (m1.trans ((u _).trans aux_sym_8753))))) fun l _ => aux_sym_10103 _ K _ (aux_sym_7269 aux_sym_8675) aux_sym_5336.2.1
      (aux_sym_5555.trans v) (aux_sym_3657 (I l)).1 (W.aux_sym_3091.mono (aux_sym_3657 _).2 (by exact_mod_cast v))) ((AuxNs924.aux_le_lem_5047 (aux_sym_7269 (aux_sym_7269 aux_sym_8675))).trans_eq (by rw [aux_eq_lem_6854, aux_eq_lem_6854]))
  rintro τ o y p _ _ ⟨a, a0, rfl⟩ ⟨c, c0, rfl⟩
  have x := s.2.2.2.2.1.1 o
  have a1 := div_ne_zero (pow_ne_zero m a0) (H0 _ x)
  have v : ∀ I : Fin m → aux_sym_6119 g M, ∏ l, (a • aux_sym_9136 M τ) (I l) = a ^ m / H (π τ) * (H (π τ) * ∏ l, aux_sym_9136 M (t (π τ)) (I l)) := fun I => by
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ x), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]; rfl
  simp only [v]
  refine ⟨fun h => ?_, fun ⟨γ, i, _, q, e⟩ j l P hP z => ?_⟩
  · obtain ⟨γ, i, r, aux_sym_6612, e⟩ := aux_decl_16 lv ho nu aux_sym_4494 aux_sym_6643 one_pos n0 full (fun _ _ => ⟨1, fun _ _ => one_ne_zero, fun P q => by
      simpa using eval_mem_of_mvpoly_complex_lem_4 aux_sym_9191.aux_sym_4243.2.2.2.2 q⟩) p (smul_ne_zero c0 (b.model.ne y p)) (smul_ne_zero a1 (n0 _ x))
        fun P q z => h _ hd.le P q fun y c => z y c.1.1
    obtain ⟨δ, j, _, rfl, e'⟩ := aux_sym_9191.sep _ x _ (AuxStruct23.aux_sym_9938 lv i p) ⟨r⁻¹ * _, mul_ne_zero (inv_ne_zero aux_sym_6612) a1, by
      rw [mul_smul, e, inv_smul_smul₀ aux_sym_6612]⟩
    obtain ⟨r, aux_sym_6612, e⟩ := (b.sep y p _ (AuxStruct23.aux_sym_9938 lv i p)).2 ⟨γ, i, rfl⟩
    obtain ⟨r', r1, e''⟩ := (b.sep _ x _ (AuxStruct23.aux_sym_9938 lv i p)).2 ⟨δ, j, e'⟩
    exact ((b.sep _ x y p).1 ⟨r⁻¹ * r', mul_ne_zero (inv_ne_zero aux_sym_6612) r1, by rw [mul_smul, ← e'', e, inv_smul_smul₀ aux_sym_6612]⟩).imp
      fun γ i => ⟨i.1, _, rfl, i.2⟩
  obtain ⟨r, -, e⟩ := (b.sep _ x y p).2 ⟨γ, i, q ▸ e⟩
  refine (congrArg (eval · P) (funext fun i => ?_)).trans ((aux_sym_2832.aux_lem_5346 hP (c * r * (a ^ m / H (π τ))) _).trans (mul_eq_zero_of_right _
    (Q.aux_sym_4091 _ u0 Λ _ ((Nat.mul_le_mul_left _ l).trans aux_sym_6133) _ (aux_sym_6445.aux_lem_5725 h_step_23700 ((aux_sym_624 aux_sym_10862 le_rfl).trans (u _))) (aux_iff_lem_1079.2 (eval_mem_of_mvpoly_complex_lem_4 f1 hP)) z _ x)))
  simp only [e, Pi.smul_apply, smul_eq_mul]
  ring
end aux_sym_4729.MvpolyMatrixNs13
