import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.AbelianHeights.WittSubspaceNs1178AbelianHeightsMvpoly
import Proofs.WittSubspace.WittSubspaceNs1178SuppSumMem
import Proofs.WittSubspace.WittSubspaceNs1178MatrixLinearEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K WittSubspaceNs1178 WittSubspaceNs424 MvPolynomial NumberField Height Module Function Set

def core_arithmetic_eq_lem_288 (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def card_eq_lem_300 (k g N : ℕ) : ℕ := (core_arithmetic_eq_lem_288 k g N + 1) * k + 2

def size (k g N : ℕ) : ℕ := core_arithmetic_eq_lem_288 k g N + card_eq_lem_300 k g N * N ^ (2 * g) + card_eq_lem_300 k g N + k + 1

def degree_2 (e : ℕ → ℕ) (k g N : ℕ) : ℕ := bound e (size k g N) + card_eq_lem_300 k g N * N ^ (2 * g) * k + k

theorem log_height_exp_card_exists_lem (g N : ℕ) : Fintype.card (MatrixLinearNs1568 (Fin g) N) = N ^ (2 * g) := by
  simp [two_mul, pow_add]

section
variable {ι B L : Type} [DecidableEq B] [Field L]

theorem abelian_heights_eq_of_mvpoly_poly_lem_8 (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : WittSubspaceNs94 β Q) : WittSubspaceNs94 β (map i Q) :=
  let _ := i.toAlgebra
  h.map i

theorem schemes_curves_iff_of_mvpoly_poly_lem [Fintype B] (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : WittSubspaceNs94 β Q) {κ : B → ℂ}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → L) : eval (fun l => κ (β l) * i (x l)) (map i Q) = 0 ↔ eval x Q = 0 := by
  rw [(abelian_heights_eq_of_mvpoly_poly_lem_8 i h).mvpoly_poly_eq_zero_lem_190 hκ]
  exact .trans (by rw [map_eval]; rfl) (_root_.map_eq_zero i)

theorem PolynomialRingsRepresentsNs.artin_galois_eq_zero_of_mvpoly_poly_lem_94 {i : L →+* ℂ} {x : ι → L} {p : ι → ℂ} (h : PolynomialRingsRepresentsNs i x p)
    {Q : MvPolynomial ι L} {n : ℕ} (hQ : Q.IsHomogeneous n) : eval p (map i Q) = 0 ↔ eval x Q = 0 := by
  obtain ⟨κ, hκ, rfl⟩ := h
  exact schemes_curves_iff_of_mvpoly_poly_lem i (witt_subspace_iff_of_mvpoly_poly_lem_10.2 ⟨n, hQ⟩) (κ := fun _ => κ) (fun _ => hκ) x

end

variable {g N M c d k r : ℕ} {L : Type} [Field L] [NumberField L] {z : WittSubspaceNs800 g M L}
  {f : Option (Fin g) → MatrixLinearNs1568 (Fin g) N} {ρ : MatrixLinearNs1568 (Fin g) N → (Fin d → Option (Option (Fin g))) → L}

theorem AbelianHeightsNs196.mvpolyPolyAbsDef (h : AbelianHeightsNs196) {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hN : Even N) (hM : M ≠ 0)
    (hk : N * k.factorial ∣ M) {J : Type} (s : Finset J) (H : J → MvPolynomial (Fin r × MatrixLinearNs1568 (Fin g) N) ℂ)
    (hs : ∑ j ∈ s, (H j).totalDegree ≤ k) (hH : ∀ j ∈ s, WittSubspaceNs94 Prod.fst (H j) ∧
      ∃ a : Fin r → V (Fin g), eval (fun v => core_arithmetic_nonempty_lem N Ω (a v.1) v.2) (H j) ≠ 0) :
    ∃ l : Fin r → _, ∀ j ∈ s, eval (fun v => core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (l v.1)) v.2) (H j) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := h g N M k r Ω (s.image H) h_step_hyp_61992 hN hM hk
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hs) (Finset.forall_mem_image.2 hH)
  exact ⟨l, fun j hj => hl _ (Finset.mem_image_of_mem H hj)⟩

variable (z f ρ) in
def IsMvpolyPolyLogHeightExistsPred12 : Set (MatrixLinearNs1568 (Fin g) N → L) :=
  {x | ∃ l, PolynomialRingsRepresentsNs z.i x (core_arithmetic_nonempty_lem N z.Ω (core_arithmetic_eq_lem_118 M l)) ∧ logHeight x ≤ logHeight z.y ∧
    ∀ b ∉ range f, eval x (pderiv b (mvpolyPolyDef_636 f b (ρ b))) ≠ 0}

theorem abelian_heights_prop_of_mvpoly_poly_lem_4 (hT : IsLogHeightExistsPred) (hD : AbelianHeightsNs196) (hN : Even N) (hM : M ≠ 0) {a : ℕ}
    (hk : N * k.factorial ∣ M) (ha : a + r * N ^ (2 * g) * d ≤ k)
    (hf : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (core_arithmetic_nonempty_lem N z.Ω a ∘ f) Q = 0) → Q = 0)
    (hρ : ∀ b ∉ range f, ∃ a, eval (core_arithmetic_nonempty_lem N z.Ω a) (pderiv b (map z.i (mvpolyPolyDef_636 f b (ρ b)))) ≠ 0) :
    WittSubspaceNs1178.ConvexMeasureNs58 r a f (IsMvpolyPolyLogHeightExistsPred12 z f ρ) := by
  classical
  intro S hS h
  have hom (b) : (pderiv b (mvpolyPolyDef_636 f b (ρ b))).IsHomogeneous (d - 1) := (sum_eq_lem_1462 b (ρ b)).pderiv
  have d₁ (H : MvPolynomial (Fin r × Option (Fin g)) L) :
      (rename (Prod.map id f) (map z.i H)).totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have d₂ (v : Fin r × MatrixLinearNs1568 (Fin g) N) :
      (rename (Prod.mk v.1) (map z.i (pderiv v.2 (mvpolyPolyDef_636 f v.2 (ρ v.2))))).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans (((hom v.2).map z.i).totalDegree_le.trans (Nat.sub_le _ _))
  obtain ⟨l, hl⟩ := hD.mvpolyPolyAbsDef z.absDef_314 hN hM hk
    (S.disjSum (Finset.univ.filter fun v : Fin r × MatrixLinearNs1568 (Fin g) N => v.2 ∉ range f))
    (Sum.elim (fun H => rename (Prod.map id f) (map z.i H))
      fun v => rename (Prod.mk v.1) (map z.i (pderiv v.2 (mvpolyPolyDef_636 f v.2 (ρ v.2))))) (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (add_le_add ((Finset.sum_le_sum fun H _ => d₁ H).trans hS)
        ((Finset.sum_le_card_nsmul _ _ d fun v _ => d₂ v).trans (Nat.mul_le_mul_right d ?_))).trans ha
      exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, log_height_exp_card_exists_lem, Fintype.card_fin])) (by
      rintro (H | v) m
      · obtain ⟨h0, hb⟩ := h H (Finset.inl_mem_disjSum.1 m)
        obtain ⟨a, ha⟩ := (abelian_heights_eq_of_mvpoly_poly_lem_8 z.i hb).polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 (p := fun a => core_arithmetic_nonempty_lem N z.Ω a ∘ f) hf
          ((map_ne_zero_iff _ (map_injective z.i z.i.injective)).2 h0)
        exact ⟨(abelian_heights_eq_of_mvpoly_poly_lem_8 z.i hb).rename (φ := Prod.map id f) (β' := Prod.fst) id fun _ => rfl, a,
          by rwa [Sum.elim_inl, eval_rename]⟩
      · obtain ⟨a, ha⟩ := hρ v.2 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 m)).2
        refine ⟨(witt_subspace_iff_of_mvpoly_poly_lem_10.2 ⟨_, (hom v.2).map z.i⟩).rename (φ := Prod.mk v.1) (β' := Prod.fst) (fun _ => v.1)
          fun _ => rfl, fun _ => a, ?_⟩
        rwa [Sum.elim_inr, eval_rename, ← pderiv_map])
  choose x hx hh using fun j => hT g N M L z hM ((dvd_mul_right _ _).trans hk) (l j)
  refine ⟨x, fun j => ⟨l j, hx j, hh j, fun b hb => mt ((hx j).artin_galois_eq_zero_of_mvpoly_poly_lem_94 (hom b)).2 ?_⟩, fun H m => ?_⟩
  · have := hl (.inr (j, b)) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))
    rwa [Sum.elim_inr, eval_rename] at this
  · have := hl (.inl H) (Finset.inl_mem_disjSum.2 m)
    choose κ hκ e using hx
    rw [Sum.elim_inl, eval_rename] at this
    refine mt (schemes_curves_iff_of_mvpoly_poly_lem z.i (h H m).2 hκ _).2 fun o => this ?_
    rw [← o]
    exact congrArg (MvPolynomial.eval · (map z.i H)) (funext fun v => congrFun (e v.1) (f v.2))

theorem log_height_finrank_le_lem_18 (hK : IsMvpolyPolyMatrixNeZeroPred10) (hI : IsMatrixNeZeroPred2 g N) (hH : LogHeightFinrankStruct6 g N M c)
    (hρ : ∀ b ∉ range f, ∀ a, eval (core_arithmetic_nonempty_lem N z.Ω a) (map z.i (mvpolyPolyDef_636 f b (ρ b))) = 0)
    {x : MatrixLinearNs1568 (Fin g) N → L} (hx : x ∈ IsMvpolyPolyLogHeightExistsPred12 z f ρ) :
    ConvexMeasureNs18 f (fun b => mvpolyPolyDef_636 f b (ρ b)) x ∧ logHeight x ≤ logHeight z.y ∧
      ∀ v, LinearRecurrenceNs4 f (fun b => mvpolyPolyDef_636 f b (ρ b)) x v →
        (g + 2) * logHeight z.y - c * finrank ℚ L ≤ logHeight (wittSubspaceDef_430 v) := by
  obtain ⟨l, hl, hh, hs⟩ := hx
  have h (b) (hb : b ∉ range f) : eval x (mvpolyPolyDef_636 f b (ρ b)) = 0 ∧ eval x (pderiv b (mvpolyPolyDef_636 f b (ρ b))) ≠ 0 :=
    ⟨(hl.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (sum_eq_lem_1462 b (ρ b))).1 (hρ b hb _), hs b hb⟩
  refine ⟨witt_subspace_eq_of_deriv_lem h, hh, fun v core_arithmetic_eq_lem_15176 => sub_le_iff_le_add.2 (hH L z l _ ?_)⟩
  obtain ⟨κ, hκ, e⟩ := hl
  have := det_eq_of_matrix_deriv_lem z.i hκ h core_arithmetic_eq_lem_15176 (matrixDef_10 N z.Ω (core_arithmetic_eq_lem_118 M l)) fun b hb j => by
    rw [← e, ← witt_subspace_eq_lem_32]
    exact hK g N d z.Ω _ z.absDef_314 ((sum_eq_lem_1462 b (ρ b)).map z.i) (hρ b hb) _ j
  exact ⟨_, fun o => hI z.Ω z.absDef_314 (core_arithmetic_eq_lem_118 M l) (this.trans (by rw [o, zero_smul])), this⟩

theorem sum_mem_lem_756 {e : ℕ → ℕ} {k C : ℕ → ℕ → ℕ} (hC : PolynomialRingsNs780 e C) (hK : IsMvpolyPolyMatrixNeZeroPred10)
    (hT : IsLogHeightExistsPred) (hD : AbelianHeightsNs196) (hE : PolynomialRingsNs504 k) (h2 : Even N) (hI : IsMatrixNeZeroPred2 g N)
    (hM : M ≠ 0) (hd : N * (degree_2 e (k g N) g N).factorial ∣ M) (hH : LogHeightFinrankStruct6 g N M c) :
    CoreArithmeticNs1016 g M fun d => bound e (size (k g N) g N) * (c + 1) * d +
      ∑ n ∈ Finset.range (bound e (size (k g N) g N)), C n d := by
  intro L _ _ z
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have IsConvexMeasureExistsPred82 : Fintype.card (MatrixLinearNs1568 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ core_arithmetic_eq_lem_288 k g N := by
    rw [Fintype.card_prod, log_height_exp_card_exists_lem, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := log_height_finrank_le_of_inj_lem (n := size k g N) (r := card_eq_lem_300 k g N) (R := mvpolyPolyDef_1390 d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC inj (by rw [log_height_exp_card_exists_lem, size]; omega) (by rw [size]; omega)
    (fun b _ => weighted_homog_sum_eq_lem (by rw [size]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [witt_subspace_eq_lem_2758]
      exact log_height_finrank_le_lem_18 hK hI hH (fun b hb => by rw [witt_subspace_eq_lem_32]; exact (hρ b hb).1) hx)
    (abelian_heights_prop_of_mvpoly_poly_lem_4 hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (card_eq_lem_300 k g N * N ^ (2 * g)) hk
      rw [degree_2]
      omega) hf fun b hb => by rw [witt_subspace_eq_lem_32]; exact (hρ b hb).2)
  have hr : (card_eq_lem_300 k g N : ℝ) ≤ bound e (size k g N) :=
    Nat.cast_le.2 (le_trans (by rw [size]; omega) (computable_le_lem_8 e _))
  have hc : (card_eq_lem_300 k g N : ℝ) = (core_arithmetic_eq_lem_288 k g N + 1) * k + 2 := by rw [card_eq_lem_300]; push_cast; rfl
  have h1 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 IsConvexMeasureExistsPred82) 1) hz (logHeight_nonneg _) (by positivity)
  have h4 : (card_eq_lem_300 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (size k g N) * (c + 1) * finrank ℚ L * (1 + Real.log |(discr L : ℝ)|) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [Fintype.card_option, Fintype.card_fin] at h
  rw [Nat.cast_add, add_mul]
  push_cast at h h4 ⊢
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

theorem computable_eq_lem_682 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) :
    (Computable fun p : ℕ × ℕ => card_eq_lem_300 (k p.1 p.2) p.1 p.2) ∧
      Computable fun p : ℕ × ℕ => size (k p.1 p.2) p.1 p.2 := by
  have hk : Computable fun p : ℕ × ℕ => k p.1 p.2 := hk
  have h₁ : Computable fun p : ℕ × ℕ => core_arithmetic_eq_lem_288 (k p.1 p.2) p.1 p.2 := by
    unfold core_arithmetic_eq_lem_288
    fun_prop
  have h₂ : Computable fun p : ℕ × ℕ => card_eq_lem_300 (k p.1 p.2) p.1 p.2 :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add h₁ (.const 1)) hk) (.const 2)
  exact ⟨h₂, LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add h₁ (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul h₂ (by fun_prop))) h₂) hk) (.const 1)⟩

theorem core_arithmetic_eq_lem_18102 : PolynomialRingsNs70 := by
  intro e k
  refine ⟨fun g N => (degree_2 e (k g N) g N).factorial - 1, fun g N => bound e (size (k g N) g N),
    fun he hk => ?_, fun C hC hK hT hD hE g N c hN h2 hI hH => ?_⟩
  · obtain ⟨h₁, h₂⟩ := computable_eq_lem_682 hk
    have h₃ := (computable_eq_lem_1238 he).comp h₂
    have h₄ : Computable fun p : ℕ × ℕ => degree_2 e (k p.1 p.2) p.1 p.2 :=
      LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add h₃ (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul h₁ (by fun_prop)) hk)) hk
    exact ⟨LinearRecurrenceNs142.LinearRecurrenceNatNs8.core_arithmetic_prop_lem_12 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 h₄) (.const 1), h₃⟩
  · exact sum_mem_lem_756 hC hK hT hD hE h2 hI (mul_ne_zero hN (Nat.succ_ne_zero _))
      (by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]) hH

end CoreArithmeticNs2522
