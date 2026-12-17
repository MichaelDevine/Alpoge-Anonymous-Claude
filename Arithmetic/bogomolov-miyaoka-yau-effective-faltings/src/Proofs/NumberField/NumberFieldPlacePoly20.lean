import Proofs.NumberField.NumberFieldPlaceMvpoly104
import Proofs.NumberField.NumberFieldValuationPoly

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

def placeFinsetDef_3 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s N g ν : ℕ) (b : Fin s → aux_sym_7787)
  (l : FinitePlace F) (W : Finset ℕ) (G : ∀ w, Fin (dim g w) → K), AuxStruct207 C X b N → aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g →
  (∀ w ∈ W, 2 ≤ w) → l N.factorial = 1 → submoduleAlgHomFinsetDef C X g l ν G → ∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β → aux_sym_8606 β X b W G ν

def placeMatrixDetDef_3 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s g ν : ℕ) (b : Fin s → aux_sym_7787)
  (l : FinitePlace F) (W : Finset ℕ) (e G : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue aux_sym_7787 ℝ) (t κ : ℝ),
  AuxNs364 X b → aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → (∀ w ∈ W, ∀ j, C.AuxNs243 F (e w j)) →
  (∀ w ∈ W, ∀ j, C.AuxNs243 F (G w j)) → (∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β → aux_sym_8606 β X b W G ν) → IsNonarchimedean v₀ → 0 < t →
  (∀ a : F, v₀ (up a) = l a ^ t) → (∀ w ∈ W, aux_sym_7087 v₀ X b w (e w) (t * κ)) →
  ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧
    ∀ (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (ρ : F), l ρ < 1 →
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) * Real.exp κ ≤ l ρ) → (∀ w ∈ W, (c w).det ≠ 0) ∧
        (∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β → aux_sym_8606 β X b W (aux_sym_192 e c) ν) ∧ ∀ v, AuxNs4698 v l → ∀ w ∈ W,
          ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) aux_sym_7787,
            (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, aux_sym_192 e c w i = G w i + ∑ j, A i j • G w j

section

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] {v : AbsoluteValue aux_sym_7787 ℝ} (aux_sym_6589 : IsNonarchimedean v) {N : ℕ}
  {e e' : Fin N → K} {t t' : ℕ → ℝ} {X : Frame aux_sym_7787 K} {s : ℕ} {b : Fin s → aux_sym_7787}

include aux_sym_6589

theorem aux_lem_504 {ι : Type} (s : Finset ι) (a : ι → aux_sym_7787) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (a i) ≤ t) :
    v (∑ i ∈ s, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (aux_sym_6589 a b).trans (max_le ha hb)) (by simpa) h

theorem aux_lem_3274 {r : ℕ} (c : Fin r → aux_sym_7787) {ψ : K} {φ : Fin r → K} (h₀ : AuxNs6225.AuxNs985 v e N t ψ)
    (h : ∀ i, AuxNs6225.AuxNs985 v e N t' (φ i)) (hc : ∀ i j, v (c i) * t' j ≤ t j) : AuxNs6225.AuxNs985 v e N t (ψ + ∑ i, c i • φ i) := by
  choose a h1 h2 using h
  obtain ⟨a₀, rfl, h3⟩ := h₀
  refine ⟨fun j => a₀ j + ∑ i, c i * a i j, ?_, fun j hj => (aux_sym_6589 _ _).trans (max_le (h3 j hj)
    (aux_lem_504 aux_sym_6589 _ _ ((v.nonneg _).trans (h3 j hj)) fun i _ => ?_))⟩
  · simp only [h1, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h2 i j hj) (v.nonneg _)).trans (hc i j)

theorem of_matrix_lin_indep_lem {w ν : ℕ} (li : LinearIndependent aux_sym_7787 e) (n1 : aux_sym_7087 v X b w e 0) (aux_sym_6544 : aux_sym_7087 v X b w e' 0)
    {A : Matrix (Fin N) (Fin N) aux_sym_7787} (he : ∀ i, e' i = e i + ∑ j, A i j • e j) (ht : ∀ j, t j ≤ 1)
    (hA : ∀ i j, v (A i j) ≤ t j) (h_step_36891 : ∀ j < ν, t j ≤ t' j) {φ : K} (h : AuxNs6225.AuxNs985 v e N t φ) : AuxNs6225.AuxNs985 v e' ν t' φ := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', h'⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1
    (show ∑ j, c j • e j ∈ Submodule.span aux_sym_7787 (.range e') by
      rw [aux_sym_6544.1, ← n1.1]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have int : ∀ i, v (c' i) ≤ 1 := fun i => by
    have a1 := (aux_sym_6544.2 c').1
    have a2 := (n1.2 c).2
    rw [Real.exp_zero, one_mul] at a1 a2
    rw [h'] at a1
    exact (le_ciSup (Finite.bddAbove_range fun i => v (c' i)) i).trans (a1.trans (a2.trans
      (Real.iSup_le (fun j => (hc j j.2).trans (ht j)) zero_le_one)))
  have eq : ∀ j, c' j + ∑ i, c' i * A i j = c j := Fintype.linearIndependent_iffₛ.1 li _ _ (by
    rw [← h']
    simp only [he, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm])
  refine ⟨c', h'.symm, fun j hj => le_trans ?_ (h_step_36891 j hj)⟩
  rw [eq_sub_of_add_eq (eq j), sub_eq_add_neg]
  refine (aux_sym_6589 _ _).trans (max_le (hc j j.2) ?_)
  rw [v.map_neg]
  refine aux_lem_504 aux_sym_6589 _ _ ((v.nonneg _).trans (hc j j.2)) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (int i)).trans (hA i j)

theorem of_matrix_lin_indep_lem_2 {g n₀ n₁ ν T : ℕ} {G G' : ∀ w, Fin (dim g w) → K} {q : aux_sym_7787} {m : ℕ → ℕ} (hq : v q ≤ 1)
    (hm : ∀ j, m j ≤ T + 1) (li : LinearIndependent aux_sym_7787 (G (2 * n₀ + n₁ + 1)))
    (n1 : aux_sym_7087 v X b (2 * n₀ + n₁ + 1) (G (2 * n₀ + n₁ + 1)) 0)
    (aux_sym_6544 : aux_sym_7087 v X b (2 * n₀ + n₁ + 1) (G' (2 * n₀ + n₁ + 1)) 0)
    (hA : ∀ w ∈ aux_decl_303 n₀ n₁, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) aux_sym_7787,
      (∀ i j, v (A i j) ≤ v q ^ (T + 1)) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j)
    (h : aux_decl_607 v X n₀ n₁ G q ν m) : AuxNs5263 v X n₀ n₁ G' q ν m 0 := by
  have q0 := v.nonneg q
  have aux_sym_1323 : ∀ k, v q ^ k ≤ 1 := fun k => pow_le_one₀ q0 hq
  have aux_sym_1492 : v q ^ (T + 1) ≤ v q := by simpa using pow_le_pow_of_le_one q0 hq (Nat.le_add_left 1 T)
  have lin : ∀ w ∈ aux_decl_303 n₀ n₁, ∀ (t t' : ℕ → ℝ) (f : K →ₗ[aux_sym_7787] K) i, (∀ j, 0 ≤ t' j ∧ v q ^ (T + 1) * t' j ≤ t j) →
      AuxNs6225.AuxNs985 v (G (2 * n₀ + n₁ + 1)) _ t (f (G w i)) → (∀ j, AuxNs6225.AuxNs985 v (G (2 * n₀ + n₁ + 1)) _ t' (f (G w j))) →
        AuxNs6225.AuxNs985 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) t (f (G' w i)) := fun w hw t t' f i ht h1 h2 => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    simp only [a2, map_add, map_sum, map_smul]
    exact aux_lem_3274 aux_sym_6589 _ h1 h2 fun k j => (mul_le_mul_of_nonneg_right (a1 i k) (ht j).1).trans (ht j).2
  have aux_sym_10785 := fun w hw (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) f i h =>
    lin w hw t t f i (fun j => ⟨ht j, mul_le_of_le_one_left (ht j) (aux_sym_1323 _)⟩) (h i) h
  obtain ⟨A, a1, a2⟩ := hA (2 * n₀ + n₁ + 1) (by simp [aux_decl_303])
  refine ⟨fun i i' l => ?_, fun i l hi => ?_⟩
  · have t0 : ∀ j, 0 ≤ if j < ν then v q ^ m j else 1 := fun j => by split_ifs <;> positivity
    refine of_matrix_lin_indep_lem aux_sym_6589 li n1 aux_sym_6544 a2 (t := fun j => if j < ν then v q ^ m j else 1)
      (fun j => by split_ifs <;> simp [aux_sym_1323]) (fun i j => (a1 i j).trans ?_) (fun j hj => by simp [hj]) ?_
    · split_ifs
      exacts [pow_le_pow_of_le_one q0 hq (hm j), aux_sym_1323 _]
    refine aux_sym_10785 n₁ (by simp [aux_decl_303]) _ t0 (.mulLeft aux_sym_7787 _) l fun l => ?_
    refine aux_sym_10785 n₀ (by simp [aux_decl_303]) _ t0 (.mulRight aux_sym_7787 (G n₁ l) ∘ₗ
      (.mulLeft aux_sym_7787 (G' n₀ i) ∘ₗ X.D - .mulRight aux_sym_7787 (X.D (G' n₀ i)))) i' fun i' => ?_
    exact aux_sym_10785 n₀ (by simp [aux_decl_303]) _ t0 (.mulRight aux_sym_7787 (G n₁ l) ∘ₗ
      (.mulRight aux_sym_7787 (X.D (G n₀ i')) - .mulLeft aux_sym_7787 (G n₀ i') ∘ₗ X.D)) i fun i => h.wr i i' l
  · have t1 : ∀ (p : Prop) [Decidable p], v q ≤ (if p then v q else 1) ∧ (if p then v q else 1) ≤ 1 := fun p _ => by
      split_ifs <;> simp [hq]
    refine of_matrix_lin_indep_lem aux_sym_6589 li n1 aux_sym_6544 a2 (t := fun j => if ν ≤ i ∧ j < ν then v q else 1) (fun j => (t1 _).2)
      (fun i j => (a1 i j).trans (aux_sym_1492.trans (t1 _).1)) (fun j hj => by simp [hi, hj]) ?_
    refine aux_sym_10785 _ (by simp [aux_decl_303]) _ (fun j => q0.trans (t1 _).1) (.mulLeft aux_sym_7787 _) l fun l => ?_
    exact lin 2 (by simp [aux_decl_303]) _ (fun _ => 1) (.mulRight aux_sym_7787 (G _ l)) i
      (fun j => ⟨zero_le_one, (mul_one _).trans_le (aux_sym_1492.trans (t1 _).1)⟩) (h.sq i l)
      fun i => (h.sq i l).imp fun c h => ⟨h.1, fun j hj => (h.2 j hj).trans (t1 _).2⟩

end

theorem aux_lem_32947 (hPL : AuxNs1230) (aux_sym_2575 : aux_decl_748) (h_step_8232 : valuationAlgHomNnrealDef_17) (h_step_27543 : auxDef_10671) (hW : AuxNs1902) (hO : valuationSubmoduleLinIndepDef) :
    placeFinsetDef_3 := by
  intro F K _ _ _ _ _ _ n C X s N g ν b l W G hP hgen hg aux_sym_4620 h_step_8977 ⟨T, h1, h2⟩ v β hA aux_sym_6589
  obtain ⟨P⟩ := hPL.aux_sym_5528 F
  have aux_sym_8921 : aux_sym_377 X ≤ N := by have := hP.le; omega
  have h_step_35148 : ∀ x, v x = (β x : ℝ) := fun x => congrFun aux_sym_6589 x
  have h_step_54789 : v (N.factorial : aux_sym_7787) = 1 := hA.aux_eq_lem_14 h_step_8977
  have h_step_35014 : β (N.factorial : aux_sym_7787) = 1 := by
    have := h_step_54789; rw [h_step_35148] at this; exact_mod_cast this
  have hvp : v (P.p l : aux_sym_7787) < 1 := hA.aux_lt_lem_25 (P.lt l)
  have h_step_42089 : β (P.p l : aux_sym_7787) < 1 := by
    have := hvp; rw [h_step_35148] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.aux_lem_507 a)
  have aux_sym_8326 : ∀ c, ∀ ρ > 0, ∀ μ, AuxNs444 β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.AuxNs243 F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap aux_sym_7787 K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_step_8232 K X s b hP.branch v β N aux_sym_6589 aux_sym_8921 c ρ hρ μ hD
    obtain ⟨θ, h_step_54337, h_step_14401, h_step_33481, h_step_24697⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_step_54337, ?_, fun w hw j => h_step_33481 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 h_step_14401
      rwa [h_step_54789, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_step_24697 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_step_54789, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have aux_sym_5848 := aux_sym_4620 w hw
    rw [← aux_sym_6589]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) aux_sym_6589 aux_sym_8921 h_step_54789 hp0 hvp (by omega)
      (((aux_sym_2575 K X).1 g w hgen hg aux_sym_5848).2 _ (h1 w aux_sym_5848).1) (h1 w aux_sym_5848).1 (fun j c ρ hρ μ hD => ?_) (hCA w aux_sym_5848)
    obtain ⟨θ, h_step_54337, h_step_37396, h_step_33481, -⟩ := aux_sym_8326 c ρ hρ μ hD
    exact AuxNs2261.low h_step_54337 hρ h_step_37396 (h_step_33481 w aux_sym_5848 j)
  · obtain ⟨θ, h_step_54337, h_step_37396, h_step_33481, -⟩ := aux_sym_8326 c ρ hρ μ hD
    exact AuxNs2261.low h_step_54337 hρ h_step_37396 (h_step_33481 w (aux_sym_4620 w hw) j)
  · have hR := h_step_27543 F K n C X s N b β (P.p l) T i hP hp0 h_step_42089
    refine ⟨hR.toFinset, fun ρ hρ h_step_3592 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.AuxNs243 F φ} ∉ T := fun h => h_step_3592 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_step_54337, h_step_37396, h_step_33481, h_step_24697⟩ := aux_sym_8326 (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_step_24697 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have aux_sym_5848 := aux_sym_4620 w hw
    obtain ⟨a, ha⟩ := h3 w aux_sym_5848 j
    obtain ⟨a', ha'⟩ := h3 w aux_sym_5848 j'
    exact hW K X s b hP.branch β N w aux_sym_8921 h_step_35014 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_step_54337 h_step_37396
      (h_step_33481 w aux_sym_5848 j) (h_step_33481 w aux_sym_5848 j') ha ha'

theorem aux_lem_26382 (T : Val.AuxNs263) (hR : linIndepSumDef_2) (hF : aux_decl_748) (hM : valuationMatrixNnrealDef) : placeMatrixDetDef_3 := by
  intro F K _ _ _ _ _ _ n C X s g ν b l W e G v₀ t κ hP hg h2 hW h_step_28138 he aux_sym_10825 G2 aux_sym_6589 ht h_step_756 hn
  have a₀ : AuxNs4698 v₀ l := ⟨aux_sym_6589, t, ht, h_step_756⟩
  obtain ⟨β₀, hβ₀⟩ := T.aux_sym_8556 aux_sym_7787 v₀ (aux_le_lem_4886 aux_sym_6589)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → aux_sym_7087 v₀ X b w f δ →
      aux_sym_7087 v₀ X b w f' δ' → (∀ j, C.AuxNs243 F (f j)) → (∀ j, C.AuxNs243 F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 aux_sym_6544 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1
        (show f' i ∈ Submodule.span aux_sym_7787 (.range f) by rw [n1.1, ← aux_sym_6544.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have aux_sym_8407 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have aux_sym_6691 := (aux_sym_6544.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → aux_sym_7787) j • f' j = f' i by simp [Pi.single_apply]] at aux_sym_6691
      rw [ha] at aux_sym_8407
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← h_step_756, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact aux_sym_8407.trans (mul_le_mul_of_nonneg_left (aux_sym_6691.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (i_sup_le_lem_10 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have h_step_2443 : ∀ w ∈ W, aux_sym_7087 v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).aux_sym_3679 w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (h_step_2443 w hw) (he w hw) (aux_sym_10825 w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c ρ hρ hc => ?_⟩
  have mat : ∀ v, AuxNs4698 v l → ∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) aux_sym_7787,
      (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, aux_sym_192 e c w i = G w i + ∑ j, A i j • G w j := fun v aux_sym_6589 w hw => by
    obtain ⟨c', aux_sym_8407, aux_sym_6691⟩ := co w hw _ _ 0 _ (zero_add _) (h_step_2443 w hw) (hn w hw) (aux_sym_10825 w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => aux_lem_504 aux_sym_6589.1 _ _ (v.nonneg _) fun j _ => ?_,
      fun i => ?_⟩
    · rw [aux_sym_6589.aux_sym_85, map_mul]
      exact (mul_le_mul_of_nonneg_left (aux_sym_8407 j k) (apply_nonneg _ _)).trans (hc w hw i j)
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← aux_sym_6691]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  have good : ∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β → aux_sym_8606 β X b W (aux_sym_192 e c) ν := fun v β aux_sym_6589 hβ =>
    hM K X s b hP β W g ν G _ h_step_28138 (G2 v β aux_sym_6589 hβ) fun w hw => (mat v aux_sym_6589 w hw).imp fun A h => ⟨fun i j => by
      have := (h.1 i j).trans_lt ((aux_sym_6589.aux_lem_166 ρ).2 hρ)
      rw [hβ] at this
      exact_mod_cast this, h.2⟩
  refine ⟨fun w hw h => ?_, good, mat⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F aux_sym_7787)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).aux_sym_3679 w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end aux_sym_5167.AuxNs6225.AuxNs9
