import Proofs.Matrix.MatrixDetLogEq2

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxStruct29 MatrixDetNs31
open AuxNs6225.aux_sym_170 (detISupProdDef auxDef_245 aux_sym_10587)

namespace AuxNs2531

section

variable {g J : ℕ} (κ : AuxNs75 g J)

theorem aux_lt_lem_22 (j : ℕ) : 0 < κ.m j := by
  unfold AuxNs75.m
  split_ifs <;> omega

theorem aux_sym_2600 (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold AuxNs75.m
  split_ifs with h
  · exact (κ.2.1 ⟨j, h⟩).2
  · omega

theorem aux_le_lem_4874 : 0 ≤ κ.α ∧ κ.α ≤ 1 := by
  refine ⟨by unfold AuxNs75.α; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.lt_succ_iff.1 κ.2.2.2

theorem aux_eq_lem_10390 : ((J + 1 : ℕ) : ℝ) * κ.α = (((κ.2.2 : ℕ) : ℤ) : ℝ) := by
  unfold AuxNs75.α
  push_cast
  field_simp

theorem aux_sym_7790 : |3 * κ.z| ≤ ((3 * dim g 2 : ℕ) : ℝ) := by
  obtain ⟨h0, h1⟩ := aux_le_lem_4874 κ
  have h2 : 0 ≤ ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) := by positivity
  have h3 : ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) ≤ (dim g 2 : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ ?_ (by positivity)).trans ?_
    · exact_mod_cast aux_lt_lem_22 κ i
    · rw [Finset.card_range, nsmul_one]
      exact_mod_cast Nat.lt_succ_iff.1 κ.1.2
  have h4 : κ.α ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [Nat.cast_mul 3, AuxNs75.z, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 h4).trans h3) (by positivity)

theorem aux_eq_lem_12099 : ∃ a : ℤ, (((J + 1) ^ 2 * (J + 1).factorial : ℕ) : ℝ) * (3 * κ.z) = a := by
  choose c hc using fun i => Nat.dvd_factorial (aux_lt_lem_22 κ i) (aux_sym_2600 κ i)
  refine ⟨3 * (κ.2.2 : ℕ) ^ 2 * ∑ i ∈ Finset.range κ.ν, c i, ?_⟩
  have h : ((J + 1).factorial : ℝ) * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) = ∑ i ∈ Finset.range κ.ν, (c i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (κ.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (aux_lt_lem_22 κ i).ne'
    rw [hc i]
    push_cast
    field_simp
  have h' := aux_eq_lem_10390 κ
  push_cast at h' ⊢
  rw [← h, ← h', AuxNs75.z]
  ring

end

variable {P : Type} [AuxNs32 P] {V : P → Type} (al : aux_decl_1014) (aux_sym_1403 : aux_decl_504) (tr : aux_decl_838) (mm : matrixDef_182) (aux_sym_10673 : auxDef_3977)
  {S : P → AuxNs38}

include al mm aux_sym_10673 in
theorem of_matrix_lem_61 {r s M w : P → ℕ} (hr : AuxNs5212 r) (hs : AuxNs5212 s) (hM : AuxNs5212 M) (hw : AuxNs5212 w)
    (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) :
    (aux_sym_87 V fun π τ => detISupProdDef τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π))) ∧
      aux_sym_87 V fun π τ => auxDef_245 τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) :=
  (mm P V _ r (fun π τ => (A π).map τ.φ) (fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) hr
    (AuxNs1384.fin hM) (fun _ _ ρ _ j => al.atom fun π => A (ρ π) (j π).1 (j π).2) fun _ _ ρ hρ j =>
      aux_sym_10673 _ _ _ _ (fun π => w (ρ π)) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (hw.comp hρ)).imp_right
    And.left

include tr in
theorem aux_lem_25054 {f} {c : P → ℝ} (hf : AuxNs3956 V f) (hc : AuxNs5212 c) (h : ∀ π, ∃ a : ℤ, c π = a) :
    AuxNs3956 V fun π τ => c π * f π τ :=
  tr.smul (fun _ => 1) hf hc (.const 1) fun π => ⟨one_ne_zero, by simpa using h π⟩

include tr in
theorem aux_lem_21867 {f} (hS : AuxNs5212 S) (hf : AuxNs3956 V f) : AuxNs3956 V fun π τ => (2 * (S π).g - 2) * f π τ :=
  aux_lem_25054 tr hf (((AuxNs5212.const 2).aux_lem_9962 (aux_decl_35 hS).aux_decl_221).aux_lem_13128 (.const 2)) fun π => ⟨2 * (S π).g - 2, by simp⟩

variable (z : ∀ π, aux_sym_25 (V π) (S π)) (hS : AuxNs5212 S)

include al aux_sym_1403 tr hS

theorem aux_lem_19585 {n : P → ℕ} (hn : AuxNs5212 n) :
    AuxNs3956 V fun π τ => aux_sym_308 τ.v ((z π).map τ.φ).b ((z π).map τ.φ).u (n π) := by
  refine tr.log (aux_sym_1403.many (I := fun π => Fin (n π + 1))
    (f := fun π τ q => ⨆ σ : (Fin q → Fin (S π).r) × (Fin q → Fin (S π).s × Fin (S π).s),
      τ.v (Matrix.of fun i j => aux_sym_326 ((z π).map τ.φ).b (((z π).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (AuxNs1384.fin (hn.add (.const 1))) fun _ _ ρ hρ q => ?_).1
  have hq : AuxNs5212 fun π => (q π : ℕ) := (hn.comp hρ).aux_sym_224 fun π => Nat.lt_succ_iff.1 (q π).2
  have fs := AuxNs1384.fin ((aux_sym_7758 hS).comp hρ)
  refine (aux_sym_1403.many (I := fun π => (Fin (q π) → Fin (S (ρ π)).r) × (Fin (q π) → Fin (S (ρ π)).s × Fin (S (ρ π)).s))
    (f := fun π τ σ =>
      τ.v (Matrix.of fun i j => aux_sym_326 ((z (ρ π)).map τ.φ).b (((z (ρ π)).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (((AuxNs1384.fin hq).aux_lem_54 (AuxNs1384.fin ((aux_sym_1141 hS).comp hρ))).aux_decl_100 ((AuxNs1384.fin hq).aux_lem_54 (fs.aux_decl_100 fs)))
    fun _ _ ρ' h_step_39170 σ => aux_sym_1403.atom (al.det (hq.comp h_step_39170) fun _ _ h_step_5723 _ j => ?_)).1
  simp only [Matrix.of_apply, aux_sym_326, aux_sym_25.map]
  exact al.div (al.sub (al.atom _) (al.atom _)) (al.sub (al.atom _) (al.atom _))

include mm aux_sym_10673

theorem aux_lem_31644 {J : P → ℕ} (aux_sym_5952 : AuxNs5212 J) (x : ∀ π, Fin (S π).g × AuxNs75 (S π).g (J π)) :
    AuxNs3956 V fun π τ => ((z π).map τ.φ).aux_sym_2008 (J π) τ.v (x π) := by
  have h1 := aux_lem_19585 al aux_sym_1403 tr z hS (AuxNs5212.const 1)
  have h2 := aux_lem_19585 al aux_sym_1403 tr z hS (aux_sym_1141 hS)
  have aux_sym_6704 := aux_sym_5952.add (AuxNs5212.const 1)
  have d {w : P → ℕ} (hw : AuxNs5212 w) (A) :=
    (of_matrix_lem_61 al mm aux_sym_10673 (aux_lem_7863 hS hw) (aux_sym_7758 hS) (aux_sym_4872 hS) hw A (fun π => (z π).b) fun π => (z π).ξ).2
  have c1 := aux_lem_13726 al aux_sym_1403 tr mm (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS
  have c2 : AuxNs3956 V fun π τ => (((z π).c (x π).1).map τ.φ).delta τ.v (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ) :=
    tr.log (aux_sym_1403.mul (aux_sym_1403.mul (aux_sym_1403.mul (aux_sym_1403.mul (d (.const 2) fun π => ((z π).c (x π).1).A)
      (d (aux_lem_16163 hS) fun π => ((z π).c (x π).1).B)) (d (aux_lem_16650 hS) fun π => ((z π).c (x π).1).C))
      (d (aux_lem_33287 hS) fun π => ((z π).c (x π).1).D)) (d (aux_lem_25817 hS) fun π => ((z π).c (x π).1).E))
  have aux_sym_10146 : AuxNs3956 V fun π τ => aux_sym_358 τ.v (((z π).c (x π).1).map τ.φ).q :=
    tr.max tr.zero (tr.neg (tr.log (aux_sym_1403.atom (al.atom fun π => ((z π).c (x π).1).q))))
  have aux_sym_10046 := tr.smul (c := fun π => (x π).2.α) _ aux_sym_10146 ((AuxNs5212.const 1).aux_lem_20839 fun π =>
    abs_le.2 ⟨by linarith [(aux_le_lem_4874 (x π).2).1], (aux_le_lem_4874 _).2⟩) aux_sym_6704 fun π => ⟨by omega, _, aux_eq_lem_10390 _⟩
  have aux_sym_4544 := tr.smul (c := fun π => 3 * (x π).2.z) _ aux_sym_10146
    (((AuxNs5212.const 3).mul (aux_lem_7863 hS (.const 2))).aux_decl_221.aux_lem_20839 fun π => aux_sym_7790 _)
    ((aux_sym_6704.pow (.const 2)).mul aux_sym_6704.aux_decl_18) fun π => ⟨by positivity, aux_eq_lem_12099 _⟩
  have aux_sym_6327 := aux_lem_17181 al aux_sym_1403 tr (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS (fun π => (x π).2.m) aux_sym_6704
    fun π => aux_sym_2600 _
  exact tr.add (tr.add (aux_lem_21867 tr hS (tr.sub (tr.add (tr.max c1 (tr.sub h1 aux_sym_10046)) h2) h1)) aux_sym_4544)
    (aux_lem_25054 tr (tr.add c2 aux_sym_6327) (aux_sym_6470 hS).aux_decl_221 fun π => ⟨(S π).A, by simp⟩)

theorem aux_lem_25867 {J : P → ℕ} (aux_sym_5952 : AuxNs5212 J) : AuxNs3956 V fun π τ => ((z π).map τ.φ).iInfDef_3 (J π) τ.v :=
  have d := aux_lem_7863 hS (AuxNs5212.const 2)
  tr.min (aux_lem_21867 tr hS (aux_lem_19585 al aux_sym_1403 tr z hS (aux_sym_1141 hS)))
    (tr.inf (f := fun π τ x => ((z π).map τ.φ).aux_sym_2008 (J π) τ.v x)
      ((AuxNs1384.fin (aux_decl_35 hS)).aux_decl_100 ((AuxNs1384.fin (d.add (.const 1))).aux_decl_100
        (((AuxNs1384.fin d).aux_lem_54 (AuxNs1384.fin (aux_sym_5952.add (.const 1)))).aux_decl_100 (AuxNs1384.fin (aux_sym_5952.add (.const 2))))))
      fun _ _ ρ hρ x => aux_lem_31644 al aux_sym_1403 tr mm aux_sym_10673 (fun π => z (ρ π)) (hS.comp hρ) (aux_sym_5952.comp hρ) x)

end AuxNs2531

open AuxNs2531 in
theorem aux_sym_9986 : auxDef_5435 := fun al aux_sym_1403 tr mm aux_sym_10673 _ _ _ S z _ hS aux_sym_5952 =>
  tr.sub (tr.add
    (aux_lem_25054 tr (c := fun π => (S π).m * ((S π).m - 1) / 2) (aux_lem_25867 al aux_sym_1403 tr mm aux_sym_10673 z hS aux_sym_5952)
      (((aux_decl_176 hS).aux_decl_221.aux_lem_9962 ((aux_decl_176 hS).aux_decl_221.aux_lem_13128 (.const 1))).aux_lem_86 2)
      fun π => ⟨(S π).m.choose 2, by simp [Nat.cast_choose_two]⟩)
    (tr.log (of_matrix_lem_61 al mm aux_sym_10673 (aux_lem_7863 hS (aux_decl_176 hS)) (aux_sym_7758 hS) (aux_lem_21517 hS) (aux_decl_176 hS) (fun π => (z π).V) (fun π => (z π).b)
      fun π => (z π).aux_sym_444).1))
    (tr.log (of_matrix_lem_61 al mm aux_sym_10673 (aux_decl_35 hS) (aux_sym_7758 hS) (aux_lem_31549 hS) (.const 1) (fun π => (z π).V₁) (fun π => (z π).b)
      fun π => (z π).ξ₁).1)

end aux_sym_5167.aux_sym_7037
