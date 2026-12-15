import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open _root_.Arithmetic2.MilnorWood.Order _root_.Arithmetic2.MilnorWood.CoreArithmeticNs52

private theorem linear_recurrence_eq_of_card_lem {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) = k) : τ = 1 := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; exact ⟨v, Finset.mem_univ _, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega)
  exact Equiv.ext fun v => (hinj (Finset.mem_univ (τ v)) (Finset.mem_univ v)
    (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl))).trans (Perm.one_apply v).symm

private theorem linear_recurrence_exists_of_card_lem {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) + 1 = k) : ∃ p q, p ≠ q ∧ τ = swap p q := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ : ∃ p, τ p ≠ p := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have hbij : Function.Bijective (Quot.mk (fun v w : Fin k => τ v = w)) := by
      refine ⟨fun v w hvw => ?_, Quot.mk_surjective⟩
      have hgen := Quot.eqvGen_exact hvw
      clear hvw
      induction hgen with
      | rel x y hxy => rw [← hxy, coeff_ne_zero_of_val_lem]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := Nat.card_eq_of_bijective _ hbij
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
    omega
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := Finset.univ.erase p)
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by
      obtain ⟨v, rfl⟩ := Quot.exists_rep c
      by_cases core_arithmetic_eq_lem_15176 : v = p
      · subst core_arithmetic_eq_lem_15176
        exact ⟨τ v, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩,
          Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl)⟩
      · exact ⟨v, Finset.mem_erase.2 ⟨core_arithmetic_eq_lem_15176, Finset.mem_univ _⟩, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [← Nat.card_eq_fintype_card]
      omega)
  have hfix : ∀ w, w ≠ p → τ w ≠ p → τ w = w := fun w hw h_step_hyp_22412 =>
    hinj (Finset.mem_erase.2 ⟨h_step_hyp_22412, Finset.mem_univ _⟩) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)
      (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := w) (b := τ w) rfl))
  have hq : τ (τ p) = p := by
    by_contra coeff_ne_zero_of_val_lem
    exact hp (τ.injective (hfix (τ p) hp coeff_ne_zero_of_val_lem))
  refine ⟨p, τ p, hp.symm, Equiv.ext fun w => ?_⟩
  by_cases hw₁ : w = p
  · subst hw₁
    rw [swap_apply_left]
  by_cases hw₂ : w = τ p
  · subst hw₂
    rw [hq, swap_apply_right]
  rw [swap_apply_of_ne_of_ne hw₁ hw₂]
  exact hfix w hw₁ fun h_step_hyp_22412 => hw₂ (τ.injective (h_step_hyp_22412.trans hq.symm))

private theorem linear_recurrence_eq_lem_16 {n : ℕ} (P : Finset (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ i ∈ P) : coreArithmeticDef_36 P = abs_sum_exists_of_deg_lem l := by
  unfold coreArithmeticDef_36
  congr 1
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _))
    ((List.pairwise_lt_finRange n).filter _) hl ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (hl.imp ne_of_lt)]
  intro a
  simp [hm]

private theorem core_arithmetic_eq_lem_20256 {n : ℕ} (l₁ l₂ : List (Fin n)) : abs_sum_exists_of_deg_lem (l₁ ++ l₂) = abs_sum_exists_of_deg_lem l₁ * abs_sum_exists_of_deg_lem l₂ := by
  simp [abs_sum_exists_of_deg_lem]

private theorem linear_recurrence_eq_lem_38 {n : ℕ} (P Q : Finset (Fin n)) (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    coreArithmeticDef_36 (P ∪ Q) = coreArithmeticDef_36 P * coreArithmeticDef_36 Q := by
  rw [linear_recurrence_eq_lem_16 (P ∪ Q) ((List.finRange n).filter (· ∈ P) ++ (List.finRange n).filter (· ∈ Q)),
    core_arithmetic_eq_lem_20256]
  · rfl
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange n).filter _, (List.pairwise_lt_finRange n).filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h a ha.2 b hb.2
  · intro i
    simp

private theorem linear_recurrence_eq_lem_316 {n : ℕ} : coreArithmeticDef_36 (∅ : Finset (Fin n)) = 1 := by
  exact linear_recurrence_eq_lem_16 ∅ [] List.Pairwise.nil (by simp)

private theorem linear_recurrence_eq_lem_696 {n : ℕ} (i : Fin n) : coreArithmeticDef_36 {i} = gen i := by
  rw [linear_recurrence_eq_lem_16 {i} [i] (List.pairwise_singleton _ _) (by simp)]
  simp [abs_sum_exists_of_deg_lem]

private def IsAbsExistsPred226 {k d : ℕ} (u : Plane k d) (β : ℂ) (a b h h' : ℝ) : Prop :=
  β.re ∈ Ioo a b ∧ β.im ∈ Ioo h h' ∧ ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t

private theorem abs_sum_le_of_matrix_lem_20 (F : Set ℝ) (hF : F.Finite) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ F, |y - x| < δ → y = x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hF.sdiff (t := {x})).isClosed.isOpen_compl x (by simp)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hball (by simpa [Real.dist_eq] using hyx) ⟨hy, coeff_ne_zero_of_val_lem⟩

private theorem linear_recurrence_eq_lem_562 {k d : ℕ} {u : Plane k d} {β : ℂ} {m n : ℕ} (hm : u.IsCardEventuallyPred2 β m)
    (hn : u.IsCardEventuallyPred2 β n) : m = n := by
  unfold Plane.IsCardEventuallyPred2 at hm hn
  obtain ⟨r, hr1, norm_le_lem_480⟩ := (hm.and hn).exists
  exact hr1.symm.trans norm_le_lem_480

private theorem linear_recurrence_eq_of_separable_lem_6 {k d : ℕ} (hC : IsLinearRecurrenceEventuallyPred4) (hk : 0 < k) (S : Frame k d) (u : Plane k d)
    {a b h : ℝ} (hadm : ConvexMeasureNs1540 u a b h) (h_supp_mem_hyp_54 : ∀ T : ℂ, ¬(u.F T).Separable → T.re ∈ Icc a b → h < T.im) :
    S.M u a b h = 1 := by
  obtain ⟨g, hg, hgh⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hreg : ∀ x ∈ Icc a b, ∀ t ≤ h, MatrixLinearNs2330 u x t := by
    intro x hx t ht
    by_contra hs
    exact absurd (h_supp_mem_hyp_54 ⟨x, t⟩ hs hx) (not_lt.2 ht)
  have h_step_hyp_32942 : ConvexMeasureNs1540 u a b g := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx g hgh⟩
  rw [(hC k d S u a b g hk h_step_hyp_32942).2.1 h hgh (fun x hx t ht => hreg x hx t ht.2)]
  exact hg a b h_step_hyp_32942

private theorem mvpoly_poly_card_exists_lem_18 {k d : ℕ} (u : Plane k d) (hfin : {T | ¬(u.F T).Separable}.Finite) (β : ℂ) :
    ∃ a b h h', IsAbsExistsPred226 u β a b h h' := by
  obtain ⟨δ₁, hδ₁, hg₁⟩ := abs_sum_le_of_matrix_lem_20 (Complex.re '' {T | ¬(u.F T).Separable}) (hfin.image _) β.re
  obtain ⟨δ₂, hδ₂, hg₂⟩ := abs_sum_le_of_matrix_lem_20 (Complex.im '' ({T | ¬(u.F T).Separable} ∩ {T | T.re = β.re}))
    ((hfin.inter_of_left _).image _) β.im
  refine ⟨β.re - δ₁ / 2, β.re + δ₁ / 2, β.im - δ₂ / 2, β.im + δ₂ / 2,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
  intro x hx t ht
  by_contra hs
  have hxr : x = β.re :=
    hg₁ x ⟨⟨x, t⟩, hs, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  rcases ht with coeff_ne_zero_of_val_lem | ⟨ht, htne⟩
  · exact coeff_ne_zero_of_val_lem hxr
  · exact htne (hg₂ t ⟨⟨x, t⟩, ⟨hs, hxr⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))

private theorem linear_recurrence_prop_lem_112 {k d : ℕ} {u : Plane k d} {β : ℂ} {a b h h' : ℝ} (hi : IsAbsExistsPred226 u β a b h h')
    {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc h h') (coeff_ne_zero_of_val_lem : t ≠ β.im) : MatrixLinearNs2330 u x t :=
  hi.2.2 x hx t (by
    by_cases hxr : x = β.re
    · exact Or.inr ⟨ht, coeff_ne_zero_of_val_lem⟩
    · exact Or.inl hxr)

private theorem linear_recurrence_prop_lem_196 {k d : ℕ} {u : Plane k d} {β : ℂ} {a b h h' : ℝ} (hi : IsAbsExistsPred226 u β a b h h')
    {c c' t : ℝ} (hc : c ∈ Icc a b) (hc' : c' ∈ Icc a b) (hcc : c ≤ c') (h_step_hyp_41694 : c ≠ β.re) (h_ne_zero_hyp_1406 : c' ≠ β.re)
    (ht : t ∈ Icc h h') (coeff_ne_zero_of_val_lem : t ≠ β.im) : ConvexMeasureNs1540 u c c' t :=
  ⟨hcc, fun s => ⟨hi.2.2 c hc s (Or.inl h_step_hyp_41694), hi.2.2 c' hc' s (Or.inl h_ne_zero_hyp_1406)⟩,
    fun x hx => linear_recurrence_prop_lem_112 (x := x) hi ⟨hc.1.trans hx.1, hx.2.trans hc'.2⟩ ht coeff_ne_zero_of_val_lem⟩

private theorem linear_recurrence_eq_lem_784 {k d : ℕ} (hC : IsLinearRecurrenceEventuallyPred4) (hk : 0 < k) (S : Frame k d) (u : Plane k d)
    {β : ℂ} {a b h h' a' b' g g' : ℝ} (hi : IsAbsExistsPred226 u β a b h h') (hi' : IsAbsExistsPred226 u β a' b' g g')
    (ha : a ≤ a') (hb : b' ≤ b) (hh : h ≤ g) (hh' : g' ≤ h') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a' b' g' * (S.M u a' b' g)⁻¹ := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith [hi.1.1, hi.1.2]⟩
  have hB : b ∈ Icc a b := ⟨by linarith [hi.1.1, hi.1.2], le_rfl⟩
  have hA' : a' ∈ Icc a b := ⟨ha, by linarith [hi'.1.1, hi'.1.2]⟩
  have hB' : b' ∈ Icc a b := ⟨by linarith [hi'.1.1, hi'.1.2], hb⟩
  have hg : g ∈ Icc h h' := ⟨hh, by linarith [hi'.2.1.1, hi'.2.1.2]⟩
  have hg' : g' ∈ Icc h h' := ⟨by linarith [hi'.2.1.1, hi'.2.1.2], hh'⟩
  have hv₁ : S.M u a b g = S.M u a b h :=
    (hC k d S u a b h hk (linear_recurrence_prop_lem_196 hi hA hB hA.2 hi.1.1.ne hi.1.2.ne'
      ⟨le_rfl, by linarith [hi.2.1.1, hi.2.1.2]⟩ hi.2.1.1.ne)).2.1 g hh
      (fun x hx t ht => linear_recurrence_prop_lem_112 hi hx ⟨ht.1, ht.2.trans hg.2⟩ (lt_of_le_of_lt ht.2 hi'.2.1.1).ne)
  have hv₂ : S.M u a b h' = S.M u a b g' :=
    (hC k d S u a b g' hk (linear_recurrence_prop_lem_196 hi hA hB hA.2 hi.1.1.ne hi.1.2.ne' hg'
      hi'.2.1.2.ne')).2.1 h' hh'
      (fun x hx t ht => linear_recurrence_prop_lem_112 hi hx ⟨hg'.1.trans ht.1, ht.2⟩ (lt_of_lt_of_le hi'.2.1.2 ht.1).ne')
  have hcomp : ∀ t ∈ Icc h h', t ≠ β.im → S.M u a b t = S.M u a' b' t := by
    intro t ht coeff_ne_zero_of_val_lem
    have hab' : a' ≤ b' := by linarith [hi'.1.1, hi'.1.2]
    have e₁ := (hC k d S u a a' t hk (linear_recurrence_prop_lem_196 hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht coeff_ne_zero_of_val_lem)).1 b'
      (linear_recurrence_prop_lem_196 hi hA' hB' hab' hi'.1.1.ne hi'.1.2.ne' ht coeff_ne_zero_of_val_lem)
    have e₂ := (hC k d S u a b' t hk (linear_recurrence_prop_lem_196 hi hA hB' (ha.trans hab') hi.1.1.ne hi'.1.2.ne' ht coeff_ne_zero_of_val_lem)).1 b
      (linear_recurrence_prop_lem_196 hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht coeff_ne_zero_of_val_lem)
    have o₁ : S.M u a a' t = 1 :=
      linear_recurrence_eq_of_separable_lem_6 hC hk S u (linear_recurrence_prop_lem_196 hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht coeff_ne_zero_of_val_lem)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hT.1, hT.2.trans hA'.2⟩ T.im
          (Or.inl (lt_of_le_of_lt hT.2 hi'.1.1).ne)) hs
    have o₂ : S.M u b' b t = 1 :=
      linear_recurrence_eq_of_separable_lem_6 hC hk S u (linear_recurrence_prop_lem_196 hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht coeff_ne_zero_of_val_lem)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hB'.1.trans hT.1, hT.2⟩ T.im
          (Or.inl (lt_of_lt_of_le hi'.1.2 hT.1).ne')) hs
    rw [e₂, e₁, o₁, o₂, one_mul, mul_one]
  rw [hv₂, ← hv₁, hcomp g hg hi'.2.1.1.ne, hcomp g' hg' hi'.2.1.2.ne']

private theorem linear_recurrence_eq_lem_826 {k d : ℕ} (hC : IsLinearRecurrenceEventuallyPred4) (hk : 0 < k) (S : Frame k d) (u : Plane k d)
    {β : ℂ} {a b h h' a₂ b₂ h₂ h₂' : ℝ} (hi₁ : IsAbsExistsPred226 u β a b h h') (hi₂ : IsAbsExistsPred226 u β a₂ b₂ h₂ h₂') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a₂ b₂ h₂' * (S.M u a₂ b₂ h₂)⁻¹ := by
  have hi₃ : IsAbsExistsPred226 u β (max a a₂) (min b b₂) (max h h₂) (min h' h₂') := by
    refine ⟨⟨max_lt hi₁.1.1 hi₂.1.1, lt_min hi₁.1.2 hi₂.1.2⟩, ⟨max_lt hi₁.2.1.1 hi₂.2.1.1,
      lt_min hi₁.2.1.2 hi₂.2.1.2⟩, fun x hx t ht => hi₁.2.2 x ⟨(le_max_left _ _).trans hx.1,
        hx.2.trans (min_le_left _ _)⟩ t ?_⟩
    rcases ht with coeff_ne_zero_of_val_lem | ⟨ht, htne⟩
    · exact Or.inl coeff_ne_zero_of_val_lem
    · exact Or.inr ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, htne⟩
  rw [linear_recurrence_eq_lem_784 hC hk S u hi₁ hi₃ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _),
    linear_recurrence_eq_lem_784 hC hk S u hi₂ hi₃ (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      (min_le_right _ _)]

private theorem linear_recurrence_prop_of_separable_abs_lem_2 {k d : ℕ} (hW : IsCombinatoricsGraphMemPred) (hC : IsLinearRecurrenceEventuallyPred4) (hk : 0 < k) (R : ArtinGaloisNs14 (d + 2))
    (S : Frame k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ¬(u.1.F (R.y u.poly_deriv_ne_zero_lem i)).Separable)
    (hε : ∀ i a b h h', IsAbsExistsPred226 u.1 (R.y u.poly_deriv_ne_zero_lem i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = matrix_lt_lem (ε i))
    (matrix_linear_le_lem_796 : ∀ β : ℂ, (∀ i, β ≠ R.y u.poly_deriv_ne_zero_lem i) → ∀ a b h h', IsAbsExistsPred226 u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b x h : ℝ} (hadm : ConvexMeasureNs1540 u.1 a b h) (hx : x ∈ Ioo a b)
    (hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → T.re = x) (v : Fin k) :
    S.M u.1 a b h v = combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have h_step_hyp_14134 : ∀ w, combinatoricsGraphDef_16 ε w 1 = w := fun w => (hW d (Fin k) ε w).2.1
  have h_step_hyp_56500 : ∀ w g g', combinatoricsGraphDef_16 ε w (g * g') = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε w g) g' :=
    fun w g g' => (((hW d (Fin k) ε w).2.2.2.2 g).1 g').1
  have h_step_hyp_15058 : ∀ w i, combinatoricsGraphDef_16 ε w (gen i) = matrix_lt_lem (ε i) w := fun w i => ((hW d (Fin k) ε w).2.2.2.1 i).1
  have hinj : Function.Injective (R.y u.poly_deriv_ne_zero_lem) := fun i j hij =>
    (R.sorted u.poly_deriv_ne_zero_lem).injective (by simp [hij])
  have hlt : ∀ i j, (R.y u.poly_deriv_ne_zero_lem i).re = (R.y u.poly_deriv_ne_zero_lem j).re → (R.y u.poly_deriv_ne_zero_lem i).im < (R.y u.poly_deriv_ne_zero_lem j).im →
      i < j := fun i j core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem =>
    (R.sorted u.poly_deriv_ne_zero_lem).lt_iff_lt.1 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩))
  have hmem : ∀ i (O : Set ℂ), i ∈ R.at u O ↔ R.y u.poly_deriv_ne_zero_lem i ∈ O := fun i O => by simp [ArtinGaloisNs14.at]
  have h_step_hyp_32562 : ∀ T : ℂ, MatrixLinearNs2330 u.1 T.re T.im ↔ (u.1.F T).Separable := fun T => by
    simp only [MatrixLinearNs2330, Complex.eta]
  have h_step_hyp_26842 : ∀ i, (R.y u.poly_deriv_ne_zero_lem i).re ∈ Ioo a b → (R.y u.poly_deriv_ne_zero_lem i).re = x :=
    fun i hi => hcol _ (witt_subspace_prop_of_mvpoly_poly_lem_138 i) (Ioo_subset_Icc_self hi)
  suffices H : ∀ n : ℕ, ∀ h : ℝ, ConvexMeasureNs1540 u.1 a b h →
      {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.ncard = n →
      ∀ v, S.M u.1 a b h v = combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ h hadm rfl v
  intro n
  induction n with
  | zero =>
    intro h hadm hn v
    have h_step_hyp_55236 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.Finite := hfin.subset fun T hT => hT.1
    have hemp := (Set.ncard_eq_zero h_step_hyp_55236).1 hn
    have hnot : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re = x → ¬T.im < h := fun T hT hx' core_arithmetic_eq_of_has_deriv_lem => by
      have : T ∈ {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} := ⟨hT, hx', core_arithmetic_eq_of_has_deriv_lem⟩
      rw [hemp] at this
      exact this
    have h_supp_mem_hyp_54 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → h < T.im := by
      intro T hT core_arithmetic_eq_of_has_deriv_lem_2
      have hx' := hcol T hT core_arithmetic_eq_of_has_deriv_lem_2
      rcases lt_trichotomy T.im h with hl | he | hg
      · exact absurd hl (hnot T hT hx')
      · have hr := hadm.2.2 T.re core_arithmetic_eq_of_has_deriv_lem_2
        rw [← he, h_step_hyp_32562] at hr
        exact absurd hr hT
      · exact hg
    rw [linear_recurrence_eq_of_separable_lem_6 hC hk S u.1 hadm h_supp_mem_hyp_54]
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [hmem, Finset.notMem_empty, iff_false, mem_ofPred_eq, not_and]
      exact fun hi => hnot _ (witt_subspace_prop_of_mvpoly_poly_lem_138 i) (h_step_hyp_26842 i hi)
    rw [hP, linear_recurrence_eq_lem_316, h_step_hyp_14134]
    rfl
  | succ n ih =>
    intro h hadm hn v
    set C := {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} with h_step_hyp_33144
    have h_step_hyp_55236 : C.Finite := hfin.subset fun T hT => hT.1
    have h_ne_hyp_66 : C.Nonempty := by
      rw [← Set.ncard_pos h_step_hyp_55236, hn]
      omega
    obtain ⟨β, h_mem_hyp_2916, h_step_hyp_34546⟩ := h_step_hyp_55236.toFinset.exists_max_image Complex.im (by simpa using h_ne_hyp_66)
    rw [Set.Finite.mem_toFinset] at h_mem_hyp_2916
    have h_le_hyp_12200 : ∀ T ∈ C, T.im ≤ β.im := fun T hT => h_step_hyp_34546 T (by simpa using hT)
    obtain ⟨h_step_hyp_48522, h_step_hyp_57436, h_step_hyp_57952⟩ := h_mem_hyp_2916
    obtain ⟨δ, hδ, val_fld_2332⟩ := abs_sum_le_of_matrix_lem_20 (Complex.im '' {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x})
      ((hfin.subset fun T hT => hT.1).image _) β.im
    set g := β.im - δ / 2 with hg
    have h_lt_hyp_672 : g < β.im := by linarith
    have hbelow : ∀ T ∈ C, T ≠ β → T.im < g := by
      intro T hT coeff_ne_zero_of_val_lem
      by_contra IsSumExistsPred28
      push Not at IsSumExistsPred28
      have hle := h_le_hyp_12200 T hT
      have heq : T.im = β.im := val_fld_2332 _ ⟨T, ⟨hT.1, hT.2.1⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      exact coeff_ne_zero_of_val_lem (Complex.ext (by rw [hT.2.1, h_step_hyp_57436]) heq)
    have hiso : IsAbsExistsPred226 u.1 β a b g h := by
      refine ⟨by rw [h_step_hyp_57436]; exact hx, ⟨h_lt_hyp_672, h_step_hyp_57952⟩, fun x' hx' t ht => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', t⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', t⟩ hs' hx'
      rcases ht with ht | ⟨⟨core_arithmetic_eq_lem_3266, h_step_hyp_7972⟩, h_step_hyp_60990⟩
      · exact ht (hxx.trans h_step_hyp_57436.symm)
      · rcases h_step_hyp_7972.lt_or_eq with h_step_hyp_7972 | h_step_hyp_7972
        · have h_lt_hyp_1882 : (⟨x', t⟩ : ℂ) ∈ C := ⟨hs', hxx, h_step_hyp_7972⟩
          have := hbelow _ h_lt_hyp_1882 (fun he => h_step_hyp_60990 (by rw [← he]; rfl))
          exact absurd core_arithmetic_eq_lem_3266 (not_le.2 this)
        · subst h_step_hyp_7972
          exact hs (hadm.2.2 x' hx')
    have h_step_hyp_7432 : ConvexMeasureNs1540 u.1 a b g := by
      refine ⟨hadm.1, hadm.2.1, fun x' hx' => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', g⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', g⟩ hs' hx'
      have := val_fld_2332 g ⟨⟨x', g⟩, ⟨hs', hxx⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      linarith
    have h_mem_hyp_1704 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g} = C \ {β} := by
      ext T
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, h_step_hyp_33144]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, by linarith⟩, fun he => by rw [he] at h3; linarith⟩
      · rintro ⟨hT, coeff_ne_zero_of_val_lem⟩
        exact ⟨hT.1, hT.2.1, hbelow T hT coeff_ne_zero_of_val_lem⟩
    have hng : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g}.ncard = n := by
      rw [h_mem_hyp_1704, Set.ncard_sdiff_singleton_of_mem (show β ∈ C from ⟨h_step_hyp_48522, h_step_hyp_57436, h_step_hyp_57952⟩), hn]
      simp
    have h_eq_hyp_9832 := ih g h_step_hyp_7432 hng
    have h_step_hyp_33772 : S.M u.1 a b h = (S.M u.1 a b h * (S.M u.1 a b g)⁻¹) * S.M u.1 a b g :=
      (inv_mul_cancel_right _ _).symm
    have hsplit : ∀ j, R.y u.poly_deriv_ne_zero_lem j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} ↔
        R.y u.poly_deriv_ne_zero_lem j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < g} ∨ R.y u.poly_deriv_ne_zero_lem j = β := by
      intro j
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩
        by_cases hj : R.y u.poly_deriv_ne_zero_lem j = β
        · exact Or.inr hj
        · exact Or.inl ⟨core_arithmetic_eq_of_has_deriv_lem_2, hbelow _ ⟨witt_subspace_prop_of_mvpoly_poly_lem_138 j, h_step_hyp_26842 j core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ hj⟩
      · rintro (⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ | hj)
        · exact ⟨core_arithmetic_eq_of_has_deriv_lem_2, by linarith⟩
        · rw [hj, h_step_hyp_57436]
          exact ⟨hx, h_step_hyp_57952⟩
    by_cases h_exists_hyp_174 : ∃ i, β = R.y u.poly_deriv_ne_zero_lem i
    · obtain ⟨i, hi⟩ := h_exists_hyp_174
      have hτ := hε i a b g h (hi ▸ hiso)
      have h_step_hyp_40060 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
          R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} ∪ {i} := by
        ext j
        rw [Finset.mem_union, Finset.mem_singleton, hmem, hmem, hsplit, hi]
        exact or_congr Iff.rfl hinj.eq_iff
      have h_step_hyp_30152 : ∀ p ∈ R.at u {T | T.re ∈ Ioo a b ∧ T.im < g}, ∀ q ∈ ({i} : Finset (Fin (d + 2))), p < q := by
        intro p hp q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        rw [hmem] at hp
        apply hlt
        · rw [h_step_hyp_26842 p hp.1, ← hi, h_step_hyp_57436]
        · rw [← hi]
          linarith [hp.2]
      rw [h_step_hyp_33772, Perm.mul_apply, hτ, h_eq_hyp_9832, h_step_hyp_40060, linear_recurrence_eq_lem_38 _ _ h_step_hyp_30152, linear_recurrence_eq_lem_696, h_step_hyp_56500, h_step_hyp_15058]
    · push Not at h_exists_hyp_174
      have hτ := matrix_linear_le_lem_796 β h_exists_hyp_174 a b g h hiso
      have h_step_hyp_40060 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} := by
        ext j
        rw [hmem, hmem, hsplit]
        exact or_iff_left (fun hj => h_exists_hyp_174 j hj.symm)
      rw [h_step_hyp_33772, hτ, one_mul, h_eq_hyp_9832, h_step_hyp_40060]

private theorem linear_recurrence_prop_of_separable_abs_lem_4 {k d : ℕ} (hW : IsCombinatoricsGraphMemPred) (hC : IsLinearRecurrenceEventuallyPred4) (hk : 0 < k) (R : ArtinGaloisNs14 (d + 2))
    (S : Frame k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ¬(u.1.F (R.y u.poly_deriv_ne_zero_lem i)).Separable)
    (hε : ∀ i a b h h', IsAbsExistsPred226 u.1 (R.y u.poly_deriv_ne_zero_lem i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = matrix_lt_lem (ε i))
    (matrix_linear_le_lem_796 : ∀ β : ℂ, (∀ i, β ≠ R.y u.poly_deriv_ne_zero_lem i) → ∀ a b h h', IsAbsExistsPred226 u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b h : ℝ} (hadm : ConvexMeasureNs1540 u.1 a b h) (v : Fin k) :
    S.M u.1 a b h v = combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have mvpoly_poly_submodule_exists_lem_6 : ∀ T : ℂ, ¬(u.1.F T).Separable → ∀ x t : ℝ, x = T.re → t = T.im → ¬MatrixLinearNs2330 u.1 x t := by
    rintro T hT x t rfl rfl hr
    exact hT (by simpa [MatrixLinearNs2330] using hr)
  have h_step_hyp_38460 : ∀ b : ℝ, {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Finite := fun b =>
    (hfin.image Complex.re).subset (by rintro x ⟨-, T, hT, rfl⟩; exact ⟨T, hT, rfl⟩)
  suffices H : ∀ n : ℕ, ∀ b, ConvexMeasureNs1540 u.1 a b h →
      {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.ncard = n →
      ∀ v, S.M u.1 a b h v = combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ b hadm rfl v
  intro n
  induction n with
  | zero =>
    intro b hadm hn v
    have hempty := (Set.ncard_eq_zero (h_step_hyp_38460 b)).1 hn
    have hnone : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∉ Ioo a b := fun T hT hx =>
      (Set.eq_empty_iff_forall_notMem.1 hempty) T.re ⟨hx, T, hT, rfl⟩
    have hM : S.M u.1 a b h = 1 := by
      apply linear_recurrence_eq_of_separable_lem_6 hC hk S u.1 hadm
      intro T hT hx
      exfalso
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact mvpoly_poly_submodule_exists_lem_6 T hT a T.im h1 rfl (hadm.2.1 T.im).1
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact mvpoly_poly_submodule_exists_lem_6 T hT b T.im h2.symm rfl (hadm.2.1 T.im).2
      exact hnone T hT ⟨h1, h2⟩
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [ArtinGaloisNs14.at, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        mem_ofPred_eq]
      exact fun hi => hnone _ (witt_subspace_prop_of_mvpoly_poly_lem_138 i) hi.1
    rw [hM, hP, linear_recurrence_eq_lem_316, (hW d (Fin k) ε v).2.1]
    rfl
  | succ n ih =>
    intro b hadm hn v
    have coeff_ne_zero_of_val_lem : {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, h_step_hyp_58126, h_step_hyp_7774⟩ := Set.exists_max_image _ id (h_step_hyp_38460 b) coeff_ne_zero_of_val_lem
    have hxab : x ∈ Ioo a b := h_step_hyp_58126.1
    obtain ⟨δ, hδ, val_fld_2332⟩ := abs_sum_le_of_matrix_lem_20 (Complex.re '' {T | ¬(u.1.F T).Separable}) (hfin.image _) x
    set c := x - min δ (x - a) / 2 with hc
    have hm1 := min_le_left δ (x - a)
    have matrix_linear_eq_zero_lem_508 := min_le_right δ (x - a)
    have prop_fld_212 : 0 < min δ (x - a) := lt_min hδ (by linarith [hxab.1])
    have hac : a < c := by linarith
    have hcx : c < x := by linarith
    have h_step_hyp_11546 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ≠ c := by
      intro T hT he
      have := val_fld_2332 T.re ⟨T, hT, rfl⟩ (by rw [he, abs_lt]; constructor <;> linarith)
      linarith
    have h_step_hyp_27916 : ∀ t, MatrixLinearNs2330 u.1 c t := fun t => by
      by_contra hr
      exact h_step_hyp_11546 ⟨c, t⟩ hr rfl
    have hadm₁ : ConvexMeasureNs1540 u.1 a c h := ⟨hac.le, fun t => ⟨(hadm.2.1 t).1, h_step_hyp_27916 t⟩,
      fun x' hx' => hadm.2.2 x' ⟨hx'.1, hx'.2.trans (hcx.le.trans hxab.2.le)⟩⟩
    have hadm₂ : ConvexMeasureNs1540 u.1 c b h := ⟨(hcx.trans hxab.2).le, fun t => ⟨h_step_hyp_27916 t, (hadm.2.1 t).2⟩,
      fun x' hx' => hadm.2.2 x' ⟨hac.le.trans hx'.1, hx'.2⟩⟩
    have hcomp : S.M u.1 a b h = S.M u.1 c b h * S.M u.1 a c h :=
      (hC k (d + 2) S u.1 a c h hk hadm₁).1 b hadm₂
    have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc c b → T.re = x := by
      intro T hT core_arithmetic_eq_of_has_deriv_lem_2
      have h_norm_abs_le_hyp : T.re ≠ b := fun he => mvpoly_poly_submodule_exists_lem_6 T hT b T.im he.symm rfl (hadm.2.1 T.im).2
      have hle : T.re ≤ x := h_step_hyp_7774 _ ⟨⟨hac.trans_le core_arithmetic_eq_of_has_deriv_lem_2.1, lt_of_le_of_ne core_arithmetic_eq_of_has_deriv_lem_2.2 h_norm_abs_le_hyp⟩, T, hT, rfl⟩
      exact val_fld_2332 T.re ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [core_arithmetic_eq_of_has_deriv_lem_2.1])
    have h_closed_hyp_32 : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} =
        {x' | x' ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} \ {x} := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_Ioo]
      constructor
      · rintro ⟨hy, hT⟩
        exact ⟨⟨⟨hy.1, by linarith [hxab.2]⟩, hT⟩, by linarith⟩
      · rintro ⟨⟨hy, T, hT, rfl⟩, coeff_ne_zero_of_val_lem⟩
        refine ⟨⟨hy.1, ?_⟩, T, hT, rfl⟩
        by_contra h_mem_hyp_4048
        replace h_mem_hyp_4048 := not_lt.1 h_mem_hyp_4048
        have hle : T.re ≤ x := h_step_hyp_7774 _ ⟨hy, T, hT, rfl⟩
        exact coeff_ne_zero_of_val_lem (val_fld_2332 _ ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith))
    have hnc : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'}.ncard = n := by
      rw [h_closed_hyp_32, Set.ncard_sdiff_singleton_of_mem h_step_hyp_58126, hn]
      rfl
    have hsplit : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
        R.at u {T | T.re ∈ Ioo a c ∧ T.im < h} ∪ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h} := by
      ext i
      simp only [ArtinGaloisNs14.at, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
        mem_Ioo]
      have coeff_ne_zero_of_val_lem := h_step_hyp_11546 _ (witt_subspace_prop_of_mvpoly_poly_lem_138 i)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h4 | h4
        · exact Or.inl ⟨⟨h1, h4⟩, h3⟩
        · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, h2.trans (hcx.trans hxab.2)⟩, h3⟩
        · exact ⟨⟨hac.trans h1, h2⟩, h3⟩
    have hlt : ∀ p ∈ R.at u {T | T.re ∈ Ioo a c ∧ T.im < h}, ∀ q ∈ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h},
        p < q := by
      intro p hp q hq
      simp only [ArtinGaloisNs14.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo] at hp hq
      apply (R.sorted u.poly_deriv_ne_zero_lem).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hp.1.2.trans hq.1.1))
    rw [hcomp, Perm.mul_apply, ih c hadm₁ hnc v,
      linear_recurrence_prop_of_separable_abs_lem_2 hW hC hk R S u ε witt_subspace_prop_of_mvpoly_poly_lem_138 hε matrix_linear_le_lem_796 hfin hadm₂ ⟨hcx, hxab.2⟩ hcol, hsplit, linear_recurrence_eq_lem_38 _ _ hlt,
      (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1]

theorem linear_recurrence_eq_lem_334 : IsCoreArithmeticEqPred104 := by
  intro hP hPl hC hO k d R S u hk
  have hW : IsCombinatoricsGraphMemPred := hP.sum_eq_lem_1714
  have hU := (hPl k (d + 2) hk).2.2 u.1
  have hfin : {T | ¬(u.1.F T).Separable}.Finite := hU.2.1
  have hsep : ∀ β, (u.1.F β).Separable → u.1.IsCardEventuallyPred2 β k := hU.2.2.2.1
  have mvpoly_poly_tot_deg_le_lem_206 : coeff_le_lem_2 u.1.2 = ∏ i, (Polynomial.X - Polynomial.C (R.y u.poly_deriv_ne_zero_lem i)) := R.prod u.poly_deriv_ne_zero_lem
  have h_step_hyp_6248 : ∀ i, (coeff_le_lem_2 u.1.2).rootMultiplicity (R.y u.poly_deriv_ne_zero_lem i) = 1 := by
    intro i
    have hr : (coeff_le_lem_2 u.1.2).IsRoot (R.y u.poly_deriv_ne_zero_lem i) := by
      rw [mvpoly_poly_tot_deg_le_lem_206, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h1 := (Polynomial.rootMultiplicity_pos u.2.2.ne_zero).2 hr
    have h2 := Polynomial.rootMultiplicity_le_one_of_separable u.2.2 (R.y u.poly_deriv_ne_zero_lem i)
    omega
  have h_step_hyp_30134 : ∀ β : ℂ, (∀ i, β ≠ R.y u.poly_deriv_ne_zero_lem i) → (coeff_le_lem_2 u.1.2).rootMultiplicity β = 0 := by
    intro β hβ
    apply Polynomial.rootMultiplicity_eq_zero
    rw [mvpoly_poly_tot_deg_le_lem_206, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_eq_zero] using hβ i
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ¬(u.1.F (R.y u.poly_deriv_ne_zero_lem i)).Separable := by
    intro i hs
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.poly_deriv_ne_zero_lem i)
    have := linear_recurrence_eq_lem_562 hn (hsep _ hs)
    rw [h_step_hyp_6248 i] at hsum
    omega
  have hnon : ∀ β : ℂ, (∀ i, β ≠ R.y u.poly_deriv_ne_zero_lem i) → u.1.IsCardEventuallyPred2 β k := by
    intro β hβ
    by_cases hs : (u.1.F β).Separable
    · exact hsep β hs
    · obtain ⟨n, hn, hsum⟩ := u.2.1 β
      rw [h_step_hyp_30134 β hβ] at hsum
      simpa [← hsum] using hn
  have h_step_hyp_47926 : ∀ β a b h h', IsAbsExistsPred226 u.1 β a b h h' →
      u.1.IsCardEventuallyPred2 β (Nat.card (Quot fun v w => (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) v = w)) :=
    fun β a b h h' hi => (hO k (d + 2) S u.1 a b h h' β hk hi.1 hi.2.1 hi.2.2).1
  have matrix_linear_le_lem_796 : ∀ β : ℂ, (∀ i, β ≠ R.y u.poly_deriv_ne_zero_lem i) → ∀ a b h h', IsAbsExistsPred226 u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1 := fun β hβ a b h h' hi =>
    linear_recurrence_eq_of_card_lem _ (linear_recurrence_eq_lem_562 (h_step_hyp_47926 β a b h h' hi) (hnon β hβ))
  have h_eq_hyp_322 : ∀ i, ∃ e : Sym2 (Fin k), ¬e.IsDiag ∧ ∀ a b h h', IsAbsExistsPred226 u.1 (R.y u.poly_deriv_ne_zero_lem i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = matrix_lt_lem e := by
    intro i
    obtain ⟨a, b, h, h', hi⟩ := mvpoly_poly_card_exists_lem_18 u.1 hfin (R.y u.poly_deriv_ne_zero_lem i)
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.poly_deriv_ne_zero_lem i)
    rw [h_step_hyp_6248 i] at hsum
    have hc := linear_recurrence_eq_lem_562 (h_step_hyp_47926 _ a b h h' hi) hn
    obtain ⟨p, q, hpq, hτ⟩ :=
      linear_recurrence_exists_of_card_lem (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) (by omega)
    refine ⟨s(p, q), by simpa using hpq, fun a₂ b₂ h₂ h₂' hi₂ => ?_⟩
    rw [← linear_recurrence_eq_lem_826 hC hk S u.1 hi hi₂, hτ]
    rfl
  choose ε hdiag hε using h_eq_hyp_322
  refine ⟨ε, ⟨hdiag, ?_⟩, witt_subspace_prop_of_mvpoly_poly_lem_138, fun a b h v hadm => linear_recurrence_prop_of_separable_abs_lem_4 hW hC hk R S u ε witt_subspace_prop_of_mvpoly_poly_lem_138 hε matrix_linear_le_lem_796 hfin hadm v⟩
  have core_arithmetic_prop_lem_2620 : ∀ᶠ a : ℝ in atTop, ∀ i, |(R.y u.poly_deriv_ne_zero_lem i).re| < a ∧ (R.y u.poly_deriv_ne_zero_lem i).im < a :=
    eventually_all.2 fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  obtain ⟨a, ⟨hadm, hcyc⟩, core_arithmetic_eq_lem_7230⟩ := ((S.top u.1).and core_arithmetic_prop_lem_2620).exists
  have hM : ∀ v, S.M u.1 (-a) a a v = combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 Finset.univ) := by
    intro v
    rw [linear_recurrence_prop_of_separable_abs_lem_4 hW hC hk R S u ε witt_subspace_prop_of_mvpoly_poly_lem_138 hε matrix_linear_le_lem_796 hfin hadm v]
    congr 2
    ext i
    have := core_arithmetic_eq_lem_7230 i
    simp only [ArtinGaloisNs14.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo, iff_true]
    exact ⟨abs_lt.1 this.1, this.2⟩
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (n : ℕ) v, combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 Finset.univ ^ n) = (S.M u.1 (-a) a a ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simpa using (hW d (Fin k) ε v).2.1
    | succ n ih =>
      intro v
      rw [pow_succ, (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1, ih, ← hM, pow_succ', Perm.mul_apply]
  intro v w
  obtain ⟨n, -, hn⟩ := (hcyc v w).exists_pow_eq'
  exact ⟨n, by rw [deriv_coeff_nat_deg_le_lem_6, hn]⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
