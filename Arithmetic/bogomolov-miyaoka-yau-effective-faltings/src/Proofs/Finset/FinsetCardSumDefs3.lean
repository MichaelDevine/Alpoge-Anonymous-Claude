module

public import Foundations.Scheme.SchemeFilterFinset

@[expose] public section

open Finset aux_sym_6343 aux_sym_360

namespace aux_sym_4249.AuxNs289

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure AuxNs377 (φ : aux_decl_822 K V → ℝ) (𝒲 : Set (aux_decl_822 K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (aux_sym_5630 (aux_sym_4629 f w.1.f)) ≤ w.2

noncomputable def lift (φ : aux_decl_822 K V → ℝ) (𝒲 : Set (aux_decl_822 K (V ⊕ J) × ℝ)) (U : aux_decl_822 K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) / w.2}

variable {φ : aux_decl_822 K V → ℝ} {𝒲 : Set (aux_decl_822 K (V ⊕ J) × ℝ)}

theorem AuxNs377.small (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (U : aux_decl_822 K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := aux_exists_lem_130 ((hU.mul (AuxNs451.aux_sym_169 w.1.f)).trans (AuxNs451.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.aux_sym_81 hf).trans (hw.le w hm f')

theorem AuxNs377.aux_le_lem_82 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (U : aux_decl_822 K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.aux_lem_504 (fun y => aux_sym_4629 f (aux_sym_6806 (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (aux_sym_5630 fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [aux_sym_4629, aux_sym_6806]
    rw [sum_comm]
    simp
  · convert aux_eq_lem_16569 U.f y (1 : aux_decl_822 K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem AuxNs377.aux_lem_239 (hw : AuxNs377 φ 𝒲) (U : aux_decl_822 K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem AuxNs377.aux_sym_156 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) : AuxStruct2 (lift φ 𝒲) where
  mono S T H := hw.aux_lem_239 _ fun w hm f => by
    obtain ⟨f', hf⟩ := aux_exists_lem_130 (H.mul (AuxNs451.aux_sym_169 w.1.f)) f
    exact (h.aux_sym_81 hf).trans (hw.aux_le_lem_82 h T hm f')
  add X _ F G := hw.aux_lem_239 _ fun w hm f => by
    have : aux_sym_4629 f (aux_sym_6806 (F + G) w.1.f) = aux_sym_4629 f (aux_sym_6806 F w.1.f) + aux_sym_4629 f (aux_sym_6806 G w.1.f) :=
      funext fun x => by simp [aux_sym_4629, aux_sym_6806, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (aux_sym_5630 t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.aux_le_lem_82 h (aux_sym_5630 F) hm f, hw.aux_le_lem_82 h (aux_sym_5630 G) hm f]
  zero X _ := by
    refine le_antisymm (hw.aux_lem_239 _ fun w hm f => ?_) ?_
    · have : aux_sym_4629 f (aux_sym_6806 (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [aux_sym_4629, aux_sym_6806]
      exact le_trans (le_of_eq (congrArg (fun t => φ (aux_sym_5630 t)) this)) (by simp [h.zero])
    · simpa using (h.aux_sym_189 _).trans (hw.aux_le_lem_82 h _ hw.one 0)

theorem AuxNs377.aux_lem_411 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.aux_lem_239 _ fun w hm f => by simpa using hw.small h 1 (AuxNs451.aux_sym_169 _) hm f) ?_
  have := hw.aux_le_lem_82 h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.aux_sym_95 _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem AuxNs377.aux_le_lem_2380 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) {w} (hm : w ∈ 𝒲) (U : aux_decl_822 K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.aux_lem_239 _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := aux_exists_lem_130 (S := aux_sym_6806 (aux_sym_6806 w.1.f U.f) w'.1.f)
    (T := aux_sym_6806 (aux_sym_6806 (1 : aux_decl_822 K (V ⊕ J)).f U.f) (aux_sym_6806 w.1.f w'.1.f))
    (AuxNs451.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.aux_sym_81 hf).trans ((hw.aux_le_lem_82 h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem AuxNs377.aux_le_lem_5331 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (T : aux_decl_822 K V) (U : aux_decl_822 K (V ⊕ J)) :
    lift φ 𝒲 (aux_sym_5630 (aux_sym_4565 J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.aux_lem_239 _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := aux_exists_lem_130 (T := aux_sym_6806 (aux_sym_4565 J T.f) (aux_sym_6806 (1 * U).f w.1.f)) (S := aux_sym_6806 (aux_sym_6806 (aux_sym_4565 J T.f) U.f) w.1.f)
    (AuxNs451.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.aux_sym_81 hf).trans ?_
  rw [sum_eq_lem_731, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.aux_le_lem_82 h _ hm _) (h.aux_sym_189 _)

theorem AuxNs377.aux_le_lem_8184 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (T : aux_decl_822 K V) (U : aux_decl_822 K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (aux_sym_5630 (aux_sym_4565 J T.f) * U) := by
  classical
  rcases (h.aux_sym_189 T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.aux_sym_156 h).aux_sym_189 _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (aux_sym_5630 t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.aux_lem_239 _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := aux_exists_lem_130 (S := aux_sym_6806 (aux_sym_4565 J T.f) (aux_sym_6806 (1 * U).f w.1.f)) (T := aux_sym_6806 (aux_sym_6806 (aux_sym_4565 J T.f) U.f) w.1.f)
    (AuxNs451.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.aux_sym_81 hf).trans (hw.aux_le_lem_82 h (aux_sym_5630 (aux_sym_4565 J T.f) * U) hm f')
  rw [sum_eq_lem_731, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem AuxNs377.aux_lem_27574 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) : ∃ φ' : aux_decl_822 K (V ⊕ J) → ℝ, aux_sym_5458 φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : aux_decl_822 K V, φ' (aux_sym_5630 (aux_sym_4565 J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.aux_sym_156 h).aux_sym_251 (hw.aux_lem_411 h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : aux_decl_822 K V, r = (φ T, 1, 1, aux_sym_5630 (aux_sym_4565 J T.f)) ∨
      r = (1, aux_sym_5630 (aux_sym_4565 J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.aux_le_lem_2380 h hm U, hw.aux_le_lem_8184 h T U, hw.aux_le_lem_5331 h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem aux_lem_19757 {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : AuxNs451 (aux_sym_4565 J (aux_sym_4629 f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right aux_sym_6589), zero_mul]

end aux_sym_4249.AuxNs289
