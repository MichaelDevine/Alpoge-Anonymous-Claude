module

public import Foundations.Scheme.SchemeFilterFinset2

@[expose] public section

open Finset aux_sym_6343 aux_sym_360

namespace aux_sym_4249.AuxNs289

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

structure AuxNs377 (φ : aux_decl_822 K V → ℝ) (𝒲 : Set (aux_decl_822 K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (aux_sym_5630 (aux_sym_4629 f w.1.f)) ≤ w.2

noncomputable def lift (φ : aux_decl_822 K V → ℝ) (𝒲 : Set (aux_decl_822 K (V ⊕ J) × ℝ)) (U : aux_decl_822 K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) / w.2}

variable {φ : aux_decl_822 K V → ℝ} {𝒲 : Set (aux_decl_822 K (V ⊕ J) × ℝ)}

private lemma aux_sym_10358 (y : V ⊕ J → Unit) : (1 : aux_decl_822 K (V ⊕ J)).f y = 1 := rfl

private lemma aux_sym_1677 (S T : aux_decl_822 K (V ⊕ J)) : (S * T).f = aux_sym_6806 S.f T.f := rfl

theorem AuxNs377.small (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (U : aux_decl_822 K (V ⊕ J)) (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := aux_exists_lem_130 ((hU.mul (AuxNs451.aux_sym_169 w.1.f)).trans
    (AuxNs451.sub' (fun _ z => z.2) fun x => one_mul _)) f
  (h.aux_sym_81 hf).trans (hw.le w hm f')

theorem AuxNs377.aux_le_lem_82 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (U : aux_decl_822 K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.aux_lem_504
      (fun y => aux_sym_4629 f (aux_sym_6806 (fun x => if x = y then U.f y else 0) w.1.f))
      (fun x => by simp only [aux_sym_4629, aux_sym_6806]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y => hw.small h (aux_sym_5630 fun x => if x = y then U.f y else 0)
        (aux_eq_lem_16569 U.f y (1 : aux_decl_822 K (V ⊕ J)).f (fun _ => ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma aux_sym_192 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) {X : Type} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : AuxNs451 S (aux_sym_6806 U.f w.1.f)) (f : J → X → K) : φ (aux_sym_5630 (aux_sym_4629 f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := aux_exists_lem_130 hS f; (h.aux_sym_81 hf).trans (hw.aux_le_lem_82 h U hm f')

theorem AuxNs377.aux_lem_239 (hw : AuxNs377 φ 𝒲) (U : aux_decl_822 K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (aux_sym_5630 (aux_sym_4629 f (aux_sym_6806 U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

theorem AuxNs377.aux_sym_156 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) : AuxStruct2 (lift φ 𝒲) :=
  ⟨fun S T hST => hw.aux_lem_239 S fun w hm => aux_sym_192 hw h T hm (hST.mul (AuxNs451.aux_sym_169 _)),
    fun X _ F G => hw.aux_lem_239 _ fun w hm f => ((h.aux_sym_81 (AuxNs451.sub' (fun _ x => x) fun x => by
      simp [aux_sym_4629, aux_sym_6806, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.aux_le_lem_82 h (aux_sym_5630 F) hm f) (hw.aux_le_lem_82 h (aux_sym_5630 G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ => le_antisymm (hw.aux_lem_239 _ fun w hm f => by
      simp [show aux_sym_4629 f (aux_sym_6806 0 w.1.f) = 0 from funext fun _ => by simp [aux_sym_4629, aux_sym_6806], h.zero])
      (by simpa using (h.toAuxStruct2.aux_sym_189 _).trans
            (hw.aux_le_lem_82 h (aux_sym_5630 (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem AuxNs377.aux_lem_411 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.aux_lem_239 1 fun w hm f => (hw.small h 1 (AuxNs451.aux_sym_169 _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.aux_sym_95 _ (fun _ => ((), ())) (by
    simp [aux_sym_4629, aux_sym_6806, aux_sym_10358, show Fintype.card (1 : aux_decl_822 K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.aux_le_lem_82 h 1 hw.one fun _ _ => 1)

theorem AuxNs377.aux_le_lem_2380 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) {w} (hm : w ∈ 𝒲) (U : aux_decl_822 K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.aux_lem_239 _ fun w' hm' f => (aux_sym_192 hw h (1 * U) (hw.mul w hm w' hm')
    (AuxNs451.sub' (fun _ z => (((), z.1.2), z.1.1, z.2)) fun x => by simp only [aux_sym_6806, aux_sym_1677, aux_sym_10358]; ring)
    f).trans_eq (by dsimp only; ring)

theorem AuxNs377.aux_le_lem_5331 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (T : aux_decl_822 K V) (U : aux_decl_822 K (V ⊕ J)) :
    lift φ 𝒲 (aux_sym_5630 (aux_sym_4565 J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.aux_lem_239 _ fun w hm f => by
    obtain ⟨f', hf⟩ := aux_exists_lem_130 (S := aux_sym_6806 (aux_sym_5630 (aux_sym_4565 J T.f) * U).f w.1.f)
      (T := aux_sym_6806 (aux_sym_4565 J T.f) (aux_sym_6806 (1 * U).f w.1.f))
      (AuxNs451.sub' (fun _ z => (z.1.1, ((), z.1.2), z.2)) fun x => by
        simp only [aux_sym_6806, aux_sym_1677, aux_sym_10358, aux_sym_4565]; ring) f
    rw [sum_eq_lem_731] at hf
    exact (h.aux_sym_81 hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.aux_le_lem_82 h (1 * U) hm _)
      (h.toAuxStruct2.aux_sym_189 T)).trans_eq (mul_assoc ..).symm)

theorem AuxNs377.aux_le_lem_8184 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) (T : aux_decl_822 K V) (U : aux_decl_822 K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (aux_sym_5630 (aux_sym_4565 J T.f) * U) := by
  classical
  rcases (h.toAuxStruct2.aux_sym_189 T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.aux_sym_156 h).aux_sym_189 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 =>
    h0.ne' (show φ (aux_sym_5630 T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.aux_lem_239 _ fun w hm f => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s => if s.1 = t default then f j s.2 else 0
  rw [show aux_sym_6806 T.f (aux_sym_4629 f (aux_sym_6806 (1 * U).f w.1.f)) = aux_sym_4629 F (aux_sym_6806 (aux_sym_4565 J T.f) (aux_sym_6806 (1 * U).f w.1.f)) by
    rw [sum_eq_lem_731]; congr 2; ext j u; simp [F]]
  exact aux_sym_192 hw h _ hm (AuxNs451.sub' (fun _ z => ((z.1, z.2.1.2), z.2.2)) fun x => by
    simp only [aux_sym_6806, aux_sym_1677, aux_sym_10358, aux_sym_4565]; ring) F

theorem AuxNs377.aux_lem_27574 (hw : AuxNs377 φ 𝒲) (h : aux_sym_5458 φ) : ∃ φ' : aux_decl_822 K (V ⊕ J) → ℝ, aux_sym_5458 φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : aux_decl_822 K V, φ' (aux_sym_5630 (aux_sym_4565 J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.aux_sym_156 h).aux_sym_251 (hw.aux_lem_411 h)
    ((Set.range fun w : 𝒲 => (1, w.1.1, w.1.2, 1)) ∪
      Set.range (fun T => (φ T, 1, 1, aux_sym_5630 (aux_sym_4565 J T.f))) ∪
      Set.range fun T => (1, aux_sym_5630 (aux_sym_4565 J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.aux_le_lem_2380 h hm U
      · simpa using hw.aux_le_lem_8184 h T U
      · simpa using hw.aux_le_lem_5331 h T U)
  exact ⟨φ', h', fun w hm => by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T =>
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem aux_lem_19757 {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) :
    AuxNs451 (aux_sym_4565 J (aux_sym_4629 f W)) W := by
  classical
  refine ⟨fun u x y => Sum.elim (fun _ => if y = x then 1 else 0) (fun j => f j y) u, fun z => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v => z (.inl v))]
  · simp [Fintype.prod_sum_type, aux_sym_4565, aux_sym_4629]; rfl
  · intro a ha
    obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ => by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [aux_sym_6589]), zero_mul, zero_mul]

end aux_sym_4249.AuxNs289
