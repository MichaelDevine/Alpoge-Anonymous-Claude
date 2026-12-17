import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

namespace FinrankSubmoduleNs12

private noncomputable def auxDef_4611 (P : aux_sym_9762 k F) (n : ℤ) (α : aux_sym_9762 k F → F) : k :=
  P.val (P.aux_sym_350 ^ n * α P)

private noncomputable def auxDef_5748 (P : aux_sym_9762 k F) (n : ℤ) : aux_sym_9762 k F → F :=
  fun Q => if Q = P then P.aux_sym_350 ^ n else 0

private theorem aux_iff_lem_1510 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {E : AuxNs84 k F}
    {α : aux_sym_9762 k F → F} : α ∈ submoduleDef_21 E ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(E P)) (α P) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact P.aux_sym_10205 _
    | add x y _ _ hx hy => intro P; exact hA k F P _ _ _ (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      have h := P.aux_sym_1014 hM (P.aux_sym_1816 hC c) (hx P)
      simp only [zero_add] at h
      simpa only [Pi.smul_apply, Algebra.smul_def] using h
  · intro h
    exact Submodule.subset_span h

private theorem aux_le_lem_257 {D E : AuxNs84 k F} (h : D ≤ E) : submoduleDef_21 D ≤ submoduleDef_21 E :=
  Submodule.span_mono fun _ hα P => P.aux_lem_27824 (neg_le_neg (h P)) (hα P)

omit [AuxNs699 k F] in
private theorem aux_iff_lem_548 {g : aux_sym_9762 k F → F} : g ∈ aux_decl_431 k F ↔ ∃ f : F, g = fun _ => f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem aux_iff_lem_296 (hI : auxDef_4706) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    {E : AuxNs84 k F} {f : F} : f ∈ aux_sym_2217 k E ↔ (fun _ : aux_sym_9762 k F => f) ∈ submoduleDef_21 E := by
  rw [hI k F, aux_iff_lem_1510 hM hA hC]

private theorem aux_iff_lem_166 (hM : auxDef_6758) (hP : auxDef_7035) (P : aux_sym_9762 k F)
    {m n : ℤ} {x : F} : P.aux_decl_218 m (P.aux_sym_350 ^ n * x) ↔ P.aux_decl_218 (m - n) x := by
  by_cases hx : x = 0
  · simp [hx, aux_sym_9762.aux_decl_218]
  have ht := P.aux_ne_zero_lem_266 hP
  have aux_sym_8036 : P.aux_sym_350 ^ n * x ≠ 0 := mul_ne_zero (zpow_ne_zero n ht) hx
  rw [P.aux_iff_lem_967 aux_sym_8036, P.aux_iff_lem_967 hx, hM k F P _ _ (zpow_ne_zero n ht) hx, P.aux_eq_lem_11419 hM ht,
    P.aux_eq_lem_12895 hP]
  omega

private theorem alg_hom_eq_lem_236 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121)
    (P : aux_sym_9762 k F) {x y : F} (hx : P.aux_decl_218 0 x) (hy : P.aux_decl_218 0 y) (c : k) :
    P.val (x - algebraMap k F c * y) = P.val x - c * P.val y := by
  apply P.aux_lem_611 hM hA hC hV
  have h : x - algebraMap k F c * y - algebraMap k F (P.val x - c * P.val y) =
      (x - algebraMap k F (P.val x)) - algebraMap k F c * (y - algebraMap k F (P.val y)) := by
    rw [map_sub, map_mul]
    ring
  rw [h]
  refine P.aux_sym_3675 hM hA (P.aux_sym_1310 hV hx) ?_
  simpa using P.aux_sym_1014 hM (P.aux_sym_1816 hC c) (P.aux_sym_1310 hV hy)

private theorem aux_iff_lem_8 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121)
    (P : aux_sym_9762 k F) {y : F} (hy : P.aux_decl_218 0 y) : P.val y = 0 ↔ P.aux_decl_218 1 y := by
  constructor
  · intro h
    simpa [h] using P.aux_sym_1310 hV hy
  · intro h
    exact P.aux_lem_611 hM hA hC hV (by simpa using h)

private theorem aux_eq_lem_5135 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hP : auxDef_7035)
    (hV : algHomDef_121) {E : AuxNs84 k F} (P : aux_sym_9762 k F) {a b : aux_sym_9762 k F → F} (ha : a ∈ submoduleDef_21 E)
    (hb : b ∈ submoduleDef_21 E) (c : k) :
    auxDef_4611 P (E P) (a - c • b) = auxDef_4611 P (E P) a - c * auxDef_4611 P (E P) b := by
  rw [aux_iff_lem_1510 hM hA hC] at ha hb
  have h0 : ∀ β : aux_sym_9762 k F → F, (∀ Q : aux_sym_9762 k F, Q.aux_decl_218 (-(E Q)) (β Q)) →
      P.aux_decl_218 0 (P.aux_sym_350 ^ (E P) * β P) := fun β hβ => by
    rw [aux_iff_lem_166 hM hP]
    simpa using hβ P
  unfold auxDef_4611
  have h : P.aux_sym_350 ^ (E P) * (a - c • b) P =
      P.aux_sym_350 ^ (E P) * a P - algebraMap k F c * (P.aux_sym_350 ^ (E P) * b P) := by
    rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
    ring
  rw [h, alg_hom_eq_lem_236 hM hA hC hV P (h0 a ha) (h0 b hb)]

private theorem aux_iff_lem_132 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hP : auxDef_7035) (hV : algHomDef_121) {A C : AuxNs84 k F} {P : aux_sym_9762 k F} (h_step_5293 : C P = A P + 1)
    (h_step_5702 : ∀ Q : aux_sym_9762 k F, Q ≠ P → C Q = A Q) {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_21 C) :
    α ∈ submoduleDef_21 A ↔ auxDef_4611 P (C P) α = 0 := by
  rw [aux_iff_lem_1510 hM hA hC] at hα ⊢
  have h0 : P.aux_decl_218 0 (P.aux_sym_350 ^ (C P) * α P) := by
    rw [aux_iff_lem_166 hM hP]
    simpa using hα P
  unfold auxDef_4611
  rw [aux_iff_lem_8 hM hA hC hV P h0, aux_iff_lem_166 hM hP, h_step_5293,
    show (1 : ℤ) - (A P + 1) = -(A P) by ring]
  constructor
  · intro h
    exact h P
  · intro h Q
    by_cases hQ : Q = P
    · rw [hQ]
      exact h
    · rw [← h_step_5702 Q hQ]
      exact hα Q

private theorem aux_lem_29928 (h_step_51169 : auxDef_3804) (hSt : finrankDef_33) (hI : auxDef_4706) (hM : auxDef_6758)
    (hA : auxDef_4433) (hC : algHomDef_173) (hP : auxDef_7035) (hV : algHomDef_121) (A C : AuxNs84 k F)
    (P : aux_sym_9762 k F) (hCs : C = A + Finsupp.single P 1) (hfin : FiniteDimensional k (aux_sym_4464 k A)) :
    FiniteDimensional k (aux_sym_4464 k C) ∧ (finrankDef_20 k A : ℤ) - finrankDef_20 k C =
      1 - ((Module.finrank k (aux_sym_2217 k C) : ℤ) - Module.finrank k (aux_sym_2217 k A)) := by
  have h_step_5293 : C P = A P + 1 := by simp [hCs]
  have h_step_5702 : ∀ Q : aux_sym_9762 k F, Q ≠ P → C Q = A Q := fun Q hQ => by
    simp [hCs, Ne.symm hQ]
  have hAC : A ≤ C := Finsupp.le_def.mpr fun Q => by
    by_cases hQ : Q = P
    · rw [hQ, h_step_5293]
      omega
    · rw [h_step_5702 Q hQ]
  have aux_sym_8921 : (C - A).aux_sym_377 = 1 := by
    simp [hCs, AuxNs84.aux_sym_377]
  have aux_sym_5024 := hSt k F A C hAC
  rw [aux_sym_8921] at aux_sym_5024
  have := h_step_51169 k F A
  have := h_step_51169 k F C
  have h_step_14446 : aux_sym_2217 k A ≤ aux_sym_2217 k C := aux_le_lem_9854 hI hAC
  have hmono := Submodule.finrank_mono h_step_14446
  have hsup : submoduleDef_21 A ⊔ aux_decl_431 k F ≤ submoduleDef_21 C ⊔ aux_decl_431 k F := sup_le_sup_right (aux_le_lem_257 hAC) _
  unfold finrankDef_20
  by_cases h_step_49023 : aux_sym_2217 k C ≤ aux_sym_2217 k A
  ·
    have h_step_5667 : aux_sym_2217 k C = aux_sym_2217 k A := le_antisymm h_step_49023 h_step_14446
    have heC : auxDef_5748 P (-(C P)) ∈ submoduleDef_21 C := by
      rw [aux_iff_lem_1510 hM hA hC]
      intro Q
      by_cases hQ : Q = P
      · rw [hQ]
        simp only [auxDef_5748, ↓reduceIte]
        refine Or.inr ?_
        rw [P.aux_eq_lem_11419 hM (P.aux_ne_zero_lem_266 hP), P.aux_eq_lem_12895 hP, mul_one]
      · simp only [auxDef_5748, hQ, ↓reduceIte]
        exact Q.aux_sym_10205 _
    have h_step_7308 : auxDef_4611 P (C P) (auxDef_5748 P (-(C P))) = 1 := by
      simp only [auxDef_4611, auxDef_5748, ↓reduceIte]
      rw [← zpow_add₀ (P.aux_ne_zero_lem_266 hP), add_neg_cancel, zpow_zero]
      simpa using P.alg_hom_eq_lem_71 hM hA hC hV (1 : k)
    have h_step_4377 : auxDef_5748 P (-(C P)) ∈ submoduleDef_28 k F := by
      apply Submodule.subset_span
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      rw [Set.mem_singleton_iff]
      by_contra aux_sym_8036
      apply hQ
      simp only [auxDef_5748, aux_sym_8036, ↓reduceIte]
      exact Q.aux_sym_10205 0
    set aux_sym_8085 := Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 A ⊔ aux_decl_431 k F) with hSA
    set aux_sym_3096 := Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 C ⊔ aux_decl_431 k F) with hSC
    have hS : aux_sym_8085 ≤ aux_sym_3096 := Submodule.comap_mono hsup
    let e : submoduleDef_28 k F := ⟨auxDef_5748 P (-(C P)), h_step_4377⟩
    have h_step_16993 : e ∈ aux_sym_3096 := by
      rw [hSC, Submodule.mem_comap]
      exact Submodule.mem_sup_left heC
    have h_step_418 : e ∉ aux_sym_8085 := by
      intro h
      rw [hSA, Submodule.mem_comap, Submodule.mem_sup] at h
      obtain ⟨a, ha, g, hg, h_step_30175⟩ := h
      obtain ⟨f, rfl⟩ := aux_iff_lem_548.mp hg
      have h_step_49210 : auxDef_5748 P (-(C P)) = a + fun _ => f := h_step_30175.symm
      have hfC : (fun _ : aux_sym_9762 k F => f) ∈ submoduleDef_21 C := by
        have h' : (fun _ : aux_sym_9762 k F => f) = auxDef_5748 P (-(C P)) - a := by
          rw [h_step_49210]
          abel
        rw [h']
        exact sub_mem heC (aux_le_lem_257 hAC ha)
      have hfA : (fun _ : aux_sym_9762 k F => f) ∈ submoduleDef_21 A :=
        (aux_iff_lem_296 hI hM hA hC).mp (h_step_49023 ((aux_iff_lem_296 hI hM hA hC).mpr hfC))
      have h_step_39651 : auxDef_5748 P (-(C P)) ∈ submoduleDef_21 A := by
        rw [h_step_49210]
        exact add_mem ha hfA
      have h0 := (aux_iff_lem_132 hM hA hC hP hV h_step_5293 h_step_5702 heC).mp h_step_39651
      rw [h_step_7308] at h0
      exact one_ne_zero h0
    have hK : aux_sym_3096.map aux_sym_8085.mkQ = k ∙ aux_sym_8085.mkQ e := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        simp only [SetLike.mem_coe, hSC, Submodule.mem_comap, Submodule.mem_sup] at hx
        obtain ⟨a, ha, g, hg, h_step_30175⟩ := hx
        rw [Submodule.mem_span_singleton]
        refine ⟨auxDef_4611 P (C P) a, (sub_eq_zero.mp ?_).symm⟩
        rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hSA,
          Submodule.mem_comap, Submodule.mem_sup]
        refine ⟨a - auxDef_4611 P (C P) a • auxDef_5748 P (-(C P)), ?_, g, hg, ?_⟩
        · rw [aux_iff_lem_132 hM hA hC hP hV h_step_5293 h_step_5702 (sub_mem ha (Submodule.smul_mem _ _ heC)),
            aux_eq_lem_5135 hM hA hC hP hV P ha heC, h_step_7308, mul_one, sub_self]
        · simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, e]
          rw [show (x : aux_sym_9762 k F → F) = a + g from h_step_30175.symm]
          abel
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨e, h_step_16993, rfl⟩
    have aux_sym_8036 : aux_sym_8085.mkQ e ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact h_step_418
    have hK1 : Module.finrank k (aux_sym_3096.map aux_sym_8085.mkQ) = 1 := by
      rw [hK]
      exact finrank_span_singleton aux_sym_8036
    let eqv := Submodule.quotientQuotientEquivQuotient aux_sym_8085 aux_sym_3096 hS
    have : FiniteDimensional k (aux_sym_4464 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h1 := Submodule.finrank_quotient_add_finrank (aux_sym_3096.map aux_sym_8085.mkQ)
    rw [LinearEquiv.finrank_eq eqv, hK1] at h1
    rw [h_step_5667]
    change ((Module.finrank k (submoduleDef_28 k F ⧸ aux_sym_8085) : ℕ) : ℤ) - Module.finrank k (submoduleDef_28 k F ⧸ aux_sym_3096) = _
    omega
  ·
    obtain ⟨f, hfC, hfA⟩ := SetLike.not_le_iff_exists.mp h_step_49023
    have hlt : Module.finrank k (aux_sym_2217 k A) < Module.finrank k (aux_sym_2217 k C) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h_step_14446 fun h => hfA (h ▸ hfC))
    have hb := (aux_iff_lem_296 hI hM hA hC).mp hfC
    have h_step_11398 : (fun _ : aux_sym_9762 k F => f) ∉ submoduleDef_21 A := fun h => hfA ((aux_iff_lem_296 hI hM hA hC).mpr h)
    have h_step_17733 : auxDef_4611 P (C P) (fun _ : aux_sym_9762 k F => f) ≠ 0 := fun h =>
      h_step_11398 ((aux_iff_lem_132 hM hA hC hP hV h_step_5293 h_step_5702 hb).mpr h)
    have heq : Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 A ⊔ aux_decl_431 k F) =
        Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 C ⊔ aux_decl_431 k F) := by
      refine le_antisymm (Submodule.comap_mono hsup) fun x hx => ?_
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, g, hg, h_step_30175⟩ := hx
      set r := auxDef_4611 P (C P) a / auxDef_4611 P (C P) (fun _ : aux_sym_9762 k F => f)
      refine ⟨a - r • (fun _ : aux_sym_9762 k F => f), ?_, r • (fun _ : aux_sym_9762 k F => f) + g, ?_, ?_⟩
      · rw [aux_iff_lem_132 hM hA hC hP hV h_step_5293 h_step_5702 (sub_mem ha (Submodule.smul_mem _ _ hb)),
          aux_eq_lem_5135 hM hA hC hP hV P ha hb, div_mul_cancel₀ _ h_step_17733, sub_self]
      · exact add_mem (Submodule.smul_mem _ _ (aux_iff_lem_548.mpr ⟨f, rfl⟩)) hg
      · rw [← h_step_30175]
        abel
    let eqv := Submodule.quotEquivOfEq _ _ heq
    have : FiniteDimensional k (aux_sym_4464 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h2 : Module.finrank k (aux_sym_4464 k A) = Module.finrank k (aux_sym_4464 k C) := eqv.finrank_eq
    omega

omit [AuxNs699 k F] in
private theorem aux_eq_zero_lem_1431 (D : AuxNs84 k F) (h0 : 0 ≤ D) (hd : D.aux_sym_377 = 0) :
    D = 0 := by
  unfold AuxNs84.aux_sym_377 Finsupp.sum at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun P _ => h0 P] at hd
  ext P
  by_cases hP : P ∈ D.support
  · exact hd P hP
  · simpa using Finsupp.notMem_support_iff.mp hP

private theorem finrank_le_lem_73 (h_step_51169 : auxDef_3804) (hSt : finrankDef_33) (hI : auxDef_4706) (hM : auxDef_6758)
    (hA : auxDef_4433) (hC : algHomDef_173) (hP : auxDef_7035) (hV : algHomDef_121) (n : ℕ) :
    ∀ A B : AuxNs84 k F, A ≤ B → (B - A).aux_sym_377 = n → FiniteDimensional k (aux_sym_4464 k A) →
      FiniteDimensional k (aux_sym_4464 k B) ∧ (finrankDef_20 k A : ℤ) - finrankDef_20 k B =
        (B - A).aux_sym_377 - ((Module.finrank k (aux_sym_2217 k B) : ℤ) - Module.finrank k (aux_sym_2217 k A)) := by
  induction n with
  | zero =>
    intro A B hAB hd hfin
    have hBA : B - A = 0 :=
      aux_eq_zero_lem_1431 _ (sub_nonneg.mpr hAB) (by simpa using hd)
    obtain rfl : B = A := sub_eq_zero.mp hBA
    exact ⟨hfin, by simp [AuxNs84.aux_sym_377]⟩
  | succ n ih =>
    intro A B hAB hd hfin
    have aux_sym_8036 : B - A ≠ 0 := by
      intro h
      rw [h] at hd
      simp [AuxNs84.aux_sym_377] at hd
      omega
    obtain ⟨P, h_step_22978⟩ : ∃ P, (B - A) P ≠ 0 := by
      by_contra h
      exact aux_sym_8036 (Finsupp.ext fun Q => not_not.mp fun hQ => h ⟨Q, hQ⟩)
    have hlt : A P < B P := by
      have h1 := hAB P
      have h2 : B P - A P ≠ 0 := by simpa using h_step_22978
      omega
    set C := A + Finsupp.single P 1 with hCs
    have hCB : C ≤ B := Finsupp.le_def.mpr fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]
        simp [C]
        omega
      · have := hAB Q
        simp [C, Ne.symm hQ, this]
    have aux_sym_8921 : (B - C).aux_sym_377 = n := by
      rw [hCs, sub_add_eq_sub_sub, AuxNs84.aux_lem_22815, hd]
      simp [AuxNs84.aux_sym_377]
    obtain ⟨hfC, h1⟩ := aux_lem_29928 h_step_51169 hSt hI hM hA hC hP hV A C P hCs hfin
    obtain ⟨hfB, h2⟩ := ih C B hCB aux_sym_8921 hfC
    refine ⟨hfB, ?_⟩
    rw [hd]
    rw [aux_sym_8921] at h2
    push_cast
    omega

end FinrankSubmoduleNs12

theorem aux_lem_29054 : auxDef_11611 := by
  intro _ h_step_51169 hSt hI hM hA hC _ hP hV k F _ _ _ _ A B hAB hfin
  have hdn : (B - A).aux_sym_377 = ((B - A).aux_sym_377.toNat : ℤ) := by
    have : 0 ≤ (B - A).aux_sym_377 := by
      unfold AuxNs84.aux_sym_377 Finsupp.sum
      exact Finset.sum_nonneg fun P _ => sub_nonneg.mpr (hAB P)
    omega
  exact FinrankSubmoduleNs12.finrank_le_lem_73 h_step_51169 hSt hI hM hA hC hP hV _ A B hAB hdn hfin

end aux_sym_5167.AuxNs6291
