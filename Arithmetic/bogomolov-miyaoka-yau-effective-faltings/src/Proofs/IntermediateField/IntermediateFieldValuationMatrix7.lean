import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_2724

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def aux_sym_60 (S : AuxNs5357 L) (I : Set S.ι) (hI : I.Nonempty) : AuxNs5357 L where
  ι := I
  fint := Fintype.ofFinite _
  K i := S.K i.1
  field i := S.field i.1
  alg i := S.alg i.1
  aux_sym_5632 i := S.aux_sym_5632 i.1
  X i := S.X i.1
  aux_sym_2786 := id
  pos := hI.to_subtype
  aux_sym_5386 _ := rfl
  fin := by simp
  other _ h := absurd rfl h

def aux_decl_508 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (I : Set S.ι) (hI : I.Nonempty) : AuxStruct285 F (aux_sym_60 S I hI) :=
  ⟨fun i => M.v i.1, fun i => M.red i.1, fun i => M.z i.1⟩

theorem of_valuation_nnreal_lem_3 {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}
    (h : AuxStruct159 b M.toAuxStruct285) (I : Set S.ι) (hI : I.Nonempty) : AuxStruct159 b (aux_decl_508 M I hI) where
  ext i c := h.ext i.1 c
  inj _ _ e := Subtype.ext (h.inj e)
  aux_sym_3771 i := h.aux_sym_3771 i.1
  aux_sym_6601 i := h.aux_sym_6601 i.1
  aux_sym_4371 i := h.aux_sym_4371 i.1
  aux_sym_2057 i := h.aux_sym_2057 i.1
  fld_1338 i := h.fld_1338 i.1
  frame i := h.frame i.1

def aux_sym_240 {S : AuxNs5357 L} (I : Set S.ι) (hI : I.Nonempty) (σ : (aux_sym_60 S I hI).aux_sym_10325) : S.aux_sym_10325 := ⟨σ.1.1, σ.2⟩

theorem aux_injective_lem_249 {S : AuxNs5357 L} (I : Set S.ι) (hI : I.Nonempty) :
    Function.Injective (aux_sym_240 I hI) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨i', hi'⟩, P'⟩ h
  simp only [aux_sym_240] at h
  obtain ⟨rfl, h⟩ := h
  try cases h
  rfl

theorem sum_eq_lem_46 {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (hC : AuxNs2638)
    {g : K} (hg : g ≠ 0) :
    (aux_decl_448 k g).aux_sym_5160 = ∑ x ∈ (hC.fld_2726 k K g hg).toFinset, max 0 (-x.aux_sym_61 g) := by
  unfold AuxNs84.aux_sym_5160 Finsupp.sum
  have hs : (aux_decl_448 k g).support = (hC.fld_2726 k K g hg).toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, aux_sym_171 hC.fld_2726 hg]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => by rw [aux_sym_171 hC.fld_2726 hg]

theorem sum_le_lem_168 {α γ : Type} [DecidableEq γ] (T : Finset α) (e : α → γ)
    (he : Function.Injective e) (y : γ)
    (p : Prop) [Decidable p] (v : ℤ) (aux_sym_6589 : 0 ≤ v) :
    ∑ σ ∈ T, (if y = e σ ∧ p then v else 0) ≤ if p then v else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hp : p
  · rw [if_pos hp]
    have h1 : (T.filter fun σ => y = e σ ∧ p).card ≤ 1 := Finset.card_le_one.2 fun a ha a' ha' =>
      he ((Finset.mem_filter.1 ha).2.1.symm.trans (Finset.mem_filter.1 ha').2.1)
    have h2 : ((T.filter fun σ => y = e σ ∧ p).card : ℤ) ≤ 1 := by exact_mod_cast h1
    calc ((T.filter fun σ => y = e σ ∧ p).card : ℤ) * v ≤ 1 * v :=
          mul_le_mul_of_nonneg_right h2 aux_sym_6589
      _ = v := one_mul v
  · simp [hp]

theorem iff_of_valuation_nnreal_lem_5 {b : Valuation Ω ℝ≥0} (hb : AuxNs2722 L b) (hG : AuxNs6813.valuationAlgHomNnrealDef_16)
    (w : Valuation F ℝ≥0) (u : F) (l : L) : AuxNs4021 b w ((u - aux_sym_2745 Ω l)⁻¹) ↔ AuxNs4021 b w u := by
  have hl : b (-(algebraMap L Ω l)) ≤ 1 := by rw [Valuation.map_neg]; exact hb.aux_le_lem_15 l
  have hl' : b (algebraMap L Ω l) ≤ 1 := hb.aux_le_lem_15 l
  constructor
  · intro h
    have h1 := ((hG L Ω F b hb w _).2 h).2.1
    rw [inv_inv] at h1
    have h2 := ((hG L Ω F b hb w _).2 h1).2.2.2 1 (algebraMap L Ω l) (by simp) hl'
    simpa [aux_sym_2745] using h2
  · intro h
    have h2 := ((hG L Ω F b hb w _).2 h).2.2.2 1 (-(algebraMap L Ω l)) (by simp) hl
    have h3 := ((hG L Ω F b hb w _).2 h2).2.1
    convert h3 using 2
    simp [aux_sym_2745, sub_eq_add_neg]

end aux_sym_2724

namespace aux_sym_2724

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem aux_sym_1074 (k : AuxStruct41) (hR : AuxNs934) [AuxNs699 Ω F] {t : Ω} (ht : AuxNs311 L t) (X : Frame Ω F)
    (b : aux_sym_3292 L t) {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b.1 M) {u : F}
    (hu : ∀ w, AuxNs4021 b.1 w u → ∃ i, M.v i = w) (hc : ∀ c : Ω, u ≠ algebraMap Ω F c)
    (β : S.aux_sym_10325) : u ∈ M.AuxStruct4 β ∨ u⁻¹ ∈ M.AuxStruct4 β := by
  have hC : AuxNs2638 := k.aux_sym_5632
  have hb : AuxNs2722 L b.1 := k.aux_lem_516 ht b
  have hV : AuxStruct159 b.1 M.toAuxStruct285 := hM.toAuxStruct159
  have hMod : AuxNs6188 X b.1 M := k.aux_sym_21 ht X hM
  have hK := k.aux_decl_222 ht hM
  let I : Set S.ι := {i | AuxNs4021 b.1 (M.v i) u}
  have hI : I.Nonempty := by
    obtain ⟨n, v, -, aux_sym_6589⟩ := k.fld_369 L Ω F b.1 hb u (AuxNs6813.of_alg_hom_lem_203 hc)
      (hC.aux_sym_5160 Ω F u hc).1
    have h0 := (aux_sym_6589 (v 0)).2 ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hu (v 0) h0
    exact ⟨i, show AuxNs4021 b.1 (M.v i) u by rw [hi]; exact h0⟩
  let aux_sym_3447 : S.ι → L := fun i => if h : ∃ l' : L, M.v i (u - aux_sym_2745 Ω l') < 1 then h.choose else 0
  let aux_sym_8494 : Finset L := (insert β (insert (S.aux_sym_2786 β) S.aux_decl_114)).image (fun γ => M.ev γ u) ∪
    Finset.univ.image aux_sym_3447
  have := hb.aux_lem_595
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset aux_sym_8494
  have hul : u - aux_sym_2745 Ω l ≠ 0 := fun h => hc (algebraMap L Ω l) (sub_eq_zero.1 h)
  have aux_sym_2961 : ∀ i, M.v i (aux_sym_2745 Ω l) ≤ 1 := fun i => by rw [hV.ext]; exact hb.aux_le_lem_15 l
  have h_step_6200 : ∀ i ∈ I, M.v i (u - aux_sym_2745 Ω l) = 1 := by
    intro i hi
    rw [(hi (algebraMap L Ω l)).2]
    exact max_eq_left (hb.aux_le_lem_15 l)
  have hvf : ∀ i, M.v i (u - aux_sym_2745 Ω l)⁻¹ ≤ 1 := by
    intro i
    rw [map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hi : i ∈ I
    · rw [h_step_6200 i hi]
    · have hn := (k.fld_1090 L Ω F b.1 hb (M.v i) u).1 (hV.ext i)
      have hi' : ¬(M.v i u ≤ 1 ∧ ∀ l' : L, ¬M.v i (u - aux_sym_2745 Ω l') < 1) := by
        rw [← hn]; exact hi
      by_cases h1 : M.v i u ≤ 1
      · have h2 : ∃ l' : L, M.v i (u - aux_sym_2745 Ω l') < 1 := by
          by_contra h3
          push Not at h3
          exact hi' ⟨h1, fun l' => not_lt.2 (h3 l')⟩
        have hli : l ≠ aux_sym_3447 i := fun e =>
          hl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
        have hell : M.v i (u - aux_sym_2745 Ω (aux_sym_3447 i)) < 1 := by
          simp only [aux_sym_3447, dif_pos h2]
          exact h2.choose_spec
        have e1 : u - aux_sym_2745 Ω l = (u - aux_sym_2745 Ω (aux_sym_3447 i)) + aux_sym_2745 Ω (aux_sym_3447 i - l) := by
          simp only [aux_sym_2745, map_sub]
          ring
        have e2 : M.v i (aux_sym_2745 Ω (aux_sym_3447 i - l)) = 1 := by
          rw [hV.ext]
          exact hb.const _ (sub_ne_zero.2 hli.symm)
        rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [e2]; exact hell), e2]
      · push Not at h1
        have e2 : M.v i (aux_sym_2745 Ω l) < M.v i u := lt_of_le_of_lt (aux_sym_2961 i) h1
        rw [Valuation.map_sub_eq_of_lt_left _ e2]
        exact h1.le
  set f : F := (u - aux_sym_2745 Ω l)⁻¹ with h_step_21895
  have aux_sym_706 : f ≠ 0 := inv_ne_zero hul
  have h_step_51720 : ∀ i ∈ I, M.v i f = 1 := fun i hi => by rw [h_step_21895, map_inv₀, h_step_6200 i hi, inv_one]
  have h_step_52772 : ∀ i ∈ I, ∀ P : aux_sym_9762 L (S.K i), P.aux_sym_61 (M.red i f) < 0 → M.ev ⟨i, P⟩ u = l := by
    intro i hi P hP
    have hu1 : M.v i u ≤ 1 := le_of_eq (AuxNs4021.aux_eq_lem_16600 (show AuxNs4021 b.1 (M.v i) u from hi))
    have hrs : M.red i (u - aux_sym_2745 Ω l) = M.red i u - algebraMap L (S.K i) l := by
      rw [hV.aux_eq_lem_5028 hu1 (aux_sym_2961 i), hV.aux_sym_4371]
    have aux_sym_8036 : M.red i (u - aux_sym_2745 Ω l) ≠ 0 := (hV.aux_iff_lem_2068 (le_of_eq (h_step_6200 i hi))).1 (h_step_6200 i hi)
    rw [h_step_21895, hV.aux_eq_lem_11444 (h_step_6200 i hi), P.aux_eq_lem_15486 hC.aux_sym_7194 aux_sym_8036, hrs] at hP
    rw [hrs] at aux_sym_8036
    have aux_sym_1561 : P.aux_decl_218 1 (M.red i u - algebraMap L (S.K i) l) := Or.inr (by omega)
    exact P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 aux_sym_1561
  have h_step_52168 : ∀ i ∈ I, ∀ P : aux_sym_9762 L (S.K i), P.aux_sym_61 (M.red i f) < 0 →
      (⟨i, P⟩ : S.aux_sym_10325) ∉ S.aux_decl_114 ∧ (⟨i, P⟩ : S.aux_sym_10325) ≠ β ∧ (⟨i, P⟩ : S.aux_sym_10325) ≠ S.aux_sym_2786 β := by
    intro i hi P hP
    have e := h_step_52772 i hi P hP
    have aux_sym_7472 : ∀ γ ∈ insert β (insert (S.aux_sym_2786 β) S.aux_decl_114), M.ev γ u ≠ l := fun γ hγ e' =>
      hl (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, hγ, e'⟩))
    refine ⟨fun h => aux_sym_7472 _ (by simp [h]) e, fun h => aux_sym_7472 _ (by simp [h]) e,
      fun h => aux_sym_7472 _ (by simp [h]) e⟩
  let Z := (hC.fld_2726 Ω F f aux_sym_706).toFinset
  have h_step_45713 : ∀ i ∈ I, ∀ P : aux_sym_9762 L (S.K i), P.aux_sym_61 (M.red i f) < 0 →
      P.aux_sym_61 (M.red i f) = ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ then x.aux_sym_61 f else 0 := by
    intro i hi P hP
    obtain ⟨hn, -, -⟩ := h_step_52168 i hi P hP
    have h1 := k.AuxNs336 ht hM ⟨i, P⟩ aux_sym_706
    rw [if_neg hn, add_zero] at h1
    have h2 := hK.aux_sym_7887 ⟨i, P⟩ f 1 (by rw [one_smul]; exact h_step_51720 i hi)
    rw [one_smul] at h2
    have h_step_19063 : S.aux_sym_2786 ⟨i, P⟩ = ⟨i, P⟩ := S.aux_iff_lem_272.1 hn
    have h3 : M.aux_sym_4293 ⟨i, P⟩ f = ∑ x ∈ Z, if M.Over x ⟨i, P⟩ then x.aux_sym_61 f else 0 :=
      M.sum_eq_lem_143 hC _ aux_sym_706
    have h4 : P.aux_sym_61 (M.red i f) = M.aux_sym_4293 ⟨i, P⟩ f := by
      unfold AuxStruct121.aux_sym_4293
      rw [h1, h2]
    rw [h4, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [AuxStruct121.Over, h_step_19063, or_self]
  have hbound : ∀ i ∈ I, ∀ P : aux_sym_9762 L (S.K i), max 0 (-P.aux_sym_61 (M.red i f)) ≤
      ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ ∧ ¬M.Over x β then max 0 (-x.aux_sym_61 f) else 0 := by
    intro i hi P
    by_cases hP : P.aux_sym_61 (M.red i f) < 0
    · rw [max_eq_right (by omega), h_step_45713 i hi P hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨-, h1, h2⟩ := h_step_52168 i hi P hP
      by_cases hx : M.sp x = ⟨i, P⟩
      · have hnb : ¬M.Over x β := by
          rintro (e | e)
          · exact h1 (hx.symm.trans e)
          · exact h2 (hx.symm.trans e)
        rw [if_pos hx, if_pos ⟨hx, hnb⟩]
        exact le_max_right _ _
      · rw [if_neg hx, if_neg (fun h => hx h.1), neg_zero]
    · rw [max_eq_left (by omega)]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have h_step_34538 : auxDef_269 b.1 (aux_decl_508 M I hI).v f := by
    intro w
    rw [iff_of_valuation_nnreal_lem_5 hb k.fld_1090 w u l]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hu w hw
      exact ⟨⟨i, show AuxNs4021 b.1 (M.v i) u by rw [hi]; exact hw⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have aux_sym_8921 := k.fld_2724 L Ω F b.1 (aux_sym_60 S I hI) (aux_decl_508 M I hI) hb (of_valuation_nnreal_lem_3 hV I hI) f h_step_34538
  have h_step_53218 : ∀ i : (aux_sym_60 S I hI).ι, (aux_decl_508 M I hI).red i f ≠ 0 := fun i =>
    (hV.aux_iff_lem_2068 (le_of_eq (h_step_51720 i.1 i.2))).1 (h_step_51720 i.1 i.2)
  let T := (Finset.univ : Finset (aux_sym_60 S I hI).ι).sigma fun i =>
    (hC.fld_2726 L ((aux_sym_60 S I hI).K i) ((aux_decl_508 M I hI).red i f) (h_step_53218 i)).toFinset
  have hsum : ∑ x ∈ Z, max 0 (-x.aux_sym_61 f) ≤
      ∑ x ∈ Z, if ¬M.Over x β then max 0 (-x.aux_sym_61 f) else 0 := by
    rw [← sum_eq_lem_46 hC aux_sym_706, aux_sym_8921]
    calc ∑ i : (aux_sym_60 S I hI).ι, (aux_decl_448 L ((aux_decl_508 M I hI).red i f)).aux_sym_5160
        ≤ ∑ σ ∈ T, ∑ x ∈ Z,
            if M.sp x = aux_sym_240 I hI σ ∧ ¬M.Over x β then max 0 (-x.aux_sym_61 f) else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_le_sum
          intro i _
          rw [sum_eq_lem_46 hC (h_step_53218 i)]
          exact Finset.sum_le_sum fun P _ => hbound i.1 i.2 P
      _ = ∑ x ∈ Z, ∑ σ ∈ T,
            if M.sp x = aux_sym_240 I hI σ ∧ ¬M.Over x β then max 0 (-x.aux_sym_61 f) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          sum_le_lem_168 T (aux_sym_240 I hI) (aux_injective_lem_249 I hI) (M.sp x) (¬M.Over x β)
            (max 0 (-x.aux_sym_61 f)) (le_max_left _ _)
  have hnp : ∀ x, M.Over x β → x.aux_decl_218 0 f := by
    intro x hx
    have hsplit : ∑ y ∈ Z, max 0 (-y.aux_sym_61 f) = ∑ y ∈ Z, ((if M.Over y β then max 0 (-y.aux_sym_61 f) else 0)
        + if ¬M.Over y β then max 0 (-y.aux_sym_61 f) else 0) :=
      Finset.sum_congr rfl fun y _ => by by_cases h : M.Over y β <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib] at hsum
    have hnn : ∀ y ∈ Z, 0 ≤ if M.Over y β then max 0 (-y.aux_sym_61 f) else 0 := fun y _ => by
      split_ifs <;> simp
    have key := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    by_cases h_step_48475 : x ∈ Z
    · have hz := key x h_step_48475
      rw [if_pos hx] at hz
      exact Or.inr (by omega)
    · have : x.aux_sym_61 f = 0 := by simpa [Z] using h_step_48475
      exact Or.inr (by omega)
  have h_step_24803 : f ∈ M.AuxStruct4 β := ⟨hnp, hvf _, hvf _⟩
  obtain ⟨-, -, -, hunit⟩ := (hR L Ω F t ht X b S M hM).2 β
  obtain ⟨-, -, -, aux_sym_398⟩ := hunit f h_step_24803
  have aux_sym_446 : aux_sym_2745 Ω l ∈ M.AuxStruct4 β := M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β (hb.aux_le_lem_15 l)
  by_cases h0 : M.ev β f = 0
  · right
    have h_step_91 : 1 + aux_sym_2745 Ω l * f ∈ M.AuxStruct4 β :=
      (M.ring hC β).add_mem (M.ring hC β).one_mem ((M.ring hC β).mul_mem aux_sym_446 h_step_24803)
    obtain ⟨-, -, -, h_step_33668⟩ := hunit _ h_step_91
    have h_step_2205 : M.ev β (1 + aux_sym_2745 Ω l * f) = 1 := by
      have hr : M.red β.1 (1 + aux_sym_2745 Ω l * f) =
          1 + algebraMap L (S.K β.1) l * M.red β.1 f := by
        rw [hV.aux_sym_3771 _ _ _ (by simp)
          (by rw [Valuation.map_mul]; exact mul_le_one' (aux_sym_2961 _) (hvf _)),
          hV.aux_sym_6601 _ _ _ (aux_sym_2961 _) (hvf _), hV.aux_sym_4371, hV.aux_lem_22769]
      have aux_sym_1561 := (hMod.value β f h_step_24803).1
      have h1r : β.2.aux_decl_218 1 (M.red β.1 f) := (β.2.aux_iff_lem_8 hC aux_sym_1561).1 h0
      have h2 : β.2.aux_decl_218 1 (M.red β.1 (1 + aux_sym_2745 Ω l * f) - algebraMap L (S.K β.1) 1) := by
        rw [hr, map_one, add_sub_cancel_left]
        simpa using β.2.aux_sym_1014 hC.aux_sym_7194 (β.2.aux_sym_1816 hC.fld_124 l) h1r
      exact β.2.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h2
    have hinv := (h_step_33668.1 (by rw [h_step_2205]; exact one_ne_zero)).2
    have hu0 : u ≠ 0 := fun h => hc 0 (by rw [h, map_zero])
    have e : u⁻¹ = f * (1 + aux_sym_2745 Ω l * f)⁻¹ := by
      have h1 : (u - aux_sym_2745 Ω l) * f = 1 := mul_inv_cancel₀ hul
      have e1 : 1 + aux_sym_2745 Ω l * f = u * f := by linear_combination -h1
      rw [e1, mul_inv, mul_left_comm, mul_inv_cancel₀ aux_sym_706, mul_one]
    rw [e]
    exact (M.ring hC β).mul_mem h_step_24803 hinv
  · left
    have hinv := (aux_sym_398.1 h0).2
    rw [h_step_21895, inv_inv] at hinv
    have e : u = (u - aux_sym_2745 Ω l) + aux_sym_2745 Ω l := by ring
    rw [e]
    exact (M.ring hC β).add_mem hinv aux_sym_446

end aux_sym_2724

theorem aux_sym_2724 : auxDef_13689 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM u hu β
  have hC : AuxNs2638 := k.aux_sym_5632
  have hV : AuxStruct159 b.1 M.toAuxStruct285 := hM.toAuxStruct159
  by_cases hc : ∃ c : Ω, u = algebraMap Ω F c
  · obtain ⟨c, rfl⟩ := hc
    by_cases h1 : b.1 c ≤ 1
    · exact Or.inl (M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β h1)
    · right
      rw [← map_inv₀]
      apply M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β
      rw [map_inv₀]
      push Not at h1
      exact inv_le_one_of_one_le₀ h1.le
  push Not at hc
  exact aux_sym_2724.aux_sym_1074 k hR ht X b hM hu hc β

end aux_sym_5167.AuxNs6225.AuxNs36
