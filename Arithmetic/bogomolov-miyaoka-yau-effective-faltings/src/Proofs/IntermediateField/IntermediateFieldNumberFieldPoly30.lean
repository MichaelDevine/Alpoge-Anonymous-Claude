import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical


namespace AuxNs4277

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (hC : AuxNs2638)
include hC

theorem aux_sym_1014 {P : aux_sym_9762 k F} {m n : ℤ} {a b : F} (ha : P.aux_decl_218 m a) (hb : P.aux_decl_218 n b) :
    P.aux_decl_218 (m + n) (a * b) := by
  by_cases h0 : a = 0
  · left; simp [h0]
  by_cases h1 : b = 0
  · left; simp [h1]
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  right
  rw [hC.aux_sym_7194 k F P a b h0 h1]
  omega

theorem aux_sym_1816 (P : aux_sym_9762 k F) (c : k) : P.aux_decl_218 0 (algebraMap k F c) := by
  by_cases h : c = 0
  · left; simp [h]
  · right; rw [hC.fld_124 k F P c h]

theorem aux_sym_6020 (P : aux_sym_9762 k F) : P.aux_decl_218 0 (1 : F) := by
  simpa using aux_sym_1816 hC P 1

omit hC [AuxNs699 k F] in
theorem aux_lem_27824 {P : aux_sym_9762 k F} {m n : ℤ} {a : F} (h : P.aux_decl_218 n a) (hmn : m ≤ n) : P.aux_decl_218 m a :=
  h.imp id (fun h => le_trans hmn h)

theorem aux_sym_7075 {P : aux_sym_9762 k F} {n : ℤ} {a : F} (h : P.aux_decl_218 n a) : P.aux_decl_218 n (-a) := by
  have := aux_sym_1014 hC (aux_sym_1816 hC P (-1 : k)) h
  simpa using this

theorem aux_sym_3675 {P : aux_sym_9762 k F} {n : ℤ} {a b : F} (ha : P.aux_decl_218 n a) (hb : P.aux_decl_218 n b) :
    P.aux_decl_218 n (a - b) := by
  rw [sub_eq_add_neg]; exact hC.aux_sym_3120 k F P n _ _ ha (aux_sym_7075 hC hb)

theorem aux_lem_27939 {P : aux_sym_9762 k F} {n : ℤ} {a : F} (h : P.aux_decl_218 n a) (i : ℕ) :
    P.aux_decl_218 (i * n) (a ^ i) := by
  induction i with
  | zero => simpa using aux_sym_6020 hC P
  | succ i ih =>
    rw [pow_succ]
    convert aux_sym_1014 hC ih h using 1
    push_cast; ring

theorem prod_mem_of_finset_lem_9 {P : aux_sym_9762 k F} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.aux_decl_218 0 (f i)) : P.aux_decl_218 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (P.aux_decl_218 0) (fun a b ha hb => by simpa using aux_sym_1014 hC ha hb)
    (aux_sym_6020 hC P) h

theorem sum_mem_of_finset_lem_38 {P : aux_sym_9762 k F} {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.aux_decl_218 n (f i)) : P.aux_decl_218 n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (P.aux_decl_218 n) (fun a b ha hb => hC.aux_sym_3120 k F P n a b ha hb) (Or.inl rfl) h

theorem aux_lem_611 {P : aux_sym_9762 k F} {a : F} {c : k} (h : P.aux_decl_218 1 (a - algebraMap k F c)) :
    P.val a = c := by
  have hex : ∃ c : k, P.aux_decl_218 1 (a - algebraMap k F c) := ⟨c, h⟩
  have aux_sym_6589 : P.val a = Classical.choose hex := by
    simp [aux_sym_9762.val, hex]
  have hs := Classical.choose_spec hex
  rw [aux_sym_6589]
  by_contra aux_sym_8036
  have h2 : P.aux_decl_218 1 (algebraMap k F (c - Classical.choose hex)) := by
    have := aux_sym_3675 hC hs h
    convert this using 1
    simp [map_sub]
  rcases h2 with h2 | h2
  · apply aux_sym_8036
    have := (algebraMap k F).injective (h2.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · rw [hC.fld_124 k F P _ (sub_ne_zero.mpr (Ne.symm aux_sym_8036))] at h2
    omega

theorem aux_sym_290 {P : aux_sym_9762 k F} {a : F} (h : P.aux_decl_218 1 a) : P.val a = 0 :=
  aux_lem_611 hC (by simpa using h)

end Ord


section AuxNs5246

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (hC : AuxNs2638)
  (hV : Val.AuxNs263) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : AuxNs364 X b)
include hC

omit [AuxNs699 k K] in
theorem aux_lem_22514 [AuxNs699 k K] {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : aux_sym_9762 k K) :
    y.aux_decl_218 (-((w : ℤ) * X.K y)) φ := by
  have := (hC.aux_sym_3971 k K ((w : ℤ) • X.K + 0) φ).mp hφ y
  simpa using this

include hV hb

theorem aux_lem_6365 (w : ℕ) (y : aux_sym_9762 k K) (hy : y.aux_decl_218 0 X.x) :
    y.aux_decl_218 ((w : ℤ) * X.K y) (aux_sym_310 X b ^ w) := by
  obtain ⟨-, -, -, -, h_step_26621⟩ := hV.aux_sym_3699 k K X s b hb
  have h1 : y.aux_decl_218 1 (X.x - algebraMap k K (y.val X.x)) := hC.aux_sym_7926 k K y _ hy
  obtain ⟨-, -, hK, h_step_33515, h_step_12431⟩ := (h_step_26621 y).2 _ h1
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i0, aux_sym_8999⟩ := hc
    have h_step_25383 : aux_sym_310 X b = (X.x - algebraMap k K (b i0)) *
        ∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i)) :=
      (Finset.mul_prod_erase Finset.univ (fun i => X.x - algebraMap k K (b i))
        (Finset.mem_univ i0)).symm
    have hf : y.aux_decl_218 (X.K y + 1) (X.x - algebraMap k K (b i0)) := by
      right; rw [aux_sym_8999, hK]; omega
    have hr : y.aux_decl_218 0 (∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i))) := by
      apply prod_mem_of_finset_lem_9 hC
      intro i hi
      right
      rw [h_step_12431 (b i) (fun h => (Finset.mem_erase.mp hi).1 (hb.inj (h.trans aux_sym_8999.symm)))]
    have hd : y.aux_decl_218 (X.K y + 1) (aux_sym_310 X b) := by
      rw [h_step_25383]; simpa using aux_sym_1014 hC hf hr
    have hw : (0 : ℤ) ≤ (w : ℤ) := by positivity
    refine aux_lem_27824 (aux_lem_27939 hC hd w) ?_
    nlinarith
  · have hd : y.aux_decl_218 0 (aux_sym_310 X b) := by
      apply prod_mem_of_finset_lem_9 hC
      intro i _
      right
      rw [h_step_12431 (b i) (fun h => hc ⟨i, h⟩)]
    rw [h_step_33515 hc]
    simpa using aux_lem_27939 hC hd w

theorem aux_decl_305 (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : aux_sym_9762 k K) (hy : y.aux_decl_218 0 X.x) :
    y.aux_decl_218 0 (φ * aux_sym_310 X b ^ w) := by
  simpa using aux_sym_1014 hC (aux_lem_22514 hC X hφ y) (aux_lem_6365 hC hV X b hb w y hy)

theorem aux_sym_9573 (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : aux_sym_9762 k K) {c : k}
    (hy : y.aux_decl_218 1 (X.x - algebraMap k K c)) (hc : c ∉ Set.range b) : y.aux_decl_218 0 φ := by
  obtain ⟨-, -, -, -, h_step_26621⟩ := hV.aux_sym_3699 k K X s b hb
  obtain ⟨-, -, -, h_step_33515, -⟩ := (h_step_26621 y).2 c hy
  simpa [h_step_33515 hc] using aux_lem_22514 hC X hφ y

end AuxNs5246

section AuxNs5088

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (hC : AuxNs2638)
  (hV : Val.AuxNs263) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : AuxNs364 X b)
include hC hV hb

theorem aux_sym_597 (N₀ N w : ℕ) (hN₀ : aux_sym_377 X + s ≤ N₀) (hN : w * N₀ ^ 2 + N₀ ≤ N) {φ : K}
    (hφ : φ ∈ X.R w 0)
    (h0 : ∀ Q : aux_sym_9762 k K, auxDef_6023 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0) :
    φ = 0 := by
  obtain ⟨aux_sym_6778, hfd, -, -, h_step_26621⟩ := hV.aux_sym_3699 k K X s b hb
  have := hfd
  have : CharZero k := (‹AuxNs699 k K›).fld_2218
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  set ψ := φ * aux_sym_310 X b ^ w with hψ
  have aux_sym_4074 := hb.two
  set i0 : Fin s := ⟨0, by omega⟩
  set aux_sym_7635 : Fin s := ⟨1, by omega⟩
  have hd : b aux_sym_7635 - b i0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hb.inj h
    simp [i0, aux_sym_7635, Fin.ext_iff] at this)
  set cc : ℕ → k := fun l => b i0 + (l : k) * (b aux_sym_7635 - b i0) with hcc
  have hinj : Function.Injective cc := by
    intro l l' h
    simp only [hcc, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have h_step_35349 : ∀ i, 1 ≤ i → i ≤ aux_sym_377 X → aux_sym_79 X (ψ ^ i) = 0 := by
    intro i hi1 aux_sym_3241
    obtain ⟨-, h_step_45878⟩ := hV.aux_sym_1537 k K X s b hb w φ hφ i
    set L := (Finset.range (N + 1)).filter (fun l => cc l ∉ Set.range b) with hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun l : L => cc l.1) (fun l l' h => Subtype.ext (hinj h))
    · rintro ⟨l, hl⟩
      have hl' := Finset.mem_filter.mp hl
      have hreg : ∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 (ψ ^ i) := fun y hy => by
        simpa using aux_lem_27939 hC (aux_decl_305 hC hV X b hb w hφ y hy) i
      rw [hV.aux_sym_8986 k K X s b hb (ψ ^ i) hreg (cc l) hl'.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro y
      rw [finsum_eq_if]
      split_ifs with hy
      swap
      · rfl
      obtain ⟨hy0, hyv, -, -, -⟩ := (h_step_26621 y).2 _ hy
      have h_step_27836 : auxDef_6023 X b N y :=
        ⟨hy0, i0, aux_sym_7635, l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'.1), hyv⟩
      have aux_sym_10642 := h0 y h_step_27836 (by rw [hyv]; exact hl'.2)
      have hφ1 : y.aux_decl_218 1 φ := by
        have := hC.aux_sym_7926 k K y φ (aux_sym_9573 hC hV X b hb w hφ y hy hl'.2)
        simpa [aux_sym_10642] using this
      have h_step_25383 := aux_lem_6365 hC hV X b hb w y hy0
      obtain ⟨-, -, -, h_step_33515, -⟩ := (h_step_26621 y).2 _ hy
      rw [h_step_33515 hl'.2, mul_zero] at h_step_25383
      have h_step_20810 : y.aux_decl_218 1 ψ := by simpa using aux_sym_1014 hC hφ1 h_step_25383
      apply aux_sym_290 hC
      refine aux_lem_27824 (aux_lem_27939 hC h_step_20810 i) ?_
      omega
    · rw [Fintype.card_coe]
      have h_step_21078 : ((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).card ≤ s := by
        calc _ = (((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).image cc).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.image b).card := by
              apply Finset.card_le_card
              intro c hc
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨j, hj⟩ := not_not.mp (Finset.mem_filter.mp hl).2
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          _ ≤ s := by simpa using Finset.card_image_le (s := Finset.univ) (f := b)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.range (N + 1)) (fun l => cc l ∉ Set.range b)
      rw [Finset.card_range] at hsplit
      have hA : (s - 2) * w * i ≤ w * N₀ ^ 2 := by
        calc (s - 2) * w * i ≤ N₀ * w * N₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = w * N₀ ^ 2 := by ring
      have := h_step_45878
      rw [hL, hψ]
      generalize (s - 2) * w * i = A at *
      generalize w * N₀ ^ 2 = B at *
      omega
  have h_step_2570 : ∀ i, 1 ≤ i → i ≤ finrank k⟮X.x⟯ K → Algebra.trace k⟮X.x⟯ K (ψ ^ i) = 0 := by
    intro i h1 h2
    obtain ⟨hIs, -⟩ := hV.aux_sym_1537 k K X s b hb w φ hφ i
    have h_step_30743 : aeval (AdjoinSimple.gen k X.x) (aux_sym_79 X (ψ ^ i)) =
        Algebra.trace k⟮X.x⟯ K (ψ ^ i) := hIs
    rw [← h_step_30743, h_step_35349 i h1 h2, map_zero]
  obtain ⟨e, he0, hrec, hsum⟩ := hV.aux_sym_962 k⟮X.x⟯ K ψ
  have he : ∀ j, 1 ≤ j → j ≤ finrank k⟮X.x⟯ K → e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hr := hrec j
      have hs0 : ∑ i ∈ Finset.range j, e i * Algebra.trace k⟮X.x⟯ K (ψ ^ (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [h_step_2570 (j - i) (by omega) (by omega), mul_zero]
      rw [hs0, neg_zero] at hr
      rcases mul_eq_zero.mp hr with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
      · exact h
  rw [Finset.sum_range_succ'] at hsum
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [he (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_smul])] at hsum
  rw [zero_add, he0, one_smul, Nat.sub_zero] at hsum
  have h_step_43690 : ψ = 0 := eq_zero_of_pow_eq_zero hsum
  rw [hψ] at h_step_43690
  rcases mul_eq_zero.mp h_step_43690 with h | h
  · exact h
  · exfalso
    have h' := eq_zero_of_pow_eq_zero h
    simp only [aux_sym_310] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    apply aux_sym_6778
    rw [sub_eq_zero.mp hi]
    exact isAlgebraic_algebraMap _

end AuxNs5088

end AuxNs4277

theorem AuxNs4277 : auxDef_4429 := by
  intro hC hV N₀ N w K _ _ _ X s b hb hN₀ hN hw
  obtain ⟨-, -, -, hfin, h_step_26621⟩ := hV.aux_sym_3699 aux_sym_7787 K X s b hb
  refine ⟨?_, ?_⟩
  · have hsub : {Q | auxDef_6023 X b N Q} ⊆ ⋃ (i : Fin s) (j : Fin s) (l : Fin (N + 1)),
        {y : aux_sym_9762 aux_sym_7787 K |
          y.aux_decl_218 1 (X.x - algebraMap aux_sym_7787 K (b i + ((l : ℕ) : aux_sym_7787) * (b j - b i)))} := by
      rintro Q ⟨h_step_17208, i, j, l, hl, aux_sym_6589⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i, j, ⟨l, by omega⟩, ?_⟩
      have := hC.aux_sym_7926 aux_sym_7787 K Q X.x h_step_17208
      rw [aux_sym_6589] at this
      exact this
    exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun l => hfin _).subset hsub
  · intro r f hli hf
    let G := {Q : aux_sym_9762 aux_sym_7787 K | auxDef_6023 X b N Q ∧ Q.val X.x ∉ Set.range b}
    let v : G → (Fin r → aux_sym_7787) := fun Q i => Q.1.val (f i)
    have h_step_26873 : Submodule.span aux_sym_7787 (Set.range v) = ⊤ := by
      by_contra aux_sym_8036
      obtain ⟨ℓ, hℓ, aux_sym_5060⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr aux_sym_8036) inferInstance
      let c : Fin r → aux_sym_7787 := fun i => ℓ fun j => if i = j then 1 else 0
      have h_step_30142 : ∀ u, ℓ u = ∑ i, u i * c i := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ ℓ u]; rfl
      have hc : c ≠ 0 := by
        intro hc0
        apply hℓ
        refine LinearMap.ext fun u => ?_
        rw [h_step_30142 u]
        simp [hc0]
      have aux_sym_6647 : ∀ Q : G, ∑ i, Q.1.val (f i) * c i = 0 := by
        intro Q
        have hmem : ℓ (v Q) ∈ (Submodule.span aux_sym_7787 (Set.range v)).map ℓ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨Q, rfl⟩)
        rw [aux_sym_5060, Submodule.mem_bot, h_step_30142] at hmem
        exact hmem
      set φ : K := ∑ i, c i • f i with h_step_6776
      have hφ : φ ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
      have aux_sym_1515 : ∀ Q : aux_sym_9762 aux_sym_7787 K, auxDef_6023 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0 := by
        intro Q hQ hQb
        have h1 : Q.aux_decl_218 1 (X.x - algebraMap aux_sym_7787 K (Q.val X.x)) := hC.aux_sym_7926 aux_sym_7787 K Q X.x hQ.1
        have hsum : Q.aux_decl_218 1 (φ - algebraMap aux_sym_7787 K (∑ i, c i * Q.val (f i))) := by
          have heq : φ - algebraMap aux_sym_7787 K (∑ i, c i * Q.val (f i)) =
              ∑ i, algebraMap aux_sym_7787 K (c i) * (f i - algebraMap aux_sym_7787 K (Q.val (f i))) := by
            simp [h_step_6776, Algebra.smul_def, map_sum, mul_sub, Finset.sum_sub_distrib]
          rw [heq]
          apply AuxNs4277.sum_mem_of_finset_lem_38 hC
          intro i _
          have := AuxNs4277.aux_sym_1014 hC (AuxNs4277.aux_sym_1816 hC Q (c i))
            (hC.aux_sym_7926 aux_sym_7787 K Q (f i) (AuxNs4277.aux_sym_9573 hC hV X b hb w (hf i) Q h1 hQb))
          simpa using this
        rw [AuxNs4277.aux_lem_611 hC hsum]
        have := aux_sym_6647 ⟨Q, hQ, hQb⟩
        simpa [mul_comm] using this
      have h_step_1004 := AuxNs4277.aux_sym_597 hC hV X b hb N₀ N w hN₀ hN hφ aux_sym_1515
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c h_step_1004))
    obtain ⟨B, h_step_30557, h_step_8328, h_step_40114⟩ := exists_linearIndependent aux_sym_7787 (Set.range v)
    let β := Basis.mk h_step_40114 (by rw [Subtype.range_coe, h_step_8328, h_step_26873])
    let e : B ≃ Fin r := β.indexEquiv (Pi.basisFun aux_sym_7787 (Fin r))
    have hQ : ∀ j : Fin r, ∃ Q : G, v Q = (e.symm j).1 := fun j => h_step_30557 (e.symm j).2
    choose Q h_step_40344 using hQ
    refine ⟨fun j => (Q j).1, fun j => (Q j).2, ?_⟩
    have hcols : LinearIndependent aux_sym_7787 (Matrix.of fun i j => (Q j).1.val (f i)).col := by
      have : (Matrix.of fun i j => (Q j).1.val (f i)).col =
          fun j => ((e.symm j) : Fin r → aux_sym_7787) := by
        funext j i
        rw [← h_step_40344 j]
        rfl
      rw [this]
      exact h_step_40114.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end aux_sym_5167.AuxNs6225.aux_sym_3661
