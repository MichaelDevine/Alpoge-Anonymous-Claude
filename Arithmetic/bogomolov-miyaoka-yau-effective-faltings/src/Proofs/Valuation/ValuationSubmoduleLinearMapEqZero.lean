import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical

namespace AuxNs6799

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem aux_eq_zero_lem_585 {V : Type} [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) (W : Submodule Ω V)
    (h : ∀ v ∈ W, ν' v = ν v) : drop ν ν' W = 0 := by
  have hb : ∀ j, aux_sym_363 W j ∈ W := fun j => by
    unfold aux_sym_363
    split_ifs
    · exact (Module.finBasis Ω W j).2
    · exact W.zero_mem
  have aux_sym_6589 : aux_sym_10069 Ω ν (aux_sym_363 W) = aux_sym_10069 Ω ν' (aux_sym_363 W) := by
    unfold aux_sym_10069
    congr 1
    funext g
    refine Finset.prod_congr rfl fun i _ => (h _ ?_).symm
    exact W.sum_mem fun j _ => W.smul_mem _ (hb j)
  rw [drop, aux_sym_6589, sub_self]

theorem le_of_valuation_submodule_lem (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {ρ r : ℕ} (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω)
    (h_step_26873 : Submodule.span Ω (Set.range η) = X.R 2 0) (h_step_2341 : AuxNs3290 b (aux_sym_5384 X 2 b) η)
    (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) {q : F} (hq : q ∈ X.R 2 0) (aux_sym_1386 : aux_sym_5384 X 2 b q ≤ 1) (a : Fin r) :
    b (ξ a q) ≤ 1 := by
  rw [← h_step_26873, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  rw [h_step_2341 c] at aux_sym_1386
  rw [map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' ((Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ j)).trans aux_sym_1386) (hξ a j)

omit [Algebra L Ω] in
theorem eq_zero_of_valuation_submodule_lem_2 {S : AuxNs5357 L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AuxStruct121 Ω F S) {ρ r : ℕ}
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (h_step_26873 : Submodule.span Ω (Set.range η) = X.R 2 0)
    (h_step_2341 : AuxNs3290 b (aux_sym_5384 X 2 b) η) (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) : aux_sym_4185 X b M ∅ ξ = 0 := by
  have hmem : ∀ j, η j ∈ auxDef_10379 X b M ∅ := fun j => by
    refine ⟨h_step_26873 ▸ Submodule.subset_span ⟨j, rfl⟩, ?_, by simp⟩
    have := h_step_2341 (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [this]
    refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp
  have hle : ∀ v ∈ X.R 2 0, ∀ a, b (ξ a v) ≤ aux_sym_156 b (auxDef_10379 X b M ∅) v := by
    intro v aux_sym_6589 a
    have aux_sym_8036 : {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ auxDef_10379 X b M ∅) ∧
        (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}.Nonempty := by
      have hv' := aux_sym_6589
      rw [← h_step_26873, Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, hc⟩ := hv'
      exact ⟨Finset.univ.sup fun i => b (c i), ρ, c, η, hmem,
        fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), hc.symm⟩
    refine le_csInf aux_sym_8036 ?_
    rintro s ⟨n, c, q, hq, hc, rfl⟩
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul' (hc i) (le_of_valuation_submodule_lem X b η ξ h_step_26873 h_step_2341 hξ (hq i).1 (hq i).2.1 a)
  unfold aux_sym_4185
  rw [aux_eq_zero_lem_585 _ _ _ fun v aux_sym_6589 => ?_]
  · simp
  · simp only [Pi.sup_apply]
    exact sup_eq_left.2 (Finset.sup_le fun a _ => hle v aux_sym_6589 a)


theorem aux_lem_12535 (k : AuxStruct41) [AuxNs699 Ω F] {t : Ω} (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) (X : Frame Ω F)
    (b : aux_sym_3292 L t) {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs6188 X b.1 M) (hn : S.aux_decl_114 = ∅) : S.auxDef_3918 := by
  have h_step_19063 : ∀ β, S.aux_sym_2786 β = β := fun β => by
    by_contra h
    have : β ∈ S.aux_decl_114 := by
      unfold AuxNs5357.aux_decl_114
      exact (Set.Finite.mem_toFinset _).2 h
    simp [hn] at this
  have hconn := k.conn L Ω F t ht hg X b S M hM
  have aux_sym_8921 := k.model.degree L Ω F t ht X b S M hM.pre
  have aux_sym_3753 : ∀ i j : S.ι, i = j := fun i j => by
    have := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [h_step_19063]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := this ▸ Set.mem_univ j
    exact (Set.mem_singleton_iff.1 hj).symm
  refine ⟨fun i => ?_, fun β hβ => by simp [hn] at hβ⟩
  have hsum : ∑ j, S.d j = S.d i := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (aux_sym_3753 j i) hj]
  have : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
  refine ⟨by omega, fun h => by omega⟩


theorem aux_lem_531 (hC : AuxNs2638) [AuxNs699 Ω F] (P : aux_sym_9762 Ω F) {a : F} (ha : P.aux_decl_218 0 a) (n : ℕ) :
    P.aux_decl_218 0 (a ^ n) ∧ P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using P.aux_sym_1816 hC.fld_124 (1 : Ω), ?_⟩
    simpa using P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (1 : Ω)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨by simpa using P.aux_sym_1014 hC.aux_sym_7194 ih.1 ha, ?_⟩
    rw [P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ih.1 ha, ih.2]

theorem aux_eq_lem_11715 (hC : AuxNs2638) [AuxNs699 Ω F] (P : aux_sym_9762 Ω F) {a : F} (ha : P.aux_decl_218 0 a) :
    P.val (-a) = -P.val a := by
  apply P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
  have h := P.aux_sym_7075 hC.aux_sym_7194 (P.aux_sym_1310 hC.aux_sym_7926 ha)
  rw [map_neg]
  convert h using 1
  ring


theorem aux_lem_16297 (k : AuxStruct41) [AuxNs699 Ω F] {t : Ω} (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) (X : Frame Ω F)
    (b : aux_sym_3292 L t) {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs6188 X b.1 M) (hB : S.auxDef_3918) (x : aux_sym_9762 Ω F) :
    ∃ s ∈ X.R 3 0, aux_sym_5384 X 3 b.1 s ≤ 1 ∧ x.aux_decl_218 0 (s * M.gen X (M.sp x) ^ 3) ∧
      b.1 (x.val (s * M.gen X (M.sp x) ^ 3)) = 1 := by
  have hC := k.aux_sym_5632
  obtain ⟨s, hs, hsn, h1⟩ := k.aux_sym_5774 L Ω F t ht hg X b S M hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  simp only [Height.aux_decl_387, AuxNs253.aux_decl_138] at h1
  have aux_sym_10234 : x.aux_sym_61 x.aux_sym_350 = 1 := x.aux_eq_lem_12895 hC.fld_1474
  obtain ⟨hD, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 x aux_sym_10234
  have h_step_18697 : x.aux_sym_61 (M.gen X (M.sp x)) = X.K x := (k.form.aux_sym_4531 L Ω F t ht hg X b S M hM).2.1 _ x (Or.inl rfl)
  have hsx : x.aux_decl_218 (-(3 * X.K x)) s := by simpa using (hC.aux_sym_3971 Ω F _ s).1 hs x
  have aux_sym_706 : x.aux_decl_218 0 (s / X.D x.aux_sym_350 ^ (3 : ℤ)) := by
    by_cases hs0 : s = 0
    · left; simp [hs0]
    right
    rw [x.aux_eq_lem_10546 hC.aux_sym_7194 hs0 (zpow_ne_zero _ hD), x.aux_eq_lem_11419 hC.aux_sym_7194 hD]
    have := hsx.resolve_left hs0
    omega
  have aux_sym_8602 : x.aux_decl_218 0 (M.gen X (M.sp x) * X.D x.aux_sym_350) := by
    by_cases hg0 : M.gen X (M.sp x) = 0
    · left; simp [hg0]
    right
    rw [hC.aux_sym_7194 Ω F x _ _ hg0 hD, h_step_18697]
    omega
  have h_step_26621 : x.aux_sym_61 (s / X.D x.aux_sym_350 ^ (3 : ℤ)) = 0 := by
    by_cases hf' : s / X.D x.aux_sym_350 ^ (3 : ℤ) = 0
    · rw [hf', aux_sym_9762.aux_sym_210]
    have hle : 0 ≤ x.aux_sym_61 (s / X.D x.aux_sym_350 ^ (3 : ℤ)) := aux_sym_706.resolve_left hf'
    by_contra aux_sym_8036
    have hpos : 0 < x.aux_sym_61 (s / X.D x.aux_sym_350 ^ (3 : ℤ)) := lt_of_le_of_ne hle (Ne.symm aux_sym_8036)
    simp only [aux_sym_9762.aux_decl_4, hpos, ↓reduceIte, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  simp only [aux_sym_9762.aux_decl_4, h_step_26621] at h1
  simp only [sub_zero, Int.toNat_zero, aux_sym_9762.aux_decl_320, h_step_26621, neg_zero, zpow_zero, mul_one] at h1
  have heq : s * M.gen X (M.sp x) ^ 3 =
      s / X.D x.aux_sym_350 ^ (3 : ℤ) * (M.gen X (M.sp x) * X.D x.aux_sym_350) ^ 3 := by
    field_simp
  have hp := aux_lem_531 hC x aux_sym_8602 3
  rw [heq]
  refine ⟨by simpa using x.aux_sym_1014 hC.aux_sym_7194 aux_sym_706 hp.1, ?_⟩
  rw [x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 aux_sym_706 hp.1, hp.2, map_mul, map_pow]
  exact h1


theorem aux_ne_zero_lem_540 (k : AuxStruct41) [AuxNs699 Ω F] {t : Ω} (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) (X : Frame Ω F)
    (b : aux_sym_3292 L t) {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs6188 X b.1 M) (hB : S.auxDef_3918) (β : S.aux_sym_10325) :
    ∃ s ∈ X.R 3 0, aux_sym_5384 X 3 b.1 s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0 := by
  have hC := k.aux_sym_5632
  obtain ⟨-, aux_sym_4641, aux_sym_9959, aux_sym_6735, -⟩ := k.form.aux_sym_4531 L Ω F t ht hg X b S M hM
  obtain ⟨x, hx⟩ := hM.aux_sym_6565 β
  obtain ⟨s, hs, hsn, hx0, h1⟩ := aux_lem_16297 k ht hg X b hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  have h_step_56076 : s * M.gen X β ^ 3 = s * M.gen X (M.sp x) ^ 3 ∨
      s * M.gen X β ^ 3 = -(s * M.gen X (M.sp x) ^ 3) := by
    rcases hx with hx | hx
    · left; rw [hx]
    · by_cases ho : S.aux_sym_2786 β = β
      · left; rw [hx, ho]
      · right
        have hn : β ∈ S.aux_decl_114 := by
          unfold AuxNs5357.aux_decl_114
          exact (Set.Finite.mem_toFinset _).2 ho
        rw [hx, (k.model.fld_450 L Ω F t ht X b S M hM.pre β hn).1]
        ring
  have hsx : ∀ P : aux_sym_9762 Ω F, P.aux_decl_218 (-(3 * X.K P)) s := fun P => by
    simpa using (hC.aux_sym_3971 Ω F _ s).1 hs P
  have aux_sym_6589 : ∀ i, M.aux_sym_4658 X (-1) i (M.gen X β) = 1 → M.v i (s * M.gen X β ^ 3) ≤ 1 := fun i hi => by
    have hD := ((k.model.vertex L Ω F t ht X b S M hM.pre) i).2.2
    have he : s * M.gen X β ^ 3 =
        s / X.D (M.z i) ^ (3 : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ 3 := by
      rw [zpow_neg_one]
      field_simp
    unfold AuxStruct121.aux_sym_4658 at hi
    rw [he, map_mul, map_pow, hi, one_pow, mul_one]
    calc M.v i (s / X.D (M.z i) ^ (3 : ℤ)) = M.aux_sym_4658 X 3 i s := rfl
      _ ≤ aux_sym_5384 X 3 b.1 s := by
        rw [aux_sym_6735 3 (by norm_num) s hs]
        exact Finset.le_sup (f := fun i => M.aux_sym_4658 X 3 i s) (Finset.mem_univ i)
      _ ≤ 1 := hsn
  have hO : s * M.gen X β ^ 3 ∈ M.AuxStruct4 β := by
    refine ⟨fun x' hx' => ?_, aux_sym_6589 _ (aux_sym_9959 β).1, aux_sym_6589 _ (aux_sym_9959 β).2.1⟩
    by_cases hg0 : M.gen X β = 0
    · left; simp [hg0]
    have h3 : x'.aux_decl_218 (3 * X.K x') (M.gen X β ^ 3) :=
      Or.inr (by rw [x'.aux_lem_108 hC.aux_sym_7194 hg0, aux_sym_4641 β x' hx']; push_cast; rfl)
    simpa using x'.aux_sym_1014 hC.aux_sym_7194 (hsx x') h3
  have aux_sym_3753 : b.1 (x.val (s * M.gen X β ^ 3)) = 1 := by
    rcases h_step_56076 with e | e
    · rw [e]; exact h1
    · rw [e, aux_eq_lem_11715 hC x hx0, Valuation.map_neg]; exact h1
  intro h0
  have hlt := (hM.value β _ hO).2 x hx
  rw [h0, map_zero, sub_zero, aux_sym_3753] at hlt
  exact lt_irrefl _ hlt


end AuxNs6799

open AuxNs6799 in
theorem aux_sym_2688 : auxDef_10908 := by
  intro k _ L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  have aux_sym_6281 := k.aux_sym_5298 ht
  have h_step_47666 : ∀ (b : aux_sym_3292 L t) {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}, AuxNs6188 E.X b.1 M → S.auxDef_3918 →
      AuxStruct266 E.X b.1 M ∅ :=
    fun b S M hM hB => ⟨hM, Finset.empty_subset _, aux_ne_zero_lem_540 k ht hg E.X b hM hB, by simp⟩
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨S, M, hM, hB, -⟩ := k.aux_sym_940 L Ω F t ht hg C b
    rw [hCX] at hM
    exact ⟨S, M, h_step_47666 b hM hB⟩
  · have h1 := (k.nodal L Ω F t ht hg C).2.1
    have h2 := k.fld_1582 L Ω F t ht hg C 2 (by norm_num) ρ η hE.ind fun i => by
      rw [hCX, ← hE.span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h3 := aux_lem_15195 aux_sym_6281 (Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
    refine aux_lem_21580 (aux_sym_6281.both _ _ h1 (aux_sym_6281.both _ _ h2 h3)) fun b ⟨hG, h_step_2341, hI⟩ => ?_
    obtain ⟨S, M, hM, hn, -⟩ := hG
    rw [hCX] at hM
    refine ⟨S, M, h_step_47666 b hM (aux_lem_12535 k ht hg E.X b hM hn), hn, ?_⟩
    have h_step_15207 : AuxNs3290 b.1 (aux_sym_5384 E.X 2 b.1) η := by
      simpa [AuxNs409.ν, hCX] using h_step_2341
    rw [eq_zero_of_valuation_submodule_lem_2 E.X b.1 M η ξ hE.span h_step_15207 fun a j => ?_]
    rw [← hE.aux_sym_4531]
    exact (hI _ (Finset.mem_image.2 ⟨(a, j), Finset.mem_univ _, rfl⟩)).1

end aux_sym_5167.AuxNs6225.AuxNs18
