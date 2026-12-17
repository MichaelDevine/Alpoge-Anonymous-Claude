import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff
import Proofs.IntermediateField.IntermediateFieldValuationFinrank9

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_666 : auxDef_6430 := by
  intro aux_sym_6199 _ h_step_47938 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ρ η h_step_26873 hind
  classical
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have h_step_41701 : (2 : Ω) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hfin : Module.Finite Ω (X.R 2 0) := by
    rw [← h_step_26873]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range η)
  have h_step_6662 := AuxNs3227.aux_sym_5846 aux_sym_6199 hB hM hP hfin
  have hρ : finrank Ω (X.R 2 0) = ρ := by
    rw [← h_step_26873, finrank_span_eq_card hind, Fintype.card_fin]
  have hch : ∀ β : S.aux_sym_10325, ∃ (c : Ω) (y y' : aux_sym_9762 Ω F), M.Over y β ∧ M.Over y' β ∧ (β ∈ P → c ≠ 0 ∧ b.1 c < 1 ∧
      M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c ∧ ∀ a ∈ M.AuxStruct4 β, ((∃ a' ∈ M.AuxStruct4 β, ∃ a'' ∈ M.AuxStruct4 β,
        a = M.par β * a' + M.par (S.aux_sym_2786 β) * a'') ↔ b.1 (y.val a + y'.val a) ≤ b.1 c)) := by
    intro β
    by_cases hβ : β ∈ P
    · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 (hP.sub hβ)
      obtain ⟨y, y', -, hy, hy', -, hiff, -⟩ := h_step_47938 L Ω F t hB X b S M hM.pre β (hP.sub hβ) c hc
      exact ⟨c, y, y', hy, hy', fun _ => ⟨hc0, hc1, hc, hiff⟩⟩
    · obtain ⟨x, hx⟩ := hM.aux_sym_6565 β
      exact ⟨1, x, x, hx, hx, fun h => absurd h hβ⟩
  choose c y y' hy hy' h_step_52055 using hch
  let mu : S.aux_sym_10325 → F → Ω := fun β q => (y β).val (q * M.gen X β ^ 2) + (y' β).val (q * M.gen X β ^ 2)
  have h_step_55380 : ∀ β {n : ℕ} (a : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ X.R 2 0) →
      mu β (∑ i, a i • q i) = ∑ i, a i * mu β (q i) := by
    intro β n a q hq
    simp only [mu]
    rw [AuxNs3227.sum_lem_4 aux_sym_6199 hB hM (hy β) _ a q hq, AuxNs3227.sum_lem_4 aux_sym_6199 hB hM (hy' β) _ a q hq,
      ← Finset.sum_add_distrib]
    simp only [mul_add]
  have h_step_41960 : ∀ β (a : Ω) q, q ∈ X.R 2 0 → mu β (a • q) = a * mu β q := by
    intro β a q hq
    simpa using h_step_55380 β (n := 1) (fun _ => a) (fun _ => q) fun _ => hq
  have h_step_461 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q + q') = mu β q + mu β q' := by
    intro β q q' hq hq'
    have := h_step_55380 β (n := 2) (fun _ => 1) ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two] using this
  have h_step_21159 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q - q') = mu β q - mu β q' := by
    intro β q q' hq hq'
    have := h_step_55380 β (n := 2) ![1, -1] ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using this
  have h_step_14547 : ∀ β q, q ∈ X.R 2 0 → b.1 (mu β q) ≤ aux_sym_5384 X 2 b.1 q :=
    fun β q hq => AuxNs3227.aux_le_lem_115 aux_sym_6199 hB hM h_step_6662 hq (hy β) (hy' β)
  have hI : ∀ β ∈ P, ∀ q ∈ X.R 2 0, aux_sym_5384 X 2 b.1 q ≤ 1 → ((∃ a' ∈ M.AuxStruct4 β, ∃ a'' ∈ M.AuxStruct4 β,
      q * M.gen X β ^ 2 = M.par β * a' + M.par (S.aux_sym_2786 β) * a'') ↔ b.1 (mu β q) ≤ b.1 (c β)) :=
    fun β hβ q hq hn => (h_step_52055 β hβ).2.2.2 _ (AuxNs3227.aux_lem_8092 aux_sym_6199 hB hM hq hn β)
  let en : Fin P.card ≃ P := P.equivFin.symm
  have aux_sym_9403 : ∀ β ∈ P, ∃ m, (en m : S.aux_sym_10325) = β := fun β hβ => ⟨en.symm ⟨β, hβ⟩, by simp⟩
  have h_step_31574 : ∀ i : Fin P.card, ∃ φ : F, φ ∈ X.R 2 0 ∧ aux_sym_5384 X 2 b.1 φ ≤ 1 ∧
      ∀ j, b.1 (mu (en j) φ - if j = i then 2 else 0) < 1 := by
    intro i
    obtain ⟨φ, hφ, hn, aux_sym_6589⟩ := hP.free (en i) (en i).2
    refine ⟨φ, hφ, hn, fun j => ?_⟩
    have ha := AuxNs3227.aux_lem_8092 aux_sym_6199 hB hM hφ hn (en j)
    have e1 := (hM.value _ _ ha).2 _ (hy (en j))
    have e2 := (hM.value _ _ ha).2 _ (hy' (en j))
    have h_step_44515 : ((en j : S.aux_sym_10325) = en i) ↔ j = i := ⟨fun h => en.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [aux_sym_6589 (en j) (en j).2] at e1 e2
    simp only [h_step_44515] at e1 e2
    have e : mu (en j) φ - (if j = i then 2 else 0) =
        ((y (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) +
          ((y' (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) := by
      simp only [mu]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [e]
    exact b.1.map_add_lt e1 e2
  choose φ h_step_4402 h_step_27410 h_step_5731 using h_step_31574
  let G : Matrix (Fin P.card) (Fin P.card) Ω := fun i j => (2 : Ω)⁻¹ * mu (en j) (φ i)
  have hG : ∀ i j, b.1 (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j) < 1 := by
    intro i j
    have e : G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j =
        (2 : Ω)⁻¹ * (mu (en j) (φ i) - if j = i then 2 else 0) := by
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [G, ↓reduceIte]
        rw [mul_sub, inv_mul_cancel₀ h_step_41701]
      · simp only [G, hij, Ne.symm hij, ↓reduceIte, sub_zero]
    rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
    exact h_step_5731 i j
  have h_step_51441 : ∀ i j, b.1 (G i j) ≤ 1 := fun i j => by
    have := b.1.map_add (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
      ((1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hG i j).le (AuxNs3227.matrix_le_lem_28 b.1 i j))
  have aux_sym_6395 := AuxNs3227.aux_eq_lem_11266 b.1 G hG
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => by rw [h, map_zero] at aux_sym_6395; exact zero_ne_one aux_sym_6395
  have hinv := AuxNs3227.le_of_matrix_lem_6 b.1 G h_step_51441 aux_sym_6395
  let E : Fin P.card → F := fun i => ∑ j, G⁻¹ i j • φ j
  have h_step_6700 : ∀ i, E i ∈ X.R 2 0 := fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_step_4402 j)
  have h_step_2949 : ∀ i, aux_sym_5384 X 2 b.1 (E i) ≤ 1 := fun i => by
    refine (AuxNs3227.aux_lem_504 b.1 h_step_6662 _ _ fun j => Submodule.smul_mem _ _ (h_step_4402 j)).trans
      (Finset.sup_le fun j _ => ?_)
    rw [AuxNs3227.aux_eq_lem_17 b.1 h_step_6662 _ (h_step_4402 j)]
    exact (mul_le_of_le_one_left zero_le (hinv i j)).trans (h_step_27410 j)
  have h_step_23087 : ∀ i m, mu (en m) (E i) = if i = m then 2 else 0 := by
    intro i m
    rw [h_step_55380 _ _ _ h_step_4402]
    have e : ∀ j, G⁻¹ i j * mu (en m) (φ j) = 2 * (G⁻¹ i j * G j m) := fun j => by
      simp only [G]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul G hunit,
      Matrix.one_apply]
    split_ifs <;> simp
  let W' : Submodule Ω F :=
    { carrier := {q | q ∈ X.R 2 0 ∧ ∀ β ∈ P, mu β q = 0}
      add_mem' := fun {q q'} hq hq' => ⟨Submodule.add_mem _ hq.1 hq'.1, fun β hβ => by
        rw [h_step_461 β q q' hq.1 hq'.1, hq.2 β hβ, hq'.2 β hβ, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun β _ => by
        simpa using h_step_41960 β 0 0 (Submodule.zero_mem _)⟩
      smul_mem' := fun a q hq => ⟨Submodule.smul_mem _ _ hq.1, fun β hβ => by
        rw [h_step_41960 β a q hq.1, hq.2 β hβ, mul_zero]⟩ }
  have h_step_22757 : W' ≤ X.R 2 0 := fun q hq => hq.1
  obtain ⟨r, s, e, e', aux_sym_7598, -, h_step_2341⟩ :=
    (aux_sym_6199.fld_761.norm Ω F F b.1).sub (aux_sym_5384 X 2 b.1) (X.R 2 0) W' h_step_6662 h_step_22757
  have he := AuxNs3227.aux_lem_16420 b.1 h_step_2341
  have h_step_39866 : ∀ l, e l ∈ W' := fun l => aux_sym_7598 ▸ Submodule.subset_span ⟨l, rfl⟩
  let h : Fin (P.card + r) → F := Fin.append E e
  have h_step_10149 : ∀ i, h i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [h] using h_step_6700 i
    | right l => simpa [h] using (h_step_39866 l).1
  have h_step_40667 : ∀ (a : Fin (P.card + r) → Ω) m, mu (en m) (∑ i, a i • h i) = 2 * a (Fin.castAdd r m) := by
    intro a m
    rw [h_step_55380 _ _ _ h_step_10149, Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right, h_step_23087, (h_step_39866 _).2 _ (en m).2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp [mul_comm]
  have h_step_31103 : AuxNs3290 b.1 (aux_sym_5384 X 2 b.1) h := by
    refine AuxNs3227.aux_lem_9915 b.1 h_step_6662 h h_step_10149 (fun i => ?_) (fun a i => ?_)
    · induction i using Fin.addCases with
      | left i => simpa [h] using h_step_2949 i
      | right l => simp [h, he.apply l]
    · have aux_sym_6589 : ∑ j, a j • h j ∈ X.R 2 0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_step_10149 j)
      have hleft : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ aux_sym_5384 X 2 b.1 (∑ j, a j • h j) := fun m => by
        have := h_step_14547 (en m) _ aux_sym_6589
        rwa [h_step_40667, map_mul, h2, one_mul] at this
      induction i using Fin.addCases with
      | left m => exact hleft m
      | right l =>
        have h_step_42058 : ∑ m, a (Fin.castAdd r m) • E m ∈ X.R 2 0 :=
          Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_step_6700 m)
        have aux_sym_7719 : ∑ l, a (Fin.natAdd P.card l) • e l = ∑ j, a j • h j - ∑ m, a (Fin.castAdd r m) • E m := by
          rw [Fin.sum_univ_add]
          simp [h]
        refine (AuxNs3227.aux_sym_9849 b.1 he (fun l => a (Fin.natAdd P.card l)) l).trans ?_
        rw [aux_sym_7719]
        refine (AuxNs3227.aux_lem_490 b.1 h_step_6662 aux_sym_6589 h_step_42058).trans (max_le le_rfl ?_)
        refine (AuxNs3227.aux_lem_504 b.1 h_step_6662 _ _ fun m => Submodule.smul_mem _ _ (h_step_6700 m)).trans
          (Finset.sup_le fun m _ => ?_)
        rw [AuxNs3227.aux_eq_lem_17 b.1 h_step_6662 _ (h_step_6700 m)]
        exact (mul_le_of_le_one_right zero_le (h_step_2949 m)).trans (hleft m)
  have h_step_4073 : Submodule.span Ω (Set.range h) = X.R 2 0 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 h_step_10149)
    · intro q hq
      have hsum : ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ X.R 2 0 :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_step_6700 m)
      have h_step_4602 : q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ W' := by
        refine ⟨Submodule.sub_mem _ hq hsum, fun β hβ => ?_⟩
        obtain ⟨m, rfl⟩ := aux_sym_9403 β hβ
        rw [h_step_21159 _ _ _ hq hsum, h_step_55380 _ _ _ h_step_6700]
        simp only [h_step_23087]
        rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte]
        field_simp
        ring
      rw [← aux_sym_7598] at h_step_4602
      have e1 : q = (q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m) + ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m := by
        abel
      have hsub : Set.range e ⊆ Set.range h := Set.range_subset_iff.2 fun l => ⟨Fin.natAdd P.card l, by simp [h]⟩
      rw [e1]
      refine Submodule.add_mem _ (Submodule.span_mono hsub h_step_4602) (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd r m, by simp [h]⟩))
  have h_step_40890 : ρ = P.card + r := by
    rw [← hρ]
    exact AuxNs420.finrank_eq_lem h_step_31103 h_step_4073
  have hpos : 0 < P.card + r := h_step_40890 ▸ hρ ▸ AuxNs3227.finrank_lt_lem_2 aux_sym_6199 hg
  subst h_step_40890
  let η' : Fin (P.card + r) → F := Fin.append (fun m => c (en m) • E m) e
  let w : Fin (P.card + r) → Ω := Fin.append (fun m => c (en m)) fun _ => 1
  let io : S.aux_sym_10325 → Fin (P.card + r) := fun β =>
    if hβ : β ∈ P then Fin.castAdd r (en.symm ⟨β, hβ⟩)
    else if hβ' : S.aux_sym_2786 β ∈ P then Fin.castAdd r (en.symm ⟨S.aux_sym_2786 β, hβ'⟩) else ⟨0, hpos⟩
  have hc0 : ∀ m, c (en m) ≠ 0 := fun m => (h_step_52055 _ (en m).2).1
  have h_step_38330 : (fun j => (w j)⁻¹ • η' j) = h := by
    funext j
    induction j using Fin.addCases with
    | left m => simp [w, η', h, inv_smul_smul₀ (hc0 m)]
    | right l => simp [w, η', h]
  have h_step_31986 : LinearIndependent Ω η' := by
    have := h_step_31103.lin_indep_lem.units_smul (Fin.append (fun m => Units.mk0 (c (en m)) (hc0 m)) fun _ => 1)
    convert this using 1
    funext j
    induction j using Fin.addCases with
    | left m => simp [η', h]
    | right l => simp [η', h]
  have h_step_2455 : ∀ i, η' i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left m => simpa [η'] using Submodule.smul_mem _ _ (h_step_6700 m)
    | right l => simpa [η'] using (h_step_39866 l).1
  have h_step_19942 : ∀ m, io (en m) = Fin.castAdd r m := fun m => by simp [io, (en m).2]
  obtain ⟨m, h_step_45463, hm⟩ := AuxNs3227.matrix_lem_41 η η' hind h_step_31986 fun i => h_step_26873 ▸ h_step_2455 i
  refine ⟨m, w, io, h_step_45463, ?_⟩
  rw [hm]
  refine ⟨?_, ?_, AuxNs3227.aux_decl_391 aux_sym_6199 hB hM hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_38330]
    exact h_step_31103
  · refine AuxNs3227.of_lin_indep_sum_lem b.1 _ η' h_step_31986 (fun i => ?_) ?_
    · induction i using Fin.addCases with
      | left m =>
        have hn : aux_sym_5384 X 2 b.1 (c (en m) • E m) ≤ 1 := by
          rw [AuxNs3227.aux_eq_lem_17 b.1 h_step_6662 _ (h_step_6700 m)]
          exact (mul_le_of_le_one_right zero_le (h_step_2949 m)).trans (h_step_52055 _ (en m).2).2.1.le
        simp only [η', Fin.append_left]
        refine ⟨Submodule.smul_mem _ _ (h_step_6700 m), hn, fun β hβ =>
          (hI β hβ _ (Submodule.smul_mem _ _ (h_step_6700 m)) hn).2 ?_⟩
        obtain ⟨m', rfl⟩ := aux_sym_9403 β hβ
        rw [h_step_41960 _ _ _ (h_step_6700 m), h_step_23087]
        split_ifs with hmm
        · subst hmm
          rw [map_mul, h2, mul_one]
        · rw [mul_zero, map_zero]
          exact zero_le
      | right l =>
        simp only [η', Fin.append_right]
        refine ⟨(h_step_39866 l).1, (he.apply l).le, fun β hβ => (hI β hβ _ (h_step_39866 l).1 (he.apply l).le).2 ?_⟩
        rw [(h_step_39866 l).2 β hβ, map_zero]
        exact zero_le
    · rintro q ⟨hq, hn, h_step_22709⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range h)
        by rw [h_step_4073]; exact hq)
      have ha : ∀ i, b.1 (a i) ≤ 1 := fun i => (AuxNs3227.aux_sym_9849 b.1 h_step_31103 a i).trans hn
      have hac : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ b.1 (c (en m)) := fun m => by
        have := (hI _ (en m).2 _ hq hn).1 (h_step_22709 _ (en m).2)
        rwa [h_step_40667, map_mul, h2, one_mul] at this
      refine ⟨Fin.append (fun m => a (Fin.castAdd r m) / c (en m)) fun l => a (Fin.natAdd P.card l),
        fun i => ?_, ?_⟩
      · induction i using Fin.addCases with
        | left m =>
          simp only [Fin.append_left]
          rw [map_div₀]
          exact div_le_one_of_le₀ (hac m) zero_le
        | right l => simpa using ha _
      · rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [η', h, Fin.append_left, Fin.append_right, smul_smul, div_mul_cancel₀ _ (hc0 _)]
  · intro β
    by_cases hβ : β ∈ P
    · have hβ' := AuxNs3227.aux_decl_391 aux_sym_6199 hB hM hP β hβ
      have h_step_49727 : S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P := by rw [S.aux_sym_5386]; exact hβ
      simp only [io, hβ, hβ', h_step_49727, dite_true, dite_false]
      congr 2
      exact Subtype.ext (S.aux_sym_5386 β)
    · by_cases hβ' : S.aux_sym_2786 β ∈ P
      · simp [io, hβ, hβ']
      · simp [io, hβ, hβ', S.aux_sym_5386]
  · intro β hβ β' hβ' h_step_8510
    rw [Finset.mem_coe] at hβ hβ'
    simp only [io, hβ, hβ', ↓reduceDIte] at h_step_8510
    exact congrArg Subtype.val (en.symm.injective (Fin.castAdd_injective _ _ h_step_8510))
  · intro β hβ
    obtain ⟨m, rfl⟩ := aux_sym_9403 β hβ
    rw [h_step_19942]
    simpa [w] using (h_step_52055 _ (en m).2).2.2.1
  · intro j hj
    induction j using Fin.addCases with
    | left m => exact absurd (h_step_19942 m) (hj _ (en m).2)
    | right l => simp [w]
  · intro β hβ j
    obtain ⟨m, rfl⟩ := aux_sym_9403 β hβ
    rw [congrFun h_step_38330 j, h_step_19942]
    have h_step_42856 := AuxNs3227.aux_lem_8092 aux_sym_6199 hB hM (h_step_10149 j) (h_step_31103.apply j).le (en m)
    have hz : h j * M.gen X (en m) ^ 2 - (if j = Fin.castAdd r m then 1 else 0) ∈ M.AuxStruct4 (en m) := by
      split_ifs
      · exact AuxNs3227.aux_mem_lem_1176 aux_sym_6199 h_step_42856 (AuxNs3227.aux_mem_lem_2734 aux_sym_6199 _)
      · rw [sub_zero]
        exact h_step_42856
    refine ((h_step_52055 _ (en m).2).2.2.2 _ hz).2 ?_
    have h_step_43104 : mu (en m) (h j) = if j = Fin.castAdd r m then 2 else 0 := by
      induction j using Fin.addCases with
      | left i => simp [h, h_step_23087]
      | right l =>
        simp only [h, Fin.append_right, (h_step_39866 l).2 _ (en m).2]
        rw [eq_comm, ite_eq_right_iff]
        intro hh
        have := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have aux_sym_6589 : ∀ x : aux_sym_9762 Ω F, M.Over x (en m) →
        x.val (h j * M.gen X (en m) ^ 2 - if j = Fin.castAdd r m then 1 else 0) =
          x.val (h j * M.gen X (en m) ^ 2) - if j = Fin.castAdd r m then 1 else 0 := by
      intro x hx
      split_ifs
      · rw [x.aux_lem_432 aux_sym_6199.aux_sym_5632 (h_step_42856.1 x hx) ((AuxNs3227.aux_mem_lem_2734 aux_sym_6199 _).1 x hx), x.aux_lem_319 aux_sym_6199.aux_sym_5632]
      · rw [sub_zero, sub_zero]
    rw [aux_sym_6589 _ (hy _), aux_sym_6589 _ (hy' _)]
    have e2 : (y (en m)).val (h j * M.gen X (en m) ^ 2) + (y' (en m)).val (h j * M.gen X (en m) ^ 2) =
        if j = Fin.castAdd r m then 2 else 0 := h_step_43104
    rw [show ∀ u u' z : Ω, (u - z) + (u' - z) = (u + u') - 2 * z from fun u u' z => by ring, e2]
    split_ifs <;> norm_num

end aux_sym_5167.AuxNs6225.AuxNs18
