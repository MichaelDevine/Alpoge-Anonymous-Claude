module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldLe358
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero64
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldLe315
public import Proofs.Measure.MeasureGaloisNumberFieldMem12
public import Proofs.General.ExpLogLe22
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero55
public import Proofs.Measure.MeasureIntegrableGaloisEq2
public import Proofs.Measure.MeasureGaloisNumberField273

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private theorem aux_lem_23733 {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.aux_sym_49 (0 : w.W.M.F) R B e := by
  have hr : aux_sym_740 (0 : w.W.M.F) 0 := ⟨(aux_lem_31007 one_pos).2.1, (aux_lem_31007 one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).aux_sym_2728, (Ext.IsRat.aux_sym_2728 (MeasureIntegrableNs25.aux_lem_18671 _) hr).mono ?_ ?_, ?_⟩
  · simp [aux_sym_6440.aux_sym_8397]; linarith
  · rw [MeasureIntegrableNs25.aux_eq_zero_lem_2119]; linarith
  · have h_step_42243 : aux_sym_4249.aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
    rw [AuxNs284.dist_eq_lem_154 h_step_42243, aux_sym_6440.aux_sym_8397, abs_zero];   exact he

private theorem finset_eq_zero_lem_7 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (u : σ → X) :
    aux_sym_4518 (∅ : Finset σ) u = 0 := by
  unfold aux_sym_4518
  simp

private theorem finset_eq_zero_of_zmod_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (n : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, AuxNs5949 n (a α)) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) (ha0 : ∀ α, a α = 0) :
    (aux_sym_4518 Finset.univ fun α => w.aux_sym_345.aux_decl_194 P n (a α) (E α)) = 0 := by
  rw [← w.finset_of_zmod_nnreal_lem_9 P n a ha E hE (∅ : Finset σ) id (fun i hi => absurd hi (Finset.notMem_empty i))
    fun α _ => ha0 α]
  exact finset_eq_zero_lem_7 _

private theorem of_alg_hom_nnreal_lem_27 {ν : Type} [Fintype ν] [DecidableEq ν] {sc : AuxStruct286}
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hs : ∀ i, AuxNs5949 sc.n (a i)) (ha : ∀ i, a i = 0)
    (V : ν → aux_sym_1797 → 𝓞 L) : w.AuxNs6522 sc a V 0 := by
  classical
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  refine ⟨aux_sym_6440.aux_sym_8397, aux_lem_23733 w (by linarith) (by linarith) sc.aux_sym_1729.le, ?_⟩
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.aux_lem_2689 (ω := sc.ω) fun P _ => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  have hb := finset_eq_zero_of_zmod_nnreal_lem w P sc.n a hs E (by convert hE.1) ha
  rw [w.aux_sym_2057]
  calc dist (0 : (w.A.res P).M.F) _ = dist (0 : (w.A.res P).M.F) 0 := by congr 1
    _ = 0 := dist_self _
    _ ≤ sc.e := sc.aux_sym_1729.le

private theorem eq_of_list_lem_138 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (l : List σ)
    (u : σ → X) (q : σ → Bool) (hu : ∀ i ∈ l, q i = false → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = ((l.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    cases hq : q i
    · simp [List.filter_cons, hq, hu i List.mem_cons_self hq, ih']
    · simp [List.filter_cons, hq, ih']

private theorem dist_sum_le_of_list_lem_4 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (l : List σ)
    (u v : σ → X) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_eq_of_list_lem_11 {σ : Type} (l : List σ) (q : σ → Bool) (g : σ → ℝ) :
    ((l.filter q).map g).sum = (l.map fun i => if q i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases hq : q i <;> simp [List.filter_cons, hq, ih]

private theorem card_eq_of_finset_lem_16 {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hnd := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem sum_eq_of_list_lem_19 {σ : Type} (l : List σ) (g : σ → ℝ) (c d : ℝ) :
    (l.map fun i => g i * c + d).sum = (l.map g).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring


open Classical in
def algHomNnrealFinsetDef_3 {sc' : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc' i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (γ : ν) (X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) : w.W.M.F :=
  aux_sym_4518 Finset.univ fun τ' => if h : (γ, τ') ∈ aux_sym_4525 then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
theorem finset_of_alg_hom_exp_lem {sc sc' : AuxStruct286} (hω : w.AuxStruct101 sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ aux_sym_4525, a i = 0) (hs : ∀ i, AuxNs5949 sc.n (a i))
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc' i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (h_step_48508 : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : aux_sym_4525.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * aux_sym_4525.card * sc'.e ≤ sc.e) (h_step_23409 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (aux_sym_4525.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.aux_sym_9065 * (aux_sym_4525.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : ∀ γ, AuxNs2909 (X γ)) :
    w.AuxNs6522 sc a (fun γ => w.algHomDef_175 1 (X γ)) (aux_sym_4518 Finset.univ fun γ => w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h_step_34561, h_step_14462, h_step_37104, hT', h_step_157, he'0, h_step_4642, h_step_42496, h_step_15990, h_step_46660⟩ := sc'
  simp only at h_step_48508 hn hτ hε he h_step_23409 hG
  subst h_step_48508 hn hτ
  obtain ⟨N, h_step_50861⟩ : ∃ N, N = aux_sym_4525.card := ⟨_, rfl⟩
  rw [← h_step_50861] at hε he hN hG
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have hΛ := sc.fld_1990
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_41258 : (1 : ℝ) ≤ G' := by linarith
  have h_step_17960 : e' ≤ 1 := h_step_4642.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ' =>
    if h : (γ, τ') ∈ aux_sym_4525 then (J ⟨(γ, τ'), h⟩).Y (X γ) else 0
  let aux_sym_5829 : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ' => decide ((γ, τ') ∈ aux_sym_4525)
  let nm : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ', (γ, τ') ∈ aux_sym_4525)
  let h_step_7705 : ν → w.W.M.F := fun γ => w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ (X γ)
  have h_step_47635 : ∀ γ τ', τ' ∈ aux_sym_5829 γ → (γ, τ') ∈ aux_sym_4525 := fun γ τ' h => by simpa [aux_sym_5829] using h
  have h_step_31252 : ∀ γ, (¬ ∃ τ', (γ, τ') ∈ aux_sym_4525) → aux_sym_5829 γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ' _ h => hγ ⟨τ', by simpa using h⟩
  have hxy : ∀ γ, h_step_7705 γ = aux_sym_4518 Finset.univ (y γ) := by
    intro γ
    show w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ (X γ) = _
    unfold AuxNs1686.algHomNnrealFinsetDef_3
    congr 1
    funext τ'
    simp only [y]
  have aux_sym_7472 : ∀ γ, h_step_7705 γ = ((aux_sym_5829 γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    rw [hxy γ]
    show ((Finset.univ.toList.map (y γ)).foldr (· ⊞₂ ·) 0) = _
    exact eq_of_list_lem_138 _ _ _ fun τ' _ h => dif_neg (by simpa using h)
  have hout : (aux_sym_4518 Finset.univ fun γ => w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ (X γ)) = (nm.map h_step_7705).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map h_step_7705).foldr (· ⊞₂ ·) 0) = _
    exact eq_of_list_lem_138 _ _ _ fun γ _ hγ => by
      rw [aux_sym_7472 γ, h_step_31252 γ (by simpa using hγ)]; rfl
  have h_step_47938 : ∀ γ, (h_step_7705 γ).aux_sym_181 = 0 := fun γ => by
    rw [hxy γ]
    refine w.eq_zero_of_finset_lem_37 _ _ fun τ' _ => ?_
    by_cases h : (γ, τ') ∈ aux_sym_4525
    · simp only [y, dif_pos h]; exact ((J _).aux_sym_3123 _ (hX γ)).aux_sym_181
    · simp only [y, dif_neg h]; exact aux_sym_6440.aux_sym_8397
  have h_step_32411 : (aux_sym_4518 Finset.univ fun γ => w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ (X γ)).aux_sym_181 = 0 :=
    w.eq_zero_of_finset_lem_37 _ _ fun γ _ => h_step_47938 γ
  rcases Nat.eq_zero_or_pos N with aux_sym_6804 | hN1
  · have h_step_21010 : aux_sym_4525 = ∅ := Finset.card_eq_zero.1 (h_step_50861 ▸ aux_sym_6804)
    have hnm : nm = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ', hτ'⟩ := of_decide_eq_true h
      simp [h_step_21010] at hτ'
    rw [hout, hnm]
    exact of_alg_hom_nnreal_lem_27 w a hs (fun α => ha0 α (by simp [h_step_21010])) _
  have aux_sym_3331 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_step_24301 : (0 : ℝ) < N := by linarith
  obtain ⟨h_step_43490, h_step_7878, h_step_6787, h_step_50101, h_step_32809⟩ :=
    AuxNs6649.log_le_of_exp_lem_18 aux_sym_1538 hdc aux_sym_3331 hT h_step_41943 hep he1 hΛ h_step_41258 he'0 h_step_17960 h_step_23409 hN hG
  have aux_sym_9320 : ∀ γ, (aux_sym_5829 γ).length ≤ N := by
    intro γ
    rw [card_eq_of_finset_lem_16, h_step_50861]
    refine Finset.card_le_card_of_injOn (fun τ' => (γ, τ')) ?_ ?_
    · intro τ' hτ'; simpa using hτ'
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have hnm : nm.length ≤ N := by
    rw [card_eq_of_finset_lem_16, h_step_50861]
    calc _ ≤ (aux_sym_4525.image Prod.fst).card := Finset.card_le_card (by
          intro γ hγ
          obtain ⟨τ', h⟩ := of_decide_eq_true (Finset.mem_filter.1 hγ).2
          exact Finset.mem_image.2 ⟨(γ, τ'), h, rfl⟩)
      _ ≤ aux_sym_4525.card := Finset.card_image_le
  have hsum : (nm.map fun γ => ((aux_sym_5829 γ).length : ℝ)).sum ≤ N := by
    rw [sum_eq_of_list_lem_11, Finset.sum_map_toList]
    calc _ ≤ ∑ γ, ((aux_sym_5829 γ).length : ℝ) := Finset.sum_le_sum fun γ _ => by
          split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ γ, ∑ τ' : L ≃ₐ[ℚ] L, (if (γ, τ') ∈ aux_sym_4525 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [card_eq_of_finset_lem_16, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun τ' _ => ?_
          by_cases h : (γ, τ') ∈ aux_sym_4525 <;> simp [h]
      _ = ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ aux_sym_4525 then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
      _ = N := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, h_step_50861]
  have h_step_47349 : (nm.length : ℝ) ≤ N := by exact_mod_cast hnm
  have hinner : ∀ γ, w.aux_sym_49 (h_step_7705 γ) (2 * (N * (G' + 2)))
      (N * G' + w.aux_sym_9065 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
      ((aux_sym_5829 γ).length * e' + 20 * N * (e' / N)) ∧
      sc.ω.AuxNs6603 (sc.e / (4 * N)) fun P => dist (w.aux_sym_27 P (h_step_7705 γ))
        (((aux_sym_5829 γ).map fun τ' => w.aux_sym_27 P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
          2 * ((aux_sym_5829 γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N) := by
    intro γ
    obtain ⟨h1, h2⟩ := AuxNs6649.dist_log_le_of_card_lem_2 w (aux_sym_5829 γ) (aux_sym_9320 γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R₀ := G') (B₀ := G') (e₀ := e' / N) (e₁ := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ' h => by simp only [y, dif_pos (h_step_47635 γ τ' h)]; exact ((J _).aux_sym_3123 _ (hX γ)).aux_sym_181)
      (fun τ' h => by simp only [y, dif_pos (h_step_47635 γ τ' h)]; exact (J _).approx _ (hX γ))
      h_step_41258 (by linarith) (div_pos he'0 h_step_24301) (by rw [div_le_one h_step_24301]; linarith) (by positivity) rfl h_step_7878
    have hs : ((aux_sym_5829 γ).map fun _ => e').sum = (aux_sym_5829 γ).length * e' := by simp
    rw [hs] at h1 h2
    rw [aux_sym_7472 γ]
    exact ⟨h1, h2⟩
  let f : ν → ℝ := fun γ => ((aux_sym_5829 γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨h_step_42651, h_step_455⟩ := AuxNs6649.dist_log_le_of_card_lem_2 w nm hnm hN1 h_step_7705 f sc.ω hω
    (R₀ := 2 * (N * (G' + 2)))
    (B₀ := N * G' + w.aux_sym_9065 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (e₀ := e') (e₁ := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => h_step_47938 γ) (fun γ _ => (hinner γ).1) (by nlinarith) h_step_43490 he'0 h_step_17960 (by positivity) rfl h_step_6787
  have h_step_41701 : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have h_step_36914 : (nm.map f).sum =
      (nm.map fun γ => ((aux_sym_5829 γ).length : ℝ)).sum * e' + nm.length * (20 * N * (e' / N)) :=
    sum_eq_of_list_lem_19 nm _ e' _
  have h_step_10671 : (nm.map fun γ => ((aux_sym_5829 γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have h_step_2717 : (nm.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right h_step_47349 he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (nm.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right h_step_47349 (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨h_step_32411, ?_, ?_⟩
  · rw [hout]
    refine AuxNs1686.aux_sym_49.mono w h_step_42651 (by linarith) h_step_32809 ?_
    rw [h_step_36914, h_step_41701]
    nlinarith
  have h_step_33781 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) (Finset.univ : Finset aux_sym_4525) (fun _ => e')
    (fun i P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.AuxNs4512 P sc.n sc.τ E (fun o => aux_sym_1850 (w.aux_decl_33 i.1.2) (X i.1.1 o)) →
        dist (w.aux_sym_27 P ((J i).Y (X i.1.1))) (w.aux_sym_345.aux_decl_194 P sc.n (a i.1) E) ≤ e')
    fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← h_step_50861] at h_step_33781
  have h_step_23515 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) nm.toFinset (fun _ => sc.e / (4 * N))
    (fun γ P => dist (w.aux_sym_27 P (h_step_7705 γ)) (((aux_sym_5829 γ).map fun τ' => w.aux_sym_27 P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
      2 * ((aux_sym_5829 γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N))
    fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_23515
  have h_step_16653 : (nm.toFinset.card : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le nm) (by positivity)) hq
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω)
    (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_33781 h_step_23515) h_step_455) (by linarith) ?_
  rintro P _ ⟨⟨hn, hi⟩, hm⟩ E hE
  have h_step_23314 : ∀ i, AuxNs2909 (E i) := fun i => aux_sym_9833.aux_lem_23252 (by convert hE.1) i
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ' =>
    if (γ, τ') ∈ aux_sym_4525 then w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E (γ, τ')) else 0
  have hcin : ∀ γ, (aux_sym_4518 Finset.univ (c γ)) = ((aux_sym_5829 γ).map (c γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    show ((Finset.univ.toList.map (c γ)).foldr (· ⊞₂ ·) 0) = _
    exact eq_of_list_lem_138 _ _ _ fun τ' _ h => if_neg (by simpa using h)
  have h_step_43186 : (aux_sym_4518 Finset.univ fun γ => ((aux_sym_5829 γ).map (c γ)).foldr (· ⊞₂ ·) 0) =
      (nm.map fun γ => ((aux_sym_5829 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map _).foldr (· ⊞₂ ·) 0) = _
    exact eq_of_list_lem_138 _ _ _ fun γ _ hγ => by rw [h_step_31252 γ (by simpa using hγ)]; rfl
  have aux_sym_7077 := AuxNs6649.finset_mem_of_alg_hom_zmod_lem w P sc.n a hs E (by convert hE.1) aux_sym_4525 ha0
  have hcone : (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) =
      (nm.map fun γ => ((aux_sym_5829 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    rw [← h_step_43186, ← aux_sym_7077]
    congr 1
    funext γ
    rw [← hcin γ]
    rfl
  rw [hout]
  suffices h_step_32665 : dist (w.aux_sym_27 P ((nm.map h_step_7705).foldr (· ⊞₂ ·) 0))
      ((nm.map fun γ => ((aux_sym_5829 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤ sc.e by
    calc _ = dist (w.aux_sym_27 P ((nm.map h_step_7705).foldr (· ⊞₂ ·) 0))
          ((nm.map fun γ => ((aux_sym_5829 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) := by
          congr 1
      _ ≤ sc.e := h_step_32665
  have h_step_31000 : ∀ γ τ', ∀ hl : (γ, τ') ∈ aux_sym_4525,
      dist (w.aux_sym_27 P ((J ⟨(γ, τ'), hl⟩).Y (X γ))) (w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E (γ, τ'))) ≤ e' := by
    intro γ τ' hl
    refine hn ⟨(γ, τ'), hl⟩ (Finset.mem_univ _) (E (γ, τ')) ⟨h_step_23314 (γ, τ'), ?_⟩
    have h1 := hE.2 γ τ'
    convert h1 using 4 with o
    exact congrArg (w.aux_sym_3555 P sc.n) (w.eq_of_alg_hom_lem_149 τ' (X γ) o)
  have h_step_12338 : ∀ γ ∈ nm, ∀ τ' ∈ aux_sym_5829 γ, dist (w.aux_sym_27 P (y γ τ')) (c γ τ') ≤ e' := by
    intro γ _ τ' hτ'
    have hl := h_step_47635 γ τ' hτ'
    have hy : y γ τ' = (J ⟨(γ, τ'), hl⟩).Y (X γ) := dif_pos hl
    have hc : c γ τ' = w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E (γ, τ')) := if_pos hl
    rw [hy, hc]
    exact h_step_31000 γ τ' hl
  have hB : dist ((nm.map fun γ => ((aux_sym_5829 γ).map fun τ' => w.aux_sym_27 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((aux_sym_5829 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((aux_sym_5829 γ).length : ℝ)).sum * e' + nm.length * 0 := by
    rw [← sum_eq_of_list_lem_19]
    refine (dist_sum_le_of_list_lem_4 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    refine (dist_sum_le_of_list_lem_4 _ _ _).trans ?_
    calc ((aux_sym_5829 γ).map fun τ' => dist (w.aux_sym_27 P (y γ τ')) (c γ τ')).sum ≤ ((aux_sym_5829 γ).map fun _ => e').sum :=
          List.sum_le_sum fun τ' hτ' => h_step_12338 γ hγ τ' hτ'
      _ = ((aux_sym_5829 γ).length : ℝ) * e' + 0 := by simp
  have hA : dist ((nm.map fun γ => w.aux_sym_27 P (h_step_7705 γ)).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((aux_sym_5829 γ).map fun τ' => w.aux_sym_27 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((aux_sym_5829 γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N)) := by
    rw [← sum_eq_of_list_lem_19]
    refine (dist_sum_le_of_list_lem_4 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    have := hi γ (List.mem_toFinset.2 hγ)
    rw [h_step_41701] at this
    linarith
  calc _ ≤ _ := dist_triangle4 _ ((nm.map fun γ => w.aux_sym_27 P (h_step_7705 γ)).foldr (· ⊞₂ ·) 0)
        ((nm.map fun γ => ((aux_sym_5829 γ).map fun τ' => w.aux_sym_27 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) _
    _ ≤ (2 * (nm.map f).sum + 20 * N * e' + sc.e / 4) +
        ((nm.map fun γ => ((aux_sym_5829 γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N))) +
        ((nm.map fun γ => ((aux_sym_5829 γ).length : ℝ)).sum * e' + nm.length * 0) := add_le_add (add_le_add hm hA) hB
    _ ≤ sc.e := by
        rw [h_step_36914, h_step_41701]
        nlinarith

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
