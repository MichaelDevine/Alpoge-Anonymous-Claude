import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace AuxNs4592

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}


theorem aux_iff_lem_1921 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : aux_sym_6360 x ≤ aux_sym_6360 y ↔ y ≤ x := by
  unfold aux_sym_6360
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact_mod_cast Iff.rfl

theorem aux_sym_7409 {r : ℕ} (v : Fin r → Ω) : ∑ i, v i • (1 : Matrix (Fin r) (Fin r) Ω) i = v := by
  ext j
  simp [Finset.sum_apply, Matrix.one_apply]

theorem aux_le_lem_1919 (s δ J : ℝ) (hδ : 0 < δ) (aux_sym_5952 : -s < J) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s + q * J ∧ s + q * J ≤ max 0 s + δ := by
  by_cases hs : 0 ≤ s
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hs, by simp [hs, hδ.le]⟩
  replace hs := not_le.1 hs
  have h_step_35628 : 0 < J := by linarith
  have ha : -s / J < min 1 ((-s + δ) / J) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one h_step_35628]; exact aux_sym_5952
    · exact div_lt_div_of_pos_right (by linarith) h_step_35628
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn ha
  have h1 : -s < q * J := by rwa [div_lt_iff₀ h_step_35628] at aux_sym_1386
  have h2 : (q : ℝ) * J < -s + δ := by
    have := (lt_min_iff.1 aux_sym_5010).2
    rwa [lt_div_iff₀ h_step_35628] at this
  have h0 : (0 : ℝ) < q := lt_trans (div_pos (by linarith) h_step_35628) aux_sym_1386
  refine ⟨q, by exact_mod_cast h0.le, by exact_mod_cast (lt_min_iff.1 aux_sym_5010).1.le, by linarith, ?_⟩
  rw [max_eq_left hs.le]
  linarith

theorem aux_sym_334 (c : L) : t - algebraMap L Ω c ∈ (AuxNs345.aux_decl_417 : AuxNs345 L t).1 := by
  have h := (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem
    ((⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯) - ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩)
  simp only [map_sub] at h
  exact h

theorem eq_of_alg_hom_lem_269 (b : aux_sym_3292 L t) {c c' : L} (h : b.1 (t - algebraMap L Ω c) < 1)
    (h' : b.1 (t - algebraMap L Ω c') < 1) : c = c' := by
  by_contra aux_sym_8036
  have e := b.aux_eq_lem_84 (sub_ne_zero.2 (Ne.symm aux_sym_8036))
  have : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    have : algebraMap L Ω (c' - c) = (t - algebraMap L Ω c) - (t - algebraMap L Ω c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt h h')
  exact absurd e this.ne

theorem alg_hom_finset_lt_lem (hB : AuxNs311 L t) (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {p : aux_sym_3292 L t → Prop} (hp : AuxNs1717 p) (J : ℕ) :
    ∃ T : Finset L, T.card = J ∧ ∀ c ∈ T, ∀ b : aux_sym_3292 L t, b.1 (t - algebraMap L Ω c) < 1 → p b := by
  obtain ⟨s, hs⟩ := aux_sym_6281.finite AuxNs345.aux_decl_417 p hp
  have hfin : {c : L | ∃ b' ∈ s, b'.1 (t - algebraMap L Ω c) < 1}.Finite := by
    have h1 : (⋃ b' ∈ (s : Set (aux_sym_3292 L t)), {c : L | b'.1 (t - algebraMap L Ω c) < 1}).Finite :=
      s.finite_toSet.biUnion fun b' _ => Set.Subsingleton.finite fun c hc c' hc' => eq_of_alg_hom_lem_269 b' hc hc'
    refine h1.subset ?_
    rintro c ⟨b', hb', h⟩
    exact Set.mem_biUnion hb' h
  have := hB.char
  have : Infinite L := CharZero.infinite L
  obtain ⟨T, hT, hc⟩ := hfin.infinite_compl.exists_subset_card_eq J
  refine ⟨T, hc, fun c h_step_14040 b hb => (hs b).resolve_right ?_⟩
  rintro ⟨b', hb', e⟩
  exact hT h_step_14040 ⟨b', hb', by rwa [← e _ (aux_sym_334 c)]⟩



def aux_decl_313 (t : Ω) (T : Finset L) : Ω := ∏ c ∈ T, (t - algebraMap L Ω c)

theorem ne_zero_of_finset_lem_18 (hB : AuxNs311 L t) (T : Finset L) : aux_decl_313 t T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 fun h => hB.trans ?_
  rw [h]
  exact isAlgebraic_algebraMap c

theorem alg_hom_le_of_finset_lem_3 (b : aux_sym_3292 L t) (T : Finset L) (h : b.1 (aux_decl_313 t T) < 1) : ∃ c ∈ T,
    b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (aux_decl_313 t T) = b.1 (t - algebraMap L Ω c) ∧ b.1 t ≤ 1 := by
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 := by
    by_contra hn
    push Not at hn
    refine absurd h (not_lt.2 ?_)
    rw [aux_decl_313, map_prod]
    exact Finset.one_le_prod hn
  refine ⟨c, hc, hlt, ?_, ?_⟩
  · rw [aux_decl_313, map_prod, ← Finset.mul_prod_erase T _ hc, Finset.prod_eq_one, mul_one]
    intro c' hc'
    have aux_sym_8036 : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have e : t - algebraMap L Ω c' = (t - algebraMap L Ω c) + algebraMap L Ω (c - c') := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right, b.aux_eq_lem_84 (sub_ne_zero.2 aux_sym_8036)]
    rwa [b.aux_eq_lem_84 (sub_ne_zero.2 aux_sym_8036)]
  · have e := b.1.map_add (t - algebraMap L Ω c) (algebraMap L Ω c)
    rw [sub_add_cancel] at e
    exact e.trans (max_le hlt.le (b.alg_hom_le_lem c))

theorem aux_lem_7061 (b : aux_sym_3292 L t) (T : Finset L) :
    aux_sym_6360 (b.1 (aux_decl_313 t T)) - T.card * aux_sym_6360 (max 1 (b.1 t)) = if b.1 (aux_decl_313 t T) < 1 then aux_sym_6360 (b.1 (aux_decl_313 t T)) else 0 := by
  split_ifs with h
  · obtain ⟨c, -, -, -, ht⟩ := alg_hom_le_of_finset_lem_3 b T h
    simp [max_eq_left ht, aux_sym_1385]
  by_cases ht : b.1 t ≤ 1
  · have hle : b.1 (aux_decl_313 t T) ≤ 1 := by
      rw [aux_decl_313, map_prod]
      exact Finset.prod_le_one fun c _ => b.1.map_sub_le ht (b.alg_hom_le_lem c)
    have e : b.1 (aux_decl_313 t T) = 1 := le_antisymm hle (not_lt.1 h)
    simp [e, max_eq_left ht, aux_sym_1385]
  · push Not at ht
    have e : b.1 (aux_decl_313 t T) = b.1 t ^ T.card := by
      rw [aux_decl_313, map_prod, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun c _ => Valuation.map_sub_eq_of_lt_left _ ?_
      exact lt_of_le_of_lt (b.alg_hom_le_lem c) ht
    rw [e, aux_lem_27474, max_eq_right ht.le]
    ring



variable {r : ℕ}

theorem matrix_le_of_submodule_nnreal_lem (k : AuxStruct41) (hB : AuxNs311 L t) {ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0}
    (hν : AuxNs1126 ν (⊤ : Submodule Ω (Fin r → Ω))) (κ : Fin r → Ω) :
    AuxNs1717 fun b : aux_sym_3292 L t => AuxNs3290 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1 := by
  have dl := k.fld_761.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have aux_sym_2720 : Submodule.span Ω (Set.range (1 : Matrix (Fin r) (Fin r) Ω)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [← aux_sym_7409 v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω (1 : Matrix (Fin r) (Fin r) Ω) := by
    have e : (1 : Matrix (Fin r) (Fin r) Ω) = ⇑(Pi.basisFun Ω (Fin r)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    exact (Pi.basisFun Ω (Fin r)).linearIndependent
  have h1 := (dl.basis ν r (1 : Matrix (Fin r) (Fin r) Ω) (by rw [aux_sym_2720]; exact hν) hli).2.2.2
  have h2 := aux_lem_15195 (k.aux_sym_5298 hB) (Finset.univ.image κ)
  exact aux_lem_21580 ((k.aux_sym_5298 hB).both _ _ h1 h2) fun b hb =>
    ⟨hb.1, fun i => (hb.2 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1⟩

theorem aux_lem_159 (hB : AuxNs311 L t) (π : Ω) (q : ℚ) : ∃ u : Ω, u ^ q.den = π ^ q.num.toNat := by
  have := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq _ q.den_pos

theorem aux_ne_zero_lem_1122 {π u : Ω} {q : ℚ} (hπ : π ≠ 0) (hu : u ^ q.den = π ^ q.num.toNat) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow q.den_pos.ne'] at hu
  exact pow_ne_zero _ hπ hu.symm

theorem eq_of_valuation_nnreal_lem_17 {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq : 0 ≤ q) (hu : u ^ q.den = π ^ q.num.toNat) :
    aux_sym_6360 (b u) = q * aux_sym_6360 (b π) := by
  have h := congrArg (fun x => aux_sym_6360 (b x)) hu
  simp only [map_pow, aux_lem_27474] at h
  have hn : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [hn] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

theorem aux_lem_11135 {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (aux_sym_2439 : 0 ≤ q) (aux_sym_1386 : q ≤ 1) (hπ : π ≠ 0)
    (hu : u ^ q.den = π ^ q.num.toNat) (h : b π < 1) : b u ≤ 1 ∧ b π ≤ b u := by
  have e := eq_of_valuation_nnreal_lem_17 (b := b) aux_sym_2439 hu
  have h_step_19738 : 0 < b π := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 hπ)
  have pu : 0 < b u := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 (aux_ne_zero_lem_1122 hπ hu))
  have aux_sym_7933 : 0 ≤ aux_sym_6360 (b π) := by
    rw [← aux_sym_1385]
    exact (aux_iff_lem_1921 one_pos h_step_19738).2 h.le
  have h_step_36723 : (q : ℝ) ≤ 1 := by exact_mod_cast aux_sym_1386
  have h_step_20504 : (0 : ℝ) ≤ q := by exact_mod_cast aux_sym_2439
  constructor
  · refine (aux_iff_lem_1921 one_pos pu).1 ?_
    rw [aux_sym_1385, e]
    exact mul_nonneg h_step_20504 aux_sym_7933
  · refine (aux_iff_lem_1921 pu h_step_19738).1 ?_
    rw [e]
    exact mul_le_of_le_one_left aux_sym_7933 h_step_36723

def aux_sym_3663 (ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0) (π : Ω) (u : Fin r → Ω) : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0 :=
  fun b v => if b.1 π < 1 then Finset.univ.sup fun i => b.1 (u i * v i) else ν b v

theorem finset_eq_of_nnreal_lem_7 {ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : aux_sym_3292 L t} (h : b.1 π < 1)
    (v : Fin r → Ω) : aux_sym_3663 ν π u b v = Finset.univ.sup fun i => b.1 (u i * v i) := by
  simp [aux_sym_3663, h]

theorem eq_of_nnreal_lem_151 {ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : aux_sym_3292 L t} (h : ¬b.1 π < 1)
    (v : Fin r → Ω) : aux_sym_3663 ν π u b v = ν b v := by
  simp [aux_sym_3663, h]

theorem matrix_finset_of_valuation_lem (b : Valuation Ω ℝ≥0) {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    AuxNs3290 b (fun v : Fin r → Ω => Finset.univ.sup fun i => b (u i * v i)) (Matrix.diagonal fun i => (u i)⁻¹) := by
  intro a
  have e : ∑ i, a i • (Matrix.diagonal fun i => (u i)⁻¹) i = fun j => a j * (u j)⁻¹ := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply]
  simp only [e]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_inv_cancel₀ (hu i), mul_one]

theorem matrix_submodule_eq_lem_4 {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    Submodule.span Ω (Set.range (Matrix.diagonal fun i => (u i)⁻¹)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have e : ∑ i, (v i * u i) • (Matrix.diagonal fun i => (u i)⁻¹) i = v := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply, hu j]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end AuxNs4592

open AuxNs4592

theorem aux_sym_7780 : auxDef_10226 := by
  intro k aux_sym_3262 h_step_4223 L Ω _ _ _ t hB r ν hν κ ε hκ hε
  have aux_sym_6281 := k.aux_sym_5298 hB
  have hI := aux_sym_6281.fld_1035
  have hA := aux_sym_6281.both
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, ∀ i, s i = aux_sym_302 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i :=
    ⟨_, fun _ => rfl⟩
  have aux_sym_6035 : 0 < ε / (r + 1) := by positivity
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : ℕ, ∀ i, -s i < J := by
    refine ⟨⌈∑ i, |s i|⌉₊ + 1, fun i => ?_⟩
    have h1 : -s i ≤ ∑ j, |s j| := (neg_le_abs (s i)).trans
      (Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    push_cast
    linarith [Nat.le_ceil (∑ j, |s j|)]
  choose q aux_sym_2439 aux_sym_1386 h_step_5671 h_step_31836 using fun i => aux_le_lem_1919 (s i) (ε / (r + 1)) J aux_sym_6035 (aux_sym_5952 i)
  obtain ⟨T, h_step_39332, hT⟩ := alg_hom_finset_lt_lem hB aux_sym_6281 (matrix_le_of_submodule_nnreal_lem k hB hν κ) J
  have aux_sym_5293 : aux_decl_313 t T ≠ 0 := ne_zero_of_finset_lem_18 hB T
  choose u hu using fun i => aux_lem_159 hB (aux_decl_313 t T) (q i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => aux_ne_zero_lem_1122 aux_sym_5293 (hu i)
  have aux_sym_3024 : ∀ b : aux_sym_3292 L t, b.1 (aux_decl_313 t T) < 1 →
      (AuxNs3290 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1) ∧
        ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (aux_decl_313 t T) = b.1 (t - algebraMap L Ω c) := by
    intro b h
    obtain ⟨c, hc, hlt, he, -⟩ := alg_hom_le_of_finset_lem_3 b T h
    exact ⟨hT c hc b hlt, c, hc, hlt, he⟩
  have hle : aux_sym_3663 ν (aux_decl_313 t T) u ≤ ν := by
    intro b v
    by_cases h : b.1 (aux_decl_313 t T) < 1
    · have h_step_2341 := (aux_sym_3024 b h).1.1 v
      rw [aux_sym_7409] at h_step_2341
      rw [finset_eq_of_nnreal_lem_7 h, h_step_2341]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [map_mul]
      exact mul_le_of_le_one_left (by positivity) (aux_lem_11135 (aux_sym_2439 i) (aux_sym_1386 i) aux_sym_5293 (hu i) h).1
    · rw [eq_of_nnreal_lem_151 h]
  have aux_sym_1012 : AuxNs1126 (aux_sym_3663 ν (aux_decl_313 t T) u) (⊤ : Submodule Ω (Fin r → Ω)) := by
    obtain ⟨hl, N, r', e, aux_sym_7598, aux_sym_8919, hae⟩ := hν
    obtain ⟨N', hNN, hA', -⟩ := aux_sym_6281.level N
      (insert (aux_decl_313 t T) ((Finset.univ.image fun p : Fin r' × Fin r => e p.1 p.2) ∪ Finset.univ.image u))
    have fix : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (x : Ω), x ∈ N'.1 → γ x = x := fun γ x hx => γ.commutes ⟨x, hx⟩
    refine ⟨fun b => ?_, N', r', e, aux_sym_7598, ?_, ?_⟩
    · by_cases h : b.1 (aux_decl_313 t T) < 1
      · exact ⟨r, _, matrix_submodule_eq_lem_4 hu0, (matrix_finset_of_valuation_lem b.1 hu0).congr fun v _ => (finset_eq_of_nnreal_lem_7 h v).symm⟩
      · exact (hl b).congr fun v _ => (eq_of_nnreal_lem_151 h v).symm
    · intro γ b b' h_step_27897 a
      have h_step_8926 : γ (aux_decl_313 t T) = aux_decl_313 t T := fix γ _ (hA' _ (Finset.mem_insert_self _ _))
      have aux_sym_4002 : ∀ i, γ (u i) = u i := fun i => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
      have aux_sym_7073 : ∀ i j, γ (e i j) = e i j := fun i j => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin r' × Fin r => e p.1 p.2)
          (Finset.mem_univ (i, j))))))
      have hb : b'.1 (aux_decl_313 t T) = b.1 (aux_decl_313 t T) := by rw [h_step_27897, h_step_8926]
      by_cases h : b.1 (aux_decl_313 t T) < 1
      · rw [finset_eq_of_nnreal_lem_7 h, finset_eq_of_nnreal_lem_7 (hb ▸ h)]
        refine Finset.sup_congr rfl fun i _ => ?_
        have key : γ ((∑ j, a j • e j) i) = (∑ j, γ (a j) • e j) i := by
          simp [Finset.sum_apply, map_sum, map_mul, aux_sym_7073]
        rw [h_step_27897, map_mul, aux_sym_4002, key]
      · rw [eq_of_nnreal_lem_151 h, eq_of_nnreal_lem_151 (by rwa [hb])]
        exact aux_sym_8919 (aux_decl_171 hNN γ) b b' h_step_27897 a
    · obtain ⟨a, ha, hp⟩ := hA _ _ hae (⟨aux_decl_313 t T, aux_sym_5293, fun b hb => hb⟩ : AuxNs1717 fun b : aux_sym_3292 L t => b.1 (aux_decl_313 t T) = 1)
      refine ⟨a, ha, fun b hb => (hp b hb).1.congr fun v _ => (eq_of_nnreal_lem_151 ?_ v).symm⟩
      rw [(hp b hb).2]
      exact lt_irrefl 1
  have aux_sym_5417 : algHomFinsetDef_4 (aux_sym_3663 ν (aux_decl_313 t T) u) κ := by
    obtain ⟨Z, aux_sym_5944⟩ := hκ
    refine ⟨Z ∪ T, fun b => ?_⟩
    by_cases h : b.1 (aux_decl_313 t T) < 1
    · obtain ⟨⟨-, h_step_9480⟩, c, hc, -, he⟩ := aux_sym_3024 b h
      refine ⟨c, Finset.mem_union_right _ hc, fun v aux_sym_6589 => ?_⟩
      rw [finset_eq_of_nnreal_lem_7 h, Finset.sup_le_iff] at aux_sym_6589
      rw [dotProduct, Finset.sum_mul]
      refine Valuation.map_sum_le _ fun i _ => ?_
      have h2 := (aux_lem_11135 (aux_sym_2439 i) (aux_sym_1386 i) aux_sym_5293 (hu i) h).2
      have h_step_41242 := aux_sym_6589 i (Finset.mem_univ i)
      rw [map_mul] at h_step_41242
      rw [map_mul, map_mul, ← he]
      calc b.1 (κ i) * b.1 (v i) * b.1 (aux_decl_313 t T) ≤ 1 * b.1 (v i) * b.1 (u i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (h_step_9480 i) (by positivity)) h2 (by positivity) (by positivity)
        _ = b.1 (u i) * b.1 (v i) := by ring
        _ ≤ 1 := h_step_41242
    · obtain ⟨c, hc, h_step_8070⟩ := aux_sym_5944 b
      exact ⟨c, Finset.mem_union_left _ hc, fun v aux_sym_6589 => h_step_8070 v (by rwa [eq_of_nnreal_lem_151 h] at aux_sym_6589)⟩
  obtain ⟨⟨m, hm⟩, -, hdiag⟩ := h_step_4223 L Ω t hB r ν hν 1 (by simp)
  obtain ⟨-, hsum', h_step_32428⟩ := h_step_4223 L Ω t hB r (aux_sym_3663 ν (aux_decl_313 t T) u) aux_sym_1012 1 (by simp)
  let m₀ : aux_sym_3292 L t → Matrix (Fin r) (Fin r) Ω := fun b => if b.1 (aux_decl_313 t T) < 1 then 1 else m b
  let m₁ : aux_sym_3292 L t → Matrix (Fin r) (Fin r) Ω := fun b =>
    if b.1 (aux_decl_313 t T) < 1 then Matrix.diagonal (fun i => (u i)⁻¹) else m b
  have aux_sym_4786 : AuxNs2322 ν 1 m₀ := by
    intro b
    by_cases h : b.1 (aux_decl_313 t T) < 1
    · simp only [m₀, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), (aux_sym_3024 b h).1.1⟩
    · simp only [m₀, h, ite_false]
      exact hm b
  have aux_sym_9572 : AuxNs2322 (aux_sym_3663 ν (aux_decl_313 t T) u) 1 m₁ := by
    intro b
    by_cases h : b.1 (aux_decl_313 t T) < 1
    · simp only [m₁, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_lt hij),
        (matrix_finset_of_valuation_lem b.1 hu0).congr fun v _ => (finset_eq_of_nnreal_lem_7 h v).symm⟩
    · simp only [m₁, h, ite_false]
      exact ⟨(hm b).1, (hm b).2.congr fun v _ => (eq_of_nnreal_lem_151 h v).symm⟩
  have aux_sym_8265 := aux_sym_3262.fld_1828 L Ω t hB
  have hP := aux_sym_6281.product (aux_decl_313 t T) aux_sym_5293
  let φ : aux_sym_3292 L t → ℝ := fun b => aux_sym_6360 (b.1 (aux_decl_313 t T)) - T.card * aux_sym_6360 (max 1 (b.1 t))
  have h_step_22458 : AuxNs46 φ := AuxNs46.map₂ hA (fun x y => x - T.card * y) (by simp) hP.1 aux_sym_8265.1
  have h_step_32964 : aux_sym_181 φ = J := by
    have aux_sym_4074 : AuxNs46 ((T.card : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) :=
      AuxNs46.map₂ hA (fun x _ => T.card * x) (by simp) aux_sym_8265.1 aux_sym_8265.1
    have e1 : φ = (fun b => aux_sym_6360 (b.1 (aux_decl_313 t T))) - (T.card : ℝ) • (fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) := by
      funext b
      simp [φ]
    rw [e1, hI.aux_sym_60 hA hP.1 aux_sym_4074, hI.smul _ _ aux_sym_8265.1, hP.2, aux_sym_8265.2.1, h_step_39332]
    ring
  have aux_sym_5024 : ∀ i, aux_sym_302 (Ω := Ω) (aux_sym_3663 ν (aux_decl_313 t T) u) (1 : Matrix (Fin r) (Fin r) Ω) i = s i + q i * J := by
    intro i
    obtain ⟨-, hs0, hm0⟩ := hdiag m₀ aux_sym_4786 i
    obtain ⟨-, -, hm1⟩ := h_step_32428 m₁ aux_sym_9572 i
    have hqs : AuxNs46 ((q i : ℝ) • φ) := AuxNs46.map₂ hA (fun x _ => q i * x) (by simp) h_step_22458 h_step_22458
    have aux_sym_2202 : (fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (m₁ b i i))) = (fun b => -aux_sym_6360 (b.1 (m₀ b i i))) + (q i : ℝ) • φ := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m₀, m₁, φ]
      rw [aux_lem_7061 b T]
      by_cases h : b.1 (aux_decl_313 t T) < 1
      · simp only [h, ite_true, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, aux_sym_1385, map_inv₀, aux_eq_lem_503,
          eq_of_valuation_nnreal_lem_17 (b := b.1) (aux_sym_2439 i) (hu i)]
        ring
      · simp only [h, ite_false]
        ring
    rw [← hm1, aux_sym_2202, hI.add _ _ hs0 hqs, hI.smul _ _ h_step_22458, hm0, h_step_32964, hs]
  refine ⟨aux_sym_3663 ν (aux_decl_313 t T) u, aux_sym_1012, hle, aux_sym_5417, fun i => ?_, ?_⟩
  · rw [aux_sym_5024 i]
    exact h_step_5671 i
  · rw [← hsum']
    simp only [aux_sym_5024]
    have hr : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ i, (s i + q i * J) ≤ ∑ i, (max 0 (s i) + ε / (r + 1)) :=
          Finset.sum_le_sum fun i _ => h_step_31836 i
      _ = ∑ i, max 0 (s i) + r * (ε / (r + 1)) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ i, max 0 (aux_sym_302 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε := by
          simp only [hs]
          linarith

end aux_sym_5167.AuxNs6225.AuxNs18
