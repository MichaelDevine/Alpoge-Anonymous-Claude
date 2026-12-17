module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.Scheme.SchemeIdealLocalRing4
public import Proofs.Scheme.SchemeLocalRingRingHom2
public import Proofs.Scheme.SchemeSheafLocalization
public import Proofs.NumberField.NumberFieldNormFinsetExists
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs416.AuxNs4368
open AlgebraicGeometry NumberField Finset aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs1316

section Norms
variable (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
include hL

theorem aux_le_lem_6726 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

theorem aux_eq_lem_5307 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

theorem norm_sum_le_lem {ι : Type} (S : Finset ι) (x : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, w.norm (x i) ≤ M) : w.norm (∑ i ∈ S, x i) ≤ w.bound 2 ^ S.card * M := by
  classical
  have hb := ((hL F).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    calc w.norm (x a + ∑ i ∈ S, x i)
        ≤ w.bound 2 * max (w.norm (x a)) (w.norm (∑ i ∈ S, x i)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ S.card * M) :=
          mul_le_mul_of_nonneg_left (max_le ((hx a (mem_insert_self a S)).trans
            (le_mul_of_one_le_left hM (one_le_pow₀ hb)))
            (ih fun i hi => hx i (mem_insert_of_mem hi))) (zero_le_one.trans hb)
      _ = w.bound 2 ^ (S.card + 1) * M := by ring

end Norms

theorem log_le_lem_636 {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ B) (hab : a ≤ B * b)
    (hba : b ≤ B * a) : |-Real.log a + Real.log b| ≤ Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 0 := le_antisymm (by simpa using hba) hb
    simp [this, Real.log_nonneg hB]
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := le_antisymm (not_lt.1 h) hb
    rw [this, mul_zero] at hab
    exact absurd hab (not_le.2 ha')
  rw [abs_le]
  constructor
  · have := Real.log_le_log ha' hab
    rw [Real.log_mul hB0.ne' hb'.ne'] at this
    linarith
  · have := Real.log_le_log hb' hba
    rw [Real.log_mul hB0.ne' ha'.ne'] at this
    linarith

section AuxNs6103
variable {k : Type} [Field k] {V : AuxNs4790 k}

theorem aux_lem_4301 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : aux_decl_704 U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : AuxNs1037 x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem of_sheaf_lem_8 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K}
    (hf : f ∈ algHomDef_261 Y x) : AuxNs1037 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

theorem mem_of_sheaf_lem_6 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : sumDef_33 Y U h) {x : V.X} (hx : x ∈ U.1) (l : Fin n) :
    h l ∈ algHomDef_261 Y x := by
  classical
  refine (hh x hx (h l)).2 ⟨Pi.single l 1, fun i => ?_, by simp [Pi.single_apply]⟩
  by_cases hi : i = l
  · rw [hi, Pi.single_eq_same]
    exact (aux_sym_5398 x).one_mem
  · rw [Pi.single_eq_of_ne hi]
    exact (aux_sym_5398 x).zero_mem

theorem aux_mem_lem_1793 (hC : AuxNs5790) (hU : AuxNs1896) {U U' : V.X.affineOpens}
    {s s' : ℕ} {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : aux_decl_704 U t)
    (ht' : aux_decl_704 U' t') (aux_sym_8036 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (O : ValuationSubring V.K)
    (hO : (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring ≤ O.toSubring) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, AuxNs1037 x g → g ∈ O := by
  have hsub : ∀ {r : ℕ} (u : Fin r → V.K), Set.range u ⊆ Set.range (Sum.elim t t') →
      ∀ f ∈ Algebra.adjoin k (Set.range u), f ∈ O :=
    fun u hu f hf => hO (Algebra.adjoin_mono hu hf)
  obtain ⟨x, hx, hdx⟩ := hC k V U O aux_sym_8036 fun f hf =>
    hsub t (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hsub t' (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

theorem prod_mem_of_finset_lem_22 {x : V.X} {ι : Type} (S : Finset ι) (b : ι → V.K)
    (hb : ∀ i ∈ S, AuxNs5534 x (b i)) : AuxNs5534 x (∏ i ∈ S, b i) := by
  refine Finset.prod_induction b (AuxNs5534 x) (fun _ _ h h' => h.mul h') ?_ hb
  have h1 : AuxNs1037 x 1 := (aux_sym_5398 x).one_mem
  exact ⟨one_ne_zero, h1, by simpa using h1⟩

theorem aux_lem_8368 (hC : AuxNs5790) (hU : AuxNs1896) (hS : AuxNs1423)
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : aux_decl_704 U t)
    (ht' : aux_decl_704 U' t') (aux_sym_8036 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : sumDef_33 Y U h) (hh' : sumDef_33 Y U' h') (j : Fin n') :
    ∃ a : Fin n → V.K, (∀ l, a l ∈ Algebra.adjoin k (Set.range (Sum.elim t t'))) ∧
      h' j = ∑ l, a l * h l := by
  classical
  let R : Subring V.K := (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring
  let N : Submodule R V.K := Submodule.span R (Set.range h)
  suffices hmem : h' j ∈ N by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
    exact ⟨fun l => c l, fun l => (c l).2, by rw [← hc]; rfl⟩
  by_contra hnot
  have htop : N.colon {h' j} ≠ ⊤ := fun htop =>
    hnot (by simpa using Submodule.mem_colon_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _))
  obtain ⟨B, h_step_30675, hCB⟩ := Ideal.image_subset_nonunits_valuationSubring _ htop
  obtain ⟨x, hx, hx', hxB⟩ := aux_mem_lem_1793 hC hU ht ht' aux_sym_8036 hne' B h_step_30675
  obtain ⟨c, hc, hfc⟩ := (hh x hx (h' j)).1 (mem_of_sheaf_lem_6 hh' hx' j)
  choose a b hab hb hba using fun l => hS k V U x (c l) hx (hc l)
  have hR : ∀ f, (∀ y ∈ U.1, AuxNs1037 y f) → f ∈ R := fun f hf =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) ((ht f).1 hf)
  have hβ : AuxNs5534 x (∏ l, b l) := prod_mem_of_finset_lem_22 _ _ fun l _ => hb l
  have h_step_37646 : (∏ l, b l) ∈ R := R.prod_mem fun l _ => hR _ fun y hy => (hab l y hy).2
  have h_step_37769 : (⟨_, h_step_37646⟩ : R) ∈ N.colon {h' j} := by
    refine Submodule.mem_colon_singleton.2 ?_
    have : (∏ l, b l) * h' j = ∑ l, ((∏ m ∈ univ.erase l, b m) * a l) * h l := by
      rw [hfc, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← hba l, ← prod_erase_mul _ _ (mem_univ l)]
      ring
    change (∏ l, b l) * h' j ∈ N
    rw [this]
    refine N.sum_mem fun l _ => ?_
    have h_step_36023 : (∏ m ∈ univ.erase l, b m) * a l ∈ R :=
      R.mul_mem (R.prod_mem fun m _ => hR _ fun y hy => (hab m y hy).2) (hR _ fun y hy => (hab l y hy).1)
    exact N.smul_mem (⟨_, h_step_36023⟩ : R) (Submodule.subset_span ⟨l, rfl⟩)
  have hnon := hCB ⟨_, h_step_37769, rfl⟩
  rcases (ValuationSubring.mem_nonunits_iff_or B).1 hnon with h0 | hinv
  · exact hβ.1 h0
  · exact hinv (hxB _ hβ.2.2)

end AuxNs6103

section Values
variable {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F] [Algebra k F]

theorem sum_lem_261 (P : V.AuxStruct13 F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, AuxNs1037 P.pt (u i)) : P.aux_sym_42 (∑ i ∈ S, u i) = ∑ i ∈ S, P.aux_sym_42 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), AuxStruct13.aux_lem_450, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha,
      P.aux_lem_4782 (hu a) ((aux_sym_5398 P.pt).sum_mem fun i _ => hu i), ih]

end Values

theorem number_field_norm_le_of_sheaf_lem (hL : AuxNs1230) (h_step_55255 : numberFieldNormDef_3) (hC : AuxNs5790)
    (hU : AuxNs1896) (hS : AuxNs1423) {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k}
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : aux_decl_704 U t)
    (ht' : aux_decl_704 U' t') (aux_sym_8036 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : sumDef_33 Y U h) (hh' : sumDef_33 Y U' h') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.aux_sym_42 (t' j)) ≤ w.bound N) →
          (⨆ j, w.norm (P.aux_sym_42 (h' j))) ≤ w.bound M * ⨆ l, w.norm (P.aux_sym_42 (h l)) := by
  choose a ha hsum using aux_lem_8368 hC hU hS ht ht' aux_sym_8036 hne' hh hh'
  choose aux_sym_696 h_step_55367 using fun j l => h_step_55255 k V _ (Sum.elim t t') (a j l) (ha j l) N
  refine ⟨2 ^ n * ∏ j, ∏ l, aux_sym_696 j l, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have h_step_25479 := (hL F).1 w
  have hreg : ∀ i, AuxNs1037 P.pt (Sum.elim t t' i) := by
    rintro (i | i)
    · exact aux_lem_4301 ht i hP
    · exact aux_lem_4301 ht' i hP'
  have aux_sym_7917 : ∀ i, w.norm (P.aux_sym_42 (Sum.elim t t' i)) ≤ w.bound N := by
    rintro (i | i)
    · exact hb i
    · exact hb' i
  have h_step_20598 : ∀ l, AuxNs1037 P.pt (h l) := fun l =>
    of_sheaf_lem_8 (mem_of_sheaf_lem_6 hh hP l)
  set S := ⨆ l, w.norm (P.aux_sym_42 (h l))
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun l => (h_step_25479 _ 0).2.2.1
  have hle : ∀ l, w.norm (P.aux_sym_42 (h l)) ≤ S := fun l =>
    le_ciSup (Set.finite_range fun l => w.norm (P.aux_sym_42 (h l))).bddAbove l
  have hM1 := ((hL F).2.1 w (∏ j, ∏ l, aux_sym_696 j l) 1).1
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS0)
  rw [hsum j, sum_lem_261 P _ fun l => (aux_sym_5398 P.pt).mul_mem (h_step_55367 j l F P w hreg aux_sym_7917).1 (h_step_20598 l),
    ← aux_eq_lem_5307 hL, mul_assoc]
  have := norm_sum_le_lem hL w univ (fun l => P.aux_sym_42 (a j l * h l))
    (mul_nonneg (zero_le_one.trans hM1) hS0) fun l _ => by
      rw [P.aux_lem_10141 (h_step_55367 j l F P w hreg aux_sym_7917).1 (h_step_20598 l), (h_step_25479 _ _).1]
      refine mul_le_mul ((h_step_55367 j l F P w hreg aux_sym_7917).2.trans (aux_le_lem_6726 hL w ?_)) (hle l)
        (h_step_25479 _ 0).2.2.1 (zero_le_one.trans hM1)
      exact (dvd_prod_of_mem (fun l => aux_sym_696 j l) (mem_univ l)).trans
        (dvd_prod_of_mem (fun j => ∏ l, aux_sym_696 j l) (mem_univ j))
  simpa using this

end AuxNs1316

open AuxNs1316 in
theorem aux_lem_4095 : AuxNs1316 := by
  intro hL h_step_31185 h_step_55255 h_step_17875 k _ _ V Y
  obtain ⟨q, s, 𝒜, aux_sym_8036, -⟩ := h_step_31185 k V Empty Empty.elim
  choose n₀ g hg₀ hgen using fun i => (h_step_17875 k V Y).2 (𝒜.U i)
  clear hg₀
  let H : Fin (q + 1) → Fin (∑ i, n₀ i) → V.K := fun i l => g i l
  have hH : ∀ i, sumDef_33 Y (𝒜.U i) (H i) := fun i =>
    hgen i _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h_step_6270 := fun (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F) =>
    AuxNs973.aux_sym_4372 𝒜 P (𝒜.covers P.pt) w
  refine ⟨fun F _ _ _ P w => -Real.log (⨆ l, w.norm (P.aux_sym_42 (H (h_step_6270 F P w).choose l))),
    fun x => ?_⟩
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, _, H i₀, s, 𝒜.t i₀, hx, hH i₀, 𝒜.aux_sym_9165 i₀, fun N => ?_⟩
  choose M hM using fun i => number_field_norm_le_of_sheaf_lem hL h_step_55255 aux_lem_19335 aux_lem_7603
    aux_lem_1298 (𝒜.aux_sym_9165 i₀) (𝒜.aux_sym_9165 i) (aux_sym_8036 i₀) (aux_sym_8036 i) (hH i₀) (hH i) N
  choose M' hM' using fun i => number_field_norm_le_of_sheaf_lem hL h_step_55255 aux_lem_19335 aux_lem_7603
    aux_lem_1298 (𝒜.aux_sym_9165 i) (𝒜.aux_sym_9165 i₀) (aux_sym_8036 i) (aux_sym_8036 i₀) (hH i) (hH i₀) N
  refine ⟨∏ i, M i * M' i, fun F _ _ _ P w hP _ aux_sym_7917 => ?_⟩
  obtain ⟨hc, h_step_51957⟩ := (h_step_6270 F P w).choose_spec
  set c := (h_step_6270 F P w).choose
  have h_step_33018 : ∀ j, w.norm (P.aux_sym_42 (𝒜.t c j)) ≤ w.bound N :=
    h_step_51957 i₀ hP _ ((hL F).2.1 w N 1).1 aux_sym_7917
  have h_step_25479 := (hL F).1 w
  have hdvd : ∀ {m : ℕ+}, m ∣ M c * M' c → w.bound m ≤ w.bound (∏ i, M i * M' i) := fun hm =>
    aux_le_lem_6726 hL w (hm.trans (dvd_prod_of_mem (fun i => M i * M' i) (mem_univ c)))
  have h₁ := hM c F P w hP hc aux_sym_7917 h_step_33018
  have h₂ := hM' c F P w hc hP h_step_33018 aux_sym_7917
  refine log_le_lem_636 (Real.iSup_nonneg fun l => (h_step_25479 _ 0).2.2.1)
    (Real.iSup_nonneg fun l => (h_step_25479 _ 0).2.2.1) ((hL F).2.1 w _ 1).1 ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_right _ _))
      (Real.iSup_nonneg fun l => (h_step_25479 _ 0).2.2.1))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_left _ _))
      (Real.iSup_nonneg fun l => (h_step_25479 _ 0).2.2.1))

end aux_sym_5167.AuxNs416.AuxNs4368
