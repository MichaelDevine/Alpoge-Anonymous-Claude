module
public import Proofs.Sheaf.SheafNumberFieldPlace
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry NumberField Module TopologicalSpace aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs5787

private theorem aux_lem_17 {k : Type} [Field k] (V : AuxNs4790 k)
    (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) {h_step_36316 : ⋀[V.K]^V.dim Ω[V.K⁄k]} (h₀ : h_step_36316 ≠ 0)
    (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : ∃ f : V.K, f • h_step_36316 = ω := by
  have : Module.Finite V.K Ω[V.K⁄k] := Module.finite_of_rank_eq_nat hrank
  have hfin : finrank V.K (⋀[V.K]^V.dim Ω[V.K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_of_rank_eq hrank, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' h_step_36316 h₀).1 hfin ω

private theorem norm_log_of_number_field_lem_2 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) :
    (Function.support fun w : aux_sym_9762 F => Real.log (⨆ i, w.norm (x i))).Finite := by
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => ((hPL F).2.2.1 (x i) i.2).1).subset ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (x i))
  rw [Function.mem_support, ← hi] at hw
  have hx : x i ≠ 0 := fun h => hw (by rw [h, ((hPL F).1 w 0 0).2.2.2.1.2 rfl, Real.log_zero])
  exact Set.mem_iUnion.2 ⟨⟨i, hx⟩, fun h => hw (by rw [h, Real.log_one])⟩

private theorem log_of_number_field_lem_2 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) : (Function.support fun w : aux_sym_9762 F => Real.log (w.bound N)).Finite := by
  refine ((hPL F).2.2.1 ((N : ℕ) : F) (Nat.cast_ne_zero.2 N.ne_zero)).1.subset ?_
  intro w hw h
  apply hw
  change Real.log (w.bound N) = 0
  rw [show w.bound N = 1 by simp only [aux_sym_9762.bound]; rw [h]; simp]
  exact Real.log_one

private theorem log_le_of_number_field_lem_13 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F]
    (w : aux_sym_9762 F) (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hPL F).2.1 w N N).1

private theorem sum_eq_lem_571 {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    ∑ᶠ x, (f x + g x + c * h x + e x) = ∑ᶠ x, f x + ∑ᶠ x, g x + c * ∑ᶠ x, h x + ∑ᶠ x, e x := by
  have hch : (Function.support fun x => c * h x).Finite :=
    hh.subset fun x hx => right_ne_zero_of_mul hx
  have hfg : (Function.support fun x => f x + g x).Finite :=
    (hf.union hg).subset (Function.support_add _ _)
  rw [finsum_add_distrib ((hfg.union hch).subset (Function.support_add _ _)) he,
    finsum_add_distrib hfg hch, finsum_add_distrib hf hg, mul_finsum]

private theorem aux_lem_10920 {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    (Function.support fun x => f x + g x + c * h x + e x).Finite := by
  refine ((hf.union hg).union (hh.union he)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hx (by simp [hn.1.1, hn.1.2, hn.2.1, hn.2.2])

end AuxNs5787

open AuxNs5787 in
theorem aux_lem_20065 : AuxNs5787 := by
  intro hPL h_step_25124 h_step_8023 hCE hSB hHG h_step_50695 h_step_11496 h_step_26455 h_step_14151 h_step_40482 h_step_2522 h_step_49886 h_step_38647 k _ _ V D hD a N ω hω r ε hε
  classical
  obtain ⟨-, K, h_step_36316, hK⟩ := hCE k (auxDef_13438 V)
  obtain ⟨D', h_step_26255, h_step_34448, h_step_44780⟩ := h_step_26455 k (auxDef_13438 V) D hD
  obtain ⟨A, h_step_10372, h_step_37170⟩ := h_step_14151 k V
  obtain ⟨h_step_55577, h_step_10913⟩ := h_step_25124 k (auxDef_13438 V) K
  obtain ⟨aux_sym_7133, h_step_54600⟩ := h_step_25124 k (auxDef_13438 V) D'
  obtain ⟨aux_sym_966, h_step_22731⟩ := h_step_25124 k (auxDef_13438 V) A
  choose f hf using fun i => aux_lem_17 (auxDef_13438 V) (h_step_11496 k _) hK.1 (ω i)
  have h_step_6366 : ∀ i x, AuxNs1037 x (f i * (K.eqn x * D'.eqn x * A.eqn x ^ a)) := fun i =>
    h_step_2522 k V D K D' A h_step_36316 a (f i) hK h_step_26255 h_step_10372 (by rw [hf i]; exact hω i)
  have h_step_43120 : ∀ i : {i // f i ≠ 0}, ∃ (Z : Closeds V.X) (M : ℕ+), Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (auxDef_13438 V).AuxStruct13 F)
        (w : aux_sym_9762 F), P.pt ∉ Z → Real.log (w.norm (P.aux_sym_42 (f i))) ≤
          h_step_55577 F P w + aux_sym_7133 F P w + a * aux_sym_966 F P w + Real.log (w.bound M) := by
    intro i
    obtain ⟨Z, M, aux_sym_5944, hb⟩ := hSB k (auxDef_13438 V) (Fin 3) ![K, D', A] ![h_step_55577, aux_sym_7133, aux_sym_966]
      ![1, 1, (a : ℤ)] (f i) (by intro j; fin_cases j; exacts [h_step_10913, h_step_54600, h_step_22731]) i.2
      (by
        intro x
        rw [Fin.prod_univ_three]
        change AuxNs1037 x (f i * (K.eqn x ^ (1 : ℤ) * D'.eqn x ^ (1 : ℤ) * A.eqn x ^ (a : ℤ)))
        rw [zpow_one, zpow_one, zpow_natCast]
        exact h_step_6366 i x)
    refine ⟨Z, M, aux_sym_5944, fun F _ _ _ P w hP => ?_⟩
    have hbw := hb F P w hP
    rw [Fin.sum_univ_three] at hbw
    refine hbw.trans_eq ?_
    change ((1 : ℤ) : ℝ) * h_step_55577 F P w + ((1 : ℤ) : ℝ) * aux_sym_7133 F P w + ((a : ℤ) : ℝ) * aux_sym_966 F P w + _ = _
    push_cast
    ring
  choose aux_sym_4529 aux_sym_7035 h_step_44884 hMs using h_step_43120
  obtain ⟨aux_sym_8118, aux_sym_3777, h_step_832⟩ := h_step_50695 k (auxDef_13438 V)
  obtain ⟨aux_sym_7681, h_step_18853, hu⟩ := aux_sym_8118 ((Set.range fun i : {i // f i ≠ 0} => f i) ∪
      Set.range fun i => V.coord i / V.coord 0) ((Set.finite_range _).union (Set.finite_range _))
    (by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact i.2 hi
      · exact div_ne_zero (V.aux_sym_10820 i) (V.aux_sym_10820 0) hi)
  obtain ⟨h_step_50839, h_step_27326, hKs⟩ := aux_sym_3777 K
  obtain ⟨aux_sym_3974, h_step_8684, hAs⟩ := aux_sym_3777 A
  obtain ⟨aux_sym_10506, aux_sym_4453, h_step_50309, hB⟩ := h_step_49886 k V D D' aux_sym_7133 hD h_step_26255 h_step_54600
  have hAx : ∀ x : V.X, ∃ b, x ∈ (V.aux_sym_7565 b).1 ∧
      AuxNs5534 (V := auxDef_13438 V) x ((V.coord 0 / V.coord b) / A.eqn x) := fun x =>
    let ⟨b, hb⟩ := V.fld_1630 x
    ⟨b, hb, h_step_10372 b x hb⟩
  have h_step_38551 : ∀ (x : V.X) (b i : Fin (V.M + 1)), V.coord i / V.coord 0 * A.eqn x =
      V.coord i / V.coord b * ((V.coord 0 / V.coord b) / A.eqn x)⁻¹ := by
    intro x b i
    have := V.aux_sym_10820 0
    have := V.aux_sym_10820 b
    have := A.aux_ne_zero_lem_859 x
    field_simp
  obtain ⟨aux_sym_655, aux_sym_11007, aux_sym_8136, h_step_11640, hH⟩ := hHG k (auxDef_13438 V) A aux_sym_966 (V.M + 1)
    (fun i => V.coord i / V.coord 0) h_step_22731
    (fun i x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      rw [pow_one, h_step_38551 x b i]
      exact (aux_sym_5398 x).mul_mem ((V.aux_sym_5640 b x).1 hb i) hu.2.2)
    (fun x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      refine ⟨b, ?_⟩
      rw [h_step_38551 x b b, div_self (V.aux_sym_10820 b), one_mul]
      exact hu.aux_decl_130)
  obtain ⟨h_step_24885, h_step_29368, h_step_30826⟩ := h_step_832 {i // f i ≠ 0} aux_sym_4529 h_step_44884
  obtain ⟨aux_sym_1421, h_step_14523, h_step_40293⟩ := h_step_38647 k (auxDef_13438 V) K A 1 (fun _ => D') ⟨h_step_36316, hK⟩ h_step_37170
    (fun _ => h_step_34448) r ε hε
  obtain ⟨Z, aux_sym_5944, h_step_43784⟩ := h_step_832 (Fin 7) ![aux_sym_1421, h_step_24885, aux_sym_7681, h_step_50839, aux_sym_3974, aux_sym_10506, aux_sym_655]
    (by intro i; fin_cases i; exacts [h_step_14523, h_step_29368, h_step_18853, h_step_27326, h_step_8684, h_step_50309, h_step_11640])
  obtain ⟨C₁, hC₁⟩ := h_step_40293 h_step_55577 aux_sym_966 (fun _ => aux_sym_7133) h_step_10913 h_step_22731 (fun _ => h_step_54600)
  refine ⟨Z, C₁ + 2 * finrank ℚ k * (Real.log ((∏ i, aux_sym_7035 i : ℕ+) : ℕ) + Real.log (aux_sym_4453 : ℕ)) +
    (a + ε) * aux_sym_8136, aux_sym_5944, ?_⟩
  intro F _ _ _ hr P h_step_8033 h_step_49761 y z hy hz
  have hnot : ∀ i, P.pt ∉ ![aux_sym_1421, h_step_24885, aux_sym_7681, h_step_50839, aux_sym_3974, aux_sym_10506, aux_sym_655] i := fun i h => h_step_8033 (h_step_43784 i h)
  obtain ⟨P', h_step_23194, hP'⟩ := h_step_40482 k V F P
  have h_step_9001 : P'.pt ∉ aux_sym_1421 := h_step_23194 ▸ hnot 0
  have h_step_49448 : P'.pt ∉ h_step_24885 := h_step_23194 ▸ hnot 1
  have h_step_32599 : P'.pt ∉ aux_sym_7681 := h_step_23194 ▸ hnot 2
  have hPK : P'.pt ∉ h_step_50839 := h_step_23194 ▸ hnot 3
  have h_step_13420 : P'.pt ∉ aux_sym_3974 := h_step_23194 ▸ hnot 4
  have h_step_55255 : P'.pt ∉ aux_sym_10506 := h_step_23194 ▸ hnot 5
  have h_step_31056 : P'.pt ∉ aux_sym_655 := h_step_23194 ▸ hnot 6
  obtain ⟨c, hc, hyc⟩ := hP' (Fin (V.M + 1)) V.K (V.coord 0) (fun i => V.coord i / V.coord 0) y
    (V.aux_sym_10820 0) (fun i => Or.inr (hu _ (hnot 2) _ (Or.inr ⟨i, rfl⟩)))
    (by
      convert hy using 1
      funext i
      rw [smul_eq_mul, div_mul_cancel₀ _ (V.aux_sym_10820 0)])
  obtain ⟨c', hc', aux_sym_1439⟩ := hP' (Fin (N + 1)) _ h_step_36316 f z hK.1
    (fun i => by
      by_cases h : f i = 0
      exacts [Or.inl h, Or.inr (hu _ (hnot 2) _ (Or.inl ⟨⟨i, h⟩, rfl⟩))])
    (by
      convert hz using 1
      funext i
      exact hf i)
  have h_step_18726 : z ≠ 0 := by
    obtain ⟨-, b, -, -, ⟨i, hi⟩, hzb⟩ := hz
    intro h0
    have h1 := congr_fun h0 i
    rw [hzb i] at h1
    exact (hi.map (P.iso.toRingHom.comp (V.X.residue P.pt).hom)).ne_zero h1
  have hx0 : (fun i => P'.aux_sym_42 (f i)) ≠ 0 := fun h => h_step_18726 (by
    rw [aux_sym_1439]
    exact (congrArg (c' • ·) h).trans (smul_zero c'))
  have h_step_7558 : P'.aux_sym_42 0 = 0 := by simpa using P'.aux_sym_1622 0
  have h_step_21006 : (0 : ℝ) < finrank k F := by
    have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact_mod_cast Module.finrank_pos
  have h_step_2756 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hsK := h_step_8023 k _ K h_step_55577 h_step_10913 F P' fun h => hPK (hKs h)
  have h_step_33768 := h_step_8023 k _ D' aux_sym_7133 h_step_54600 F P' (by rw [h_step_44780, h_step_23194]; exact h_step_49761)
  have hsA := h_step_8023 k _ A aux_sym_966 h_step_22731 F P' fun h => h_step_13420 (hAs h)
  have h_step_13710 : ∀ (w : aux_sym_9762 F) (j : {i // f i ≠ 0}),
      Real.log (w.bound (aux_sym_7035 j)) ≤ Real.log (w.bound (∏ i, aux_sym_7035 i)) := by
    intro w j
    rw [← Finset.mul_prod_erase Finset.univ aux_sym_7035 (Finset.mem_univ j), ((hPL F).2.1 w _ _).2.1]
    have h1 := ((hPL F).2.1 w (aux_sym_7035 j) 1).1
    have h2 := ((hPL F).2.1 w (∏ i ∈ Finset.univ.erase j, aux_sym_7035 i) 1).1
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) h2)
  have h_step_12597 : ∀ w : aux_sym_9762 F, Real.log (⨆ i, w.norm (P'.aux_sym_42 (f i))) ≤
      h_step_55577 F P' w + aux_sym_7133 F P' w + a * aux_sym_966 F P' w + Real.log (w.bound (∏ i, aux_sym_7035 i)) := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i, w.norm (P'.aux_sym_42 (f i)) = ⨆ j, w.norm (P'.aux_sym_42 (f j)) :=
      exists_eq_ciSup_of_finite
    rw [← hi]
    have h_step_41242 : P'.aux_sym_42 (f i) ≠ 0 := by
      intro h0
      apply hx0
      funext j
      change P'.aux_sym_42 (f j) = 0
      have hle : w.norm (P'.aux_sym_42 (f j)) ≤ w.norm (P'.aux_sym_42 (f i)) := by
        rw [hi]
        exact le_ciSup (Set.finite_range fun j => w.norm (P'.aux_sym_42 (f j))).bddAbove j
      rw [h0, ((hPL F).1 w 0 0).2.2.2.1.2 rfl] at hle
      exact ((hPL F).1 w _ 0).2.2.2.1.1 (le_antisymm hle ((hPL F).1 w _ 0).2.2.1)
    have hfi : f i ≠ 0 := fun h => h_step_41242 (by rw [h, h_step_7558])
    exact (hMs ⟨i, hfi⟩ F P' w fun h => h_step_49448 (h_step_30826 ⟨i, hfi⟩ h)).trans
      (by linarith [h_step_13710 w ⟨i, hfi⟩])
  have hsN := log_of_number_field_lem_2 hPL (F := F) (∏ i, aux_sym_7035 i)
  have e1 : Height.logHeight z = ∑ᶠ w : aux_sym_9762 F, Real.log (⨆ i, w.norm (P'.aux_sym_42 (f i))) := by
    rw [aux_sym_1439, Height.logHeight_smul_eq_logHeight _ hc']
    exact (hPL F).2.2.2.2 _ _ hx0
  have e2 : ∑ᶠ w : aux_sym_9762 F, Real.log (⨆ i, w.norm (P'.aux_sym_42 (f i))) ≤ ∑ᶠ w, h_step_55577 F P' w +
      ∑ᶠ w, aux_sym_7133 F P' w + a * ∑ᶠ w, aux_sym_966 F P' w +
        2 * finrank ℚ F * Real.log ((∏ i, aux_sym_7035 i : ℕ+) : ℕ) := by
    rw [← (hPL F).2.2.2.1 (∏ i, aux_sym_7035 i), ← sum_eq_lem_571 (a : ℝ) hsK h_step_33768 hsA hsN]
    exact finsum_le_finsum (norm_log_of_number_field_lem_2 hPL fun i => P'.aux_sym_42 (f i))
      (aux_lem_10920 _ hsK h_step_33768 hsA hsN) h_step_12597
  obtain ⟨h_step_20973, h_step_32377⟩ := hB F P' c h_step_55255 hc
  let T : Finset (aux_sym_9762 F) :=
    Finset.univ.image Sum.inl ∪ h_step_20973.toFinset.image fun v => Sum.inr (FinitePlace.mk v)
  have h_step_37502 : ∑ w ∈ T, w.aux_sym_4393 = ∑ v ∈ h_step_20973.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v, -, h⟩ := Finset.mem_image.1 h2
        exact Sum.inr_ne_inl h),
      Finset.sum_eq_zero (fun w hw => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rfl),
      zero_add, Finset.sum_image fun v _ v' _ h => FinitePlace.mk_eq_iff.1 (Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Real.log (Ideal.absNorm (FinitePlace.mk v).maximalIdeal.asIdeal) = _
    rw [FinitePlace.maximalIdeal_mk]
  have htc : V.finrankSumDef D y =
      (∑ v ∈ h_step_20973.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank k F := by
    rw [AuxNs4306.finrankSumDef, hyc]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ h_step_20973
  have h_step_12653 : ∀ w, aux_sym_7133 F P' w ≤ (T : Set (aux_sym_9762 F)).indicator (aux_sym_7133 F P') w +
      Real.log (w.bound aux_sym_4453) := by
    intro w
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hw)]
      linarith [log_le_of_number_field_lem_13 hPL w aux_sym_4453]
    · rw [Set.indicator_of_notMem (fun h => hw (Finset.mem_coe.1 h)), zero_add]
      rcases w with w | w
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) hw
      · refine h_step_32377 w fun h_step_23599 => hw (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w.maximalIdeal, h_step_20973.mem_toFinset.2 h_step_23599, ?_⟩))
        rw [FinitePlace.mk_maximalIdeal]
  have h_step_52889 : (Function.support ((T : Set (aux_sym_9762 F)).indicator (aux_sym_7133 F P'))).Finite :=
    T.finite_toSet.subset Set.support_indicator_subset
  have h_step_17549 := log_of_number_field_lem_2 hPL (F := F) aux_sym_4453
  have aux_sym_7858 : ∑ᶠ w, aux_sym_7133 F P' w ≤ ∑ w ∈ T, aux_sym_7133 F P' w + 2 * finrank ℚ F * Real.log (aux_sym_4453 : ℕ) := by
    rw [← (hPL F).2.2.2.1 aux_sym_4453, ← finsum_mem_coe_finset, finsum_mem_def,
      ← finsum_add_distrib h_step_52889 h_step_17549]
    exact finsum_le_finsum h_step_33768 ((h_step_52889.union h_step_17549).subset (Function.support_add _ _)) h_step_12653
  have aux_sym_755 : (∑ᶠ w, h_step_55577 F P' w) / finrank k F + (∑ w ∈ T, aux_sym_7133 F P' w - ∑ w ∈ T, w.aux_sym_4393) /
      finrank k F ≤ numberFieldFinrankLogDef_100 k F + ε * ((∑ᶠ w, aux_sym_966 F P' w) / finrank k F) + C₁ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort T]
    exact hC₁ F hr P' h_step_9001 T fun _ => 0
  have aux_sym_6595 : (∑ᶠ w, aux_sym_966 F P' w) / finrank k F ≤ Height.logHeight y / finrank k F + aux_sym_8136 := by
    have h := (abs_le.1 (hH F P' h_step_31056).2).2
    unfold AuxNs5602.aux_decl_136 at h
    rw [hyc, Height.logHeight_smul_eq_logHeight _ hc]
    linarith
  unfold numberFieldFinrankLogDef_100 at aux_sym_755
  rw [htc, e1, ← h_step_37502]
  have key : (∑ᶠ w : aux_sym_9762 F, Real.log (⨆ i, w.norm (P'.aux_sym_42 (f i)))) / finrank k F ≤
      (∑ᶠ w, h_step_55577 F P' w) / finrank k F + (∑ w ∈ T, aux_sym_7133 F P' w) / finrank k F +
        a * ((∑ᶠ w, aux_sym_966 F P' w) / finrank k F) + 2 * finrank ℚ k *
          (Real.log ((∏ i, aux_sym_7035 i : ℕ+) : ℕ) + Real.log (aux_sym_4453 : ℕ)) := by
    rw [div_le_iff₀ h_step_21006, add_mul, add_mul, add_mul, div_mul_cancel₀ _ h_step_21006.ne',
      div_mul_cancel₀ _ h_step_21006.ne', mul_assoc (a : ℝ), div_mul_cancel₀ _ h_step_21006.ne']
    rw [h_step_2756] at e2 aux_sym_7858
    nlinarith
  have aux_sym_8197 : (a + ε) * ((∑ᶠ w, aux_sym_966 F P' w) / finrank k F) ≤
      (a + ε) * (Height.logHeight y / finrank k F) + (a + ε) * aux_sym_8136 := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left aux_sym_6595 (by positivity)
  rw [sub_div] at aux_sym_755
  linarith

end aux_sym_5167.AuxNs416
