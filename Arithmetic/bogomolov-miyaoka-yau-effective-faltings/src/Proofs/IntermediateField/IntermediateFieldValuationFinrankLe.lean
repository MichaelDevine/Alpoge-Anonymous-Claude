import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField
open scoped NNReal

theorem aux_le_lem_5228 {g k n s h m aux_sym_5702 : ℝ} (hg : 10 ^ 20 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) (hm : h + 2 ≤ k * m)
    (hm0 : 0 ≤ m) (hka : aux_sym_5702 ≤ 20 * h) (hn : 400 * g ≤ n) (hs : s ≤ 399 * g) (hn' : n ≤ 2 * s)
    (H : -(100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n) + (n - s) * m ≤ n * (200 * aux_sym_5702 / (2 * g - 2))) :
    g ≤ 10 ^ 30 * k := by
  have aux_sym_6713 : 0 < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  have g2 : 2 ≤ g := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have e1 : 200 * aux_sym_5702 / (2 * g - 2) ≤ 4000 * h / g := div_le_div₀ (by positivity) (by linarith) aux_sym_6713 (by linarith)
  have e2 : n / g ≤ 800 := by rw [div_le_iff₀ aux_sym_6713]; linarith
  have aux_sym_7858 : g * m ≤ n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) := by
    have a1 : g * m ≤ (n - s) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have a2 : n * (200 * aux_sym_5702 / (2 * g - 2)) ≤ n * (4000 * h / g) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have a3 : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) =
        100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n + n * (4000 * h / g) := by field_simp; ring
    linarith
  have aux_sym_755 : g * m ≤ 10 ^ 30 * (h + 2) := by
    have : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) ≤ 800 * (4 * 10 ^ 22 * h + 20100 + 4000 * h) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  have aux_sym_6595 : g * (h + 2) ≤ 10 ^ 30 * k * (h + 2) := by
    have := mul_le_mul_of_nonneg_left hm aux_sym_6713.le
    have := mul_le_mul_of_nonneg_left aux_sym_755 hk
    nlinarith
  exact le_of_mul_le_mul_right aux_sym_6595 (by linarith)

theorem lt_of_valuation_submodule_lem_2 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : AuxNs420 b ν W) {v : V} (aux_sym_6589 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, rfl, he⟩ := h
  obtain ⟨a, rfl⟩ := AuxNs3290.aux_sym_143 v aux_sym_6589
  rw [he a, pos_iff_ne_zero]
  refine fun hz => h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := hz ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(Valuation.zero_iff b).1 (le_zero_iff.1 this), zero_smul]

theorem aux_sym_9221 : auxDef_3559 := by
  intro cl al bu aux_sym_6979 co two twist choose cut conj aux_sym_6909 diag dual h_step_29012 L Ω F _ _ _ _ _ _ t hb h2 C hg r d₀ d a₀ a hS hσ
  obtain ⟨h0, hka, hV, hint⟩ := co L Ω F t hb h2 C hg r d₀ d a₀ a hS
  obtain ⟨-, -, -, h_step_35170⟩ := aux_sym_6979 L Ω F t hb h2 C
  obtain ⟨h_step_46083, h1, aux_sym_8036⟩ := choose L Ω t hb C.N
  obtain ⟨σ, h_step_27897, hm⟩ := aux_sym_8036 fun h => by linarith [h1 h]
  obtain ⟨F', _, _, _, X', j, hj, hg', hR⟩ := twist Ω F C.X σ.toRingEquiv
  obtain ⟨ν', h_step_50472, aux_sym_5406⟩ := h_step_29012 L Ω F t hb h2 C σ F' j h_step_27897 hj
  obtain ⟨e, aux_sym_5070, aux_sym_2136, hef, aux_sym_7728⟩ := dual L Ω F t hb h2 C r d₀ d a₀ a hS
  have hb2 := bu L Ω F t hb h2 C
  have aux_sym_2765 := al.mean L Ω t hb
  have heR : ∀ i, e i ∈ C.X.R 2 0 := fun i => by simpa [Pi.single_apply] using (aux_sym_7728 (Pi.single i 1)).1
  have T := (h_step_50472 2 le_rfl r e aux_sym_5070 heR hef).1
  obtain ⟨hD, hD0⟩ := diag L Ω t hb C.N σ F F' r _ _ _ e T fun b c i => by
    obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_7728 c
    exact (aux_sym_4257 i ▸ hint b i _ aux_sym_1323 aux_sym_1492).trans ((hb2 2 le_rfl).2.2.2.1 b _ aux_sym_1323).1
  set D := Submodule.span Ω (Set.range fun i => (e i, j.toAddEquiv (e i))) with h_step_7547
  have h_step_48618 := (conj L Ω t hb C.N σ F F' r _ _ _ e T).1
  have h_step_19628 : D ≤ both Ω j.toAddEquiv e := by
    rw [h_step_7547, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  have h_step_47264 := (al.degree L Ω t hb (F × F') F F).sub _ _ _ (aux_sym_6909 L Ω t hb C.N σ F F' r _ _ _ e T).1 h_step_19628
  have h_step_21353 : finrank Ω D = r := by
    have : LinearIndependent Ω fun i => (e i, j.toAddEquiv (e i)) := .of_comp (LinearMap.fst Ω F F') aux_sym_5070
    rw [h_step_7547, finrank_span_eq_card this, Fintype.card_fin]
  set g := aux_sym_2928 Ω F with h_step_45057
  have h_step_52882 : (10 : ℝ) ^ 20 ≤ g := by exact_mod_cast hg
  have aux_sym_6713 : (0 : ℝ) < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  obtain ⟨U, hU, hc, h_step_34474⟩ := (cut L Ω t hb _ _ D h_step_47264).1 (200 * (2 * 10 ^ 18 * C.N.aux_decl_336 + 1) / g) (1 / g)
    (by positivity) (by positivity) hD0
  have h_step_44255 : 200 * r ≤ 200 * finrank Ω U + g := by
    have e1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one aux_sym_6713]; linarith [show (1 : ℝ) < 10 ^ 20 by norm_num]
    rw [h_step_21353, div_mul_eq_mul_div, div_le_iff₀ aux_sym_6713] at hc
    rw [← aux_sym_2136] at hV
    have e2 : (2 * 10 ^ 18 * C.N.aux_decl_336 + 1) * (200 * ((r : ℝ) - finrank Ω U)) ≤ (2 * 10 ^ 18 * C.N.aux_decl_336 + 1) * g := by
      refine le_trans (le_of_eq (by ring)) (hc.trans (mul_le_mul_of_nonneg_right (by linarith) aux_sym_6713.le))
    have aux_sym_7858 := le_of_mul_le_mul_left e2 (by positivity)
    have : (200 : ℝ) * r ≤ 200 * finrank Ω U + g := by linarith
    exact_mod_cast this
  have aux_sym_5952 : AuxNs4045 C.X X' g U := by
    refine ⟨⟨rfl, hg'⟩, ⟨fun ψ => ?_⟩, hU.trans ?_, fun u hu h => ?_⟩
    · obtain ⟨c, h_step_7475, hc'⟩ := h_step_27897
      refine hc' (hσ σ (j.trans ψ.symm.toRingEquiv) (fun c => ?_) c h_step_7475)
      simp [hj]
    · rw [h_step_7547, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨heR i, (hR 2 _).1 (heR i)⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hU hu)
      have : ∀ i, c i = 0 := by
        rcases h with h | h
        · exact Fintype.linearIndependent_iff.1 aux_sym_5070 c (by simpa [Prod.fst_sum] using h)
        · exact Fintype.linearIndependent_iff.1 h_step_48618 c (by simpa [Prod.snd_sum] using h)
      simp [this]
  have hcard := hS.card
  have hrank := two Ω F F' C.X X' g U aux_sym_5952 (g / 100) (by omega) (by omega) (by omega)
  obtain ⟨s, f, hfi, aux_sym_6822, hff, hle, hN⟩ := aux_sym_5406 r e U _ aux_sym_5070 heR hef (hU.trans h_step_19628) h_step_34474 99
  rw [show (2 : ℤ) * (((99 : ℕ) : ℤ) + 1) = 200 by norm_num] at aux_sym_6822 hN
  rw [show 99 + 1 = 100 from rfl] at hle hN
  generalize (U ^ 100 : Submodule Ω (F × F')) = J at hle hN hrank
  have T' := (h_step_50472 200 (by norm_num) s f hfi (fun i => aux_sym_6822 ▸ Submodule.subset_span ⟨i, rfl⟩) hff).1
  obtain ⟨hPa, -, hP⟩ := aux_sym_6909 L Ω t hb C.N σ F F' s _ _ _ f T'
  obtain ⟨hν, h_step_24901, -, hcmp, -⟩ := hb2 200 (by norm_num)
  have g1 : (0 : ℝ) < 2 * g - 2 := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have key := hP _ hle (200 * C.aux_sym_5702 / (2 * g - 2)) fun v aux_sym_6589 aux_sym_10642 => by
    rw [aux_sym_6822] at aux_sym_6589
    have dl := al.degree L Ω t hb F F F
    have m1 : aux_sym_6081 (C.hat 200) v ≤ aux_sym_6081 (C.ν 200) v := aux_sym_2765.fld_1035.mono aux_sym_2765.both (dl.line _ _ v h_step_24901 aux_sym_6589 aux_sym_10642).1
      (dl.line _ _ v hν aux_sym_6589 aux_sym_10642).1 fun b => aux_sym_6850 (lt_of_valuation_submodule_lem_2 (hν.1 b) aux_sym_6589 aux_sym_10642) (hcmp b v aux_sym_6589).1
    have aux_sym_1112 := h_step_35170 200 (by norm_num) v aux_sym_6589 aux_sym_10642
    rw [le_div_iff₀ g1]
    push_cast at aux_sym_1112
    nlinarith
  have hbot := hN ⊥ bot_le
  rw [(cut L Ω t hb _ _ _ hPa).2.2.2, finrank_bot] at hbot
  have hs : (s : ℤ) ≤ 399 * g := by
    have e1 : ((200 : ℤ) • C.X.K + 0).aux_sym_377 = 200 * (2 * g - 2) := by rw [add_zero, AuxNs84.aux_lem_9692, cl.fld_1093]
    have e2 := cl.fld_1690 Ω F ((200 : ℤ) • C.X.K + 0) (by rw [e1]; omega)
    have aux_sym_7858 : finrank Ω (C.X.R 200 0) = s := by rw [← aux_sym_6822, finrank_span_eq_card hfi, Fintype.card_fin]
    rw [e1, show finrank Ω (aux_sym_2217 Ω ((200 : ℤ) • C.X.K + 0)) = s from aux_sym_7858] at e2
    omega
  have hn' : finrank Ω J ≤ 2 * s := by
    have e1 : both Ω j.toAddEquiv f ≤ .span Ω (Set.range (Sum.elim (fun i => (f i, 0)) fun i => (0, j (f i)))) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
      obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨Sum.elim c c', by
        simp [Fintype.sum_sum_type, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩
    have := Module.Finite.span_of_finite Ω
      (Set.finite_range (Sum.elim (fun i => ((f i, 0) : F × F')) fun i => (0, j (f i))))
    refine (Submodule.finrank_mono (hle.trans e1)).trans ((finrank_range_le_card _).trans ?_)
    simp [two_mul]
  have hm0 : 0 ≤ aux_sym_181 (auxDef_11864 C.N σ) := aux_sym_2765.fld_1035.nonneg _ (h_step_46083 σ h_step_27897) fun b => by
    unfold auxDef_11864
    split_ifs
    exacts [(aux_sym_2765.aux_sym_4795 C.N b).1.le, le_rfl]
  have fin := aux_le_lem_5228 (n := finrank Ω J) (s := s) h_step_52882 (Nat.cast_nonneg _) h0 hm hm0 hka
    (by exact_mod_cast hrank) (by exact_mod_cast hs) (by exact_mod_cast hn') (by
      push_cast at hbot key
      linarith)
  exact_mod_cast fin

end aux_sym_5167.AuxNs6291.Pair
