module

public import Proofs.Finset.ExpLogFinsetLe5

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

theorem aux_le_lem_9950 (Y : aux_sym_384 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) : 0 ≤ aux_sym_9555 Y I j := Real.log_natCast_nonneg _

theorem aux_le_lem_4750 {Y Y' : aux_sym_384 auxDef_9505} (h : Y ≤ Y') : aux_sym_9555 Y' I j ≤ aux_sym_9555 Y I j := by
  classical
  have hf : Function.FactorsThrough (aux_sym_8238.aux_sym_5829 Y' : aux_sym_8238 I j → _) (aux_sym_8238.aux_sym_5829 Y) := fun _ _ => aux_sym_8238.aux_eq_lem_10574 h
  refine log_le_lem_848 (card_le_card_of_surjOn (Function.extend (aux_sym_8238.aux_sym_5829 Y) (aux_sym_8238.aux_sym_5829 Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_lem_43 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs6217 I) (j : ℕ) :
    IntegrableOn (fun t => aux_sym_9555 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => aux_sym_9555 (x t) I j := fun _ _ h => aux_le_lem_4750 (hx.mono h)
  have h1 : IntegrableOn (fun t => aux_sym_9555 (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), aux_eq_zero_lem_1922]

theorem aux_eq_lem_7180 (x : aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) :
    integralFinsetDef_2 x I j = (∫ t in Set.Ioi (0 : ℝ), aux_sym_9555 (x (t * (aux_sym_197 j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => aux_sym_9555 (x t) I j) 0 (inv_pos.2 (aux_sym_6118 j)), integralFinsetDef_2, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem log_card_le_lem_3 (hx : ∀ c, (s.x c).AuxNs6217 I) {M : ℝ} (aux_sym_7333 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : aux_sym_1848 s I E j n τ ≠ 0) : integralISupDef (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) ≤
      ∑ c, auxDef_4518 τ c * integralFinsetDef_2 (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := aux_sym_6118 j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * aux_sym_197 j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => auxDef_4518 τ c * aux_sym_9555 (s.x c (t * (aux_sym_197 j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have aux_sym_6026 (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => aux_sym_9555 (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using integrable_lem_43 (hx c) j)
    exact this.const_mul _
  have aux_sym_989 (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_9950 ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * aux_sym_197 j then logDef_80 (aux_sym_1848 s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => aux_sym_6026 c)) ?_
    · split_ifs
      exacts [aux_le_lem_8496 .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (aux_sym_989 t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * aux_sym_197 j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (log_card_le_lem_14 hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (aux_le_lem_4750 ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (aux_sym_989 t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * aux_sym_197 j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg aux_sym_7333 hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, auxDef_4518 τ c * integralFinsetDef_2 (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, aux_eq_lem_7180]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => aux_sym_6026 c), integral_finsetSum _ fun c _ => aux_sym_6026 c,
    hA, hB] at hle
  rw [integralISupDef]
  nlinarith [mul_le_mul_of_nonneg_left (aux_sym_5122 j) (mul_nonneg aux_sym_7333 hκ)]

end aux_sym_4249.AuxNs65.AuxNs4959
