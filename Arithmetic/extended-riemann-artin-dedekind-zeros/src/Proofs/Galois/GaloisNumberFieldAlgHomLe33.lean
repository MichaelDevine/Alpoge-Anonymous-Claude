module
public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHom17
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero2
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.GaloisNumberFieldNs85

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5817 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B : ℝ)
    (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p : R.supp,
      (R.L' p).aux_sym_7328 * (R.L' p).g.η + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * (R.L' p).g.η) ≤
        8 * AuxStruct101.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have aux_sym_398 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp aux_sym_398
  refine ⟨x₀, ?_⟩
  intro aux_sym_10075 h_step_22687 aux_sym_1105 c B AuxStruct101 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ AuxStruct101.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have hxpos : 0 < AuxStruct101.x := by linarith
  have h_step_51966 : 2 ≤ Real.log AuxStruct101.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.fld_404
  have h_step_39626 : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
  set aux_sym_2031 : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with h_step_4739
  set aux_sym_1382 : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have h_step_23090 : 0 ≤ |aux_sym_1382| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_35910 : 0 ≤ |aux_sym_2031| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_3662 : 3 * (|aux_sym_2031| * Real.log AuxStruct101.x) + |aux_sym_1382| * Real.log AuxStruct101.x + 3 ≤ AuxStruct101.x := by
    have e : (3 * |aux_sym_2031| + |aux_sym_1382|) * Real.log AuxStruct101.x = 3 * (|aux_sym_2031| * Real.log AuxStruct101.x) + |aux_sym_1382| * Real.log AuxStruct101.x := by ring
    linarith
  intro p
  have h_step_15532 : (R.L' p).N₁ = ⌈AuxStruct101.x ^ (2 * (a + 30))⌉₊ := R.fld_2924 p.1 p.2
  have h_step_5214 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * AuxStruct101.x ^ (a + 30)⌉₊ := R.log_fld_3 p.1 p.2
  have h_step_6298 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).aux_sym_5647
  have h_step_26 : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).aux_sym_7328 := (R.L' p).aux_sym_8422
  have aux_sym_4200 : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).aux_sym_4968
  have h_step_64 : (R.L' p).auxDef_5233 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have h_step_18057 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).fld_1473
  have h_step_14500 : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).fld_423
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set aux_sym_4428 : ℝ := ((R.L' p).aux_sym_7328 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with h_step_55017
  set t : ℝ := AuxStruct101.x ^ (a + 30) with ht
  have h_step_652 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_step_6479 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_step_6298 ▸ h_step_652
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_step_4179 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, h_step_5214]; exact Nat.le_ceil _
  have h_step_13441 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_step_4179 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← h_step_6298]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_step_652
  have h_step_35868 : AuxStruct101.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : AuxStruct101.x ^ ((60 : ℕ) : ℝ) ≤ AuxStruct101.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, h_step_15532]
    exact h1.trans (Nat.le_ceil _)
  have h_step_27655 : aux_sym_4428 * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * aux_sym_4428 := by rw [h_step_26]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) aux_sym_4200
    rw [Real.log_exp, hK] at h
    linarith
  have h_step_13827 : 0 < R.Z := by linarith [R.aux_sym_5516]
  have h_step_55398 : Real.log R.Z ≤ |aux_sym_1382| * Real.log AuxStruct101.x := by
    have h := Real.log_le_log h_step_13827 R.aux_sym_3820
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have h_step_15834 : (0 : ℝ) < AuxStruct101.x ^ (27 : ℕ) := by positivity
  have h_step_43815 : 0 < n1 := by linarith
  have aux_sym_5406 : AuxStruct101.x * AuxStruct101.x ^ (27 : ℕ) ≤ AuxStruct101.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : aux_sym_4428 * η * AuxStruct101.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : aux_sym_4428 * η * n1 ≤ AuxStruct101.x := by linarith
    have h2 : aux_sym_4428 * η * n1 * AuxStruct101.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 h_step_15834.le]
    have h3 : aux_sym_4428 * η * AuxStruct101.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 h_step_43815
  have hu1 : 1 ≤ AuxStruct101.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have aux_sym_5952 : (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * AuxStruct101.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ AuxStruct101.x ^ (a + 3))
    linarith
  have hut : AuxStruct101.x ^ (a + 3) * AuxStruct101.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).auxDef_5233 + 2 * η ≤ 2 * (n1 * η) := by
    rw [h_step_64]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left h_step_6479.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η) * AuxStruct101.x ^ (27 : ℕ) ≤ 4 := by
    have h_step_17229 : 0 ≤ (R.L' p).auxDef_5233 + 2 * η := by
      rw [h_step_64]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) h_step_6479.le
      linarith
    calc (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η) * AuxStruct101.x ^ (27 : ℕ)
        ≤ (2 * AuxStruct101.x ^ (a + 3)) * (2 * (n1 * η)) * AuxStruct101.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (AuxStruct101.x ^ (a + 3) * AuxStruct101.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * AuxStruct101.x ^ (-27 : ℝ) = 8 / AuxStruct101.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ h_step_15834]
  have e : (aux_sym_4428 * η + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η)) * AuxStruct101.x ^ (27 : ℕ) =
      aux_sym_4428 * η * AuxStruct101.x ^ (27 : ℕ) + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η) * AuxStruct101.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


set_option maxHeartbeats 800000 in
theorem aux_le_lem_7161 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p : R.supp, ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      haveI := AuxStruct101.fld_337
      dist (R.auxDef_9476 X)
          (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) ^ 2 ≤
        (AuxStruct101.I : ℝ) * AuxStruct101.x ^ (-25 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_step_35227, hB⟩ := aux_le_lem_5817 (L := L) β₀ A a K₀ Q cH
  refine ⟨max cF 8, fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have hcF : cF ≤ h_step_22687 := le_trans (le_max_left _ _) hc
  have h_step_7795 : 8 ≤ h_step_22687 := le_trans (le_max_right _ _) hc
  obtain ⟨aux_sym_10451, hxF⟩ := hF h_step_22687 hcF aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max aux_sym_10451 h_step_35227) (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1)), fun AuxStruct101 R hx p X aux_sym_7894 h_step_4137 => ?_⟩
  have h_step_9102 : aux_sym_10451 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_31201 : h_step_35227 ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_6518 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_step_35057 : 100 ≤ AuxStruct101.x := by nlinarith
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  haveI := AuxStruct101.fld_337
  obtain ⟨h_step_18674, h_step_27016, -, h_step_32598, h_step_49819, -, -, -, -, -, h_step_32987, -⟩ := hxF AuxStruct101 R h_step_9102
  have hX1 := hB aux_sym_10075 h_step_22687 aux_sym_1105 c B AuxStruct101 R h_step_31201 p
  set E : AuxNs3964 L := R.L' p with hE
  have h_step_1921 : E.AuxNs149 h_step_22687 := R.fld_1504 p.1 p.2
  set f : R.AuxStruct203 → AuxNs3964.AuxNs2220 L := fun k => E.flat AuxStruct101.a₀ (R.S k) with h_step_3303
  have h_step_7389 : ∀ (b : Fin AuxStruct101.I) τ u, ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b},
      R.S k.1 (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
    intro b τ u
    have := h_step_27016 p b τ u
    simpa only [GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b] using this
  have h_step_33743 : (0 : ℝ) ≤ AuxStruct101.aux_sym_3042 / 2 := by positivity
  have h_step_48416 : ∀ k τ j, f k τ j ≤ AuxStruct101.aux_sym_3042 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ AuxStruct101.aux_sym_3042 / 2 :=
      GaloisNumberFieldNs48.le_of_alg_hom_log_lem (h_step_18674 p (R.auxDef_8728 k)) h_step_33743 (h_step_7389 (R.auxDef_8728 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ AuxStruct101.aux_sym_3042 := by linarith [show (0 : ℝ) ≤ AuxStruct101.aux_sym_3042 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have ha := R.fld_404
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := by linarith [R.aux_sym_5516]
  have h_step_30075 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have h_step_48626 : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_step_30075
    have h3 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.alg_hom_card_fld]
  have h_step_48475 : AuxStruct101.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ h_step_48626
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hnx : (AuxStruct101.sc.n : ℝ) ≤ 2 * AuxStruct101.x := by
    have hn := AuxStruct101.aux_sym_4392.n_eq
    have hce := Nat.ceil_lt_add_one hx0.le
    rw [hn]
    linarith
  have h_step_1054 : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.aux_sym_2847 := le_trans h_step_7795 h_step_1921.1
  have hU : AuxNs2909 (fun o (k : R.AuxStruct203) => X k o) :=
    aux_sym_1069.aux_sym_9113 (E := fun o (k : R.AuxStruct203) => X k o) (E' := fun o (b : Fin AuxStruct101.I) => aux_sym_7894 b o) h_step_4137
  have h_step_22528 : ∀ k, AuxNs2909 (X k) := fun k => (aux_iff_lem_1763.mp hU).1 k
  have h_step_13241 : ∀ k, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 (E.aux_sym_205 (f k)) := fun k =>
    ⟨(h_step_32598 k).1, (h_step_32598 k).2.1, E.g, E.aux_sym_7415, E.fld_2971, AuxNs3964.AuxNs3630.aux_sym_7704 E (fun τ j => h_step_48416 k τ j)⟩
  set aux_sym_7049 : R.AuxStruct203 → AuxStruct101.w.W.M.F := fun k => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k) with h_step_241
  set aux_sym_3429 : R.AuxStruct203 → AuxStruct101.w.W.M.F := fun k => R.ℛ.aux_sym_3555 (E.aux_sym_205 (f k)) AuxStruct101.q (X k) with hyc
  have h_step_35965 : R.auxDef_9476 X = aux_sym_4518 Finset.univ aux_sym_7049 := rfl
  show dist (R.auxDef_9476 X) (aux_sym_4518 Finset.univ aux_sym_3429) ^ 2 ≤ (AuxStruct101.I : ℝ) * AuxStruct101.x ^ (-25 : ℝ)
  have h_step_28296 : dist (R.auxDef_9476 X) (aux_sym_4518 Finset.univ aux_sym_3429) ^ 2 = ∑ k, dist (aux_sym_7049 k) (aux_sym_3429 k) ^ 2 := by
    rw [h_step_35965]
    exact AuxNs205.dist_finset_eq_lem_5 (w := AuxStruct101.w) hU aux_sym_7049 aux_sym_3429
      (fun k => R.ℛ.aux_sym_3123 (X k) (h_step_32598 k) h_step_49819 (h_step_22528 k)) (fun k => R.ℛ.aux_sym_3123 (X k) (h_step_13241 k) h_step_49819 (h_step_22528 k))
      (fun k => R.ℛ.fix (X k) (h_step_32598 k) h_step_49819 (h_step_22528 k)) (fun k => R.ℛ.fix (X k) (h_step_13241 k) h_step_49819 (h_step_22528 k))
  have hk : ∀ k, dist (aux_sym_7049 k) (aux_sym_3429 k) ^ 2 ≤
      auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.dist_le_lem_383 (by omega) (by omega) (h_step_32598 k) (h_step_13241 k) h_step_49819 (h_step_22528 k)
  have h_step_26231 : ∀ b : Fin AuxStruct101.I, ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b},
      auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k.1)) (E.aux_sym_205 (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (AuxNs3964.alg_hom_card_le_lem_14 (h_step_18674 p b) AuxStruct101.aux_sym_3042) ?_
    exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have h_step_10244 : ∑ k, auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) ≤
      AuxStruct101.I * (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.auxDef_8728 (fun k => auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)))]
    calc _ ≤ ∑ _b : Fin AuxStruct101.I, (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_step_26231 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have aux_sym_9572 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.aux_sym_5686
  have aux_sym_4786 : 0 < R.sc'.T := by linarith
  have h_step_14050 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have h_step_44833 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ aux_sym_1266 h_step_7795) h_step_1921.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos aux_sym_4786 8) h_step_44833)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 aux_sym_4786.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_step_1054 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_step_1054 2) (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
  have h_step_50338 : (Fintype.card R.AuxStruct203 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.AuxStruct203 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul h_step_32987 h_step_14050 (mul_nonneg R.sc'.aux_sym_1729.le (sq_nonneg _)) h_step_1054.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_step_1054.ne', one_mul]
  have hs1 : ∑ k, dist (aux_sym_7049 k) (aux_sym_3429 k) ^ 2 ≤ ∑ k, auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) +
      Fintype.card R.AuxStruct203 * (R.sc'.e * R.sc'.T ^ 2) := by
    calc _ ≤ ∑ k, (auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_19903 : AuxStruct101.x ^ (-27 : ℝ) = (AuxStruct101.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_step_24191 : AuxStruct101.x ^ (-25 : ℝ) = (AuxStruct101.x ^ 25)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  set u : ℝ := (AuxStruct101.x ^ 25)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hx2 : (0 : ℝ) < AuxStruct101.x ^ 2 := by positivity
  have h_step_53612 : (AuxStruct101.x ^ 27)⁻¹ = u * (AuxStruct101.x ^ 2)⁻¹ := by
    rw [hu, show AuxStruct101.x ^ 27 = AuxStruct101.x ^ 25 * AuxStruct101.x ^ 2 by ring, mul_inv]
  have hdx : 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ AuxStruct101.x := by linarith
  have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * AuxStruct101.sc.n * 8 ≤ (16 / 100) * AuxStruct101.x ^ 2 := by
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnx aux_sym_6653
    have h2 := mul_le_mul_of_nonneg_right hdx hx0.le
    nlinarith
  have hB1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ)) ≤ (16 / 100) * u := by
    rw [h_step_19903, h_step_53612]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * AuxStruct101.sc.n * (8 * (u * (AuxStruct101.x ^ 2)⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * AuxStruct101.sc.n * 8) * (AuxStruct101.x ^ 2)⁻¹ * u := by ring
      _ ≤ ((16 / 100) * AuxStruct101.x ^ 2) * (AuxStruct101.x ^ 2)⁻¹ * u := by gcongr
      _ = (16 / 100) * u := by field_simp
  have h_step_18853 : R.Z⁻¹ ≤ u / 100 := by
    have h1 : 100 * AuxStruct101.x ^ 25 ≤ R.Z := by
      have h2 : 100 * AuxStruct101.x ^ 25 ≤ AuxStruct101.x * AuxStruct101.x ^ 25 := mul_le_mul_of_nonneg_right h_step_35057 (by positivity)
      have h3 : AuxStruct101.x * AuxStruct101.x ^ 25 ≤ AuxStruct101.x ^ (120 : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    calc R.Z⁻¹ ≤ (100 * AuxStruct101.x ^ 25)⁻¹ := inv_anti₀ (by positivity) h1
      _ = u / 100 := by rw [hu, mul_inv]; ring
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have hI0 : (0 : ℝ) ≤ AuxStruct101.I := by linarith
  have h_step_7688 : (AuxStruct101.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ))) ≤
      AuxStruct101.I * ((16 / 100) * u) := mul_le_mul_of_nonneg_left hB1 hI0
  rw [h_step_28296, h_step_24191]
  have h_step_33445 : u / 100 ≤ AuxStruct101.I * u / 100 := by
    have := mul_le_mul_of_nonneg_right hI1 hu0.le
    linarith
  nlinarith [hs1, h_step_10244, h_step_50338, h_step_7688, h_step_18853, h_step_33445]

end aux_sym_10207.GaloisNumberFieldNs85

end
