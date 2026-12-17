module
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe20

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type}

private theorem aux_exists_lem_586 (V : AuxNs1083 hT s d Ω) {δ M : ℝ} {C R A : ℕ} (hδ : 0 < δ)
    (hC : ∀ o (i j : Fin s.β.r), (auxDef_6454 (V.X o).F (V.J o)).size ((V.C o).a j - (V.C o).a i) ≤ C)
    (hM : V.aux_sym_10485 ≤ M) (h_step_12408 : 0 < R)
    (h_step_11496 : 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) ≤ R * δ)
    (hA : 16 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * M / δ ≤ A) (o : Ω)
    (hsize : (V.X o).size ≤ δ / (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) / (d + 2) * V.J o) :
    ∃ U q : ℕ, (V.C o).AuxNs4576 (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with h_step_51294
  have h_step_41184 : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast h_step_41184
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, h_step_29743⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [h_step_29743]; positivity
  rw [← h_step_29743] at hsize
  obtain ⟨K, h_step_19517⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [h_step_19517]; positivity
  have hR : (0 : ℝ) < R := by exact_mod_cast h_step_12408
  have h_step_11496 : K ≤ R * D := by
    have hμ : (Fintype.card μ : ℝ) ≤ ((s.β.r * s.β.r : ℕ) : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)
    rw [h_step_19517, h_step_29743, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card μ : ℝ) * (d * C) * (192 * n)
        ≤ 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * n) := by gcongr
      _ ≤ R * δ := h_step_11496
  have hJ1 : 1 ≤ V.J o := V.aux_sym_95 o
  have aux_sym_6910 := V.aux_sym_2587 o
  generalize h_step_4891 : V.J o = J at *
  have h_step_16697 : 1 ≤ D / (d + 2) * J := (V.X o).aux_le_lem_10575.trans hsize
  have hd : (0 : ℝ) < d := by
    have := finrank_lt_lem_5 (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have h2D : 2 * (D / (d + 2)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hd.le hD.le]
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C * J := by
    intro m
    have h := aux_iff_lem_399.mp (hC o m.1.1 m.1.2)
    rw [h_step_4891, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with h_step_9484
  obtain ⟨U, h_step_23455, -, hUS, h_step_49278, h_step_6681⟩ :=
    hT.fld_1069 (V.X o).F μ y S' (d * (C : ℝ)) J R 1 h_step_12408 one_pos hy0 hyh
  have hsum : ∑ w ∈ S', Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ d * (D / (d + 2)) * J := by
    refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _).trans ?_
    simp only [FinitePlace.maximalIdeal_mk]
    have hdisc : 0 ≤ Real.log |(discr (V.X o).F : ℝ)| := by
      apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero (V.X o).F)
    have aux_sym_2965 := hsize
    simp only [aux_sym_2482.size, conductorSize_2, (V.X o).finrank_eq] at aux_sym_2965
    have hS : (∑ l ∈ (V.X o).S, Real.log (Ideal.absNorm l.asIdeal)) / d ≤ D / (d + 2) * J := by
      linarith
    rw [div_le_iff₀ hd] at hS
    linarith
  have h_step_54979 : Real.log U ≤ δ * J / (64 * n) := by
    have h1 : 2 * Fintype.card μ * (d * (C : ℝ)) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR, ← h_step_19517]
      linarith [mul_le_mul_of_nonneg_right h_step_11496 h_step_35628]
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right this h_step_35628
    have h3 : Real.log 3 ≤ D * J := by
      have h_step_54981 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [mul_le_mul_of_nonneg_right h2D h_step_35628]
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [h_step_29743]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at h_step_6681
    linarith
  have h_step_28198 : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have aux_sym_7560 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_step_37921 : 2 ≤ D * J := by
      linarith [mul_le_mul_of_nonneg_right h2D h_step_35628]
    have h_step_10449 : δ * J = 192 * n * (D * J) := by
      rw [h_step_29743]; field_simp
    push_cast
    rw [h_step_10449]
    linarith [mul_le_mul_of_nonneg_left aux_sym_7560 hn.le, mul_le_mul_of_nonneg_left h_step_37921 hn.le]
  obtain ⟨q, aux_sym_5010, h_step_43747, h_step_15364, -⟩ := hT.fld_2774.2 (4 * n) δ J (by omega) h_step_28198
  have h_step_7959 : δ * J / (16 * n) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) h_step_43747
    rw [Real.log_exp] at this
    convert this using 2
    push_cast; ring
  refine ⟨U, q, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (V.X o).F))
  refine
    { aux_sym_8324 := ?_
      aux_sym_2305 := aux_sym_5010
      small := fun l hl => ?_
      aux_sym_9646 := fun w i j hij => ?_
      pow_le := ?_
      aux_sym_1290 := fun i => ?_
      aux_sym_5421 := ?_ }
  · have h := (h_step_49278 v).1
    rw [InfinitePlace.map_natCast] at h
    have : 1 < U := by exact_mod_cast h
    omega
  · obtain ⟨h1, h2⟩ := hUS _ (Finset.mem_image_of_mem _ hl)
    exact ⟨h1, fun i j hij => h2 ⟨(i, j), hij⟩⟩
  · have h := (h_step_49278 w).2 ⟨(i, j), hij⟩
    rwa [InfinitePlace.map_natCast] at h
  · have h : 2 * (4 * n) = 8 * (8 * s.σ.g - 8) := by omega
    rw [← h]
    exact h_step_15364
  · have hl := V.aux_sym_9855 o i
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← Real.exp_log hl, ← Real.exp_log (pow_pos aux_sym_2439 A), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log (V.lam o i) ≤ M * J :=
      (le_abs_self _).trans ((aux_sym_6910 i).trans (mul_le_mul_of_nonneg_right hM (by linarith)))
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul hA h_step_7959 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem AuxNs1083.AuxNs5898.aux_le_lem_10629 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxNs1083 hT s d Ω} (hV : V.AuxNs5898 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ R A : ℕ, R ≤ aux_sym_1727 G b ∧ A ≤ aux_sym_1727 G b ∧ ∀ o, (aux_sym_1727 G b : ℕ) * (V.X o).size ≤ V.J o →
      ∃ U q : ℕ, (V.C o).AuxNs4576 (V.lam o) ((m : ℝ)⁻¹ * V.J o) R A U q := by
  set n : ℕ := 8 * s.σ.g - 8 with h_step_51294
  set r : ℕ := s.β.r with h_step_7004
  have hg2 := s.σ.two_le
  have hgb := hs.model.aux_sym_2928
  have aux_sym_9763 : r ≤ b := hs.branch.values
  have hb2 : b + 2 ≤ G^[2] b := hG.aux_le_lem_105 (hG.aux_le_lem_105 (hG.aux_sym_224 0 le_rfl))
  set c : ℕ := G^[3] b with h_step_12036
  have hc : 1000 * (b + 2) ≤ c := hG.aux_sym_351 (hG.aux_le_lem_4309 b) hb2
  have h4 : c ^ 4 ≤ G^[4] b := hG.aux_sym_32 le_rfl (by omega)
  obtain ⟨R, h_step_42806⟩ : ∃ R : ℕ, R = 384 * (r * r) * d * (2 * b + 1) * n * m + 1 := ⟨_, rfl⟩
  obtain ⟨A, h_step_49589⟩ : ∃ A : ℕ, A = 16 * n * b * m := ⟨_, rfl⟩
  have h_step_31068 : R ≤ aux_sym_1727 G b := by
    have h7 : c ^ 7 ≤ G^[4] b := hG.aux_sym_32 le_rfl (by omega)
    refine hG.aux_le_lem_498 (n := 5) (by norm_num) (h_step_42806 ▸ hG.aux_le_lem_105 (h7.trans' ?_))
    calc 384 * (r * r) * d * (2 * b + 1) * n * m ≤ c * (c * c) * c * c * c * c := by
          gcongr <;> omega
      _ = c ^ 7 := by ring
  have h_step_590 : A ≤ aux_sym_1727 G b := by
    refine hG.aux_le_lem_498 (n := 4) (by norm_num) (h_step_49589 ▸ h4.trans' ?_)
    calc 16 * n * b * m ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  have h_step_41110 : 192 * n * m * (d + 2) ≤ aux_sym_1727 G b := by
    refine hG.aux_le_lem_498 (n := 4) (by norm_num) (h4.trans' ?_)
    calc 192 * n * m * (d + 2) ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  refine ⟨R, A, h_step_31068, h_step_590, fun o ho => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have aux_sym_1930 : 0 < n := by omega
  refine aux_exists_lem_586 V (C := b + b + 1) (M := b) (inv_pos.mpr hm0)
    (fun o i j => ((auxDef_6454 _ _).aux_sym_8302 _ _).trans
      (by have := hV.aux_sym_3527.value o i; have := hV.aux_sym_3527.value o j; omega))
    hV.aux_sym_10485 (by omega) ?_ ?_ o ?_
  · rw [le_mul_inv_iff₀ hm0, h_step_42806]
    push_cast
    linarith
  · rw [div_inv_eq_mul, h_step_49589]
    push_cast
    exact le_of_eq (by ring)
  · have hs0 : 0 ≤ (V.X o).size := zero_le_one.trans (V.X o).aux_le_lem_10575
    have h_step_7190 : 0 < 192 * n * m * (d + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) aux_sym_1930) hm) (by omega)
    have hN : ((192 * n * m * (d + 2) : ℕ) : ℝ) ≤ (aux_sym_1727 G b : ℕ) := by exact_mod_cast h_step_41110
    have e : (m : ℝ)⁻¹ / (192 * n) / (d + 2) * V.J o = V.J o / ((192 * n * m * (d + 2) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ (by exact_mod_cast h_step_7190)]
    linarith [mul_le_mul_of_nonneg_right hN hs0]

end aux_sym_5167.aux_sym_3096
