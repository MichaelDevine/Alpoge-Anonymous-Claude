module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureZmodDistLe23
public import Proofs.Measure.MeasureZmodNnreal27
public import Proofs.Measure.MeasureDistNnreal11
public import Proofs.Measure.MeasureZmodNnrealLt
public import Proofs.Measure.MeasureZmodFilterLe24
public import Proofs.Measure.MeasureZmodDist49

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs5569
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142
open aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem aux_sym_2476 {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    116 * o + 124 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_step_44833 : (1000 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (1000 : ℝ) ^ 6 ≤ 10 ^ 18).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos aux_sym_4786 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast aux_sym_4786.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast aux_sym_4786.le]; congr 1; norm_num
  have aux_sym_10106 : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast aux_sym_4786.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have h_step_10629 : a ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    have h1 : (1 / 1000 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h_step_48525 : 1 / T ≤ (1 / 1000 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) h_step_44833
    linarith
  rw [h2]
  rw [h3] at ho
  have e1 : 124 / T = 124 * a ^ 6 := by rw [← aux_sym_10106]; ring
  rw [e1]
  have hsq : 0 ≤ a ^ 2 := by positivity
  have aux_sym_5336 : a ^ 3 ≤ a ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left h_step_10629 hsq; nlinarith
  have aux_sym_5555 : a ^ 6 ≤ a ^ 2 * (1 / 1000) := by
    have h4 : a ^ 4 ≤ 1 / 1000 := by
      have : a ^ 4 ≤ a := by
        have h1 : a ≤ 1 := by linarith
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le h1) ha0.le
          _ = a := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 hsq
    nlinarith
  nlinarith

theorem finset_of_zmod_log_lem (hT : aux_sym_7357.auxDef_12108 sc) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ)
    (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_step_28002 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le zmodDef_292 ξ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ sc.G sc.G o) (hyR : AuxNs207.AuxNs243 y sc.G sc.G o)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_step_45840 : ∀ P, Eqv (h_step_31493 P)) (h_step_40408 : ∀ P, Eqv (yp P)) (hξ : auxDef_258 sc τ' ξ h_step_31493 ε) (hy : auxDef_258 sc τ' y yp ε) :
    sc.ω.AuxNs6603 (2 * ε + aux_sym_7357.aux_decl_302 sc 1) fun P => distDef_23 (δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 1) (h_step_31493 P)
      (fun E => aux_sym_4518 Finset.univ (fun α => θ • aux_sym_9505 (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  classical
  have he : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z₀, h_step_50784, -⟩ := aux_lem_9289 (∀ α, ZMod (Q α)) (Z := fun _ : aux_sym_1797 => (0 : ℕ)) ⟨∅, by intro x y _; rfl⟩
  have h_step_6475 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_step_25288 Z₀ h_step_50784
    exact dist_nonneg.trans hz
  have h_step_33369 := aux_sym_2476 hT.1 ho
  have aux_sym_9572 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω
    (MeasureZmodNs36.zmod_dist_le_lem_44 h_step_45840 hξ) (MeasureZmodNs36.zmod_dist_le_lem_44 h_step_40408 hy))
    (aux_sym_1917.zmod_dist_le_lem_13 hT h_step_34771 hlq θ hθ ho h_step_25288 hyR)
  refine AuxNs26.AuxNs6603.mono sc.ω hM ?_ ?_
  · rw [he]
    have : (0 : ℝ) ≤ 124 / sc.T := by positivity
    have h2 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
    linarith
  rintro P h_step_32314 ⟨⟨g1, g2⟩, rr⟩
  set m : ℕ := (P : ℕ) ^ sc.n with h_step_20199
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ sc.Y ^ sc.n := by
    rw [h_step_20199]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
  have h_step_14050 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.aux_sym_2272]
  have hτ1 : τ' ≤ 1 := h_step_52148.trans (sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le (by linarith)) h_step_14050))
  have h_step_20504 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_step_17208 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_step_43537 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [h_step_17208 α])
  have aux_sym_1714 : ∀ α, (m : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (h_step_20504 α)]; nlinarith [hq α]
  have h_step_40041 : ∀ α, (m : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (h_step_20504 α) (h_step_43537 α)).trans (aux_sym_1714 α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [h_step_17208 α])]; nlinarith [hQ α]
  have h_step_17828 : ∀ α, m ≤ q α := fun α => by
    have h1 : (m : ℝ) ≤ q α := by
      have := aux_sym_1714 α
      rw [div_le_iff₀ (h_step_20504 α)] at this
      nlinarith [h_step_20504 α]
    exact_mod_cast h1
  have h_step_14202 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_step_43537 α
  have : NeZero m := ⟨by rw [h_step_20199]; exact pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨A, X, aux_sym_9478, aux_sym_9697, T, h_step_34477, hE, h_step_7257, h_step_37732, h_step_39188, h_step_25955, h_step_22511, h_step_21675, h_step_27960⟩ :=
    aux_sym_1917.zmod_le_lem_29 (Q := Q) m h_step_17828 h_step_14202
  have hA : AuxNs2909 A := aux_sym_9113 h_step_34477
  have hX : AuxNs2909 X := aux_sym_10511 h_step_34477
  have hA' : AuxNs2909 fun o => zmodDef_292 (A o) (X o) := (MeasureZmodNs26.zmod_le_lem_26 1 h_step_34477).1
  have hKP : ∃ a : aux_sym_7243 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  refine AuxNs4729.of_dist_lem_12 (h_step_45840 P) (aux_sym_1917.zmod_finset_of_nnreal_lem θ (h_step_40408 P)) hE ?_
  rw [aux_sym_1917.dist_finset_of_zmod_lem hKP (w.core P) hE h_step_25955 h_step_22511 (h_step_45840 P) (h_step_40408 P) θ]
  have d1 := g1 _ hA' _ (AuxNs4729.aux_lem_3356 hE) fun α => (h_step_39188 α).trans (by linarith [h_step_40041 α, aux_sym_1714 α, hwr α])
  have d2 := g1 A hA aux_sym_9478 (aux_sym_9113 hE) fun α => (h_step_7257 α).trans (by linarith [h_step_40041 α, aux_sym_1714 α])
  have d3 := g2 X hX aux_sym_9697 (aux_sym_10511 hE) fun α => (h_step_37732 α).trans (by linarith [aux_sym_1714 α])
  have aux_sym_7769 := (aux_sym_1917.dist_log_le_of_zmod_lem_12 (w.A.res P) hKP hX h_step_22511 h_step_21675 h_step_27960 h_step_17828 θ).trans
    (aux_sym_1917.log_sum_le_of_nnreal_lem hT h_step_34771 hlq (fun α => (aux_sym_1714 α).trans (by linarith)) θ hθ)
  obtain ⟨r1, r2⟩ := rr A X h_step_34477
  have aux_sym_2439 := hle.2 A X h_step_34477
  have aux_sym_9222 : dist (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂
      (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).Y X))
      (w.A.auxDef_6224 P (ξ.Y A ⊞₂ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).Y X)) ≤ δ :=
    (w.dist_le_lem_162 P _ _).trans (by rw [dist_comm]; exact aux_sym_2439)
  set aux_sym_3340 := aux_sym_4646 (w.A.res P) (fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) (fun _ => θ)
  set aux_sym_3528 := aux_sym_4646 (w.A.res P) (fun α o => X o α) (fun _ => θ)
  set a' := w.A.auxDef_6224 P (ξ.Y fun o => zmodDef_292 (A o) (X o))
  set a := w.A.auxDef_6224 P (ξ.Y A)
  set b := w.A.auxDef_6224 P (y.Y X)
  set i' := (w.core P).aux_decl_62 (h_step_31493 P fun o => aux_sym_9478 o + aux_sym_9697 o)
  set i := (w.core P).aux_decl_62 (h_step_31493 P aux_sym_9478)
  set j := (w.core P).aux_decl_62 (yp P aux_sym_9697)
  have u1 := aux_sym_10020.dist_lem_19 i' (aux_sym_3340 ⊞₂ j) a' (aux_sym_3528 ⊞₂ b)
  have aux_sym_8753 := aux_sym_10020.dist_lem_19 a (aux_sym_3528 ⊞₂ b) i (aux_sym_3340 ⊞₂ j)
  have aux_sym_10939 := aux_sym_10020.dist_lem_19 aux_sym_3340 j aux_sym_3528 b
  have u4 := aux_sym_10020.dist_lem_19 aux_sym_3528 b aux_sym_3340 j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have aux_sym_10146 : dist j b = dist b j := dist_comm _ _
  have aux_sym_4544 : dist aux_sym_3528 aux_sym_3340 = dist aux_sym_3340 aux_sym_3528 := dist_comm _ _
  have aux_sym_4595 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  set R' := w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂
      (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).Y X) with hR'
  set R := w.A.auxDef_6224 P (ξ.Y A ⊞₂ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).Y X) with hR
  have s1 : dist (i' ⊞₂ (aux_sym_3340 ⊞₂ j)) (a' ⊞₂ (aux_sym_3528 ⊞₂ b)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm aux_sym_3340 aux_sym_3528]
  have s2 : dist (a' ⊞₂ (aux_sym_3528 ⊞₂ b)) R' ≤ 60 * o + 61 / sc.T := by rw [dist_comm]; exact r2
  have aux_sym_7098 : dist R R' ≤ δ := by rw [dist_comm]; exact aux_sym_9222
  have aux_sym_9858 : dist R (a ⊞₂ (aux_sym_3528 ⊞₂ b)) ≤ 60 * o + 61 / sc.T := r1
  have aux_sym_4813 : dist (a ⊞₂ (aux_sym_3528 ⊞₂ b)) (i ⊞₂ (aux_sym_3340 ⊞₂ j)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm a i, dist_comm b j]
  rw [he]
  show dist (i' ⊞₂ (aux_sym_3340 ⊞₂ j)) (i ⊞₂ (aux_sym_3340 ⊞₂ j)) ≤ _
  have aux_sym_5336 := dist_triangle (i' ⊞₂ (aux_sym_3340 ⊞₂ j)) (a' ⊞₂ (aux_sym_3528 ⊞₂ b)) (i ⊞₂ (aux_sym_3340 ⊞₂ j))
  have aux_sym_5555 := dist_triangle (a' ⊞₂ (aux_sym_3528 ⊞₂ b)) R' (i ⊞₂ (aux_sym_3340 ⊞₂ j))
  have aux_sym_3657 := dist_triangle R' R (i ⊞₂ (aux_sym_3340 ⊞₂ j))
  have aux_sym_9236 := dist_triangle R (a ⊞₂ (aux_sym_3528 ⊞₂ b)) (i ⊞₂ (aux_sym_3340 ⊞₂ j))
  have aux_sym_4183 : dist R' R ≤ δ := by rw [dist_comm]; exact aux_sym_7098
  have aux_sym_7150 : dist (i' ⊞₂ (aux_sym_3340 ⊞₂ j)) (i ⊞₂ (aux_sym_3340 ⊞₂ j)) ≤
      δ + 4 * ε + (120 * o + 124 / sc.T) := by
    have : (120 : ℝ) * o + 124 / sc.T = (60 * o + 61 / sc.T) + (60 * o + 61 / sc.T) + 2 / sc.T := by ring
    have h_step_53592 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  linarith

end aux_sym_10207.aux_sym_142.AuxNs5569
