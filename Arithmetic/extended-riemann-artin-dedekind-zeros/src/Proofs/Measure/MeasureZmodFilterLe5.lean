module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureZmodDistLe23
public import Proofs.Measure.MeasureZmodNnreal27
public import Proofs.Measure.MeasureDistNnrealLe8
public import Proofs.Measure.MeasureDistNnreal11
public import Proofs.Measure.MeasureZmodFilterLe35

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

namespace MeasureZmodNs59

theorem aux_sym_2476 {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    4 * o + 2 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_step_44833 : (8 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (8 : ℝ) ^ 6 ≤ 10 ^ 6).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos aux_sym_4786 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast aux_sym_4786.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast aux_sym_4786.le]; congr 1; norm_num
  have aux_sym_10106 : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast aux_sym_4786.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have h_step_10629 : a ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have h1 : (1 / 8 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h_step_48525 : 1 / T ≤ (1 / 8 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) h_step_44833
    linarith
  rw [h2]
  rw [h3] at ho
  have hsq : 0 ≤ a ^ 2 := by positivity
  have hb : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have aux_sym_5336 : a ^ 2 * a ≤ a ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left h_step_10629 hsq
  have aux_sym_5555 : a ^ 2 * (a * a ^ 3) ≤ a ^ 2 * (1 / 8 * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h_step_10629 hb (by positivity) (by norm_num)) hsq
  have aux_sym_7858 : a ^ 3 = a ^ 2 * a := by ring
  have aux_sym_8197 : a ^ 6 = a ^ 2 * (a * a ^ 3) := by ring
  have : 2 / T = 2 * a ^ 6 := by rw [← aux_sym_10106]; ring
  nlinarith

end MeasureZmodNs59

theorem aux_lem_29449 (hT : aux_sym_7357.auxDef_12108 sc) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ)
    (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_step_28002 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le zmodDef_292 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ sc.G sc.G o) (hyR : AuxNs207.AuxNs243 y sc.G sc.G o)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_step_45840 : ∀ P, Eqv (h_step_31493 P)) (h_step_40408 : ∀ P, Eqv (yp P)) (hξ : auxDef_258 sc τ' ξ h_step_31493 ε) (hy : auxDef_258 sc τ' y yp ε) :
    sc.ω.AuxNs6603 (2 * ε + aux_sym_7357.aux_decl_302 sc 1) fun P => distDef_23 (δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 1) (h_step_31493 P) (yp P) := by
  classical
  have he : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z, aux_sym_5944, -⟩ := aux_lem_9289 ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : aux_sym_1797 => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : aux_sym_1797 → ∀ α, ZMod (Q α) := fun o => (Z o).1 with aux_sym_1012
  set X : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_step_37235
  have h_step_34477 : AuxNs2909 fun o => (A o, X o) := aux_sym_5944
  have hA : AuxNs2909 A := aux_sym_9113 h_step_34477
  have hX : AuxNs2909 X := aux_sym_10511 h_step_34477
  have hA' : AuxNs2909 fun o => zmodDef_292 (A o) (X o) := (MeasureZmodNs26.zmod_le_lem_26 1 h_step_34477).1
  have aux_sym_2439 := hle.2 A X h_step_34477
  have h_step_6475 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_step_25288 A hA
    exact dist_nonneg.trans hz
  have h_step_33369 := MeasureZmodNs59.aux_sym_2476 hT.1 ho
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω
    (MeasureZmodNs36.zmod_dist_le_lem_44 h_step_45840 hξ) (MeasureZmodNs36.zmod_dist_le_lem_44 h_step_40408 hy)) (MeasureDistNs8.dist_le_lem_260 (h_step_25288 A hA) (hyR X hX)))
    (MeasureDistNs8.dist_le_lem_260 (h_step_25288 _ hA') (hyR X hX))
  refine AuxNs26.AuxNs6603.mono sc.ω hM ?_ ?_
  · rw [he]
    have h2 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  rintro P h_step_32314 ⟨⟨⟨g1, g2⟩, r1⟩, r2⟩
  obtain ⟨-, aux_sym_9478, aux_sym_9697, h_step_266, h_step_7257, h_step_37732, h_step_39188⟩ := MeasureZmodNs26.zmod_le_lem_26 ((P : ℕ) ^ sc.n) h_step_34477
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have hm0 : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
  have aux_sym_9572 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_14050 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.aux_sym_2272]
  have hτ1 : τ' ≤ 1 := h_step_52148.trans (sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le (by linarith)) h_step_14050))
  have h_step_20504 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_step_17208 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_step_43537 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [h_step_17208 α])
  have aux_sym_1714 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (h_step_20504 α)]; nlinarith [hq α]
  have h_step_40041 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (h_step_20504 α) (h_step_43537 α)).trans (aux_sym_1714 α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [h_step_17208 α])]; nlinarith [hQ α]
  refine AuxNs4729.of_dist_lem_12 (h_step_45840 P) (h_step_40408 P) h_step_266 ?_
  have d1 := g1 _ hA' _ (AuxNs4729.aux_lem_3356 h_step_266) fun α => (h_step_39188 α).trans (by linarith [h_step_40041 α, aux_sym_1714 α, hwr α])
  have d2 := g1 A hA aux_sym_9478 (aux_sym_9113 h_step_266) fun α => (h_step_7257 α).trans (by linarith [h_step_40041 α, aux_sym_1714 α])
  have d3 := g2 X hX aux_sym_9697 (aux_sym_10511 h_step_266) fun α => (h_step_37732 α).trans (by linarith [aux_sym_1714 α])
  have aux_sym_9222 : dist (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X)) (w.A.auxDef_6224 P (ξ.Y A ⊞₂ y.Y X)) ≤ δ :=
    (w.dist_le_lem_162 P _ _).trans (by rw [dist_comm]; exact aux_sym_2439)
  rw [← (w.core P).aux_lem_6748.dist_eq, Core.aux_eq_lem_1073, Core.aux_eq_lem_1073]
  set a' := w.A.auxDef_6224 P (ξ.Y fun o => zmodDef_292 (A o) (X o))
  set a := w.A.auxDef_6224 P (ξ.Y A)
  set b := w.A.auxDef_6224 P (y.Y X)
  set i' := (w.core P).aux_decl_62 (h_step_31493 P fun o => aux_sym_9478 o + aux_sym_9697 o)
  set i := (w.core P).aux_decl_62 (h_step_31493 P aux_sym_9478)
  set j := (w.core P).aux_decl_62 (yp P aux_sym_9697)
  have u1 := aux_sym_10020.dist_lem_19 i' j a' b
  have aux_sym_8753 := aux_sym_10020.dist_lem_19 a b i j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have aux_sym_10146 : dist j b = dist b j := dist_comm _ _
  have aux_sym_10046 : dist (a' ⊞₂ b) (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X)) =
      dist (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X)) (a' ⊞₂ b) := dist_comm _ _
  have h_step_44630 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
  linarith [dist_triangle (i' ⊞₂ j) (a' ⊞₂ b) (i ⊞₂ j),
    dist_triangle (a' ⊞₂ b) (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X))
      (w.A.auxDef_6224 P (ξ.Y A ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.auxDef_6224 P (ξ.Y A ⊞₂ y.Y X)) (a ⊞₂ b) (i ⊞₂ j)]

theorem finset_of_zmod_log_lem_3 (hT : aux_sym_7357.auxDef_12108 sc) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ)
    (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_step_28002 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le zmodDef_292 ξ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ sc.G sc.G o) (hyR : AuxNs207.AuxNs243 y sc.G sc.G o)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_step_45840 : ∀ P, Eqv (h_step_31493 P)) (h_step_40408 : ∀ P, Eqv (yp P)) (hξ : auxDef_258 sc τ' ξ h_step_31493 ε) (hy : auxDef_258 sc τ' y yp ε) :
    sc.ω.AuxNs6603 (2 * ε + aux_sym_7357.aux_decl_302 sc 1) fun P => distDef_23 (δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 1) (h_step_31493 P)
      (fun E => aux_sym_4518 Finset.univ (fun α => θ • aux_sym_9505 (w.core P).W' fun o => E o α) ⊞₂ yp P E) :=
  AuxNs5569.finset_of_zmod_log_lem hT hτ h_step_52148 h_step_34771 hq hlq hQ h_step_28002 θ hθ hle ho h_step_25288 hyR h_step_45840 h_step_40408 hξ hy

end aux_sym_10207.aux_sym_142
