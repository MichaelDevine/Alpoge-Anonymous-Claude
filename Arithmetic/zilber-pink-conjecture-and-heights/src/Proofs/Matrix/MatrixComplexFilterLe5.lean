import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.Matrix.MatrixLinearMapRingHomLe

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs3230
open aux_sym_6671 Matrix Complex Filter K aux_sym_6671.L aux_sym_6671.Z.aux_sym_4567
open aux_sym_10665 (aux_sym_4497)
variable {D : AuxStruct54} {a : D.AuxNs3719} {R b : ℕ}

instance aux_sym_5690 {s : Sc} {i j k l : ℕ} {α : Type} [AuxNs165 ℝ α] [aux_sym_2733 s a.m k] [aux_sym_2733 s D.n j] [∀ x y, aux_sym_2733 s (a.N x y).natAbs l] {f : α → Fin a.m → ℂ}
    [h : aux_sym_3623 ℝ s f i] : aux_sym_360 ℝ s (fun p => a.aux_sym_4347 (f p)) (max (max i j) (max k l) + 4) :=
  have := h.p; have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : aux_sym_360 ℝ s (fun p => ∑ j, f p j • fun i => (a.N j i : ℂ)) _).up'
theorem aux_sym_2600 (a : D.AuxNs3719) : a.m ≤ D.n := by simpa using a.ind.fintype_card_le_finrank

set_option maxHeartbeats 1000000 in
theorem aux_sym_6931 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (h : aux_sym_2788 D R) (l : A 300 R ≤ b) (c : aux_sym_3388.aux_sym_8737 R a) : aux_sym_10149 R b a := by
  have B := h.1
  have := AuxNs366.aux_lem_6265.aux_sym_10768 B
  have : aux_sym_4596 (aux_sym_10768 B) D 0 := ⟨h⟩
  have : aux_sym_2733 (aux_sym_10768 B) a.m 0 := ⟨(aux_sym_2600 a).trans h.2.1.1⟩
  have : ∀ x y, aux_sym_2733 (aux_sym_10768 B) (a.N x y).natAbs 0 := fun x y => .aux_lem_90 (c.N x y)
  obtain ⟨ρ, h_step_16186, e⟩ := c.K
  have : aux_sym_2733 (aux_sym_10768 B) ρ 0 := ⟨h_step_16186⟩
  have mk : ∀ x, x ∈ a.K ↔ x ∈ D.X ∧ ‖x‖ ≤ ρ := fun x => by rw [e]; rfl
  obtain ⟨π, p0, p1, -, aux_sym_838, aux_sym_2364⟩ := c.aux_sym_8744
  have : ∀ i, K.aux_sym_8737 ℚ (aux_sym_10768 B) (π i) 0 := fun i => .aux_sym_273 (p0 i)
  have aux_sym_6736 : 1 ≤ R := le_trans (by decide) B
  have lb : ∀ j ≤ 299, A 1 (A j R) ≤ b := fun j q => (AuxNs4961.aux_eq_lem_6854.trans_le (AuxNs4961.aux_le_lem_8047 (by omega))).trans l
  have sq : ∀ {α : aux_sym_5046 D.n ℚ}, auxDef_6426 ℚ ((aux_sym_10768 B).aux_sym_326 20) α → AuxNs4330 b α := fun q => aux_lem_33514 (fun i j => q (i, j, ())) ((AuxNs4961.aux_le_lem_8047 (by decide)).trans l)
  have iso := aux_sym_2364 R (Nat.cast_pos.2 aux_sym_6736)
  have aux_sym_5336 := top a p1 aux_sym_838 R
  have sα : K.aux_sym_8737 ℚ (aux_sym_10768 B) (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) 20 := ⟨by
    rw [Finset.sum_congr rfl fun (i : Fin 5) _ => show (R : ℚ) ^ (2 - (i.val : ℤ)) • π i = ((R : ℚ) ^ 2 * (R : ℚ)⁻¹ ^ i.val) • π i by
      rw [zpow_sub₀ (Nat.cast_pos.2 aux_sym_6736).ne', zpow_natCast, div_eq_mul_inv, inv_pow, zpow_ofNat]]
    exact aux_sym_13 _ 20⟩
  generalize (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) = α at iso aux_sym_5336 sα
  have H : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧
      ‖aux_sym_4062 α *ᵥ y‖ ≤ b + ‖y‖ / R ∧ ∀ g, aux_sym_4497 D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ b * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ b * (1 + ‖g *ᵥ y‖) := by
    refine aux_lem_25851 (AuxNs4961.aux_sym_7269 B) (S := fun u => ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y →
      ‖y‖ ≤ u * (1 + ‖t‖) ∧ ‖aux_sym_4062 α *ᵥ y‖ ≤ u + ‖y‖ / R ∧ ∀ g, aux_sym_4497 D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ u * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ u * (1 + ‖g *ᵥ y‖)) (by simp only [mk]; exact aux_lem_13881 (aux_sym_10768 B) 150) ?_ (lb 150 (by decide))
    obtain ⟨U, aux_sym_7338, hU⟩ := norm_le_lem_239 a
    obtain ⟨V, aux_sym_9435, hV⟩ := aux_sym_2646 cn a
    obtain ⟨W, hW⟩ := aux_sym_2728 a (by positivity) aux_sym_5336
    filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_ge_atTop W, eventually_ge_atTop (U * V)]
      with u l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 x hx t t0 y q
    have r1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 aux_sym_6736
    refine ⟨(hU _ (le_add_of_nonneg_right (norm_nonneg t)) t (fun j => ⟨t0 j, le_add_of_nonneg_of_le zero_le_one
      ((le_abs_self _).trans (norm_le_pi_norm t j))⟩) x hx y q).trans (by gcongr), (hW x hx t t0 y q).trans (add_le_add aux_sym_2187 ?_),
      fun g r i => ?_⟩
    · rw [inv_mul_eq_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg y) (by linarith) (by nlinarith)
    have v := hV x (a.aux_sym_1588.2 hx) t t0 y q g r i
    exact ⟨((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (Real.norm_of_nonneg (t0 j)).trans_le (v j)).trans (by gcongr),
      (hU _ (one_le_mul_of_one_le_of_one_le aux_sym_9435 (le_add_of_nonneg_right (norm_nonneg _))) t (fun j => ⟨t0 j, v j⟩) x hx y q).trans
        ((mul_assoc _ _ _).ge.trans (by gcongr))⟩
  have G := fun γ (g : auxDef_4889 D.L D.y₀ γ) x hx t t0 y q => (H x hx t t0 y q).2.2 _ (aux_lem_1278 g) fun j => aux_lem_4007 γ⁻¹ (a.ind.ne_zero j)
  refine ⟨fun x hx z aux_sym_7014 => ?_, fun x hx t t0 y q => ⟨(H x hx t t0 y q).1, ?_⟩, fun y _ γ g ⟨t, t0, x, hx, q⟩ => ?_,
    ⟨α, ⟨iso, sq sα.al⟩, fun y ⟨t, t0, x, hx, q⟩ => (H x hx t t0 y q).2.1⟩, fun ν s => ?_⟩
  · have E := aux_lem_25851 (AuxNs4961.aux_sym_7269 B) (S := fun u => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ u * (z j).im) → ∃ y, D.aux_sym_1065 (a.aux_sym_4347 z) x y)
      (by simp only [mk]; exact aux_lem_13881 (aux_sym_10768 B) 150) (by
        obtain ⟨η, aux_sym_5940, O, -, o, k, -⟩ := aux_sym_6249 D 1 a a.K one_pos a.aux_sym_1588.1 a.aux_sym_1588.2
        filter_upwards [eventually_gt_atTop η⁻¹] with u l x hx z aux_sym_7014
        refine k x (a.aux_sym_1588.2 hx) (o ⟨x, hx, rfl⟩) z fun j => lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ (aux_sym_7014 j)) ((inv_pos.2 aux_sym_5940).trans l).le
        linarith [(inv_lt_iff_one_lt_mul₀ aux_sym_5940).1 l]) (b := (aux_sym_10768 B).aux_sym_326 151) AuxNs4961.aux_eq_lem_6854.le
    have aux_sym_619 : ∀ j, -1 ≤ ((aux_sym_10768 B).aux_sym_326 151 : ℝ) * (z j).im := fun j => le_trans (by
      rw [mul_neg, mul_one_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.2 ((AuxNs4961.aux_le_lem_8047 (by decide)).trans l)) b.cast_nonneg)
        (mul_le_mul_of_nonneg_left (aux_sym_7014 j) (Nat.cast_nonneg _))
    obtain ⟨y, q⟩ := E x hx z aux_sym_619
    exact ⟨y, q, of_eventually_filter_lem_11 (AuxNs4961.aux_sym_7269 B) (S := fun p => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ ((aux_sym_10768 B).aux_sym_326 151 : ℝ) * (z j).im) → ‖z‖ ≤ p.1 →
      ∀ y, D.aux_sym_1065 (a.aux_sym_4347 z) x y → ‖y‖ ≤ p.2 ∧ ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ≤ p.2 ∧ 1 ≤ p.2 * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖)
      (by simp only [mk]; exact aux_sym_10488 (aux_sym_10768 B) 200) (aux_sym_79 cn a E) (fun t t' u _ l k x hx z aux_sym_7014 aux_sym_619 => k x hx z aux_sym_7014 (aux_sym_619.trans l))
      (lb 200 (by decide)) (norm_nonneg z) le_rfl x hx z aux_sym_619 le_rfl y q⟩
  · simpa only [one_mulVec] using ((H x hx t t0 y q).2.2 1 ⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩ fun j => by
      have := aux_lem_4007 1 (a.ind.ne_zero j)
      rwa [show aux_sym_7426 ℝ (1 : aux_sym_5527 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one] at this).1
  · simpa only [aux_sym_47, mulVec_mulVec, (aux_eq_lem_10532 γ).2, one_mulVec] using (G γ g x hx t t0 _ q).2
  · have : K.aux_sym_8737 ℚ (aux_sym_10768 B) ν 0 := ⟨fun y => s y.1⟩
    exact ⟨_, ⟨(aux_sym_76 a ν rfl).1, sq (aux_sym_13 _ 20)⟩, (aux_sym_76 a ν rfl).2⟩

theorem aux_decl_458 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) {F : ℕ → ℕ} (g : AuxStruct114 F) : aux_sym_2962 (aux_sym_8270 F) :=
  fun _ R _ h l _ c => aux_sym_6931 cn aux_sym_6249 h ((aux_sym_4136 g (by decide) R).trans l) c

end aux_sym_4729.aux_sym_3388.AuxNs3230
