import Proofs.MvPolynomial.MvpolyPolyMatrix192
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs1666
open MvPolynomial Matrix aux_sym_4729.AuxNs4961 Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

section
variable {κ : Type} {P Q : MvPolynomial κ ℂ}
theorem mvpoly_complex_lem_8 : aux_sym_4942 ζ 1 (1 : MvPolynomial κ ℂ) := ⟨1, ⟨by simp, fun m => by rw [coeff_one]; split_ifs <;> simp⟩, by simp⟩
theorem aux_lem_6929 (h : aux_sym_4942 ζ R P) (i : κ) : aux_sym_4942 ζ (R + 1) (P * X i) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  refine ⟨P * X (.inr i), ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), fun m => ?_⟩, by simp⟩
  rw [coeff_mul_X']
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 R.le_succ)
  · rw [abs_zero]; positivity
theorem aux_lem_16992 (h : aux_sym_4942 ζ R P) (k : aux_sym_4942 ζ R' Q) : aux_sym_4942 ζ (R + R') (P - Q) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  obtain ⟨Q, ⟨d', c'⟩, rfl⟩ := k
  refine ⟨P - Q, ⟨(totalDegree_sub _ _).trans (by omega), fun m => ?_⟩, by simp⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (c m) (c' m))
theorem aux_lem_5165 (h : aux_sym_4942 ζ R P) (l : R ≤ R') : aux_sym_4942 ζ R' P :=
  let ⟨P, ⟨d, c⟩, e⟩ := h; ⟨P, ⟨d.trans l, fun m => (c m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem aux_sym_6799 (i : κ) : aux_sym_4942 ζ 2 (X i : MvPolynomial κ ℂ) := one_mul (X i : MvPolynomial κ ℂ) ▸ aux_lem_6929 mvpoly_complex_lem_8 i
end
theorem aux_subset_lem_68 (l : ρ ≤ ρ') : aux_sym_6279 ρ a ⊆ aux_sym_6279 ρ' a := fun _ h j => ⟨(h j).1, (h j).2.trans_le l⟩
theorem aux_sym_4897 : AuxStruct101 a ⊆ aux_sym_6279 1000 a := fun _ h j => ⟨(h j).1, (h j).2.trans_lt (by norm_num)⟩
theorem aux_sym_297 (i : Fin a) (x : V a) : AnalyticAt ℂ (fun y : V a => y i) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x
theorem aux_decl_151 {f : V a → V r} {x : V a} : AnalyticAt ℂ f x ↔ ∀ i, AnalyticAt ℂ (f · i) x := analyticAt_pi_iff (f := fun i x => f x i)
theorem aux_sym_4870 {φ : V a → V r} (p : aux_sym_567 ζ R ρ φ) (i : Fin r) : aux_sym_9214 ζ R (aux_sym_6279 ρ a) (φ · i) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := p
  obtain ⟨l, e⟩ := e i
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := g l
  exact ⟨Q, aux_sym_1323, aux_sym_1492, fun x hx => by simpa only [e x hx] using aux_sym_4257 x hx⟩
theorem of_card_lem_89 {S : Set (V r)} {Q : ∀ a, (V a → V r) → Prop} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ R) (d : ι → ℕ)
    (φ : ∀ i, V (d i) → V r) (h1 : ∀ i, AuxNs204 ζ R 1000 (φ i)) (h2 : ∀ p ∈ S, ∃ i, Q _ (φ i) ∧ ∃ x ∈ AuxStruct101 (d i), φ i x = p) : AuxNs2555 ζ R S Q := by
  let e := (Fintype.equivFin {i // Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans c, fun n => d (e n).1, fun n => φ (e n).1, fun n => ⟨h1 _, (e n).2⟩, fun p hp => ?_⟩
  obtain ⟨i, q, x⟩ := h2 p hp
  obtain ⟨n, hn⟩ := e.surjective ⟨i, q⟩
  obtain rfl : i = (e n).1 := by rw [hn]
  exact ⟨n, x⟩

structure H (ζ : V s) (F : ℕ → ℕ) (R : ℕ) : Prop where
  (cmp : auxDef_10406) (unit : auxDef_6868) (aux_sym_10973 : auxDef_11092) (ref : auxDef_9991) (ord : auxDef_6686) (L : AuxNs4220 ζ F) (B : aux_sym_6058 R)
namespace H
variable (h : H ζ F R) {φ : V a → V r} {ψ : V a' → V a} {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop} {x : ℕ}
include h
theorem le (p : x ≤ F^[j] R) (l : j ≤ k := by omega) : x ≤ F^[k] R :=
  p.trans (Function.monotone_iterate_of_id_le (fun y => (aux_sym_151 le_rfl).trans (h.L.aux_sym_8744.le y)) l R)
theorem aux_sym_7269 (j : ℕ) : aux_sym_6058 (F^[j] R) := h.le (j := 0) h.B
theorem aux_sym_212 {i : ℕ} (p : x ≤ A i (F^[j] R)) (l : j + 1 ≤ k := by omega) (e : i ≤ 9 := by decide) : x ≤ F^[k] R :=
  h.le (((up p e).trans (h.L.aux_sym_8744.le _)).trans_eq (Function.iterate_succ_apply' F j R).symm) l
theorem on {P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop} (p : aux_sym_7508 k P) (j : ℕ) : P ζ (F^[j] R) (F^[k + j] R) :=
  (Function.iterate_add_apply F k j R).symm ▸ p s ζ F _ h.L (h.aux_sym_7269 j)
theorem aux_sym_5420 (p : aux_sym_567 ζ (F^[j] R) ρ φ) : AnalyticOnNhd ℂ φ (aux_sym_6279 ρ a) := (h.on h.cmp j a r ρ φ p).1
theorem aux_decl_389 (p : aux_sym_567 ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : aux_sym_567 ζ (F^[k] R) ρ φ := (h.on h.cmp j a r ρ φ p).2.1 _ _ (h.le le_rfl l) le_rfl
theorem aux_decl_224 (p : AuxNs204 ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : AuxNs204 ζ (F^[k] R) ρ φ := ⟨h.aux_decl_389 p.1 l, p.2⟩
theorem aux_sym_135 (p : AuxNs204 ζ (F^[j] R) ρ φ) (q : AuxNs204 ζ (F^[j] R) ρ' ψ) (m : MapsTo ψ (aux_sym_6279 ρ' a') (aux_sym_6279 ρ a)) : AuxNs204 ζ (F^[4 + j] R) ρ' (φ ∘ ψ) :=
  ⟨(h.on h.cmp j a r ρ φ p.1).2.2.1 _ _ _ q.1 m, fun x hx => by
    rw [fderiv_comp x (h.aux_sym_5420 p.1 _ (m hx)).differentiableAt (h.aux_sym_5420 q.1 x hx).differentiableAt]
    exact (p.2 _ (m hx)).comp (q.2 x hx)⟩
theorem aux_sym_638 {r' : ℕ} (p : aux_sym_567 ζ (F^[j] R) ρ φ) (l : r' ≤ F^[j] R) (f : V a → V r') (P : Fin r' → MvPolynomial (Option (Fin r)) ℂ)
    (n : AnalyticOnNhd ℂ f (aux_sym_6279 ρ a)) (z : ∀ i, aux_sym_4942 ζ 9 (P i))
    (e : ∀ x ∈ aux_sym_6279 ρ a, ∀ i, (aux_sym_347 (P i) (φ x)).eval (f x i) = 0 ∧ (aux_sym_347 (P i) (φ x)).derivative.eval (f x i) ≠ 0) : aux_sym_567 ζ (F^[4 + j] R) ρ f :=
  (h.on h.cmp j a r ρ φ p).2.2.2.2 r' l f P n fun i => ⟨aux_lem_5165 (z i) (le_trans (by decide) (h.aux_sym_7269 j)), fun x hx => e x hx i⟩
theorem aux_decl_411 (p : AuxNs2555 ζ (F^[j] R) S Q) (hs : S' ⊆ S) (hq : ∀ a ψ, Q a ψ → Q' a ψ) (l : j ≤ k := by omega) : AuxNs2555 ζ (F^[k] R) S' Q' :=
  let ⟨n, hn, d, φ, h1, h2⟩ := p
  ⟨n, h.le hn l, d, φ, fun i => ⟨h.aux_decl_224 (h1 i).1 l, hq _ _ (h1 i).2⟩, fun p hp => h2 p (hs hp)⟩
theorem aux_decl_5 {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ F^[j] R) (d : ι → ℕ) (χ : ∀ i, V (d i) → V r)
    (h1 : ∀ i, AuxNs204 ζ (F^[j] R) ρ (χ i)) (W : ∀ i a, (V a → V (d i)) → Prop)
    (hc : ∀ i, AuxNs2555 ζ (F^[j] R) (AuxStruct101 (d i)) fun a ψ => MapsTo ψ (aux_sym_6279 1000 a) (aux_sym_6279 ρ (d i)) ∧ W i a ψ)
    (hp : ∀ p ∈ S, ∃ i, ∃ z ∈ AuxStruct101 (d i), χ i z = p ∧ ∀ a ψ, MapsTo ψ (aux_sym_6279 1000 a) (aux_sym_6279 ρ (d i)) → W i a ψ → ∀ x ∈ AuxStruct101 a, ψ x = z →
      Q a (χ i ∘ ψ)) : AuxNs2555 ζ (F^[4 + j] R) S Q := by
  choose n hn b ψ h2 h3 using hc
  refine of_card_lem_89 (ι := Σ i, Fin (n i)) (h.aux_sym_212 (le_trans ?_ (aux_sym_255 (j := 0) (h.aux_sym_7269 j) c le_rfl))) (fun q => b q.1 q.2) (fun q => χ q.1 ∘ ψ q.1 q.2)
    (fun q => h.aux_sym_135 (h1 _) (h2 _ _).1 (h2 _ _).2.1) fun p hs => ?_
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (Fintype.card_fin _).trans_le (hn i)
  · obtain ⟨i, z, hz, rfl, e⟩ := hp p hs
    obtain ⟨m, x, hx, rfl⟩ := h3 i z hz
    exact ⟨⟨i, m⟩, e _ _ (h2 _ _).2.1 (h2 _ _).2.2 x hx rfl, x, hx, rfl⟩
theorem aux_sym_233 (j : ℕ) : (1 : ℝ) ≤ F^[j] R := Nat.one_le_cast.2 (le_trans (by decide) (h.aux_sym_7269 j))
theorem aux_sym_105 (j : ℕ) : 1 + 1 / (F^[j] R : ℝ) ≤ 2 := by linarith [(div_le_one (one_pos.trans_le (h.aux_sym_233 j))).2 (h.aux_sym_233 j)]
theorem aux_decl_581 (l : a ≤ F^[j] R) : AuxNs2555 ζ (F^[4 + (3 + j)] R) (AuxStruct101 a) fun a' ψ => MapsTo ψ (aux_sym_6279 1000 a') (aux_sym_6279 (1 + 1 / F^[j] R) a) ∧
    ∀ x ∈ aux_sym_6279 1000 a', ∀ y ∈ aux_sym_6279 1000 a', ∀ q : V a → ℂ, AnalyticOnNhd ℂ q (aux_sym_6279 (1 + 1 / F^[j] R) a) →
      (∀ z ∈ aux_sym_6279 (1 + 1 / F^[j] R) a, ‖q z‖ ≤ F^[j] R) → ‖q (ψ x) - q (ψ y)‖ < 1 / 2 := by
  obtain ⟨n, hn, d, χ, h1, h2⟩ := h.on h.ref j a l
  refine h.aux_decl_5 (ρ := 1000) ((Fintype.card_fin n).trans_le (h.le hn)) d χ (fun i => h.aux_decl_224 (h1 i).1) (fun i a ψ => MapsTo ψ (aux_sym_6279 1000 a) (aux_sym_6279 2 (d i)) ∧
    ∀ x ∈ aux_sym_6279 1000 a, ∀ y ∈ aux_sym_6279 1000 a, ‖ψ x - ψ y‖ ≤ 1 / F^[2 + j] R) (fun i => h.aux_decl_411 (h.on h.ref (2 + j) _ (h.le (h1 i).1.1.1)) subset_rfl
      fun _ _ m => ⟨m.1.mono_right (aux_subset_lem_68 ((h.aux_sym_105 _).trans (by norm_num))), m.1.mono_right (aux_subset_lem_68 (h.aux_sym_105 _)), m.2⟩) fun p hp => ?_
  obtain ⟨i, z, hz, e⟩ := h2 p hp
  refine ⟨i, z, hz, e, fun b ψ m w _ _ _ => ⟨(h1 i).2.1.comp m, fun x hx y hy q n c => ?_⟩⟩
  have t : aux_sym_6279 3 (d i) ⊆ aux_sym_6279 1000 (d i) := aux_subset_lem_68 (by norm_num)
  have e1 := h.aux_sym_10973 _ (q ∘ χ i) _ ((n.comp (h.aux_sym_5420 (h1 i).1.1) (h1 i).2.1).mono t) (fun u hu => c _ ((h1 i).2.1 (t hu))) _ (w.1 hx) _ (w.1 hy)
  have e2 : 3 * (d i * F^[j] R) ≤ F^[2 + j] R := h.aux_sym_212 (aux_sym_255 (h.aux_sym_7269 (1 + j)) (aux_sym_2745 (h.aux_sym_7269 _) (by decide))
    (aux_sym_255 (j := 0) (h.aux_sym_7269 _) (h1 i).1.1.1 (h.le le_rfl)))
  have aux_sym_7858 : 3 * ((d i : ℝ) * F^[j] R) ≤ F^[2 + j] R := by exact_mod_cast e2
  have aux_sym_755 := h.aux_sym_233 (2 + j)
  refine (e1.trans (mul_le_mul_of_nonneg_left (w.2 x hx y hy) (by positivity))).trans_lt ?_
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  linarith
end H

end aux_sym_4729.AuxNs475.AuxNs1666
