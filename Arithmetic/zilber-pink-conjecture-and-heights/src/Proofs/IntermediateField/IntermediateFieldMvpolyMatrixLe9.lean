import Proofs.Scheme.SchemeIntermediateFieldMatrix
import Proofs.Scheme.SchemeIntermediateFieldMvpolyDefs
import Proofs.Matrix.MatrixSubmoduleSubgroupSubset
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixExists2
import Proofs.Complex.SubgroupComplexIUnion2
import Proofs.General.AuxLeLemmas50

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F
open aux_sym_6671 aux_sym_6671.AuxStruct23 Matrix MvPolynomial
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_3620 (AuxNs6792 AuxNs781)
open aux_sym_3620.aux_sym_8411.K (aux_sym_4831)
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_sym_280)
variable {D : AuxStruct54} {M : ℕ} {Γ : Subgroup (aux_sym_5527 D.n)}

theorem le_of_complex_eval_lem (f : aux_sym_4831) {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯} (m : aux_sym_9078.F.AuxNs400 X θ 𝒯) (h : aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) Y)
    {w : ℕ} (k : ∀ c : Fin (w + 2) → κ, ∃ P e, P ≠ 0 ∧ IsHomogeneous P e ∧ ∀ τ ∈ Y, eval (θ τ ∘ c) P = 0) : aux_sym_9078.F.dim X (aux_sym_4243 θ) Y ≤ w := by
  obtain ⟨τ, hτ⟩ := h.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (m.ne τ (aux_sym_3620.aux_sym_779.aux_subset_lem_65 h.1 hτ))
  rw [(f.fld_1818 A κ X θ 𝒯 m).2 Y c h ⟨τ, hτ, hc⟩]
  by_contra! l
  obtain ⟨j, hj⟩ := ((f.fld_917 κ _ (((f.fld_710 A κ X θ 𝒯 m).2 c).1 Y h ⟨τ, hτ, hc⟩).1).1 (w + 1)).1 l
  obtain ⟨P, e, p0, p1, p2⟩ := k (Fin.cons c j)
  have t : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin (w + 1) => x i.succ / x 0)
      (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ e * eval x P := fun x z => by
    rw [comp_aeval_apply, ← aux_sym_3620.aux_sym_122.eval_of_mvpoly_lem_5 p1, aeval_eq_eval]
    exact congrArg (eval · P) (funext (Fin.cases (by simp [z]) fun i => by simp [div_eq_inv_mul]))
  rw [hj (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (mem_vanishingIdeal_iff.2 (by
    rintro _ ⟨σ, s, rfl⟩
    rw [aeval_rename]
    exact (t (θ σ ∘ Fin.cons c j) s.2).trans (by rw [p2 σ s.1, mul_zero])))] at t
  refine mul_ne_zero p0 (X_ne_zero 0) (MvPolynomial.funext fun x => ?_)
  by_cases z : x 0 = 0
  · simp [z]
  · simpa [z] using t x z
theorem aux_sym_2804 (lv : aux_sym_6671.F.aux_sym_3085) : ∀ γ ∈ D.aux_sym_5807 1, ∀ s ∈ D.aux_sym_5807 M, γ * s * γ⁻¹ ∈ D.aux_sym_5807 M := fun γ g s h => by
  obtain ⟨a, c⟩ := ((lv D M).1 s).1 h
  refine ((lv D M).1 _).2 ⟨aux_decl_416 lv (mul_mem (mul_mem g (((lv D 1).1 s).2 ⟨a, fun _ _ => one_dvd _⟩)) (inv_mem g)), fun i j => ?_⟩
  rw [show (γ * s * γ⁻¹).1 - 1 = γ.1 * (s.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_right ?_ _
  rw [mul_apply]; exact Finset.dvd_sum fun _ _ => (c _ _).mul_left _
theorem aux_sym_5928 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_9982 : auxDef_13616) (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677) (M0 : 0 < M) {𝓕} (n : aux_sym_9078.F.AuxStruct322 D.X 𝓕)
    (cl : ∀ W, aux_sym_9078.F.aux_sym_223 D.X 𝓕 W ↔ aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 (D.aux_sym_5807 M) W = W) (l : D.aux_sym_5807 M ≤ Γ) (a : Γ ≤ D.aux_sym_5807 1) :
    aux_sym_280 (fun γ : Γ => aux_sym_47 γ.1) ((D.aux_sym_5807 M).subgroupOf Γ) D.X 𝓕 (aux_sym_3597 D Γ) :=
  ⟨fun x u => ⟨aux_sym_122.aux_sym_324 x, fun γ _ => ⟨aux_sym_9938 lv (a γ.2) u, fun _ _ => aux_sym_122.aux_sym_10662 _ _ x⟩⟩,
    ⟨fun z => ((aux_sym_9982 D).1 M M0).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩, n.empty, n.union, fun W h γ => by
      obtain ⟨h1, h2⟩ := aux_sym_9434.1 ((cl W).1 h).1
      refine (cl _).2 ⟨aux_sym_9434.2 ⟨Set.forall_mem_image.2 fun x u => aux_sym_9938 lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (aux_eq_lem_16542 (aux_sym_2804 lv) (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h2 _ (aux_sym_9938 lv (a γ⁻¹.2) u) fun v => n ⟨_, v, aux_sym_3653 γ.1⁻¹ x⟩
      exact ⟨_, aux_mem_lem_359 ho (aux_decl_416 lv (a γ⁻¹.2)) aux_sym_8407, aux_sym_6691, Set.forall_mem_image.2 fun y v =>
        (congrArg f (aux_sym_3653 γ.1 y)).trans (aux_sym_5404 y v)⟩,
    fun W h s u => of_subgroup_lem_10.1 ((cl W).1 h).2 s.1 u, fun W => ((aux_sym_6886 D Γ a).2.1 W).trans (by
      rw [aux_sym_4919]
      exact and_congr_left fun e => ((cl W).trans (and_iff_left (of_subgroup_lem_10.2 fun γ u => of_subgroup_lem_10.1 e γ (l u)))).symm)⟩
theorem aux_decl_946 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (l : D.aux_sym_5807 M ≤ Γ) {PP c} {b ω : ℝ} (re : auxDef_12768 D M PP c) (aux_sym_2767 : ∀ P ∈ PP, AuxNs3778 D P c b)
    {S N} (h : auxDef_10227 D M S N) (o : b * N ^ 2 ≤ ω) : submoduleDef_86 D.L D.y₀ Γ ω (aux_sym_1032 Γ S) := by
  obtain ⟨U, y, a, d, rfl⟩ := h
  obtain ⟨γ, g, P, hP, r⟩ := re y a.1
  obtain ⟨n, e, -⟩ := aux_sym_122.aux_sym_79 lv aux_sym_6849 (aux_decl_416 lv g) (aux_sym_122.aux_lem_4423 a)
  obtain ⟨v, v1, v2⟩ := aux_sym_2767 P hP _ _ N r n (aux_sym_122.aux_lem_17073 (aux_decl_416 lv g) d)
  rw [← (aux_lem_13982 ⟨n.1, n.2.1, aux_sym_122.aux_mem_lem_127 a.2.2⟩).2] at e
  generalize U.map (aux_sym_5088 γ).mulVecLin = U' at n e v2
  have s : ∀ j, aux_sym_7755 (Pi.single j 1 : aux_sym_3583 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [aux_sym_7755, Pi.single_apply]
  have : Submodule.span ℚ (aux_sym_7755 '' Set.range fun j => v *ᵥ Pi.single j 1) = U' := by
    have le : Submodule.span ℚ (aux_sym_7755 '' Set.range fun j => v *ᵥ Pi.single j 1) ≤ U' := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (v2 _).1)
    refine le.antisymm fun x m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d.1.ne' : (N : ℚ) ≠ 0)).1 ?_
    have t : ∑ j, x j • aux_sym_7755 (v *ᵥ Pi.single j 1) ∈ Submodule.span ℚ (aux_sym_7755 '' Set.range fun j => v *ᵥ Pi.single j 1) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 (aux_sym_122.aux_sym_5360 n (sub_mem (U'.smul_mem _ m) (le t)) fun z u => ?_)) t
    rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • aux_sym_7755 (Pi.single j 1) by
      simp only [s, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (v2 _).2 z u, smul_zero]
  subst this
  refine ⟨_, ?_, n.2.1, (aux_lem_19605 l _).trans (.trans (Set.Subset.antisymm ?_ ?_) (congrArg (aux_sym_1032 Γ) e))⟩
  · rintro _ ⟨j, rfl⟩ i
    simpa using (v1 i j).trans o
  · rintro _ ⟨δ, h, x, b, rfl⟩
    exact ⟨δ * γ⁻¹, mul_mem h (inv_mem (l g)), _, ⟨x, b, rfl⟩, by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right]⟩
  · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem h (l g), x, b, (aux_sym_122.aux_sym_10662 _ _ _).symm⟩
open IntermediateField in
theorem aux_lem_28220 {d : ℕ} {K : IntermediateField ℚ ℂ} (h : AuxNs317 d K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ d' K', AuxNs317 d' K' ∧ ζ ∈ K' ∧ K ≤ K' := by
  obtain ⟨m, t, K₀, a1, a2, -, rfl⟩ := h
  have := adjoin.finiteDimensional (a.isIntegral.tower_top (A := adjoin ℚ (Set.range t)))
  exact ⟨_, _, ⟨m, t, K₀ ⊔ adjoin _ {ζ}, a1, finiteDimensional_sup _ _, le_rfl, rfl⟩,
    (le_sup_right : _ ≤ K₀ ⊔ _) (mem_adjoin_simple_self _ ζ), fun _ u => (le_sup_left : K₀ ≤ _) u⟩
theorem of_mvpoly_subfield_lem_6 {κ ι : Type} {K : Subfield ℂ} {δ : ℕ} {P : MvPolynomial ι ℂ} (h : AuxNs781 K δ P) (c : ι → κ) : AuxNs781 K δ (rename c P) := by
  obtain ⟨⟨k, a, b⟩, e⟩ := h
  obtain ⟨Q, rfl⟩ : P ∈ (map K.subtype).range := mem_range_map_iff_coeffs_subset.2 fun x u => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, e m⟩, rfl⟩
  exact ⟨⟨k, a, b.rename_isHomogeneous⟩, fun m => by rw [← map_rename, coeff_map]; exact Subtype.property _⟩

open aux_sym_3620.aux_sym_7040 aux_sym_3620.aux_sym_779 aux_sym_3620.aux_sym_8411.K in
theorem aux_sym_288 (f : aux_sym_4831) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_10622 : auxDef_4396) (aux_sym_9982 : auxDef_13616) (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677) (fr : auxDef_12162) (aux_sym_6407 : auxDef_8176) : auxDef_9597 := by
  intro D M κ _ θ 𝒯 M0 aux_sym_7414 B ζ b C aux_sym_3384 aux_sym_2720 aux_sym_10990 hX hb hm Γ l g V hV
  classical
  have aux_sym_3024 := B.model
  have hno := (f.fld_1818 _ _ _ _ _ aux_sym_3024).1
  have c := aux_sym_5928 lv aux_sym_9982 ho aux_sym_6886 M0 hno (aux_sym_10622 D M κ θ 𝒯 M0 aux_sym_7414 B) l g
  have e : aux_sym_223 D.L D.y₀ Γ = aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ) := funext fun W => propext (fr D Γ g W)
  have aux_sym_5370 : auxDef_14139 D.L D.y₀ Γ = aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Γ) := by unfold auxDef_14139; rw [e]; rfl
  have aux_sym_2833 : auxDef_1201 D.L D.y₀ Γ = aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) := by
    unfold auxDef_1201 aux_sym_3781 dim aux_decl_20; rw [aux_sym_5370]; rfl
  rw [e] at hV
  rw [aux_sym_2833]
  refine ⟨?_, fun δ d e K he hK hζ h_step_26491 => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := aux_sym_3620.aux_lem_28127 hno ((c.cl V).1 hV).1
    obtain ⟨d', K', k', z, le⟩ := aux_lem_28220 k aux_sym_3384
    exact ⟨δ, d', K', k', z, 𝒢, fun P u => ⟨(a P u).1, fun m => le ((a P u).2 m)⟩, h⟩
  have hK' : aux_sym_3620.aux_sym_8411.AuxNs2338 d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, aux_sym_8753, aux_sym_10939, u4, h_step_45198, h_step_16111⟩ := aux_decl_13 (M := 1) hb (by omega) hm
  have aux_sym_989 : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => aux_sym_10951 (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) aux_sym_989 he hK'.aux_sym_233
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul aux_sym_8753 aux_sym_8753) (Nat.le_succ _)) (by omega) u4 h_step_45198
  have hO := fun e (he : 0 < e) => aux_sym_6407 D M κ θ 𝒯 M0 aux_sym_7414 B b C (δ + 1) (8 * e * b) aux_sym_10990 (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, aux_sym_6438, aux_sym_6135⟩ := hnum e he
  obtain ⟨d₁, -, -, aux_sym_6691, aux_sym_5404, -⟩ := hnum 1 one_pos
  have h_step_45713 := card_le_of_finset_lem_3 f aux_sym_3024 aux_sym_2720 one_pos hζ hK' h_step_26491 aux_sym_989 hX (hO e he) a3 a1 aux_sym_6438
  have hfin : {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_4243 θ) (auxDef_13998 D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := h_step_45713 s fun W hW => h1 hW
    omega
  have hq := fun W' => aux_eq_lem_1774 (W' := W') c.cl f.fld_1254 hno c.act c.aux_sym_6762 (aux_sym_1043 := auxDef_13998 D M) (h_step_11405 := AuxNs5216 D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := aux_eq_lem_7843 lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (aux_eq_lem_16542 (aux_sym_2804 lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [aux_sym_4919] using aux_lem_31090 l S) (f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_3024 aux_sym_2720).1 hV
  have hsub : {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) V W} ⊆ _ '' {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_4243 θ) (auxDef_13998 D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, aux_le_lem_9371 he (aux_sym_6135.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (aux_le_lem_2152 h_step_16111 (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_step_45713 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (aux_sym_3583 D.n ℝ)), ∀ W, W ∈ s ↔ aux_sym_9078.F.auxDef_1201 D.X (aux_sym_4243 θ) (auxDef_13998 D M) V W ∧
        aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W = aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun j : Fin (aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ AuxNs781 K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 aux_sym_838 using fun W hW => (mvpoly_complex_ne_zero_lem_41 f aux_sym_3024 aux_sym_2720 one_pos hζ hK' h_step_26491 aux_sym_989 hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k aux_sym_5336 aux_sym_5555 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ aux_sym_5336).trans (Nat.mul_le_mul_right _
        (h_step_45713 s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k aux_sym_5555⟩,
        aux_sym_3620.aux_sym_122.coeff_prod_mem_of_mvpoly_lem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (aux_sym_838 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ⟨Set.range fun j => rename j (Q j), Set.forall_mem_range.2 fun j => of_mvpoly_subfield_lem_6 (aux_sym_1492 j) j, rfl⟩, ?_⟩
    rw [AuxNs5, aux_sym_5370]
    refine ⟨⟨hW'.1, fun τ h => ⟨aux_subset_lem_65 hW'.1.1 h, Set.forall_mem_range.2 fun j => (eval_rename _ _ _).trans (aux_sym_4257 j τ h)⟩⟩,
      fun Y' ⟨aux_sym_2778, y2⟩ le => by_contra fun z => ?_⟩
    have := aux_sym_5685 c.cl f.fld_1254 hno c.act c.aux_sym_6762 hW'.1 aux_sym_2778 ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := aux_eq_lem_5853 c.cl f.fld_1254 hno c.act c.aux_sym_6762 aux_sym_2778
    have d1 := aux_eq_lem_3999 c.cl f.fld_1254 hno c.act c.aux_sym_6762 ((c.cl W').1 hW'.1.1).2.le
    have aux_sym_6682 : Y ⊆ aux_sym_9078.F.aux_decl_279 (fun γ : Γ => aux_sym_47 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (aux_sym_122.aux_sym_324 τ).symm⟩
    have d2 := aux_eq_lem_2910 c.cl f.fld_1254 hno c.act c.aux_sym_6762 y
    rw [aux_sym_9078.F.dim, aux_eq_lem_3999 c.cl f.fld_1254 hno c.act c.aux_sym_6762 ((c.cl _).1 aux_sym_2778.1).2.le] at d2
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (le_of_complex_eval_lem (w := aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) W') f aux_sym_3024 y fun j => let ⟨k, _, h⟩ := (aux_sym_1492 j).1; ⟨_, k, aux_sym_1323 j, h, fun τ h =>
      (eval_rename _ _ _).symm.trans ((y2 (aux_sym_6682 h)).2 _ ⟨j, rfl⟩)⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, aux_sym_10106⟩ := (mvpoly_complex_ne_zero_lem_41 f aux_sym_3024 aux_sym_2720 one_pos hζ hK' h_step_26491 aux_sym_989 hX (hO 1 one_pos) aux_sym_5404 h1 rfl).2
    obtain ⟨-, PP, c, -, re, aux_sym_2767⟩ := aux_sym_10990
    refine ⟨_, aux_sym_4919 Γ _ ▸ h3 _ h4, aux_decl_946 lv aux_sym_6849 l re (fun P h => (aux_sym_2767 P h).1) aux_sym_10106 ?_⟩
    exact_mod_cast (aux_le_lem_4442 aux_sym_989 hK'.aux_sym_233 (Nat.succ_pos _) aux_sym_8753 (by omega) aux_sym_6691 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (aux_le_lem_2152 h_step_16111 (Nat.succ_pos _))) _)

theorem of_complex_lem_579 {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {r a k : ℕ} {θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {ζ C C'} (t : aux_sym_6157 D θ θ' ζ a)
    (h : intermediateFieldComplexDef_8 D M θ ζ C k) (le : ∀ δ e, (a + 1) * C (a * δ) e ≤ C' δ e) : AuxNs203 D.L D.y₀ θ' M ζ C' k := fun Γ l g V hV => by
  obtain ⟨⟨δ, d, K, a1, a2, a3⟩, h⟩ := h Γ l g V hV
  refine ⟨⟨_, d, K, a1, a2, (t K a2 δ V).2 a3⟩, fun δ d e K e0 k z c => ?_⟩
  obtain ⟨aux_sym_4494, ω, o, n, h⟩ := h _ d e K e0 k z ((t K z δ V).1 c)
  have o' : (((a + 1) * ω : ℕ) : ℝ) ≤ C' δ e * (d : ℝ) ^ (1 / (e : ℝ)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left o (by positivity)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le δ e)) (by positivity)
  refine ⟨aux_sym_4494, (Nat.cast_le.2 (n.trans (Nat.le_mul_of_pos_left _ a.succ_pos))).trans o', fun W u => ?_⟩
  obtain ⟨⟨Z, aux_sym_7014, aux_sym_619⟩, S, s, A, s1, s2⟩ := h W u
  obtain ⟨𝒢, g1, g2⟩ := (t K z ω Z).2 aux_sym_7014
  refine ⟨⟨Z, ⟨𝒢, fun P u => ⟨(g1 P u).1.trans ((Nat.cast_le.2 (Nat.mul_le_mul_right _ a.le_succ)).trans o'), (g1 P u).2⟩, g2⟩, aux_sym_619⟩,
    S, s, A, fun x u i => (s1 x u i).trans ?_, s2⟩
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (le δ 1))) _
theorem aux_lem_11626 (fr : auxDef_9597) (re : auxDef_13711) (aux_sym_2767 : auxDef_1901) (sp : schemeIntermediateFieldDef) (aux_sym_822 : auxDef_12833) (cn : auxDef_4269) (aux_sym_5355 : auxDef_13442) {S : aux_sym_10109} (h : aux_sym_7375 S) :
    auxDef_122 := fun n L J M _ m _ M0 aux_sym_7414 _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 aux_sym_7414
  have s₀ := sp S D M M0 aux_sym_7414 _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', aux_sym_1403, t⟩ := aux_sym_5355 D M _ _ _ M0 aux_sym_7414 B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨c, PP, c0, re⟩ := re D M M0
  choose l aux_sym_2767 using fun P => aux_sym_2767 D P c c0
  choose C cn using fun P => cn D M _ _ _ M0 aux_sym_7414 B P c c0
  obtain ⟨b₀, aux_sym_822⟩ := aux_sym_822 S h D M M0 aux_sym_7414
  obtain ⟨b, hb⟩ : ∃ b, 16 + PP.card + ∑ P ∈ PP, ⌈l P⌉₊ + b₀ + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  refine ⟨R, r, θ, ζ, _, _, aux_sym_1403, of_complex_lem_579 t (fr D M _ _ _ M0 aux_sym_7414 B ζ b (fun δ e => ∑ P ∈ PP, C P δ e) ?_ (sp S D M M0 aux_sym_7414 ζ z')
    ⟨by omega, PP, c, by omega, re, fun P u => ⟨fun U y N a1 a2 a3 => (aux_sym_2767 P U y N a1 a2 a3).imp fun v k => ⟨fun i j => (k.1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.2 ?_)) (by positivity)), k.2⟩,
      fun δ e V e0 v T s w t1 a1 a2 => cn P δ e V e0 v T s w t1 a1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (Finset.single_le_sum (f := fun P => C P δ e) (fun _ _ => Nat.zero_le _) u)) (by positivity)).trans_lt a2)⟩⟩
    (aux_sym_822 b (by omega)) (by omega) (by rw [Fintype.card_fin]; omega)) fun _ _ => le_rfl⟩
  · obtain ⟨P, p0, -, p⟩ := aux_sym_1403.alg
    by_contra k
    exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
      fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)
  · have := Finset.single_le_sum (f := fun P => ⌈l P⌉₊) (fun _ _ => Nat.zero_le _) u
    omega

end aux_sym_4729.F
