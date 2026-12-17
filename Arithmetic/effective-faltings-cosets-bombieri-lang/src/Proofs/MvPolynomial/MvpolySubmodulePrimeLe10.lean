import Proofs.Measure.MeasureMvpolyTrace

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs3239 aux_sym_325 aux_sym_10603)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 aux_sym_10383 submoduleDef_87 submoduleDef_126 aux_sym_5845)

section aux_sym_8238
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem eval_le_of_finset_list_lem (f : AuxNs4792 ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (auxDef_3354 w ws T θ).eval f := by
  intro v aux_sym_6589
  unfold auxDef_3354 aux_sym_7815.listDef_3
  induction ws with
  | nil =>
    rw [List.mem_singleton] at aux_sym_6589
    subst aux_sym_6589
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, aux_sym_7815.eval]
    rcases List.mem_cons.1 aux_sym_6589 with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem of_finset_list_lem_6 (q : AuxNs4792 ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (auxDef_3354 w ws T θ).AuxNs366 q := by
  unfold auxDef_3354 aux_sym_7815.listDef_3
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, aux_sym_7815.AuxNs366]
    exact ⟨h u, ih⟩
end aux_sym_8238

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem le_of_prime_lem_12 [Fact p.Prime] {N : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : Type} (G : AuxNs3239 N κ)
    (f : N.toAuxStruct26.subalgebraDef_25) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.aux_sym_60 s).linearMapDef_4 f ≤ G.aux_sym_60 s' := by
  classical
  refine G.aux_le_lem_7720 fun t ht => ?_
  have aux_sym_6647 : G.aux_sym_297 s'ᶜ * f * G.π t = 0 := by
    simp only [AuxNs3239.aux_sym_297, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra aux_sym_8036
      exact hu (h u t ht aux_sym_8036)
    · simp
  have hsplit : f * G.π t = G.aux_sym_297 s' * (f * G.π t) := by
    have h1 : G.aux_sym_297 s' + G.aux_sym_297 s'ᶜ = 1 := by
      rw [← G.aux_eq_lem_8747 disjoint_compl_right, Set.union_compl_self, G.aux_eq_lem_8234]
    calc f * G.π t = (G.aux_sym_297 s' + G.aux_sym_297 s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.aux_sym_297 s' * (f * G.π t) := by rw [add_mul, ← mul_assoc      (G.aux_sym_297 s'ᶜ), aux_sym_6647, add_zero]
  change (Sub.linearMapDef_4 (G.aux_sym_297 {t}) ⊤).linearMapDef_4 f ≤ Sub.linearMapDef_4 (G.aux_sym_297 s') ⊤
  rw [← Sub.aux_eq_lem_2636, G.aux_eq_lem_14439, hsplit, Sub.aux_eq_lem_2636]
  exact Sub.aux_le_lem_3456 _ le_top

private theorem aux_le_lem_8313 [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : mvpolyDef_200) (Z : AuxStruct160 p dep) (ω : ι → ℝ) (φ : AuxStruct4 (aux_sym_7328 p) dep)
    {s s' : Set (aux_sym_384 dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      sumDef_110 p ω u = sumDef_110 p ω t + aux_sym_10383 p ω a → u ∈ s') :
    (Z.G.aux_sym_60 s).linearMapDef_4 (Z.ϱ φ) ≤ Z.G.aux_sym_60 s' := by
  refine le_of_prime_lem_12 Z.G _ fun u t ht aux_sym_8036 => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra aux_sym_3246
    simp only [not_exists, not_and, ne_eq, not_not] at aux_sym_3246
    apply aux_sym_8036
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : aux_sym_7328 p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, aux_sym_3246 a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem sum_eq_of_finset_lem_142 [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : aux_sym_384 dep → ℕ) :
    sumDef_110 p (aux_sym_5845 T) t = ∑ β ∈ aux_sym_325 dep T, auxDef_8919 p t β := by
  simp only [sumDef_110, aux_sym_5845, aux_sym_325, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem aux_le_lem_8600 (t : aux_sym_384 dep → ℕ) (β : aux_sym_384 dep) : 0 ≤ auxDef_8919 p t β := by
  unfold auxDef_8919
  positivity

private theorem aux_le_lem_205 [Fintype ι] (t : aux_sym_384 dep → ℕ) :
    0 ≤ sumDef_110 p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact aux_le_lem_8600 t β
end Cells

theorem aux_lem_16101 : auxDef_8863 := by
  intro scale shift len aux_sym_3399 aux_sym_3679 word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ
  obtain ⟨hΔ, h_step_14679, heN, h_step_36861, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (aux_sym_384 dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.aux_sym_10411
  have hσ1 : 1 ≤ σ := by nlinarith
  have h_step_11501 : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have h_step_7190 : 0 < P.N := by linarith
  have h_step_29622 : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) h_step_7190)
      h_step_29622 hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have h_step_18288 := aux_sym_3399 p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (auxDef_3354 w ws T (x + x' + e))
    (of_finset_list_lem_6 _ w ws T _ fun _ => hT)
  have h_step_55853 := aux_sym_3679 p ι dep n a e σ S z T' x' hT'
  set aux_sym_5531 := (auxDef_3354 w ws T (x + x' + e)).eval S.Z.aux_decl_200
  have h_step_6774 : ∀ v ∈ w :: ws, S.Z.aux_decl_200 (.t v T (x + x' + e)) ≤ aux_sym_5531 :=
    eval_le_of_finset_list_lem S.Z.aux_decl_200 w ws T _
  have h_step_55394 : S.Z.L.lift (S.X.AuxStruct4 P) ≤ aux_sym_5531 := le_sup_right.trans (h_step_6774 w List.mem_cons_self)
  set sz : Set (aux_sym_384 dep → ℕ) :=
    {t | ∑ β ∈ aux_sym_325 dep T', (auxDef_8919 p t β - P.Δ + 6) ≤ x' * P.N} with aux_sym_2965
  have aux_sym_6647 : (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ 0) ≤ aux_sym_5531 := by
    rw [map_zero, Sub.aux_sym_7480]
    exact bot_le
  have aux_sym_1264 : ∀ f g, (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ f) ≤ aux_sym_5531 →
      (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ g) ≤ aux_sym_5531 → (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ (f + g)) ≤ aux_sym_5531 :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.aux_le_lem_6401 _ _ _).trans (sup_le hf hg)
  have hsub : aux_sym_325 dep T ⊆ aux_sym_325 dep T' := fun β hβ => by
    simp only [aux_sym_325, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((aux_sym_325 dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have aux_sym_8976 : ∀ v ∈ w :: ws, ∀ φ ∈ submoduleDef_87 p dep (aux_sym_7328 p) (aux_sym_5845 T) (x * P.N),
      (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ (S.E v * φ)) ≤ aux_sym_5531 := by
    intro v aux_sym_6589 φ hφ
    rw [map_mul, Sub.aux_eq_lem_2636]
    refine (Sub.aux_le_lem_3456 _ (aux_le_lem_8313 shift S.Z.toAuxStruct160 (aux_sym_5845 T) φ
      (s' := {t | ∑ β ∈ aux_sym_325 dep T, (auxDef_8919 p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (h_step_6774 v aux_sym_6589))
    intro c hc u t ht hut
    have hc' : aux_sym_10383 p (aux_sym_5845 T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [sum_eq_of_finset_lem_142, sum_eq_of_finset_lem_142] at hut
    have hmono :
        ∑ β ∈ aux_sym_325 dep T, auxDef_8919 p t β ≤ ∑ β ∈ aux_sym_325 dep T', auxDef_8919 p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => aux_le_lem_8600 t β
    rw [aux_sym_2965] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((aux_sym_325 dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((aux_sym_325 dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have h_step_30432 : ∀ χ ∈ submoduleDef_126 p dep (aux_sym_7328 p) 1 ((1 + e) * P.N),
      (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ χ) ≤ aux_sym_5531 := by
    intro χ hχ
    refine (aux_le_lem_8313 shift S.Z.toAuxStruct160 1 χ ?_).trans
      (h_step_18288.2.2.1.trans h_step_55394)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ aux_sym_10383 p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := aux_le_lem_205 (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have h_step_9658 : S.Z.aux_decl_200 (.t z T' x') ≤ aux_sym_5531 := by
    refine sup_le ?_ h_step_55394
    obtain ⟨y, hy, χ, hχ, h_step_2605⟩ := Submodule.mem_sup.1 hE
    rw [← h_step_2605]
    refine aux_sym_1264 y χ ?_ (h_step_30432 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ f) ≤ aux_sym_5531) hy
      (fun v f hf => ?_) aux_sym_6647 aux_sym_1264
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.aux_sym_60 sz).linearMapDef_4 (S.Z.ϱ f) ≤ aux_sym_5531) hf
      (fun aux_sym_6589 g hg => ?_) aux_sym_6647 aux_sym_1264
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact aux_sym_8976 v aux_sym_6589 φ hφ
  set aux_sym_1056 := aux_sym_2394 S.X.toAuxStruct92 P (.t z T' x')
  set J := (auxDef_3354 w ws T (x + x' + e)).eval (aux_sym_2394 S.X.toAuxStruct92 P)
  have h_step_3188 : aux_sym_1056 ≤ S.X.M P := sup_le inf_le_left h_step_18288.2.1
  have h_step_22100 : S.X.AuxNs187 P ≤ aux_sym_1056 := h_step_18288.1.trans le_sup_right
  have hlen := ((len p (aux_sym_384 dep) (aux_sym_10603 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toAuxStruct92 P S.Z.G
    (auxDef_8919 p) S.Z.L aux_sym_1056 J h_step_3188).1 h_step_22100 (h_step_18288.1.trans hW.1.1) hW.1.2).1
  have hrel : AuxStruct315.rel (S.Z.L.lift aux_sym_1056) (S.Z.L.lift J) ≤
      AuxStruct315.rel (S.Z.L.lift aux_sym_1056) (S.Z.aux_decl_200 (.t z T' x')) :=
    sub_le_sub_left (AuxStruct315.strict.monotone (inf_le_inf_left _ (h_step_9658.trans hW.2.1))) _
  have h_step_19439 : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc AuxStruct315.rel aux_sym_1056 J ≤ AuxStruct315.rel (S.Z.L.lift aux_sym_1056) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [h_step_55853.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) h_step_19439.le

end aux_sym_5167.AuxNs6095
