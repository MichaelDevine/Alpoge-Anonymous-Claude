module
public import Proofs.Measure.MeasureZmodPrimeDefs17
public import Proofs.Measure.MeasurableMeasureZmodEq10
public import Proofs.Measure.MeasureZmodPrimeLe59

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {r n : ℕ}

structure AuxNs6647 (S : aux_sym_10109 D) (n : ℕ) (σ : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → aux_decl_584 r) (δ : ℝ) where
  η : aux_sym_3096 p W.M
  aux_sym_4288 : η.AuxNs1207
  fld_752 : ∀ s : OnePoint (aux_sym_7932 p), aux_sym_34 Z (η.aux_sym_347 s)
  dist_fld_5 : ∀ v : AuxNs269, dist (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (v.aux_sym_205 p))) (zmodDef_159 S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η
  neg : ∀ B : aux_sym_788, -aux_sym_8858 p n σ - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) η
  aux_sym_4155 : η.aux_sym_92 ≤ primeFinsetSumDef_8 p n σ + δ
  gen : ∀ j, AuxNs3837 p (y j) → ∀ v : AuxNs269, primeDef_70 p n (y j) σ - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : AuxNs269, (v = none → AuxNs3837 p (y j)) →
      primeSumDef p n (y j) σ - δ ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p (v.aux_sym_205 p)) (zmodDef_159 S n (y j) Z v) η

variable (S : aux_sym_10109 D) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} {σ : aux_decl_584 r}

def AuxNs6647.auxDef_2187 {J : Type} {y : J → aux_decl_584 r} {δ : ℝ} (c : AuxNs2557 S n σ Z y δ) :
    AuxNs6647 S n σ Z y δ :=
  ⟨c.η, c.aux_sym_4288, c.fld_752, c.dist_fld_5, c.pos, c.neg, c.aux_sym_4155, c.gen, c.con⟩

theorem aux_nonempty_lem_101 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) (hσ : auxDef_3059 n σ)
    (h_step_5365 : auxDef_13596 p σ) {J : Type} [Fintype J] (y : J → aux_decl_584 r) (hy : ∀ j, auxDef_3059 n (y j)) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (AuxNs6647 S n σ Z y δ) := by
  exact (AuxNs6437.aux_nonempty_lem_11 S hW hn aux_sym_5944 hσ h_step_5365 y hy hδ).map (AuxNs6647.auxDef_2187 S)

theorem sum_le_of_zmod_finset_lem_11 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) (hσ : auxDef_3059 n σ)
    (h_step_5365 : auxDef_13596 p σ) (N : Finset (OnePoint (ZMod p))) (y y₀ : OnePoint (ZMod p) → aux_decl_584 r)
    (hy : ∀ v, auxDef_3059 n (y v)) (hy₀ : ∀ v, auxDef_3059 n (y₀ v)) (h_step_29134 : ∀ v, AuxNs3837 p (y₀ v))
    (aux_sym_3898 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal)
    (ℓ h_step_2559 : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) (h_step_41150 : ∀ v, (h_step_2559 v).aux_sym_205 p = v)
    (h_step_36581 : ∀ v, ℓ v = none → AuxNs3837 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, AuxNs3134 (u v))
    (s : AuxNs269) :
    ∑ v ∈ N, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - primeFinsetSumDef_8 p n σ ≤
      aux_sym_6129 (aux_sym_312 p N (fun v => zmodDef_159 S n (y v) Z (ℓ v) ⊞₂ zmodDef_159 S n (y₀ v) Z (h_step_2559 v) ⊞₂ u v) (s.aux_sym_205 p))
        (zmodDef_159 S n σ Z s) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => zmodDef_159 S n (y v) Z (ℓ v) ⊞₂ zmodDef_159 S n (y₀ v) Z (h_step_2559 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - primeFinsetSumDef_8 p n σ with hL
  set hh : W.M.F := aux_sym_312 p N z (s.aux_sym_205 p) with h_step_28323
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 2 * (N.card : ℝ) + 1 + aux_sym_2804 hh := by
    have := aux_sym_6881 hh; have := (Nat.cast_nonneg N.card : (0 : ℝ) ≤ N.card); linarith
  set δ : ℝ := ε / (2 * (N.card : ℝ) + 1 + aux_sym_2804 hh) with h_step_52427
  have hδ : 0 < δ := div_pos hε hK
  have h_step_42362 : (2 * (N.card : ℝ) + 1 + aux_sym_2804 hh) * δ = ε := by
    rw [h_step_52427]; field_simp
  let aux_sym_6666 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → aux_decl_584 r := Sum.elim y y₀
  have h_step_17688 : ∀ j, auxDef_3059 n (aux_sym_6666 j) := by
    rintro (v | v)
    · exact hy v
    · exact hy₀ v
  obtain ⟨c⟩ := aux_nonempty_lem_101 S hW hn aux_sym_5944 hσ h_step_5365 aux_sym_6666 h_step_17688 hδ
  have hinj : Function.Injective (aux_sym_138 (K := aux_sym_7932 p) p) := (aux_sym_138 (K := aux_sym_7932 p) p).injective
  set N' : Finset (OnePoint (aux_sym_7932 p)) := N.map (aux_sym_138 (K := aux_sym_7932 p) p) with hN'
  set z' : OnePoint (aux_sym_7932 p) → W.M.F := fun w => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w) with hz'
  have h_step_45611 : ∀ v, z' (aux_sym_138 (K := aux_sym_7932 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have aux_sym_10268 : ∀ v ∈ N, primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ - 2 * δ ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) c.η := by
    intro v _
    have h1 := c.con (Sum.inl v) (aux_sym_3898 v) (ℓ v) (h_step_36581 v)
    have h2 := c.gen (Sum.inr v) (h_step_29134 v) (h_step_2559 v)
    have h3 := c.pos (u v) (hu v)
    rw [hℓ v] at h1
    have h4 := AuxNs4528.aux_le_lem_10053 (ξ := c.η) (s := aux_sym_138 (K := aux_sym_7932 p) p v) (z := zmodDef_159 S n (y v) Z (ℓ v))
      (z' := zmodDef_159 S n (y₀ v) Z (h_step_2559 v))
    have h5 := AuxNs4528.aux_le_lem_10053 (ξ := c.η) (s := aux_sym_138 (K := aux_sym_7932 p) p v)
      (z := zmodDef_159 S n (y v) Z (ℓ v) ⊞₂ zmodDef_159 S n (y₀ v) Z (h_step_2559 v)) (z' := u v)
    simp only [aux_sym_6666, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [hz]
    linarith
  have h_step_28045 : L - (2 * (N.card : ℝ) + 1) * δ ≤ AuxNs4528.AuxNs6552 N' z' c.η := by
    have hsum : ∑ v ∈ N, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ - 2 * δ) ≤
        ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) c.η := Finset.sum_le_sum aux_sym_10268
    have h_step_41706 : AuxNs4528.AuxNs6552 N' z' c.η = ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) c.η - c.η.aux_sym_92 := by
      simp only [AuxNs4528.AuxNs6552, hN', Finset.sum_map, h_step_45611]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have aux_sym_4448 := c.aux_sym_4155
    rw [h_step_41706, hL]
    linarith
  have hle := (aux_lem_17755 p N' z').le c.η c.aux_sym_4288
  have h_step_23817 := AuxNs4528.aux_le_lem_412 (ξ := c.η) (η := aux_sym_48 p N' z') (s := aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p))
  have hCf : (aux_sym_48 p N' z').aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p)) = hh := by
    rw [aux_eq_lem_14502]; rfl
  rw [hCf] at h_step_23817
  have h_step_42453 := c.dist_fld_5 s
  have hlip := aux_le_lem_3977 hh (c.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p))) (zmodDef_159 S n σ Z s)
  rw [aux_sym_876 hh, aux_sym_876 hh] at hlip
  have h_step_42919 := (abs_le.1 hlip).2
  have hm : aux_sym_2804 hh * dist (c.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p))) (zmodDef_159 S n σ Z s) ≤ aux_sym_2804 hh * δ :=
    mul_le_mul_of_nonneg_left h_step_42453 (aux_sym_6881 _)
  rw [aux_sym_876]
  nlinarith [h_step_42362]


theorem finset_sum_le_lem_134 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) (hσ : auxDef_3059 n σ)
    (h_step_5365 : auxDef_13596 p σ) {g : ℝ} (hg : 1 ≤ g) (h_step_41868 : nnrealDef_23 p (fun μ => (g * μ).toNNReal) σ)
    {J : Type} [Fintype J] (y : J → aux_decl_584 r) (hy : ∀ j, auxDef_3059 n (y j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : AuxNs6647 S n σ Z y δ, ∀ u : W.M.F,
      (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, aux_sym_6129 u (zmodDef_34 S n σ Z v) -
          aux_sym_2804 u * (√(2 * g * primeFinsetSumDef_8 p n σ / p) + δ) ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) c.η := by
  classical
  have h_step_25605 : (0 : ℝ) < g := by linarith
  set g' : ℝ≥0 := g.toNNReal with hg'
  have h_step_23582 : (g' : ℝ) = g := Real.coe_toNNReal g h_step_25605.le
  have h_step_32055 : g' ≠ 0 := by
    intro h0; rw [h0] at h_step_23582; simp at h_step_23582; linarith
  set t : ℝ≥0 := g'⁻¹ with ht
  have aux_sym_1552 : t * g' = 1 := inv_mul_cancel₀ h_step_32055
  have h_step_41314 : (t : ℝ) = g⁻¹ := by rw [ht, NNReal.coe_inv, h_step_23582]
  have h_step_44830 : auxDef_3059 n (t • σ) := fun i => by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hσ i
    refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB m μ
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hd m μ
    · funext μ; simp only [Pi.smul_apply, smul_eq_mul, hz m hm', Pi.zero_apply, mul_zero]
  have h_step_53424 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal := by
    intro i l μ hμ _
    have h : σ i.castSucc l μ ≤ σ i.succ l μ + (g * μ).toNNReal := h_step_41868 i l μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : (g * μ).toNNReal = g' * μ.toNNReal := by
      rw [hg', Real.toNNReal_mul h_step_25605.le]
    rw [hgm] at h
    calc t * σ i.castSucc l μ ≤ t * (σ i.succ l μ + g' * μ.toNNReal) := by gcongr
      _ = t * σ i.succ l μ + μ.toNNReal := by rw [mul_add, ← mul_assoc, aux_sym_1552, one_mul]
  set G : ℝ := primeSumDef p n σ σ with hG
  have h_step_49339 : ∀ v : AuxNs269, aux_sym_2804 (zmodDef_159 S n σ Z v) ^ 2 = G := fun v => by
    rw [← aux_sym_2604, aux_eq_lem_2989 S hσ hσ aux_sym_5944 v]
  have h_step_41509 : 0 ≤ G := by rw [← h_step_49339 none]; positivity
  set A : ℝ := √G with hA
  have h_step_37854 : 0 ≤ A := Real.sqrt_nonneg _
  have hnA : ∀ v : AuxNs269, aux_sym_2804 (zmodDef_159 S n σ Z v) = A := fun v => by
    rw [hA, ← h_step_49339 v, Real.sqrt_sq (aux_sym_6881 _)]
  set C : ℝ := 2 * g / p + 2 * g + 2 * A + 1 with hC
  have aux_sym_9176 : 0 < C := by
    have : 0 ≤ 2 * g / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    rw [hC]; linarith
  set δ' : ℝ := min 1 (min δ (δ ^ 2 / C)) with aux_sym_5513
  have aux_sym_6898 : 0 < δ' := lt_min one_pos (lt_min hδ (div_pos (pow_pos hδ 2) aux_sym_9176))
  have h_step_3300 : δ' ≤ 1 := min_le_left _ _
  have h_step_49836 : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h_step_5800 : δ' * C ≤ δ ^ 2 := by
    have h : δ' ≤ δ ^ 2 / C := (min_le_right _ _).trans (min_le_right _ _)
    calc δ' * C ≤ δ ^ 2 / C * C := by gcongr
      _ = δ ^ 2 := div_mul_cancel₀ _ aux_sym_9176.ne'
  let aux_sym_6666 : Option J → aux_decl_584 r := fun o => o.elim (t • σ) y
  have h_step_17688 : ∀ j, auxDef_3059 n (aux_sym_6666 j) := by
    rintro (_ | j)
    · exact h_step_44830
    · exact hy j
  obtain ⟨c⟩ := AuxNs6437.aux_nonempty_lem_11 S hW hn aux_sym_5944 hσ h_step_5365 aux_sym_6666 h_step_17688 aux_sym_6898
  exact ⟨AuxNs6647.auxDef_2187 S (c.aux_decl_105 S some (fun _ => rfl) h_step_49836), fun u =>
    AuxNs6437.sum_le_lem_197 S aux_sym_5944 hσ c none rfl h_step_44830 h_step_53424 h_step_25605 h_step_41314 h_step_37854 hnA aux_sym_6898 h_step_3300 hδ h_step_5800 u⟩

end aux_sym_10207.AuxNs829
