module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldExp3
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.Metric.DistEq
public import Proofs.Measure.MeasureGaloisNumberFieldNe3
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero45
public import Proofs.NumberField.NumberFieldZmodFinset2
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.Finset.NnrealFinsetLe
public import Proofs.Measure.MeasureExpNnreal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1752.MeasureGaloisNs95
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_lem_182 {w : AuxNs305.AuxNs1686 L} {G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065} {c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {p₀ : aux_sym_360 L}
    {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} (hc : c ≤ c') (h : AlgHomLogCardStruct w G c' sc g p₀ aux_sym_5829) : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829 := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  obtain ⟨⟨⟨⟨he, h_step_37521⟩, hW⟩, h_step_8035⟩, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩ := h
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  refine ⟨⟨⟨⟨le_trans he ?_, h_step_37521⟩, aux_sym_4585.aux_lem_21635 hW hT hc⟩, aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs5751.aux_lem_21635 w h_step_8035 hT hc⟩,
    h2, h3, h4, h5, le_trans (pow_le_pow_right₀ hT hc) aux_sym_10106, h7, h_step_21241, ?_, h_step_42554⟩
  · exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 hc) (pow_nonneg sc.aux_sym_7105 _)) h_step_256

theorem dist_le_of_nnreal_lem_61 {h : AuxStruct6 L} {cp : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h cp p) {y y' : h.W.M.F}
    (hy : y.aux_sym_181 = 0) (hy' : y'.aux_sym_181 = 0) {t₀ : ℝ≥0} (ht : 0 < t₀) {w : ℝ}
    (hw : dist (S.aux_sym_344 (t₀ • y)) (S.aux_sym_344 (t₀ • y')) ≤ w) :
    dist (S.aux_sym_27 y) (S.aux_sym_27 y') ^ 2 ≤ (aux_sym_2804 y + aux_sym_2804 y') * (w + 2) / t₀ := by
  have h1 := aux_sym_10207.AuxNs2966.aux_lem_31677 S.res hy hy' ht hw
  have h2 := aux_sym_10207.AuxNs2966.aux_lem_31677 S.res hy' hy ht (w := w) (by rw [dist_comm]; exact hw)
  have h3 : dist (S.aux_sym_27 y) (S.aux_sym_27 y') = dist (S.aux_sym_27 y') (S.aux_sym_27 y) := dist_comm _ _
  have e : (aux_sym_2804 y + aux_sym_2804 y') * (w + 2) / (t₀ : ℝ) =
      (2 * aux_sym_2804 y * (w + 2) / t₀ + 2 * aux_sym_2804 y' * (w + 2) / t₀) / 2 := by ring
  change dist (S.aux_sym_27 y) (S.aux_sym_27 y') ^ 2 ≤ aux_sym_2804 y' ^ 2 - aux_sym_2804 y ^ 2 + 2 * aux_sym_2804 y * (w + 2) / t₀ at h1
  change dist (S.aux_sym_27 y') (S.aux_sym_27 y) ^ 2 ≤ aux_sym_2804 y ^ 2 - aux_sym_2804 y' ^ 2 + 2 * aux_sym_2804 y' * (w + 2) / t₀ at h2
  rw [e]; rw [← h3] at h2; linarith

theorem aux_eq_lem_5101 {X : Type} [MetricSpace X] [aux_sym_10020 X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X] (g : auxDef_4947)
    (a b : X) (ha : aux_sym_2804 (g⁻¹ • a) = aux_sym_2804 a) (hb : aux_sym_2804 (g • b) = aux_sym_2804 b) : aux_sym_6129 (g⁻¹ • a) b = aux_sym_6129 a (g • b) := by
  have hd : dist (g⁻¹ • a) b = dist a (g • b) := by
    rw [← dist_smul g (g⁻¹ • a) b, smul_inv_smul]
  unfold aux_sym_6129; rw [ha, hb, hd]

theorem aux_le_lem_4781 (k : ℕ) {Z T n e β x x' w : ℝ} (aux_sym_5944 : 100 ≤ Z) (hT : Z ^ (2 * k + 20) ≤ T) (aux_sym_1930 : 0 ≤ n)
    (hn : n ≤ Z ^ 3) (he0 : 0 ≤ e) (he : e ≤ 1 / T) (hβ : T ≤ β) (hx0 : 0 ≤ x) (hx : x ≤ Z ^ 4) (h_step_54125 : 0 ≤ x')
    (hx' : x' ≤ Z ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ 2 * n * β / T + 20 * n * e * β) :
    (x + x') * (w + 2) / β ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
  have aux_sym_1266 : (1 : ℝ) ≤ Z := by linarith
  have h_step_1054 : (0 : ℝ) < Z := by linarith
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_step_45916 : 0 < β := lt_of_lt_of_le aux_sym_4786 hβ
  have h_step_52626 : (1 : ℝ) ≤ Z ^ 3 := one_le_pow₀ aux_sym_1266
  have hq : (w + 2) / β ≤ 24 * Z ^ 3 / T := by
    rw [div_le_div_iff₀ h_step_45916 aux_sym_4786]
    have h1 : w * T ≤ 2 * n * β + 20 * n * e * β * T := by
      calc w * T ≤ (2 * n * β / T + 20 * n * e * β) * T := mul_le_mul_of_nonneg_right hw aux_sym_4786.le
        _ = 2 * n * β + 20 * n * e * β * T := by rw [add_mul, div_mul_cancel₀ _ aux_sym_4786.ne']
    have h2 : e * T ≤ 1 := (le_div_iff₀ aux_sym_4786).1 he
    have h3 : n * β * (e * T) ≤ n * β * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg aux_sym_1930 h_step_45916.le)
    have h5 : n * β ≤ Z ^ 3 * β := mul_le_mul_of_nonneg_right hn h_step_45916.le
    have aux_sym_10106 : β ≤ Z ^ 3 * β := le_mul_of_one_le_left h_step_45916.le h_step_52626
    nlinarith
  have h_step_17377 : (48 : ℝ) ≤ Z ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by norm_num) aux_sym_5944 3
    norm_num at this; linarith
  calc (x + x') * (w + 2) / β = (x + x') * ((w + 2) / β) := mul_div_assoc _ _ _
    _ ≤ (2 * Z ^ 4) * (24 * Z ^ 3 / T) :=
        mul_le_mul (by linarith) hq (div_nonneg (by linarith) h_step_45916.le) (by positivity)
    _ = 48 * Z ^ 7 / T := by ring
    _ ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
        rw [div_le_iff₀ aux_sym_4786, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 48 * Z ^ 7 * Z ^ ((k + 5) * 2) = 48 * Z ^ (2 * k + 17) := by ring
          _ ≤ Z ^ 3 * Z ^ (2 * k + 17) := mul_le_mul_of_nonneg_right h_step_17377 (by positivity)
          _ = Z ^ (2 * k + 20) := by ring
          _ ≤ T := hT

theorem aux_le_lem_6348 (k : ℕ) {Z δ a b : ℝ} (aux_sym_5944 : 100 ≤ Z) (hδ : δ = (Z ^ (k + 5))⁻¹) (ha0 : 0 ≤ a) (ha : a ≤ Z)
    (aux_sym_989 : 0 ≤ b) (hb : b ≤ Z ^ 4) : (2 * δ) * (a + 2 * b + 2 * δ) ≤ (Z ^ k)⁻¹ / 3 := by
  have aux_sym_1266 : (1 : ℝ) ≤ Z := by linarith
  have h_step_1054 : (0 : ℝ) < Z := by linarith
  rw [hδ, pow_add, mul_inv]
  set u := (Z ^ k)⁻¹ with hu
  set v := (Z ^ 5)⁻¹ with aux_sym_6589
  have hu0 : 0 < u := by positivity
  have aux_sym_10642 : 0 < v := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
  have h_step_32570 : u * v ≤ 1 := mul_le_one₀ hu1 aux_sym_10642.le hv1
  have h_step_1067 : Z ≤ Z ^ 4 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h2 : (2 : ℝ) ≤ Z ^ 4 := le_trans (by linarith) h_step_1067
  have hs : a + 2 * b + 2 * (u * v) ≤ 4 * Z ^ 4 := by linarith
  have h_step_27962 : v * Z ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
  have h_step_18795 : v * Z ^ 4 * Z = 1 := by rw [← h_step_27962]; ring
  have h_step_40208 : 0 ≤ v * Z ^ 4 := by positivity
  have h_step_37617 : v * Z ^ 4 ≤ 1 / 100 := by nlinarith [mul_nonneg h_step_40208 (sub_nonneg.2 aux_sym_5944)]
  calc 2 * (u * v) * (a + 2 * b + 2 * (u * v)) ≤ 2 * (u * v) * (4 * Z ^ 4) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * u * (v * Z ^ 4) := by ring
    _ ≤ 8 * u * (1 / 100) := mul_le_mul_of_nonneg_left h_step_37617 (by positivity)
    _ ≤ u / 3 := by linarith

end aux_sym_10207.AuxNs1752.MeasureGaloisNs95

namespace aux_sym_10207.AuxNs1752.MeasureGaloisNs95
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9343 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ t ^ 2) : x ≤ t := by
  nlinarith

theorem sum_le_of_finset_lem_86 {E : AuxNs3964 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_le_lem_1798 _ _).trans (add_le_add le_rfl ih)

theorem finset_le_lem_13 {E : AuxNs3964 L} (n : ℕ) (u : ℕ → E.w.W.M.F) {Z : ℝ}
    (hu : ∀ k < n, aux_sym_2804 (u k) ≤ Z) : aux_sym_2804 (aux_sym_4518 (Finset.range n) u) ≤ n * Z := by
  refine (sum_le_of_finset_lem_86 _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun k => aux_sym_2804 (u k)) Z
    (fun k hk => hu k (Finset.mem_range.mp hk))
  simpa [Finset.card_range, nsmul_eq_mul] using this

theorem aux_eq_lem_8164 (E : AuxNs3964 L) (g : auxDef_4947) (x : E.w.W.M.F) : aux_sym_2804 (g • E.S.aux_sym_27 x) = aux_sym_2804 (E.S.aux_sym_27 x) := by
  rw [← aux_sym_10207.AuxNs2966.aux_lem_5077 (S := E.S) g x, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442,
    aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs79.aux_eq_lem_6174]

end aux_sym_10207.AuxNs1752.MeasureGaloisNs95

namespace aux_sym_10207.AuxNs1752.AuxNs2671
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5521 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r F → ∀ h_step_46396 : ℕ, cF ≤ h_step_46396 → ∀ (K : AlgHomStruct3 E m r F h_step_46396) (j : Fin 2),
      aux_sym_6129 (E.S.aux_sym_27 (finsetDef_392 E.ℛ K.G K.C.aux_sym_8338)) (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω))) - (E.Z ^ k)⁻¹ / 3 ≤ aux_sym_6129 (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) (K.g j • (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)))) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.AuxNs316.aux_exists_lem_504 hH
  obtain ⟨aux_sym_3044, hb⟩ := aux_sym_10207.AuxNs316.alg_hom_dist_le_lem_2 (L := L) c₀
  obtain ⟨cs, hs⟩ := aux_sym_10207.AuxNs316.alg_hom_dist_le_lem (L := L) c₀
  obtain ⟨cn, hn⟩ := AuxNs3964.aux_le_lem_8427 (L := L)
  refine ⟨max cn (2 * k + 20), max aux_sym_3044 cs, ?_⟩
  intro E hE m r F hm1 h_step_38147 hmn hr1 h_step_25315 hch h_step_46396 hcF K j
  have h_step_2949 := hn E (hE.mono (le_max_left _ _))
  have h_step_1921 := hE.mono (le_max_right _ _)
  have hZT : E.Z ^ (2 * k + 20) ≤ E.sc.T := h_step_1921.2.1
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_45884 : E.sc.T ≤ E.g.β := by
    have h1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
    exact (le_self_pow₀ aux_sym_9572 (by omega)).trans E.aux_sym_7415.1.2.2.2.1
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hnr : (K.G.n : ℝ) ≤ E.Z ^ 3 := by rw [K.n_eq]; exact h_step_25315
  have aux_sym_1930 : (0 : ℝ) ≤ K.G.n := Nat.cast_nonneg _
  have h_step_23016 : ∀ i ≤ K.G.n, aux_sym_4209.aux_sym_7508 E.g m (K.C.aux_sym_8338 i) := by
    intro i hi
    rw [K.fld_2869 i hi]
    have hir : i ≤ r := K.n_eq ▸ hi
    exact aux_sym_10207.AuxNs1137.aux_lem_30752 E ⟨F, ⟨hch.1, fun j hj => hch.2.1 j (by omega),
      fun j hj => hch.2.2 j (by omega)⟩, rfl⟩
  have hXm : ∀ i < K.G.n, (E.ℛ.aux_sym_3555 (K.C.aux_sym_8338 (K.G.n - i)) (K.G.aux_sym_10933 i) (K.G.X i)).aux_sym_181 = 0 ∧
      aux_sym_2804 (E.ℛ.aux_sym_3555 (K.C.aux_sym_8338 (K.G.n - i)) (K.G.aux_sym_10933 i) (K.G.X i)) ≤ E.Z := by
    intro i hi
    have hu := aux_sym_9833.Field.AuxNs6046.AuxNs4789.NumberFieldZmodNs2.aux_lem_26675 K.G hi
    have ht := K.aux_sym_939 (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).1
    refine ⟨AuxNs3846.aux_sym_181 (E.ℛ.aux_sym_3123 _ ht ha hu), MeasureGaloisNs95.aux_le_lem_9343 (aux_sym_6881 _) h_step_1054 ?_⟩
    exact h_step_2949 m _ _ _ ⟨hm1, hmn, h_step_38147, h_step_23016 _ (Nat.sub_le _ _), ha⟩ hu
  have aux_sym_6184 : ∀ i < K.G.n, (E.ℛ.aux_sym_3555 (K.C.aux_sym_8338 (K.G.n - i)) (K.G.M i)
      (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M i) (K.G.aux_sym_7269 i ω))).aux_sym_181 = 0 ∧
      aux_sym_2804 (E.ℛ.aux_sym_3555 (K.C.aux_sym_8338 (K.G.n - i)) (K.G.M i) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M i) (K.G.aux_sym_7269 i ω))) ≤ E.Z := by
    intro i hi
    have hu := K.G.aux_lem_26744 hi.le
    have ht := K.aux_sym_939 (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).2
    refine ⟨AuxNs3846.aux_sym_181 (E.ℛ.aux_sym_3123 _ ht ha hu), MeasureGaloisNs95.aux_le_lem_9343 (aux_sym_6881 _) h_step_1054 ?_⟩
    exact h_step_2949 m _ _ _ ⟨hm1, hmn, h_step_38147, h_step_23016 _ (Nat.sub_le _ _), ha⟩ hu
  set X := finsetDef_332 E.ℛ K.G K.C.aux_sym_8338 with h_step_47152
  set aux_sym_3305 := finsetDef_392 E.ℛ K.G K.C.aux_sym_8338 with h_step_18648
  set aux_sym_3129 := E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) with hy0
  have h_step_54353 : X.aux_sym_181 = 0 := aux_sym_9833.Field.AuxNs305.AuxNs1686.eq_zero_of_finset_lem_37 E.w _ _ fun i hi => (hXm i (Finset.mem_range.mp hi)).1
  have hB0 : aux_sym_3305.aux_sym_181 = 0 := aux_sym_9833.Field.AuxNs305.AuxNs1686.eq_zero_of_finset_lem_37 E.w _ _ fun i hi => (aux_sym_6184 i (Finset.mem_range.mp hi)).1
  have h_step_49382 : aux_sym_2804 X ≤ E.Z ^ 4 := by
    refine (MeasureGaloisNs95.finset_le_lem_13 (E := E) _ _ fun i hi => (hXm i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_step_1054
      _ = E.Z ^ 4 := by ring
  have h_step_6099 : aux_sym_2804 aux_sym_3305 ≤ E.Z ^ 4 := by
    refine (MeasureGaloisNs95.finset_le_lem_13 (E := E) _ _ fun i hi => (aux_sym_6184 i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_step_1054
      _ = E.Z ^ 4 := by ring
  have h_step_45667 : aux_sym_2804 aux_sym_3129 ≤ E.Z := by
    have hr0 : 0 < K.G.n := by rw [K.n_eq]; omega
    have hu := K.G.aux_lem_26744 (Nat.zero_le K.G.n)
    have ha := (K.adm 0 hr0).2
    rw [hy0, AuxNs3964.aux_sym_74, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442]
    refine MeasureGaloisNs95.aux_le_lem_9343 (aux_sym_6881 _) h_step_1054 ?_
    exact h_step_2949 m _ _ _ ⟨hm1, hmn, h_step_38147, aux_sym_10207.AuxNs1137.aux_lem_30752 E ⟨F, hch, rfl⟩, ha⟩ hu
  have hfb := MeasureGaloisNs95.of_alg_hom_lem_182 (le_trans (le_max_left _ _) hcF) K.aux_sym_1605
  have aux_sym_6822 := MeasureGaloisNs95.of_alg_hom_lem_182 (le_trans (le_max_right _ _) hcF) K.aux_sym_1605
  have h_step_34892 := hb E.w E.cp E.p E.S E.sc E.g K.aux_sym_5829 K.G m K.C E.aux_sym_2847 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfb
    K.aux_sym_939 K.adm
  have h_step_45126 := hs E.w E.cp E.p E.S E.sc E.g K.aux_sym_5829 K.G m K.C E.aux_sym_2847 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) aux_sym_6822
    K.aux_sym_939 K.adm (K.G.aux_sym_491 j.1) (Or.inr ⟨j.1, by rw [K.aux_sym_8414]; exact j.2, rfl⟩) (K.g j) (K.mv j)
  have aux_sym_9449 : 0 < E.g.β.toNNReal := Real.toNNReal_pos.2 h_step_45916
  have hc0 : ((E.g.β.toNNReal : ℝ≥0) : ℝ) = E.g.β := Real.coe_toNNReal _ h_step_45916.le
  have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
  have he1 : E.sc.e ≤ 1 / E.sc.T := E.sc.aux_sym_2272
  have aux_sym_5848 : 0 ≤ 2 * (K.G.n : ℝ) * E.g.β / E.sc.T + 20 * K.G.n * E.sc.e * E.g.β := by positivity
  set δ : ℝ := (E.Z ^ (k + 5))⁻¹ with hδ
  have aux_sym_6035 : 0 ≤ δ := by positivity
  have aux_sym_1538 : dist (E.S.aux_sym_27 X) (E.S.aux_sym_27 aux_sym_3305) ≤ δ := by
    have h := MeasureGaloisNs95.dist_le_of_nnreal_lem_61 E.S h_step_54353 hB0 aux_sym_9449 (w := K.G.n * E.g.β / E.sc.T) (by rw [dist_comm]; exact h_step_34892)
    rw [hc0] at h
    refine MeasureGaloisNs95.aux_le_lem_9343 dist_nonneg aux_sym_6035 (h.trans ?_)
    refine MeasureGaloisNs95.aux_le_lem_4781 k aux_sym_5944 hZT aux_sym_1930 hnr he0 he1 h_step_45884 (aux_sym_6881 _) h_step_49382 (aux_sym_6881 _) h_step_6099 (by positivity) ?_
    have : 0 ≤ 20 * (K.G.n : ℝ) * E.sc.e * E.g.β := by positivity
    have : (K.G.n : ℝ) * E.g.β / E.sc.T ≤ 2 * K.G.n * E.g.β / E.sc.T := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have aux_sym_5488 : dist (E.S.aux_sym_27 (K.g j • X)) (E.S.aux_sym_27 X) ≤ δ := by
    have hm' : (K.g j • X).aux_sym_181 = 0 := (E.w.W.aux_eq_lem_14757 (K.g j) X).trans h_step_54353
    have h := MeasureGaloisNs95.dist_le_of_nnreal_lem_61 E.S hm' h_step_54353 aux_sym_9449 h_step_45126
    rw [hc0, aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs79.aux_eq_lem_6174] at h
    refine MeasureGaloisNs95.aux_le_lem_9343 dist_nonneg aux_sym_6035 (h.trans ?_)
    exact MeasureGaloisNs95.aux_le_lem_4781 k aux_sym_5944 hZT aux_sym_1930 hnr he0 he1 h_step_45884 (aux_sym_6881 _) h_step_49382 (aux_sym_6881 _) h_step_49382 aux_sym_5848 le_rfl
  have hΦ : dist (E.S.aux_sym_27 aux_sym_3305) ((K.g j)⁻¹ • E.S.aux_sym_27 X) ≤ 2 * δ := by
    have e1 : dist (E.S.aux_sym_27 X) ((K.g j)⁻¹ • E.S.aux_sym_27 X) = dist (E.S.aux_sym_27 (K.g j • X)) (E.S.aux_sym_27 X) := by
      rw [← dist_smul (K.g j) (E.S.aux_sym_27 X) ((K.g j)⁻¹ • E.S.aux_sym_27 X), smul_inv_smul,
        aux_sym_10207.AuxNs2966.aux_lem_5077 (S := E.S)]
    calc dist (E.S.aux_sym_27 aux_sym_3305) ((K.g j)⁻¹ • E.S.aux_sym_27 X)
        ≤ dist (E.S.aux_sym_27 aux_sym_3305) (E.S.aux_sym_27 X) + dist (E.S.aux_sym_27 X) ((K.g j)⁻¹ • E.S.aux_sym_27 X) := dist_triangle _ _ _
      _ ≤ δ + δ := by rw [e1, dist_comm]; exact add_le_add aux_sym_1538 aux_sym_5488
      _ = 2 * δ := by ring
  have hip := le_of_dist_lem_20 (Φ := (K.g j)⁻¹ • E.S.aux_sym_27 X) (Φ' := E.S.aux_sym_27 aux_sym_3305) (y := aux_sym_3129) (y' := aux_sym_3129) (δ₂ := 0)
    (G := aux_sym_6129 (E.S.aux_sym_27 aux_sym_3305) aux_sym_3129) (ε := 0) hΦ (by simp) (by simp)
  have heq : aux_sym_6129 ((K.g j)⁻¹ • E.S.aux_sym_27 X) aux_sym_3129 = aux_sym_6129 (E.S.aux_sym_27 X) (K.g j • aux_sym_3129) :=
    MeasureGaloisNs95.aux_eq_lem_5101 (K.g j) _ _ (MeasureGaloisNs95.aux_eq_lem_8164 E _ _) (MeasureGaloisNs95.aux_eq_lem_8164 E _ _)
  have h_step_1806 := MeasureGaloisNs95.aux_le_lem_6348 k (a := aux_sym_2804 aux_sym_3129) (b := aux_sym_2804 (E.S.aux_sym_27 aux_sym_3305)) aux_sym_5944 hδ (aux_sym_6881 aux_sym_3129) h_step_45667 (aux_sym_6881 _)
    (by rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442]; exact h_step_6099)
  rw [heq] at hip
  linarith [hip, h_step_1806]

end aux_sym_10207.AuxNs1752.AuxNs2671

end
