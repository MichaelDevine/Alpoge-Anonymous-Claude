module
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasureFilterDistNe2
public import Proofs.Measure.MeasurableMeasureIntegralEq38
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureIntegrableIntegralEqZero9
public import Proofs.Measure.MeasureTendstoEventuallyLe10
public import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace aux_sym_9833.Field.AuxNs305.TendstoEventuallyNs3
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_mem_lem_2553 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [aux_sym_223.aux_eq_lem_16223] using aux_sym_223.aux_mem_lem_2553 (T := v.T) (ι := Unit)

theorem aux_mem_lem_1934 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [aux_sym_223.aux_eq_lem_16223] using v.T.aux_sym_2712 Unit

theorem aux_lem_22791 {𝔏 : Type} [aux_sym_7861 𝔏] {z : aux_sym_6440 𝔏} {φ : ℝ} (hz : aux_sym_740 z φ) : z.AuxNs381 φ :=
  ⟨fun _ ha => hz.aux_lem_27591 ha, hz.2⟩

theorem aux_le_lem_3523 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {z : aux_sym_6440 𝔏} {φ : ℝ} (hz : aux_sym_740 z φ) :
    (v.fld_2693 z).pt.1 ≤ v.T.aux_sym_9569 (-φ) v.T.o := by
  refine v.aux_le_lem_1704 (aux_lem_22791 hz) (v.T.aux_mem_lem_1060 _ (aux_mem_lem_1934 v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.aux_eq_lem_7196, aux_sym_223.aux_eq_lem_13946]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.aux_sym_2528 (z.step β) ≤ v.T.o := by simpa [aux_sym_223.aux_eq_lem_16223] using hp.2.1
    calc v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (z.step β)) ≤ v.T.aux_sym_9569 (-β) v.T.o :=
          (aux_sym_223.aux_sym_4375 (-β) hp.1 (aux_mem_lem_2553 v)).2 ho
      _ ≤ v.T.aux_sym_9569 (-φ) v.T.o := aux_sym_223.aux_sym_9837 (by linarith) (aux_mem_lem_2553 v)

theorem aux_le_lem_1162 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {z : aux_sym_6440 𝔏} {φ δ : ℝ} (hz : aux_sym_740 z φ)
    (hδ : 0 < δ) : v.T.aux_sym_9569 (φ + δ) v.T.o ≤ (v.fld_2693 (z.aux_decl_82 δ 0 hδ)).pt.1 := by
  have h_step_12054 := v.fld_791 _ (hz.aux_lem_13000 hδ)
  have htop : (z.aux_decl_82 δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.aux_decl_82 hδ).aux_lem_27591 le_rfl
  have := h_step_12054.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.aux_eq_lem_9487, neg_neg] using this

theorem aux_le_lem_492 {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

theorem aux_le_lem_1698 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {z : aux_sym_6440 𝔏} {φ ε : ℝ} (hz : aux_sym_740 z φ)
    (hε : 0 < ε) : v.T.aux_sym_9569 (φ + ε) v.T.o ≤ (v.fld_2693 z).pt.1 := by
  set c : v.T.toAuxStruct262.L Unit := ⟨v.T.aux_sym_9569 (φ + ε) v.T.o, v.T.aux_mem_lem_1060 _ (aux_mem_lem_1934 v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → aux_sym_6440 𝔏 := fun k => z.aux_decl_82 (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => AuxStruct315.aux_decl_247 (v.fld_2693 (w k)).pt (v.fld_2693 z).pt) atTop (𝓝 0) := by
    have h_step_20241 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have aux_sym_10764 : Tendsto (fun k : ℕ => √(AuxNs3889.rank (v.T.toAuxStruct262.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using h_step_20241.const_mul (√(AuxNs3889.rank (v.T.toAuxStruct262.L Unit)))
    refine squeeze_zero (fun k => AuxStruct315.aux_le_lem_7355 _ _) (fun k => ?_) aux_sym_10764
    refine (AuxNs423.aux_le_lem_9037 _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.fld_2693 (w k)) (v.fld_2693 z) ≤ dist (w k) z := by
          simpa using v.aux_lem_30343.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(aux_sym_127 𝔏) := aux_sym_6440.dist_le_lem_299 (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.aux_sym_1852, Real.sqrt_one, mul_one]
  have aux_sym_398 : ∀ᶠ k : ℕ in atTop, c ≤ (v.fld_2693 (w k)).pt := by
    obtain ⟨K, hK⟩ := aux_le_lem_492 hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.aux_sym_9569 (φ + ε) v.T.o ≤ (v.fld_2693 (w k)).pt.1
    exact (aux_sym_223.aux_sym_9837 (by linarith [hK k hk]) (aux_mem_lem_2553 v)).trans (aux_le_lem_1162 v hz (hδ k))
  exact AuxStruct315.le_of_tendsto_eventually_lem_5 (a := fun _ => c) (x := c)
    (by simpa [AuxStruct315.aux_sym_5233] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim aux_sym_398

theorem aux_le_lem_8158 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {z : aux_sym_6440 𝔏} {φ : ℝ} (hz : aux_sym_740 z φ) :
    v.T.aux_sym_9569 φ v.T.o ≤ (v.fld_2693 z).pt.1 := by
  have hN := (v.fld_2693 z).pt.2
  refine aux_sym_223.aux_le_lem_6588 hN fun ε hε => ?_
  have hC : v.T.aux_sym_9569 (φ + ε) v.T.o ∈ v.T.C Unit := v.T.aux_sym_7336 _ _ (aux_mem_lem_2553 v)
  have h := (aux_sym_223.aux_sym_4375 (-ε) hC (v.T.fld_1412 Unit hN)).2 (aux_le_lem_1698 v hz hε)
  rwa [← aux_sym_223.aux_lem_19528 _ _ (aux_mem_lem_2553 v), show -ε + (φ + ε) = φ by ring] at h

theorem aux_lem_1780 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {y : aux_sym_6440 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : aux_sym_740 y.aux_sym_2728 φ) : v.T.aux_sym_388 (v.aux_sym_344 y).pt.1 φ :=
  ⟨aux_le_lem_8158 v hy, aux_le_lem_3523 v hy⟩

end aux_sym_9833.Field.AuxNs305.TendstoEventuallyNs3
