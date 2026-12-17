module
public import Proofs.Matrix.MatrixFilterDist2
public import Proofs.Finset.FinsetCardIUnion4
public import Proofs.Topology.EventuallyFilterLogEq2
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Topology.EventuallyFilterLogLe4
public import Proofs.Topology.EventuallyFilterDistDefs3

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs57
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs6519
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}
structure _root_.aux_sym_5167.aux_sym_2357.AuxNs214 (d : AuxNs273 A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ r * s.aux_sym_5344 16
  high : (r : ℝ) * s.aux_sym_5344 16 ≤ R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) + s.aux_sym_1530 16
  fin : A.AuxNs1526 z₀
  aux_sym_5647 : auxDef_4865 z₀ (s.aux_sym_5344 16) (r * s.aux_sym_5344 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.aux_sym_181| ≤ 2 * s.aux_sym_1530 16
  aux_sym_3679 : dist z₀ (y ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • G) ≤ 3 * s.aux_sym_1530 16
  red : AuxNs6603 (s.aux_sym_1530 16) fun p : aux_sym_4191 C₀ s.J =>
    dist (A.auxDef_6224 p.1 z₀) (A.auxDef_6224 p.1 y ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • A.auxDef_6224 p.1 G) ≤ 3 * s.aux_sym_1530 16
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_27 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : c + 2 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, aux_sym_5167.aux_sym_2357.AuxNs214 d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', h_step_21568, box⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 hA h₀ 16 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 5 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 2 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 4 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 2 (c + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s box ht hl h_step_52479 aux_sym_5952 hJ₁ anti y G R D hy hG hR hD
  clear h_step_16647 h_step_21568
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := aux_sym_5167.aux_sym_2357.aux_le_lem_5672 (zero_le_one.trans l₁) (by linarith)
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have aux_sym_1169 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) ≤ 2 * s.lam * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) := by gcongr
  have aux_sym_8728 : 2 * s.lam * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, aux_sym_3679, red⟩ := box y _ R _ D _ hy (hG.smul hA (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam)) (hR.trans (aux_sym_9569 (by norm_num)))
    (range.trans (aux_sym_8728.trans (aux_sym_9569 (by norm_num)))) (hD.trans aux_sym_1169) (height.trans (aux_sym_5952.trans aux_sym_1169))
  have pos : 0 < s.aux_sym_1530 16 := anti.2.2.1 16
  have one : s.aux_sym_1530 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.aux_le_lem_620 hy
  have top : 0 ≤ R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by positivity
  set r := ⌈(R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) / s.aux_sym_1530 16⌉₊
  have low : R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ r * s.aux_sym_1530 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.aux_sym_1530 16 ≤ R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) + s.aux_sym_1530 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, aux_sym_5647, ht', aux_sym_9322, mean⟩ := hw.aux_decl_82 hA pos (R' := r * s.aux_sym_1530 16) (by nlinarith)
  rw [← aux_eq_lem_5459 (zero_le_one.trans l₁)] at low aux_sym_5647
  refine ⟨r, z₀, low, (aux_eq_lem_5459 (zero_le_one.trans l₁) 16).symm ▸ high, fin, aux_sym_5647, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [aux_sym_9569 (show c + 1 ≤ c + C' + 1 by omega), aux_sym_9569 (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • G)]
  · rw [aux_sym_279.eq_of_nnreal_lem_449] at hp
    linarith [dist_triangle (A.auxDef_6224 p.1 z₀) (A.auxDef_6224 p.1 w) (A.auxDef_6224 p.1 y ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • A.auxDef_6224 p.1 G),
      aux_lem_20003 p.1 z₀ w]
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_20 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.aux_sym_3125 C₀ + 1) → auxDef_4947) (σ : Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)), A.AuxNs1526 z₀ →
    auxDef_4865 z₀ (s.aux_sym_5344 16) (r * s.aux_sym_5344 16) → (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (auxDef_10778 ℚ ∘ σ) →
    A.AuxNs1526 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    AuxNs6603 (s.aux_sym_1530 21) fun p : aux_sym_4191 C₀ s.J => Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : aux_sym_7243 p.1) ≠ auxDef_10778 _ (σ v)) →
      dist (A.auxDef_6224 p.1 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => g i • z₀) σ x))
        (nnrealDef_183 (A.res p.1).mass (auxDef_10778 _) (s.aux_sym_5344 16) r (fun i => g i • A.auxDef_6224 p.1 z₀) σ x) ≤ s.aux_sym_1530 21 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_6 hA h₀ 21 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_log_le_lem_7 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 (4 * C) (aux_sym_5167.aux_sym_2357.aux_le_lem_2224 C),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 16 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s fib sizes hl hC aux_sym_5952 hJ₁ anti r z₀ g σ fin aux_sym_5647 hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.aux_sym_5344 16 := by rw [← NNReal.coe_pos, aux_eq_lem_5459 l₀.le]; exact anti.2.2.1 16
  have one : (s.aux_sym_5344 16 : ℝ) ≤ 1 := by rw [aux_eq_lem_5459 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨aux_sym_9607, ht⟩ := log_le_lem_269 g hA pos fin aux_sym_5647 h
  refine ⟨aux_sym_9607, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.aux_sym_5344 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := sum_eq_lem_289 g (σ := σ) hA pos fin aux_sym_5647
  obtain ⟨E, hE, hH, hg⟩ := aux_eq_lem_1118 h h₁
  have aux_sym_5734 : E.aux_sym_5734 = 2 * r := by simp [hE, aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_13]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.aux_sym_5344 16 : ℝ) * s.lam ^ 16 = 1 := by rw [aux_eq_lem_5459 l₀.le]; exact aux_eq_lem_10631 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (dist_le_lem_363 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [aux_sym_5734, pow_succ']
    push_cast
    gcongr
  · rw [aux_sym_5734, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end aux_sym_4249.aux_sym_1256.AuxNs57
