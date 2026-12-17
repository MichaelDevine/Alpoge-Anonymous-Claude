module

public import Proofs.Measure.MeasurePrimeFilterDefs8
public import Proofs.Measure.MeasurableMeasureFilterEq13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
open Set aux_sym_6440.Flat

def auxDef_3670 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem aux_iff_lem_999 {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ auxDef_3670 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [auxDef_3670, Int.le_floor, le_max_iff, le_min_iff]

theorem finset_mem_lem_12 (R : ℕ) (x : ℝ) : auxDef_3670 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨aux_iff_lem_999.2 (.inl (by simp)), ?_⟩
  rw [auxDef_3670, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem aux_eq_lem_11033 {R : ℕ} {x : ℝ} (h : |x| ≤ R) : auxDef_3670 R x = ⌊x⌋ := by
  rw [auxDef_3670, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_lem_130 (R : ℕ) : Measurable fun x => (auxDef_3670 R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : aux_sym_6440.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem aux_lem_13013 {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω => auxDef_3670 R (f ω)) (aux_decl_664 R x) := by
  have hm := (measurable_lem_130 R).comp (Φ.aux_sym_8596 hx)
  refine of_measurable_lem_9 hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω => ?_)) fun a => ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (finset_mem_lem_12 R (f ω)))
  simp only [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.aux_lem_18087.congr ?_; refine (aux_lem_13132 hx _).congr ?_;
    refine Φ.aux_lem_29552.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, aux_iff_lem_999]

structure AuxNs5727 (Φ : aux_sym_6440.Flat (M.Sub Unit) ν) (c : aux_sym_10033.AuxNs66 M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.aux_sym_9184 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.aux_sym_9184 {ω | t ≤ -μ ω} (c.z'.step t)

theorem AuxNs6435.aux_sym_5190 {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : aux_sym_10033.AuxNs66 M}
    (h : AuxNs6435 n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω => -f ω) n') :
    AuxNs5727 Φ c fun ω => auxDef_3670 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => auxDef_3670 R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact aux_lem_13013 (aux_sym_6440.Flat.aux_sym_366 (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.aux_sym_8596 hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.aux_eq_lem_4332 (aux_sym_6440.Flat.aux_sym_2786 hz hu) (aux_sym_6440.Flat.aux_sym_10934 hn hn' hu)
  exact ⟨aux_sym_6440.Flat.aux_lem_13132 hz, fun t => hz' ▸ aux_sym_6440.Flat.aux_lem_13132 hu t⟩

variable {e c c' : aux_sym_10033.AuxNs66 M} {μ φ ψ : Ω → ℤ}
theorem AuxNs5727.aux_sym_2433 (h : AuxNs5727 Φ e μ) (m : ℤ) : Φ.aux_sym_9184 {ω | μ ω = m} (aux_sym_2433 e m) := by
  refine ((h.z m).aux_decl_208 (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem AuxNs5727.shift (h : AuxNs5727 Φ c φ) (k : ℤ) : AuxNs5727 Φ (auxDef_3852 c k) fun ω => φ ω + k := by
  refine ⟨fun t => (h.z _).congr ?_, fun t => (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

private theorem aux_le_lem_2184 (he : AuxNs5727 Φ e μ) (hμ : ∀ ω, μ ω ∈ aux_sym_4391 e) {x : M.F} {xs : ℤ → M.F}
    (hx : aux_sym_6440.AuxNs5301 e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ aux_sym_2433 e m = (xs m).step t ⊓ aux_sym_2433 e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.aux_sym_9184 {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.aux_sym_9184 {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [aux_eq_lem_902 (hx t), Finset.sup_congr rfl fun m _ => eq m]
  refine (aux_sym_9184.of_finset_lem _ fun m _ => (hg m).aux_decl_208 (he.aux_sym_2433 m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ => h₂ ▸ h₁, fun h₁ => ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem AuxNs2794.aux_sym_5190 {cs : ℤ → aux_sym_10033.AuxNs66 M} (h : AuxNs2794 e c cs) (he : AuxNs5727 Φ e μ) (hμ : ∀ ω, μ ω ∈ aux_sym_4391 e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, AuxNs5727 Φ (cs m) (φ m)) : AuxNs5727 Φ c fun ω => φ (μ ω) ω :=
  ⟨fun t => aux_le_lem_2184 he hμ h.aux_sym_10934.1 (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => aux_le_lem_2184 he hμ h.aux_sym_10934.2 (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem AuxNs5727.le_of_measurable_lem_9 [Infinite K] {Λ : AuxNs1460 K} (h : AuxNs5727 Φ c φ) (h' : AuxNs5727 Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : AuxNs4528 Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : AuxStruct315.aux_decl_247 ((ξ.auxDef_6872 j s c).step a) ((ξ.auxDef_6872 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.aux_lem_13146 hB.compl
  obtain ⟨T, hT⟩ := Φ.aux_lem_13146 hB
  have hT' : Φ.aux_sym_9184 Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.aux_sym_9184 {ω | t ≤ u ω} U → Φ.aux_sym_9184 {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv =>
    (hU.aux_decl_208 hS).aux_lem_392 ((hV.aux_decl_208 hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.aux_le_lem_8911 j s c c' (hS.aux_lem_330 hT') (fun a => ?_) (fun a => ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω => by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω => by simp [eq ω hω]⟩
  · rw [← aux_sym_3844.aux_eq_lem_4150, hT.aux_lem_611]

end aux_sym_4249.aux_sym_1256
