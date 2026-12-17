module

public import Proofs.Measure.MeasurePrimeFilterDefs4
public import Proofs.Measure.MeasurableMeasureFilterEq5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
open Set aux_sym_6440.Flat

def auxDef_3670 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem aux_iff_lem_999 {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ auxDef_3670 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [auxDef_3670, Int.le_floor, le_max_iff, le_min_iff]

theorem finset_mem_lem_12 (R : ℕ) (x : ℝ) : auxDef_3670 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨aux_iff_lem_999.2 (.inl (by simp)), ?_⟩
  rw [auxDef_3670, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem aux_eq_lem_11033 {R : ℕ} {x : ℝ} (h : |x| ≤ R) : auxDef_3670 R x = ⌊x⌋ := by
  rw [auxDef_3670, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_lem_130 (R : ℕ) : Measurable fun x => (auxDef_3670 R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : aux_sym_6440.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem of_measurable_lem_33 (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (auxDef_3670 R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((measurable_lem_130 R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (finset_mem_lem_12 R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem aux_lem_13013 {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => auxDef_3670 R (f ω)) (aux_decl_664 R x) := by
  refine of_measurable_lem_9 ((measurable_lem_130 R).comp (Φ.aux_sym_8596 hx)) (of_measurable_lem_33 (Φ.aux_sym_8596 hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (auxDef_3670 R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, aux_iff_lem_999]
  rw [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.aux_lem_18087.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (aux_lem_13132 hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.aux_lem_29552.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure AuxNs5727 (Φ : aux_sym_6440.Flat (M.Sub Unit) ν) (c : aux_sym_10033.AuxNs66 M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.aux_sym_9184 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.aux_sym_9184 {ω | t ≤ -μ ω} (c.z'.step t)

theorem AuxNs6435.aux_sym_5190 {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : aux_sym_10033.AuxNs66 M} (h : AuxNs6435 n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : AuxNs5727 Φ c fun ω => auxDef_3670 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => auxDef_3670 R (κ * f ω + θ)) c.z := h.z ▸ aux_lem_13013 (aux_sym_366 (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.aux_sym_8596 hz).neg (Φ.memLp hz).neg
  exact ⟨aux_lem_13132 hz, h.aux_eq_lem_4332 (aux_sym_6440.Flat.aux_sym_2786 hz hy) (aux_sym_6440.Flat.aux_sym_10934 hn hn' hy) ▸ aux_lem_13132 hy⟩

variable {e c c' : aux_sym_10033.AuxNs66 M} {μ φ ψ : Ω → ℤ}
theorem AuxNs5727.aux_sym_2433 (h : AuxNs5727 Φ e μ) (m : ℤ) : Φ.aux_sym_9184 {ω | μ ω = m} (aux_sym_2433 e m) :=
  ((h.z m).aux_decl_208 (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem AuxNs5727.shift (h : AuxNs5727 Φ c φ) (k : ℤ) : AuxNs5727 Φ (auxDef_3852 c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem AuxNs2794.aux_sym_5190 {cs : ℤ → aux_sym_10033.AuxNs66 M} (h : AuxNs2794 e c cs) (he : AuxNs5727 Φ e μ) (hμ : ∀ ω, μ ω ∈ aux_sym_4391 e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, AuxNs5727 Φ (cs m) (φ m)) : AuxNs5727 Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, aux_sym_6440.AuxNs6352 e.z e.z' S →
      (∀ m, S ⊓ aux_sym_2433 e m = T m ⊓ aux_sym_2433 e m) → (∀ m, Φ.aux_sym_9184 (E m) (T m)) → Φ.aux_sym_9184 {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [aux_eq_lem_902 hS]
      simp only [eq]
      refine (aux_sym_9184.of_finset_lem _ fun m _ => (hE m).aux_decl_208 (he.aux_sym_2433 m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.aux_sym_10934.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.aux_sym_10934.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem AuxNs5727.le_of_measurable_lem_9 [Infinite K] {Λ : AuxNs1460 K} (h : AuxNs5727 Φ c φ) (h' : AuxNs5727 Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : AuxNs4528 Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    AuxStruct315.aux_decl_247 ((ξ.auxDef_6872 j s c).step a) ((ξ.auxDef_6872 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.aux_lem_13146 hB
  obtain ⟨T, hT⟩ := Φ.aux_lem_13146 hB.compl
  have split : ∀ {E U}, Φ.aux_sym_9184 E U → AuxNs55 T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.aux_lem_611]
  refine ξ.aux_le_lem_8911 j s c c' (hS.aux_lem_330 hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).aux_decl_208 hT).aux_lem_392 (((h'.z a).aux_decl_208 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).aux_decl_208 hT).aux_lem_392 (((h'.z' a).aux_decl_208 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end aux_sym_4249.aux_sym_1256
