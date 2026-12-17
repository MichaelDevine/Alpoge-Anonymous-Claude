module

public import Proofs.Measure.MeasurePolyMatrix9
import Proofs.Polynomial.PolyRingHomAlgHomNeZero2
import Proofs.Matrix.MatrixRingHomAlgHom7

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
structure AuxStruct275 (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  aux_sym_8972 : ∀ α, (ρ (auxDef_1167 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  aux_sym_6488 : ∀ β, (ρ (auxDef_6312 β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  fld_561 : ∀ t : Kˣ, (ρ (auxDef_11672 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def auxDef_6210 (s : OnePoint K) (r : RatFunc K) : Prop :=
  s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def aux_decl_951 (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, auxDef_6210 s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def AuxNs4091 (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem aux_iff_lem_536 {s : OnePoint K} {r : RatFunc K} :
    auxDef_6210 s r ↔ r ∈ aux_sym_7583.aux_decl_305 s :=
  aux_sym_7583.eval_iff_lem_2.symm
private theorem mem_of_submodule_lem_70 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W}
    (hr : r ∈ aux_sym_7583.aux_decl_305 s) (hx : x ∈ S) : r ⊗ₜ x ∈ aux_decl_951 s S :=
  Submodule.subset_span ⟨r, x, aux_iff_lem_536.2 hr, hx, rfl⟩
private theorem mem_of_submodule_lem_64 {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ aux_decl_951 s S) :
    aux_sym_7583.aux_decl_276 (RatFunc K) f w ∈ aux_sym_7583.aux_decl_305 s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    rw [aux_sym_7583.aux_eq_lem_1519]
    exact aux_sym_7583.aux_mem_lem_1573 _ (aux_iff_lem_536.1 hr)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower]; exact aux_sym_7583.aux_mem_lem_1573 a h
theorem AuxNs4091.aux_lem_392 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : AuxNs4091 c w x)
    (h' : AuxNs4091 c w x') : x = x' := by
  obtain ⟨v, aux_sym_6589, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e := congrArg (aux_sym_7583.aux_decl_276 (RatFunc K) f) e
  simp only [map_add, map_smul, aux_sym_7583.aux_eq_lem_1519, smul_eq_mul,
    RatFunc.smul_eq_C_mul, mul_one] at e
  refine aux_sym_7583.aux_eq_zero_lem_917 (sub_mem (mem_of_submodule_lem_64 f hv') (mem_of_submodule_lem_64 f aux_sym_6589)) ?_
  rw [map_sub, map_sub]; linear_combination e
def AuxStruct275.AuxNs99 {n : ℕ} (R : AuxStruct275 K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem mem_of_submodule_lem_54 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ aux_sym_7583.aux_decl_305 s) {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ aux_decl_951 s S) : r • T.baseChange (RatFunc K) w ∈ aux_decl_951 s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    exact mem_of_submodule_lem_70 (mul_mem hr (aux_iff_lem_536.1 hr')) (hT x hx)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
private theorem aux_mem_lem_1861 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ aux_sym_7583.aux_decl_305 s) (N : ℕ) {T : ℕ → Module.End K W}
    (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ aux_decl_951 s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ aux_decl_951 s S := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun l _ => mem_of_submodule_lem_54 (pow_mem hr l) (hT l) hw
private theorem AuxNs4091.aux_sym_256 (c : K) : AuxNs4091 c (0 : RatFunc K ⊗[K] W) 0 :=
  ⟨0, zero_mem _, by simp⟩
private theorem AuxNs4091.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : AuxNs4091 c w x)
    (h' : AuxNs4091 c w' x') : AuxNs4091 c (w + w') (x + x') := by
  obtain ⟨v, aux_sym_6589, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  exact ⟨v + v', add_mem aux_sym_6589 hv', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
private theorem AuxNs4091.aux_lem_24924 {c : K} (r : aux_sym_7583.aux_decl_305 (c : OnePoint K))
    (T : Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : AuxNs4091 c w x) :
    AuxNs4091 c (r.1 • T.baseChange (RatFunc K) w) (aux_sym_7583.ev c r • T x) := by
  obtain ⟨v, aux_sym_6589, rfl⟩ := h
  obtain ⟨r', hr', hr⟩ := aux_sym_7583.aux_lem_27393 r
  have key : r.1 ⊗ₜ[K] T x =
      1 ⊗ₜ (aux_sym_7583.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', RatFunc.smul_eq_C_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, ← add_tmul, ← hr]
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) v, add_mem
    (mem_of_submodule_lem_70 hr' Submodule.mem_top)
    (mem_of_submodule_lem_54 r.2 (fun _ _ => Submodule.mem_top) aux_sym_6589), ?_⟩
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm r.1, smul_add, add_assoc]
private theorem AuxNs4091.aux_sym_10313 {c : K} (r : aux_sym_7583.aux_decl_305 (c : OnePoint K)) (N : ℕ)
    (T : ℕ → Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : AuxNs4091 c w x) :
    AuxNs4091 c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, aux_sym_7583.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using AuxNs4091.aux_sym_256 (W := W) c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    simpa [map_pow] using ih.add (h.aux_lem_24924 (r ^ N) (T N))
private theorem of_local_ring_lem_8 {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (auxDef_1167 a)) (hu : ∀ a, p (auxDef_6312 a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h0 : auxDef_1167 (0 : A) = 1 :=
    aux_sym_7583.eq_of_matrix_lem_306 (by simp [aux_sym_7583.matrix_eq_lem_174, Matrix.one_fin_two])
  have hu0 : auxDef_6312 (0 : A) = 1 :=
    aux_sym_7583.eq_of_matrix_lem_306 (by simp [aux_sym_7583.matrix_eq_lem_207, Matrix.one_fin_two])
  have hg : g ∈ Subgroup.closure (Set.range (auxDef_1167 (A := A)) ∪ Set.range auxDef_6312) := by
    rw [subgroup_eq_of_local_ring_lem]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← aux_sym_7583.aux_eq_lem_13587, add_neg_cancel, h0])]
      exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← aux_sym_7583.aux_eq_lem_6293, add_neg_cancel, hu0])]
      exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
private theorem aux_lem_477 {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, auxDef_6210 s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (aux_sym_7583.aux_decl_305 s),
      SpecialLinearGroup.map (aux_sym_7583.aux_decl_305 s).subtype g' = g := by
  let M : Matrix (Fin 2) (Fin 2) (aux_sym_7583.aux_decl_305 s) :=
    fun i j => ⟨g i j, aux_iff_lem_536.1 (hg i j)⟩
  have hM : (aux_sym_7583.aux_decl_305 s).subtype.mapMatrix M = g := Matrix.ext fun _ _ => rfl
  refine ⟨⟨M, Subtype.ext ?_⟩, aux_sym_7583.eq_of_matrix_lem_306 hM⟩
  show (aux_sym_7583.aux_decl_305 s).subtype M.det = 1
  rw [RingHom.map_det, hM, g.2]
private def AuxStruct275.rep {n : ℕ} (R : AuxStruct275 K W n) :
    aux_sym_7583.aux_sym_96 K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (auxDef_1167 a),
    fun a b => by rw [aux_sym_7583.aux_eq_lem_13587, map_mul], R.aux_sym_8972⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (auxDef_6312 a),
    fun a b => by rw [aux_sym_7583.aux_eq_lem_6293, map_mul], R.aux_sym_6488⟩
  fld_195 _ := rfl
  fld_883 _ := rfl
private def auxDef_216 (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] Module.End K W →ₐ[F] Module.End F (F ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (Module.End.baseChangeHom K F W)
    fun _ _ => Algebra.commute_algebraMap_left _ _
private theorem aux_eq_lem_6095 (F : Type) [Field F] [Algebra K F] (a : F) (T : Module.End K W) :
    auxDef_216 F (a ⊗ₜ T) = a • T.baseChange F := by simp only [auxDef_216, Algebra.smul_def]; rfl
private theorem AuxStruct275.alg_hom_finset_eq_lem_3 [Infinite K] {n : ℕ} (R : AuxStruct275 K W n) (F : Type)
    [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (auxDef_1167 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (auxDef_6312 β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (auxDef_11672 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := (AuxStruct275.rep R).aux_lem_20466 F
  refine ⟨(Units.map (auxDef_216 (K := K) (W := W) F : F ⊗[K] Module.End K W →* _)).comp ϱ,
    fun g => ?_, fun α => ?_, fun β => ?_, fun t => ?_⟩
  · simp [hc, aux_eq_lem_6095]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hl, aux_sym_7583.AuxNs957.aux_eq_lem_2565,
      aux_sym_7583.AuxNs957.aux_sym_5695, MonoidHom.coe_coe, map_sum, aux_eq_lem_6095]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hu, aux_sym_7583.AuxNs957.aux_eq_lem_2565,
      aux_sym_7583.AuxNs957.aux_sym_5695, MonoidHom.coe_coe, map_sum, aux_eq_lem_6095]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hd, MonoidHom.coe_coe,
      (AuxStruct275.rep R).sum_eq_of_finset_lem_70 _ (fun i => -2 * i - 1) R.π R.fld_561 t, map_sum, aux_eq_lem_6095,
      Units.val_zpow_eq_zpow_val]
theorem AuxStruct275.aux_lem_20466 [Infinite K] {n : ℕ} (R : AuxStruct275 K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →*
        (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 =
          (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (auxDef_6312 β)).1 =
        ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (auxDef_11672 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
          (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, auxDef_6210 s (g i j)) →
        ∀ S, R.AuxNs99 S →
        ∀ w ∈ aux_decl_951 s S, (ϱ g).1 w ∈ aux_decl_951 s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
        (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, auxDef_6210 (c : OnePoint K) (g i j) ∧
          g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, AuxNs4091 c w x → AuxNs4091 c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hl, hu, hd⟩ := R.alg_hom_finset_eq_lem_3 (RatFunc K)
  refine ⟨ϱ, hc, hu, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g', rfl⟩ := aux_lem_477 g hg
    clear hg
    induction g' using of_local_ring_lem_8 with
    | hl a =>
      intro w hw; rw [aux_sym_7583.aux_sym_4254, hl]
      exact aux_mem_lem_1861 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw; rw [aux_sym_7583.aux_sym_6139, hu]
      exact aux_mem_lem_1861 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw; rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply]; exact hg _ (hh w hw)
  · obtain ⟨g', rfl⟩ := aux_lem_477 g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (aux_sym_7583.ev c) g' :=
      aux_sym_7583.eq_of_matrix_lem_306 (Matrix.ext fun i j => (hg i j).2)
    clear hg
    induction g' using of_local_ring_lem_8 with
    | hl a =>
      intro w x h; simp only [aux_sym_7583.aux_sym_4254, hl, R.aux_sym_8972]; exact h.aux_sym_10313 a _ _
    | hu a =>
      intro w x h; simp only [aux_sym_7583.aux_sym_6139, hu, R.aux_sym_6488]; exact h.aux_sym_10313 a _ _
    | hm g h hg hh =>
      intro w x hw; simp only [map_mul, Units.val_mul, Module.End.mul_apply]
      exact hg _ _ (hh _ _ hw)
end aux_sym_4249.aux_sym_1256
