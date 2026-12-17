module
public import Proofs.Polynomial.PolySubmoduleLinearMapMem3

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def auxDef_5161 (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ AuxStruct4 s
abbrev aux_sym_2745 (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def aux_decl_634 (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (aux_sym_3790 c ^ n) (pow_ne_zero n (aux_ne_zero_lem_234 c))
def aux_sym_7238 (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure aux_sym_9908 {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, auxDef_5161 (b v : OnePoint K) r ∧ g = aux_sym_2745 (κ v) * auxDef_11672 (aux_decl_634 (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → auxDef_5161 (s : OnePoint K) g
  infty : ∃ r, auxDef_5161 OnePoint.infty r ∧ g = r * auxDef_11672 (aux_sym_7238 K G)

structure aux_sym_96 (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends AuxStruct275 K W m where
  idem : ∀ i, π i * π i = π i
  aux_sym_8686 : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  fld_1276 : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  fld_1309 : ∀ g, (ϱ (aux_sym_2745 g)).1 = (ρ g).1.baseChange (RatFunc K)
  finset_sum_fld_2 : ∀ β, (ϱ (auxDef_6312 β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  fld_2053 : ∀ t : (RatFunc K)ˣ, (ϱ (auxDef_11672 t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  fld_1396 : ∀ s g, auxDef_5161 s g → ∀ S, toAuxStruct275.AuxNs99 S → ∀ w ∈ aux_decl_951 s S, (ϱ g).1 w ∈ aux_decl_951 s S
  fld_1264 : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, auxDef_6210 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, AuxNs4091 c w x → AuxNs4091 c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace aux_sym_96
variable (R : aux_sym_96 K W m)
abbrev aux_sym_5333 (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem aux_eq_lem_9740 (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  rw [map_mul]; rfl
theorem aux_lem_27215 : R.toAuxStruct275.AuxNs99 ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem aux_eq_lem_7047 (i j : ℤ) (w) : R.aux_sym_5333 i (R.aux_sym_5333 j w) = if i = j then R.aux_sym_5333 j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.aux_sym_8686 i j h, LinearMap.baseChange_zero]; rfl

theorem aux_eq_lem_12502 (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.aux_sym_5333 i w = w) :
    (R.ϱ (auxDef_11672 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  have key : ∀ i', R.aux_sym_5333 i' w = if i' = i then w else 0 := fun i' => by
    conv_lhs => rw [← h]
    rw [R.aux_eq_lem_7047, h]
  simp only [R.fld_2053, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [← h]
    show 0 = _ • (R.π i).baseChange (RatFunc K) w
    rw [R.out i hi, LinearMap.baseChange_zero, LinearMap.zero_apply, smul_zero]

variable {R}
theorem mem_of_submodule_lem_87 {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toAuxStruct275.AuxNs99 (z a)) {g}
    (hg : auxDef_5161 (c : OnePoint K) g) {w} (hw : w ∈ aux_sym_2064 c z) : (R.ϱ g).1 w ∈ aux_sym_2064 c z :=
  mem_of_submodule_linear_map_lem_16 (R.ϱ g).1 (aux_sym_2064 c z) (fun a _ hr _ hx => aux_mem_lem_259 a
    (R.fld_1396 _ g hg _ (hz a) _ (mem_of_submodule_lem_70 hr hx))) hw

theorem mem_of_submodule_lem_46 {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ aux_sym_2064 c z) :
    (R.ϱ (aux_sym_2745 κ * auxDef_11672 (aux_decl_634 c n))).1 w ∈ aux_sym_2064 c z' := by
  refine mem_of_submodule_linear_map_lem_16 _ (aux_sym_2064 c z') (fun a r hr x hx => ?_) hw
  simp only [R.aux_eq_lem_9740, R.fld_2053, R.fld_1309, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.baseChange_tmul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : aux_sym_3790 c ^ (-a) * (aux_decl_634 c n : RatFunc K) ^ (-2 * i - 1) = aux_sym_3790 c ^ (-(a + n * (2 * i + 1))) := by
    rw [aux_decl_634, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (aux_ne_zero_lem_234 c)]
    congr 1; ring
  rw [e]
  exact aux_mem_lem_782 _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem aux_lem_7082 (hg : aux_sym_9908 b κ n G g) (hs : ∀ v a, R.toAuxStruct275.AuxNs99 (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : aux_sym_4509 b z c w) (hi : R.aux_sym_5333 i w = w) : aux_sym_4509 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) where
  node v := by
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.aux_eq_lem_9740]
    exact mem_of_submodule_lem_46 (hz v) (mem_of_submodule_lem_87 (hs v) hr (hw.node v))
  off s hb := R.fld_1396 _ g (hg.off s hb) ⊤ R.aux_lem_27215 _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    have hX : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * (aux_sym_7238 K G : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [aux_sym_7238, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    have := R.fld_1396 _ r hr ⊤ R.aux_lem_27215 _ hw.infty
    rw [map_smul] at this
    rwa [e, R.aux_eq_lem_9740, R.aux_eq_lem_12502 _ hi, map_smul, smul_smul, hX]

variable (R b z) in
def submoduleDef_83 (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, aux_sym_4509 b z (c - G * (2 * i + 1)) w ∧ R.aux_sym_5333 i w = w}

theorem aux_mem_lem_2231 (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.aux_sym_5333 i w ∈ R.submoduleDef_83 b z G (c + G * (2 * i + 1)) := by
  have key : gen b z c ≤ (R.submoduleDef_83 b z G (c + G * (2 * i + 1))).comap (R.aux_sym_5333 i) := by
    rw [gen, Submodule.span_le]
    intro u (hu : aux_sym_4509 b z c u)
    rw [SetLike.mem_coe, Submodule.mem_comap, submoduleDef_83]
    refine Submodule.subset_span ⟨i, ?_, by rw [R.aux_eq_lem_7047]; simp⟩
    rw [add_sub_cancel_right]
    exact hu.aux_sym_125 _ fun v a x hx => hπ v a i x hx
  exact key hw

theorem aux_mem_lem_1124 (hs : ∀ v a, R.toAuxStruct275.AuxNs99 (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.submoduleDef_83 b z G c) : (R.ϱ (auxDef_11672 t * auxDef_6312 β)).1 w ∈ R.submoduleDef_83 b z G c := by
  have key : R.submoduleDef_83 b z G c ≤ (R.submoduleDef_83 b z G c).comap (R.ϱ (auxDef_11672 t * auxDef_6312 β)).1 := by
    conv_lhs => rw [submoduleDef_83]
    rw [Submodule.span_le]
    rintro u ⟨i, hu, hui⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.aux_eq_lem_9740, R.finset_sum_fld_2]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have hc : R.aux_sym_5333 (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
      have := congrArg (fun f : Module.End K W => f.baseChange (RatFunc K) u) (R.fld_1276 i l)
      have h_step_9527 : (R.π i).baseChange (RatFunc K) u = u := hui
      simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, h_step_9527] using this
    rw [R.aux_eq_lem_12502 t hc, submoduleDef_83]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.aux_sym_125 _ fun v a x hx =>
      (hs v a l).2 x hx).aux_sym_19 ?_, hc⟩)
    have : (0 : ℤ) ≤ G * l := by positivity
    linarith
  exact key hw

theorem aux_mem_lem_1146 (hg : aux_sym_9908 b κ n G g) (hs : ∀ v a, R.toAuxStruct275.AuxNs99 (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (auxDef_11672 t * auxDef_6312 β))).1 (R.aux_sym_5333 i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  have key : R.submoduleDef_83 b z G (c + G * (2 * i + 1)) ≤ (gen b z' (c + G * (2 * i + 1))).comap (R.ϱ g).1 := by
    rw [submoduleDef_83, Submodule.span_le]
    rintro u ⟨j, hu, h_step_32457⟩
    have := aux_lem_7082 hg hs hz hu h_step_32457
    rw [sub_add_cancel] at this
    exact Submodule.subset_span this
  rw [R.aux_eq_lem_9740]
  exact key (aux_mem_lem_1124 hs t β (aux_mem_lem_2231 hπ i hw))
end aux_sym_96

end aux_sym_4249.aux_sym_1256.AuxNs5370
