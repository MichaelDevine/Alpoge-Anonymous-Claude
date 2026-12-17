module

public import Proofs.Polynomial.PolySubmoduleLinearMapMem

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
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem aux_lem_27215 : R.toAuxStruct275.AuxNs99 ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem aux_eq_lem_7047 (i j : ℤ) (w) : R.aux_sym_5333 i (R.aux_sym_5333 j w) = if i = j then R.aux_sym_5333 j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.aux_sym_8686 i j h]

theorem aux_eq_lem_12502 (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.aux_sym_5333 i w = w) :
    (R.ϱ (auxDef_11672 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.fld_2053, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.aux_eq_lem_7047, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, aux_sym_5333, R.out i hi]; simp
    simp

variable {R}
theorem mem_of_submodule_lem_87 {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toAuxStruct275.AuxNs99 (z a)) {g}
    (hg : auxDef_5161 (c : OnePoint K) g) {w} (hw : w ∈ aux_sym_2064 c z) : (R.ϱ g).1 w ∈ aux_sym_2064 c z :=
  mem_of_submodule_linear_map_lem_16 _ _ (fun a _ hr _ hx => aux_mem_lem_259 a (R.fld_1396 _ g hg _ (hz a) _ (mem_of_submodule_lem_70 hr hx))) hw

theorem mem_of_submodule_lem_46 {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ aux_sym_2064 c z) :
    (R.ϱ (aux_sym_2745 κ * auxDef_11672 (aux_decl_634 c n))).1 w ∈ aux_sym_2064 c z' := by
  refine mem_of_submodule_linear_map_lem_16 _ _ (fun a r hr x hx => ?_) hw
  rw [R.aux_eq_lem_9740, R.fld_2053, R.fld_1309, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : aux_sym_3790 c ^ (-a) * ((aux_decl_634 c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      aux_sym_3790 c ^ (-(a + n * (2 * i + 1))) := by
    rw [aux_decl_634, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (aux_ne_zero_lem_234 c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact aux_mem_lem_782 _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem aux_lem_7082 (hg : aux_sym_9908 b κ n G g) (hs : ∀ v a, R.toAuxStruct275.AuxNs99 (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : aux_sym_4509 b z c w) (hi : R.aux_sym_5333 i w = w) : aux_sym_4509 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.fld_1396 _ g (hg.off s h) _ R.aux_lem_27215 _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.aux_eq_lem_9740]
    exact mem_of_submodule_lem_46 (hz v) (mem_of_submodule_lem_87 (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((aux_sym_7238 K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [aux_sym_7238, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.aux_eq_lem_9740, R.aux_eq_lem_12502 _ hi, ← map_smul, smul_smul, e]
    exact R.fld_1396 _ r hr _ R.aux_lem_27215 _ hw.infty

variable (R b z) in
def submoduleDef_83 (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, aux_sym_4509 b z (c - G * (2 * i + 1)) w ∧ R.aux_sym_5333 i w = w}

theorem aux_mem_lem_2231 (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.aux_sym_5333 i w ∈ R.submoduleDef_83 b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.submoduleDef_83 b z G _).comap (R.aux_sym_5333 i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.aux_eq_lem_7047, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact aux_sym_4509.aux_sym_125 hw _ fun v a => hπ v a i

theorem aux_mem_lem_1124 (hs : ∀ v a, R.toAuxStruct275.AuxNs99 (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.submoduleDef_83 b z G c) : (R.ϱ (auxDef_11672 t * auxDef_6312 β)).1 w ∈ R.submoduleDef_83 b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.submoduleDef_83 b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.submoduleDef_83 b z G c := by
    refine (Submodule.span_le (p := (R.submoduleDef_83 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.aux_sym_125 _ fun v a => (hs v a l).2).aux_sym_19 ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.fld_1276, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.submoduleDef_83 b z G c, (R.ϱ (auxDef_11672 t)).1 w ∈ R.submoduleDef_83 b z G c := by
    refine (Submodule.span_le (p := (R.submoduleDef_83 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.aux_eq_lem_12502 t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.aux_eq_lem_9740, R.finset_sum_fld_2, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem aux_mem_lem_1146 (hg : aux_sym_9908 b κ n G g) (hs : ∀ v a, R.toAuxStruct275.AuxNs99 (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (auxDef_11672 t * auxDef_6312 β))).1 (R.aux_sym_5333 i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.aux_eq_lem_9740]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (aux_mem_lem_1124 hs t β (aux_mem_lem_2231 (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := aux_lem_7082 hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end aux_sym_96

end aux_sym_4249.aux_sym_1256.AuxNs5370
