module
public import Proofs.Measure.MeasurePolyTendstoLe5
import Proofs.Matrix.MatrixDetRingHomEq24

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace aux_sym_8690
set_option linter.unusedSectionVars false
private theorem aux_eq_lem_13172 {L : Type*} [Lattice L] [AuxStruct315 L] (a b : L) :
    AuxStruct315.aux_decl_247 a b = val a + val b - 2 * val (a ⊓ b) := by
  show val (a ⊔ b) - val (a ⊓ b) = _; linarith [AuxStruct315.aux_sym_4634 a b]
private theorem tendsto_nhds_lem_300 (x y : aux_sym_8690 Λ M) :
    Tendsto (fun s => AuxStruct315.aux_decl_247 (x.1 s) (y.1 s)) cofinite (𝓝 (AuxStruct315.aux_decl_247 x y)) := by
  simp only [aux_eq_lem_13172, aux_sym_4922]
  exact ((tendsto_nhds_lem_5 x y).const_mul 2).const_sub _
section Hom
variable {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
include hφ in
theorem aux_lem_11468 (x : aux_sym_8690 Λ M) : auxDef_10640 Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, 𝔟, h⟩ := x.2 ε hε; ⟨f, 𝔟.hom φ, MatrixDetNs23.aux_lem_25163 φ hφ h⟩
def hom : aux_sym_8690 Λ M →o aux_sym_8690 Λ N := ⟨fun x => ⟨_, aux_lem_11468 φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem aux_lem_27178 (x : aux_sym_8690 Λ M) : val (hom φ hφ x) = val x :=
  (aux_sym_4922 OnePoint.infty _).symm.trans <| (hφ _).trans (aux_sym_4922 _ x)
theorem aux_lem_13797 : hom φ hφ (⊤ : aux_sym_8690 Λ M) = ⊤ :=
  aux_sym_8690.ext fun s => ((congrArg (φ.app Unit) (aux_eq_lem_975 s)).trans φ.aux_eq_lem_15408).trans (aux_eq_lem_975 s).symm
theorem aux_eq_lem_10960 (x y : aux_sym_8690 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine AuxStruct315.aux_eq_lem_1841 ((hom φ hφ).monotone.map_inf_le x y)
    (le_of_eq (tendsto_nhds_unique (tendsto_nhds_lem_5 _ _) ?_))
  rw [aux_lem_27178]
  refine (tendsto_nhds_lem_5 x y).congr fun s => ?_
  show val (x.1 s ⊓ y.1 s) = val (φ.app Unit (x.1 s) ⊓ φ.app Unit (y.1 s))
  rw [← φ.aux_eq_lem_2067]; exact (hφ _).symm
theorem aux_eq_lem_10947 (x y : aux_sym_8690 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (AuxStruct315.aux_eq_lem_1841 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have h₁ := AuxStruct315.aux_sym_4634 (hom φ hφ x) (hom φ hφ y)
  have h₂ := AuxStruct315.aux_sym_4634 x y
  rw [← aux_eq_lem_10960, aux_lem_27178, aux_lem_27178, aux_lem_27178] at h₁
  linarith [aux_lem_27178 φ hφ (x ⊔ y)]
theorem aux_le_lem_6986 (x : aux_sym_8690 Λ M) : aux_sym_92 (hom φ hφ x) ≤ aux_sym_92 x :=
  MatrixDetNs23.aux_sym_4155 fun _ _ 𝔟 h => ⟨𝔟.hom φ, MatrixDetNs23.aux_lem_25163 φ hφ h, (𝔟.aux_iff_lem_2053 φ hφ).2.2.le⟩
private theorem aux_eq_lem_10964 (f : ℕ) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.aux_iff_lem_2053 φ hφ).2.1.2 h) :=
  aux_sym_8690.ext fun s => (MatrixDetNs23.aux_lem_11285 φ hφ 𝔟 f s).symm
theorem aux_eq_lem_3652 (s : OnePoint K) (z : M.F) (x : aux_sym_8690 Λ M) : aux_sym_281 s (aux_sym_3844.aux_decl_926 φ hφ z) (hom φ hφ x) = aux_sym_281 s z x := by
  rw [← one_mul (aux_sym_281 s z x)]
  exact MatrixDetNs23.aux_eq_lem_364 (hom φ hφ).mono (aux_lem_27178 φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [aux_eq_lem_10964, aux_eq_lem_3269, MatrixDetNs23.aux_eq_lem_5593, one_mul]) x
end Hom
section h_step_42693
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem aux_lem_11599 (x : aux_sym_8690 Λ M) : auxDef_10640 Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, MatrixDetNs23.aux_lem_15550 γ h⟩
def auxDef_638 (x : aux_sym_8690 Λ M) : aux_sym_8690 Λ M := ⟨fun s => x.1 (γ • s), aux_lem_11599 γ x⟩
def aux_sym_1354 : aux_sym_8690 Λ M ≃o aux_sym_8690 Λ M where
  toFun := auxDef_638 γ
  invFun := auxDef_638 γ⁻¹
  left_inv x := aux_sym_8690.ext fun s => by simp [auxDef_638]
  right_inv x := aux_sym_8690.ext fun s => by simp [auxDef_638]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [auxDef_638] using h (γ⁻¹ • s), fun h s => h _⟩
theorem aux_eq_lem_6107 (x : aux_sym_8690 Λ M) : val (aux_sym_1354 γ x) = val x :=
  (aux_sym_4922 OnePoint.infty _).symm.trans (aux_sym_4922 _ x)
private theorem aux_le_lem_211 (x : aux_sym_8690 Λ M) : aux_sym_92 (auxDef_638 γ x) ≤ aux_sym_92 x :=
  MatrixDetNs23.aux_sym_4155 fun _ _ 𝔟 h => ⟨_, MatrixDetNs23.aux_lem_15550 γ h, (𝔟.aux_iff_lem_93 _).2.2.le⟩
theorem aux_eq_lem_8462 (x : aux_sym_8690 Λ M) : aux_sym_92 (aux_sym_1354 γ x) = aux_sym_92 x :=
  (aux_le_lem_211 γ x).antisymm <| (congrArg aux_sym_92 ((aux_sym_1354 γ).symm_apply_apply x)).symm.trans_le (aux_le_lem_211 γ⁻¹ _)
private theorem aux_eq_lem_4641 (f : ℕ) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    aux_sym_1354 γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.aux_sym_1354 (MatrixDetNs23.aux_decl_96 Λ f γ)) ((𝔟.aux_iff_lem_93 _).2.1.2 h) :=
  aux_sym_8690.ext fun s => (MatrixDetNs23.aux_eq_lem_3342 γ 𝔟 f s).symm
theorem aux_eq_lem_5754 (s : OnePoint K) (z : M.F) (x : aux_sym_8690 Λ M) : aux_sym_281 s z (aux_sym_1354 γ x) = aux_sym_281 (γ • s) z x := by
  rw [← one_mul (aux_sym_281 (γ • s) z x)]
  exact MatrixDetNs23.aux_eq_lem_364 (aux_sym_1354 γ).monotone (aux_eq_lem_6107 γ) zero_le_one
    (fun f 𝔟 h => by rw [aux_eq_lem_4641, aux_eq_lem_3269, MatrixDetNs23.aux_eq_lem_4871, one_mul]) x
end h_step_42693
theorem aux_lem_16445 (x : aux_sym_8690 Λ M) : auxDef_10640 Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, MatrixDetNs23.aux_lem_20880 h⟩
theorem aux_lem_16209 (x : aux_sym_8690 Λ M) : auxDef_10640 Λ fun s => x.1 (Λ.aux_sym_196 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f + 1, _, MatrixDetNs23.aux_lem_33401 h⟩
def auxDef_10160 (x : aux_sym_8690 Λ M) : aux_sym_8690 Λ M := ⟨fun s => x.1 (Λ.up 1 s), aux_lem_16445 x⟩
def aux_sym_4401 (x : aux_sym_8690 Λ M) : aux_sym_8690 Λ M := ⟨fun s => x.1 (Λ.aux_sym_196 1 s), aux_lem_16209 x⟩
def aux_decl_111 : aux_sym_8690 Λ M ≃o aux_sym_8690 Λ M where
  toFun := auxDef_10160
  invFun := aux_sym_4401
  left_inv x := aux_sym_8690.ext fun s => by simp [auxDef_10160, aux_sym_4401, AuxNs1460.aux_eq_lem_7907]
  right_inv x := aux_sym_8690.ext fun s => by simp [auxDef_10160, aux_sym_4401, AuxNs1460.aux_eq_lem_7641]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [auxDef_10160, AuxNs1460.aux_eq_lem_7907] using h (Λ.aux_sym_196 1 s), fun h s => h _⟩
theorem aux_eq_lem_14012 (x : aux_sym_8690 Λ M) (s : OnePoint K) : (aux_decl_111 x).1 s = x.1 (Λ.up 1 s) := rfl
theorem aux_eq_lem_3041 (x : aux_sym_8690 Λ M) : val (aux_decl_111 x) = val x :=
  (aux_sym_4922 OnePoint.infty _).symm.trans (aux_sym_4922 _ x)
theorem aux_eq_lem_12654 (x : aux_sym_8690 Λ M) : aux_sym_92 (aux_decl_111 x) = Λ.q * aux_sym_92 x := by
  have hq := Λ.q_pos.ne'
  apply le_antisymm
  · simpa using MatrixDetNs23.aux_le_lem_10382 (y := aux_decl_111 x) one_ne_zero hq fun _ f 𝔟 h =>
      ⟨f, 𝔟.pull Λ, MatrixDetNs23.aux_lem_20880 h, le_of_eq (by rw [(𝔟.aux_lem_3952 Λ).2.2]; push_cast; ring)⟩
  · simpa using MatrixDetNs23.aux_le_lem_10382 (x := aux_decl_111 x) hq one_ne_zero fun _ f 𝔟 h =>
      ⟨f + 1, 𝔟, by simpa [aux_eq_lem_14012, AuxNs1460.aux_eq_lem_7907] using MatrixDetNs23.aux_lem_33401 h,
        by rw [MatrixDetNs23.aux_eq_lem_6788]; simp⟩
private theorem aux_eq_lem_4890 (f : ℕ) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    aux_decl_111 (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.aux_lem_3952 Λ).2.1.2 h) :=
  aux_sym_8690.ext fun s => (MatrixDetNs23.aux_eq_lem_8873 𝔟 f s).symm
theorem nnreal_eq_lem_12 (s : OnePoint K) (z : M.F) (x : aux_sym_8690 Λ M) :
    aux_sym_281 s ((Λ.q : ℝ≥0) • z) (aux_decl_111 x) = Λ.q * aux_sym_281 (Λ.up 1 s) z x :=
  MatrixDetNs23.aux_eq_lem_364 aux_decl_111.monotone aux_eq_lem_3041 (Nat.cast_nonneg _) (fun f 𝔟 h => by rw [aux_eq_lem_4890, aux_eq_lem_3269, MatrixDetNs23.aux_eq_lem_12390]) x
section AuxStruct334
variable {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N)
theorem aux_eq_lem_3795 : ∃ F : aux_sym_8690 Λ M →o aux_sym_8690 Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => AuxStruct315.aux_decl_247 ((F x).1 s) (d.aux_sym_8744 Unit (x.1 s))) cofinite (𝓝 0) := by
  choose c hc using MatrixDetNs23.tendsto_nhds_exists_lem_3 (Λ := Λ) d
  refine ⟨⟨c, fun x y h => MatrixDetNs23.le_of_tendsto_nhds_lem_17 (hc x) (hc y) fun s => (d.aux_sym_8744 Unit).mono (h s)⟩,
    fun x => MatrixDetNs23.eq_of_tendsto_nhds_lem_10 (hc x) fun s => (d.aux_sym_6370 Unit _).trans (aux_sym_4922 s x), ?_, hc⟩
  exact MatrixDetNs23.aux_lem_26829 (hc ⊤) (by simp [aux_eq_lem_975, d.aux_sym_6579, AuxStruct315.aux_sym_5233])
def aux_sym_10573 : aux_sym_8690 Λ M →o aux_sym_8690 Λ N := (aux_eq_lem_3795 d).choose
theorem aux_eq_lem_7730 (x : aux_sym_8690 Λ M) : val (aux_sym_10573 d x) = val x := (aux_eq_lem_3795 (Λ := Λ) d).choose_spec.1 x
theorem aux_eq_lem_13164 : aux_sym_10573 d (⊤ : aux_sym_8690 Λ M) = ⊤ := (aux_eq_lem_3795 (Λ := Λ) d).choose_spec.2.1
theorem tendsto_nhds_lem_111 (x : aux_sym_8690 Λ M) :
    Tendsto (fun s => AuxStruct315.aux_decl_247 ((aux_sym_10573 d x).1 s) (d.aux_sym_8744 Unit (x.1 s))) cofinite (𝓝 0) :=
  (aux_eq_lem_3795 (Λ := Λ) d).choose_spec.2.2 x
theorem aux_eq_lem_15110 (f : ℕ) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    aux_sym_10573 d (gen Λ f 𝔟 h) = gen Λ f (𝔟.aux_sym_10573 d) (𝔟.tendsto_nhds_le_lem_25 d h).1 :=
  MatrixDetNs23.aux_lem_26829 (tendsto_nhds_lem_111 d _) (MatrixDetNs23.tendsto_nhds_lem_283 d h f)
theorem aux_le_lem_10487 (x : aux_sym_8690 Λ M) : aux_sym_92 (aux_sym_10573 d x) ≤ aux_sym_92 x := by
  refine MatrixDetNs23.aux_sym_4155 fun ε f 𝔟 hn => ⟨𝔟.aux_sym_10573 d, ⟨(𝔟.tendsto_nhds_le_lem_25 d hn.1).1, ?_⟩, (𝔟.tendsto_nhds_le_lem_25 d hn.1).2.2.1⟩
  have hg := ((tendsto_nhds_lem_111 d x).add_const ε).add (MatrixDetNs23.tendsto_nhds_lem_283 (Λ := Λ) d hn.1 f)
  rw [zero_add, add_zero] at hg
  refine (aux_iff_lem_1894 (aux_sym_10573 d x) (gen Λ f _ (𝔟.tendsto_nhds_le_lem_25 d hn.1).1) ε).1 <|
    le_of_tendsto_of_tendsto' (tendsto_nhds_lem_300 _ _) hg fun t => ?_
  have h₁ := AuxStruct315.aux_le_lem_7107 ((aux_sym_10573 d x).1 t) (d.aux_sym_8744 Unit (x.1 t)) ((𝔟.aux_sym_10573 d).at Λ f t)
  have h₂ := AuxStruct315.aux_le_lem_7107 (d.aux_sym_8744 Unit (x.1 t)) (d.aux_sym_8744 Unit (𝔟.at Λ f t)) ((𝔟.aux_sym_10573 d).at Λ f t)
  have h₃ := (MatrixDetNs23.aux_le_lem_3641 d (x.1 t) (𝔟.at Λ f t)).trans (hn.2 t)
  have h₄ := AuxStruct315.aux_eq_lem_10867 (d.aux_sym_8744 Unit (𝔟.at Λ f t)) ((𝔟.aux_sym_10573 d).at Λ f t)
  show AuxStruct315.aux_decl_247 ((aux_sym_10573 d x).1 t) ((𝔟.aux_sym_10573 d).at Λ f t) ≤ _
  linarith
end AuxStruct334
end aux_sym_8690
end aux_sym_10033
end aux_sym_4249
