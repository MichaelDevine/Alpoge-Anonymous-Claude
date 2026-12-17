module

public import Proofs.Measure.MeasureSubmoduleLinearMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5986
open aux_sym_10020 AuxNs355 aux_sym_3844 Submodule

section h_step_6295
variable {K : Type} [Field K] {N : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem of_matrix_lem_63 (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    auxDef_7151 t (fun i => if c i then x i else y i) α =
      auxDef_7151 (fun k i => if c i then t k i else 0) x α ⊔ auxDef_7151 (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, AuxStruct26.Sub.aux_sym_139 (fun _ : κ => (0 : K)) U = ⊥ := fun U => AuxStruct26.Sub.matrix_eq_lem_244 U
  simp only [auxDef_7151, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem of_matrix_lem_377 (ψ : N.toAuxStruct26.Hom N.toAuxStruct26)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), aux_sym_6360 (M := N) (ψ.app ι S) = aux_sym_6360 S) {a b : N.F} (o : aux_sym_6440.aux_sym_9799 a b)
    (ha : aux_decl_926 ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, aux_decl_926 ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, aux_decl_926 ψ (hψ Unit) (y i) = y' i) (k : ∀ i, aux_sym_6440.AuxNs5301 a b (x i) ∧ aux_sym_6440.AuxNs5301 a b (y i))
    (k' : ∀ i, aux_sym_6440.AuxNs5301 a b (x' i) ∧ aux_sym_6440.AuxNs5301 a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : aux_sym_6360 (auxDef_7151 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      aux_sym_6360 (auxDef_7151 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : aux_sym_6440.aux_sym_9799 a (aux_decl_926 ψ (hψ Unit) b) := by simpa only [ha] using (aux_iff_lem_1520 ψ (hψ Unit)).2 o
  have aux_sym_864 : ∀ {z}, aux_sym_6440.AuxNs5301 a b z → aux_sym_6440.AuxNs5301 a (aux_decl_926 ψ (hψ Unit) b) (aux_decl_926 ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using aux_sym_3844.aux_lem_13510 ψ (hψ Unit) o hz
  rw [← hψ κ (auxDef_7151 t (fun i => if c i then x i else y i ⊞₂ b) α), eq_of_matrix_lem_408 ψ (hψ Unit)]
  simp only [apply_ite (aux_decl_926 ψ (hψ Unit)), aux_sym_3844.aux_sym_1736, hx, hy, of_matrix_lem_63]
  exact i_sup_lem_12 o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ aux_sym_864 (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ aux_sym_864 (k i).2⟩)
    _ _ α α
end h_step_6295

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_lem_6645 {R : Type} [CommRing R] {g : AuxNs4788 R} {d d' : ℕ} (h : AuxNs4788.AuxStruct101 g d) (hd : d ≤ d') : AuxNs4788.AuxStruct101 g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | aux_sym_1561
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i aux_sym_1561]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem le_of_zmod_lem_20 {g : AuxNs4788 (ZMod p)} {d : ℕ} (h : AuxNs4788.AuxStruct101 g d) : (aux_sym_7833 p d).map g.1.toLinearMap ≤ aux_sym_7833 p d := by
  nth_rw 1 [aux_sym_7833]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact finset_iff_lem_3.2 (h.2 i (by simpa using hi))
theorem eq_of_zmod_lem_41 {g : AuxNs4788 (ZMod p)} {d : ℕ} (h : AuxNs4788.AuxStruct101 g d) (h' : AuxNs4788.AuxStruct101 g⁻¹ d) :
    (aux_sym_7833 p d).map g.1.toLinearMap = aux_sym_7833 p d :=
  le_antisymm (le_of_zmod_lem_20 h) fun v aux_sym_6589 => ⟨_, le_of_zmod_lem_20 h' (mem_map_of_mem aux_sym_6589), g.1.apply_symm_apply v⟩

theorem aux_lem_20234 (d d' : auxDef_270 p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : auxDef_270 p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : auxDef_270 p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.aux_sym_60 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (auxDef_270 p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ aux_sym_7833 p d₀
def Tag.AuxNs1162 (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ aux_sym_7833 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.eventually_filter_lem_16 : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.AuxNs1162 d₀
  | .inl d => eventually_filter_mem_lem_13 d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.AuxNs1162.aux_lem_490 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.AuxNs1162 d₀ → τ.aux_sym_60 d₀ ≤ aux_sym_7833 p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.aux_eq_lem_742 {d₀ : ℕ} {g : AuxNs6406 p} (hg : (aux_sym_7833 p d₀).map g.1.toLinearMap = aux_sym_7833 p d₀) :
    ∀ τ : Tag p, (τ.move g).aux_sym_60 d₀ = (τ.aux_sym_60 d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.aux_sym_60, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.aux_sym_60, Tag.aux_sym_60, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : aux_sym_6687 W j} (T : AuxNs6015 (auxDef_8671 W j) (aux_sym_1152 G)) [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l)
  (hG : aux_sym_8606 D η l j G)
include h hG

theorem aux_eq_lem_9723 {d₀ : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d₀) {g' : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p}
    (lift : ∀ a, g' (zmodDef_53 a) = zmodDef_53 (g.1 a)) {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} (hB : AuxStruct50 ≤ aux_sym_7833 p d₀)
    (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (e : h_step_46006 = AuxStruct50.map g'.toLinearMap) :
    T.b.aux_sym_4638 g (aux_sym_10856 T AuxStruct50) = aux_sym_10856 T h_step_46006 ∧ T.b.aux_sym_4638 g (aux_sym_9587 T d₀ AuxStruct50) = aux_sym_9587 T d₀ h_step_46006 := by
  have move : ∀ d, d₀ ≤ d → (auxDef_8671 W j).aux_sym_4638 g (aux_sym_3952 G AuxStruct50 d) = aux_sym_3952 G h_step_46006 d := fun d hd => by
    rw [aux_eq_lem_8247]
    refine aux_eq_lem_1223 h hG (hB.trans (aux_le_lem_2622 hd)) (aux_lem_6645 hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [aux_sym_9587, T.aux_eq_lem_4487, move d₀ le_rfl, aux_sym_9587]⟩
  rw [aux_sym_10856, T.fld_396 g _ (aux_lem_10667 h hG hB), aux_sym_10856,
    T.eq_of_eventually_filter_lem_7 (aux_lem_10667 h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem aux_lem_22775 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.AuxNs1162 d₀ →
    Sum.elim (fun d => aux_sym_10856 T (span (ZMod p) {d})) (fun φ => T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ.1)) τ =
      if τ.isLeft then aux_sym_10856 T (τ.aux_sym_60 d₀) else aux_sym_9587 T d₀ (τ.aux_sym_60 d₀) ⊞₂ auxDef_3204 T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => linear_map_eq_of_finsupp_lem T h hG φ.2 hφ

theorem aux_sym_2250 : matrixDef_274 (Sum.elim (fun d => aux_sym_10856 T (span (ZMod p) {d})) fun φ => T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : AuxNs4788 (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((AuxNs4788.eventually_filter_lem_39 g₀).and (AuxNs4788.eventually_filter_lem_39 g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.eventually_filter_lem_16 (a i)).and (Tag.eventually_filter_lem_16 (Tag.move g (a i))))).exists
  obtain ⟨aux_sym_2528, -, h_step_36098, lift⟩ := zmod_eq_lem_14 (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have aux_sym_1834 : ∀ v, g.1 (zmodDef_53 v) = zmodDef_53 (g₁.1 v) := fun v => by rw [← h_step_36098, e]
  have mapA : (aux_sym_7833 p d₀).map g.1.toLinearMap = aux_sym_7833 p d₀ := eq_of_zmod_lem_41 in₁ in₂
  have move := fun i => aux_eq_lem_9723 T h hG hg₁ aux_sym_1834 (below i).1.aux_lem_490 (below i).2.aux_lem_490 (Tag.aux_eq_lem_742 mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => aux_lem_22775 T h hG (below i).1, fun i => aux_lem_22775 T h hG (below i).2, left]
  exact of_matrix_lem_377 (T.b.hom g₁) (T.b.aux_sym_6360 g₁) (aux_lem_21717 T h hG d₀)
    (aux_eq_lem_9723 T h hG hg₁ aux_sym_1834 le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨aux_lem_27103 T h hG (below i).1.aux_lem_490, aux_lem_5739 T h hG (below i).1.aux_lem_490⟩)
    (fun i => ⟨aux_lem_27103 T h hG (below i).2.aux_lem_490, aux_lem_5739 T h hG (below i).2.aux_lem_490⟩) _ t α

theorem aux_lem_30319 {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    aux_sym_6440.aux_sym_9799 (aux_sym_10856 T (span (ZMod p) {d})) (T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((eventually_filter_mem_lem_13 d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [linear_map_eq_of_finsupp_lem T h hG hφ h₂]
  refine aux_lem_25967 T h hG hB inf_le_right ?_ (linear_map_eq_of_submodule_zmod_lem hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem zmod_lem_143 : AuxNs4094 (fun d => aux_sym_10856 T (span (ZMod p) {d})) fun φ => T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ) := by
  have e₀ := aux_lem_23404 (p := p) 0
  have e₁ := aux_lem_23404 (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → finsuppDef_53 p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → finsuppDef_53 p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ aux_sym_7833 p 2 := aux_mem_lem_593 (by omega)
  have m₁ : e p 1 ∈ aux_sym_7833 p 2 := aux_mem_lem_593 (by omega)
  have line : ∀ {v}, v ∈ aux_sym_7833 p 2 → span (ZMod p) {v} ≤ aux_sym_7833 p 2 := (span_singleton_le_iff_mem _ _).2
  have aux_sym_2866 : ∀ {v : auxDef_270 p}, finsuppDef_53 p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} aux_sym_6589 => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at aux_sym_6589)).2 fun hm => aux_sym_6589 ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [finsuppDef_53, e]
  have h_step_38056 := aux_sym_2866 (v := e p 0) (by simp [finsuppDef_53, e])
  have sup : ∀ {φ : AuxNs781 p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ aux_sym_7833 p 2 ⊔ LinearMap.ker (finsuppDef_53 p 1) ⊓ aux_sym_7833 p 2 = aux_sym_7833 p 2 := fun hφ => by
    rw [sup_comm]
    exact linear_map_eq_of_submodule_zmod_lem inf_le_right (v := e p 0) ⟨by simp [finsuppDef_53, e], m₀⟩ hφ
  have h_step_21488 := sup (φ := finsuppDef_53 p 0) (by simp [finsuppDef_53, e])
  have aux_sym_4337 := aux_eq_zero_lem_2145 T h hG (line m₀) (line m₁) h_step_38056
  refine ⟨by simpa using aux_eq_zero_lem_1123 T h hG, aux_sym_2250 T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    aux_eq_zero_lem_207 T h hG (line m₀), aux_lem_30319 T h hG e₀ (by simp [finsuppDef_53, e]), aux_sym_4337, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [linear_map_eq_of_finsupp_lem T h hG hφ hd, linear_map_eq_of_finsupp_lem T h hG ((iff_of_zmod_lem_7 hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [aux_sym_4337, zero_add] using
      (aux_lem_30319 T h hG e₁ (d := e p 1) (by simp [finsuppDef_53, e])).aux_le_lem_6218 (aux_sym_10856 T (span (ZMod p) {e p 0}))
  · rw [linear_map_eq_of_finsupp_lem T h hG e₁ s₁]
    exact aux_le_lem_9837 T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [finsuppDef_53, e], m₀⟩) inf_le_right
  · rw [linear_map_eq_of_finsupp_lem T h hG e₀ s₀, linear_map_eq_of_finsupp_lem T h hG e₁ s₁]
    exact aux_lem_16798 T h hG inf_le_right inf_le_right h_step_21488
  · rw [aux_eq_lem_14839 T h hG (line (add_mem m₀ m₁)) (line m₁) (aux_sym_2866 (by simp [finsuppDef_53, e])),
      aux_eq_lem_14839 T h hG (line m₀) (line m₁) h_step_38056, aux_lem_20234]
  · rw [linear_map_eq_of_finsupp_lem T h hG e₀ s₀, linear_map_eq_of_finsupp_lem T h hG e₁ s₁, linear_map_eq_of_finsupp_lem T h hG aux_lem_10369 (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], aux_lem_12526 T h hG inf_le_right inf_le_right,
      aux_lem_12526 T h hG inf_le_right inf_le_right, h_step_21488, sup (by simp [finsuppDef_53, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end aux_sym_4249.aux_sym_1256.AuxNs5986
