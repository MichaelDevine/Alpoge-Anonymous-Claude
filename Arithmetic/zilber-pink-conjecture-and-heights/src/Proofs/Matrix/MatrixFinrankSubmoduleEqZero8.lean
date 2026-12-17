import Proofs.Matrix.MatrixFinrankSubmodule39
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs15
import Proofs.IntermediateField.IntermediateFieldPolyMatrix30
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero9

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs6498.AuxNs6648
open Matrix aux_sym_6671.LT aux_sym_6671.LT.A aux_sym_6671.Lie aux_sym_6671.L Complex Submodule
open Module (finrank)
open Top (aux_sym_6424 AuxStruct28)
variable {D : AuxStruct54} {E : aux_sym_6424} (p : AuxStruct28 D E) {V : Submodule ℂ (aux_sym_3583 D.n ℂ)} {t x y : aux_sym_3583 D.n ℂ} {i j : Fin p.m} {σ : aux_sym_5908}

theorem aux_decl_24 (d : i ≠ j) (a : x ∈ aux_sym_13 (p.U i)) (b : y ∈ aux_sym_13 (p.U j)) : B D.L x y = 0 := aux_lem_9387 (V := ⊥) (fun u c w e => by
  rw [← aux_eq_lem_12169, aux_iff_lem_1823.1 (p.sum.2 j i d.symm e) u c]; exact funext fun _ => Rat.cast_zero) a b
theorem aux_lem_576 (h : ∀ j, aux_sym_13 (p.U j) ≤ V) (x) : x ∈ V :=
  aux_lem_4604.2 (fun _ m => iSup_le (a := aux_sym_816 V) (fun j _ c => h j (aux_sym_8779.2 c)) (p.sum.1.ge m)) (Top.U.aux_lem_7321 x)
theorem aux_mem_lem_925 (j) (x) : ∀ y ∈ W (p.P j), B D.L x y ∈ W (p.P j) := aux_iff_lem_929.1 (aux_lem_576 p (fun i u a => aux_iff_lem_929.2 fun y b => by
  obtain rfl | d := eq_or_ne i j
  exacts [aux_sym_407 _ a b, aux_sym_4150 (aux_decl_24 p d a (aux_le_lem_3582 _ b))]) x)
theorem aux_sym_1384 (j σ i) : S σ ((p.P j).e i) ∈ aux_sym_13 (p.U j) := (p.P j).gen.1.2 σ i
theorem aux_lem_4078 (h : ∀ j σ i, B D.L x (S σ ((p.P j).e i)) = 0) : x = 0 := aux_eq_zero_lem_300 D.mem (ext_iff_mulVec.2 fun y =>
  (LinearMap.mem_ker.1 (aux_lem_576 p (V := LinearMap.ker (B D.L x)) (fun j => A.gen _ (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (aux_sym_7980 x u v).trans (by rw [a, b]; simp)) (h j)) y)).trans (zero_mulVec _).symm)
theorem all (h : ∀ j σ, ∀ x ∈ W (p.P j), S σ x ∈ V) (x) : x ∈ V := aux_lem_576 p (fun j => by
  have k : ∀ u, aux_sym_6407 (W (p.P j)) ≤ (aux_sym_6407 (W (p.P j))).comap (B D.L u) := fun u => aux_lem_18765 fun σ y c => by
    rw [mem_comap, eq_of_complex_lem_834]; exact aux_mem_lem_1939 σ (aux_mem_lem_925 p j _ y c)
  exact (A.gen (p.P j) (W := aux_sym_6407 (W (p.P j))) (fun u _ y b => show B D.L u y ∈ _ from k u b) fun σ i => aux_mem_lem_1939 σ (aux_mem_lem_1976 i)).trans
    (aux_lem_18765 (h j))) x
def T : Submodule ℂ (aux_sym_3583 D.n ℂ) := ⨅ (j) (σ) (i), (ℂ ∙ S σ ((p.P j).e i)).comap ((B D.L).flip (S σ ((p.P j).e i)))
theorem aux_sym_5469 : t ∈ T p ↔ ∀ j σ i, ∃ a : ℂ, a • S σ ((p.P j).e i) = B D.L t (S σ ((p.P j).e i)) := by
  simp [T, mem_iInf, mem_span_singleton]
theorem aux_lem_16898 : AuxNs3073 (T p) := fun ρ t h => (aux_sym_5469 p).2 fun j σ i =>
  let ⟨a, e⟩ := (aux_sym_5469 p).1 h j (σ.trans ρ.symm) i
  ⟨ρ a, by rw [← aux_eq_lem_4214 ρ (S σ _), ← aux_eq_lem_8101, ← eq_of_complex_lem_864, aux_eq_lem_10052 ρ.symm, e]⟩
theorem aux_mem_lem_2515 : aux_sym_135 D.y₀ ∈ T p := (aux_sym_5469 p).2 fun _ σ i => ⟨_, (aux_sym_4448 _ σ i).symm⟩
theorem aux_mem_lem_1744 (j k) : aux_sym_231 (p.P j) k ∈ T p := (aux_sym_5469 p).2 fun i σ l => by
  have m : aux_sym_231 (p.P j) k ∈ W (p.P j) := aux_mem_lem_252 (aux_mem_lem_1976 k) (aux_mem_lem_1644 k)
  obtain rfl | d := eq_or_ne j i
  · by_cases q : A.aux_sym_360 E σ (.refl ℂ)
    · exact (of_complex_lem_411 p.cm q).elim (fun h => ⟨_, ((h _ _ (aux_lem_26841 _ l)).2 k).symm⟩) fun h => ⟨_, ((h _ _ (aux_lem_26841 _ l)).2 k).symm⟩
    · exact ⟨0, (zero_smul _ _).trans ((aux_sym_9805 _).aux_sym_1126 (p.aux_sym_7902 j).1 (fun z => q z.symm) m (aux_mem_lem_1976 l)).symm⟩
  · exact ⟨0, (zero_smul _ _).trans (aux_decl_24 p d (aux_le_lem_3582 _ m) (aux_sym_1384 p i σ l)).symm⟩
variable {p}
theorem aux_eq_zero_lem_263 (a : t ∈ T p) (b : x ∈ T p) : B D.L t x = 0 := aux_lem_4078 p fun j σ i => by
  obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro ((aux_sym_5469 p).1 a j σ i) ((aux_sym_5469 p).1 b j σ i)
  have := aux_sym_7980 (L := D.L) t x (S σ ((p.P j).e i))
  rw [← e, ← e', map_smul, map_smul, ← e, ← e', smul_comm] at this
  exact (add_eq_right.1 this.symm)
theorem aux_mem_lem_1925 (h : ∀ t ∈ T p, B D.L t x = 0) : x ∈ T p := (aux_sym_5469 p).2 fun j σ i => by
  obtain ⟨q, R⟩ := aux_sym_676 D.mem (aux_mem_lem_925 p j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S σ.symm x) ((p.P j).e i)) (by simp) (aux_lem_26841 _ i) ((aux_sym_9805 _).e0 i)
    ⟨aux_mem_lem_925 p j _ _ (aux_mem_lem_1976 i), fun k => by
      rw [aux_sym_7980, (aux_lem_26841 _ i).2, map_smul, eq_of_complex_lem_834, h _ (aux_lem_16898 p _ _ (aux_mem_lem_1744 p j k)), map_zero, map_zero, LinearMap.zero_apply, zero_add]⟩
  exact ⟨σ c, by rw [eq_of_complex_lem_834, ← e, eq_of_complex_lem_864]⟩
theorem complex_sum_eq_lem_39 (a : t ∈ T p) (j) : ∃ c : Fin (p.r j) → ℂ, ∀ v x, aux_sym_9454 (p.P j) v x → B D.L t x = (∑ k, v k * c k) • x := by
  choose c e using (aux_sym_5469 p).1 a j
  exact ⟨_, fun v x h => h.tor (fun i => (e (.refl ℂ) i).symm) fun i => ⟨c (aux_sym_4629.trans (.refl ℂ)) i, by
    rw [show (p.P j).f i = _ from (aux_sym_9805 _).AuxNs367 i (.refl ℂ), map_smul, ← e, smul_comm]⟩⟩
theorem aux_lem_7358 {a b : ℂ} (h : B D.L t x = a • x) (h' : B D.L t y = b • y) (d : a + b ≠ 0) : x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ y = 0 := by
  have := aux_eq_lem_8861 (L := D.L) t x y
  rw [← complex_eq_lem_416, ← complex_eq_lem_416, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left d

def aux_decl_48 (x : aux_sym_3583 D.n ℂ) : Fin 2 → aux_sym_3583 D.n ℂ := ![x, S aux_sym_4629 x]
def aux_decl_137 (x : aux_sym_3583 D.n ℂ) (_ : Fin 1) : aux_sym_3583 D.n ℂ := B D.L x (S aux_sym_4629 x)
abbrev aux_sym_5471 (x : aux_sym_3583 D.n ℂ) := aux_sym_6407 (Set.range (aux_decl_48 x))
abbrev aux_sym_8729 (x : aux_sym_3583 D.n ℂ) := aux_sym_6407 (Set.range (aux_decl_137 x))
theorem aux_sym_157 {a b} (c : a ∈ span ℂ (Set.range (aux_decl_48 x))) (e : b ∈ span ℂ (Set.range (aux_decl_48 x))) : B D.L a b ∈ span ℂ (Set.range (aux_decl_137 x)) := by
  have t : B D.L x (S aux_sym_4629 x) ∈ span ℂ (Set.range (aux_decl_137 x)) := subset_span ⟨0, rfl⟩
  obtain ⟨⟨r, rfl⟩, s, rfl⟩ := And.intro ((mem_span_range_iff_exists_fun ℂ).1 c) ((mem_span_range_iff_exists_fun ℂ).1 e)
  simp only [Fin.sum_univ_two, show aux_decl_48 x 0 = x from rfl, show aux_decl_48 x 1 = S aux_sym_4629 x from rfl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, aux_lem_12035, aux_sym_144 (S aux_sym_4629 x) x, smul_zero, zero_add, add_zero]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (neg_mem t))) (smul_mem _ _ (smul_mem _ _ t))
theorem aux_sym_1437 (s : AuxNs3073 V) (a : x ∈ V) (b : B D.L x (S aux_sym_4629 x) ∈ V) : aux_sym_5471 x ⊔ aux_sym_8729 x ≤ V :=
  sup_le (fun _ => mem_of_submodule_linear_map_lem_6 .id fun σ => Fin.forall_fin_two.2 ⟨s σ _ a, s σ _ (s aux_sym_4629 _ a)⟩) fun _ => mem_of_submodule_linear_map_lem_6 .id fun σ _ => s σ _ b
theorem aux_lem_32244 : AuxNs3073 (aux_sym_5471 x ⊔ aux_sym_8729 x) := fun σ w a => by
  obtain ⟨u, b, c, d, rfl⟩ := mem_sup.1 a
  rw [map_add]
  exact add_mem_sup (aux_lem_25306 σ u b) (aux_lem_25306 σ c d)
section
variable {v : Fin (p.r j) → ℤ} (h : aux_sym_9454 (p.P j) v x)
include h
theorem aux_sym_10449 : ∀ i, ∃ u, (u = v ∨ u = -v) ∧ aux_sym_9454 (p.P j) u (aux_decl_48 x i) := Fin.forall_fin_two.2 ⟨⟨_, .inl rfl, h⟩, _, .inr rfl, h.aux_sym_4629⟩
theorem aux_sym_7426 (i) : aux_decl_48 x i ∈ W (p.P j) := (aux_sym_10449 h i).choose_spec.2.1
theorem aux_lem_126 (i) : aux_decl_137 x i ∈ W (p.P j) := aux_mem_lem_252 h.1 h.aux_sym_4629.1
theorem aux_decl_35 (a : t ∈ T p) (σ i) : ∃ c : ℂ, B D.L t (S σ (aux_decl_48 x i)) = c • S σ (aux_decl_48 x i) :=
  let ⟨_, e⟩ := complex_sum_eq_lem_39 (aux_lem_16898 p σ.symm t a) j
  ⟨_, by rw [eq_of_complex_lem_834, e _ _ (aux_sym_10449 h i).choose_spec.2, eq_of_complex_lem_864]⟩
theorem aux_sym_1691 : aux_sym_8729 x ≤ T p := fun _ => mem_of_submodule_linear_map_lem_6 .id fun σ _ => aux_lem_16898 p σ _ (aux_mem_lem_1925 fun t a => by
  obtain ⟨c, e⟩ := complex_sum_eq_lem_39 a j
  rw [aux_decl_137, aux_sym_7980, e _ _ h, e _ _ h.aux_sym_4629]; simp)
theorem aux_sym_1990 (t) (a : t ∈ T p) : ∀ w ∈ aux_sym_5471 x ⊔ aux_sym_8729 x, B D.L t w ∈ aux_sym_5471 x ⊔ aux_sym_8729 x := fun w b => by
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 b
  rw [map_add, aux_eq_zero_lem_263 a (aux_sym_1691 h e), add_zero]
  refine mem_sup_left (mem_of_submodule_linear_map_lem_6 (B D.L t) (fun σ i => ?_) c)
  obtain ⟨c, e⟩ := aux_decl_35 h a σ i
  rw [e]
  exact smul_mem _ c (aux_mem_lem_1939 σ ⟨i, rfl⟩)
variable (v0 : v ≠ 0)
include v0
theorem aux_sym_8253 : aux_sym_5471 x ⊓ T p = ⊥ := eq_bot_iff.2 fun w a => aux_sym_115 D.mem (aux_lem_16898 p aux_sym_4629) (fun w b => aux_sym_4150 (aux_eq_zero_lem_263 (aux_mem_lem_2515 p) b)) w a.2 fun t b => by
  obtain ⟨l, aux_sym_7933⟩ := complex_ne_zero_lem_76 (p.P j) v0
  rw [← toBilin'_apply']
  refine mem_of_submodule_linear_map_lem_6 ((toBilin' (aux_sym_9261 D.L ℂ)).flip t) (N := ⊥) (fun σ i => ?_) a.1
  obtain ⟨u, c, e⟩ := aux_sym_10449 h i
  show toBilin' (aux_sym_9261 D.L ℂ) (S σ (aux_decl_48 x i)) t = 0
  rw [toBilin'_apply']
  refine aux_lem_7358 (t := S σ (aux_sym_231 (p.P j) l)) (by rw [← aux_eq_lem_8101, e.2, eq_of_complex_lem_864]) ((aux_eq_zero_lem_263 (aux_lem_16898 p σ _ (aux_mem_lem_1744 p j l)) b).trans (zero_smul ℂ t).symm) ?_
  rcases c with rfl | rfl <;> simpa [neg_vecMul] using aux_sym_7933
variable (x0 : x ≠ 0)
include x0
theorem aux_sym_3946 (σ) (a : A.aux_sym_360 E σ (.refl ℂ)) (i) : S σ (aux_decl_48 x i) ∈ span ℂ (Set.range (aux_decl_48 x)) := by
  obtain ⟨q, R⟩ := aux_sym_676 D.mem (aux_mem_lem_925 p j)
  have aux_sym_9138 : ∀ u y, u = v ∨ u = -v → aux_sym_9454 (p.P j) u y → y ∈ span ℂ (Set.range (aux_decl_48 x)) := by
    rintro _ y (rfl | rfl) a
    · obtain ⟨c, rfl⟩ := R.line _ _ _ v0 h x0 a
      exact smul_mem _ c (subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := R.line _ _ _ (neg_ne_zero.2 v0) h.aux_sym_4629 (aux_ne_zero_lem_852 x0) a
      exact smul_mem _ c (subset_span ⟨1, rfl⟩)
  obtain ⟨u, b, c⟩ := aux_sym_10449 h i
  exact (of_complex_lem_411 p.cm a).elim (fun e => aux_sym_9138 _ _ b (e _ _ c)) fun e => aux_sym_9138 _ _ (b.symm.imp neg_eq_iff_eq_neg.2 (congrArg _)) (e _ _ c)
theorem aux_sym_1357 : ∀ t ∈ aux_sym_5471 x ⊔ aux_sym_8729 x, ∀ w ∈ aux_sym_5471 x ⊔ aux_sym_8729 x, B D.L t w ∈ aux_sym_5471 x ⊔ aux_sym_8729 x := fun t a w b => by
  obtain ⟨u, c, t, e, rfl⟩ := mem_sup.1 a
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ (aux_sym_1990 h t (aux_sym_1691 h e) w b)
  obtain ⟨u', c', w, e', rfl⟩ := mem_sup.1 b
  rw [map_add, aux_sym_144 u w]
  refine add_mem (mem_sup_right (mem_of_submodule_linear_map_lem_6 (B D.L u) (fun ρ k => mem_of_submodule_linear_map_lem_6 ((B D.L).flip (S ρ (aux_decl_48 x k))) (fun σ i => ?_) c) c'))
    (neg_mem (aux_sym_1990 h w (aux_sym_1691 h e') u (mem_sup_left c)))
  rw [LinearMap.flip_apply, eq_of_complex_lem_834, aux_eq_lem_10052]
  by_cases c : A.aux_sym_360 E (σ.trans ρ.symm) (.refl ℂ)
  · exact mem_of_submodule_complex_lem_13 ρ (aux_sym_157 (aux_sym_3946 h v0 x0 _ c i) (subset_span ⟨k, rfl⟩))
  · exact aux_sym_4150 ((congrArg (S ρ) ((aux_sym_9805 _).aux_sym_1126 (p.aux_sym_7902 j).1 c (aux_sym_7426 h i) (aux_sym_7426 h k))).trans (map_zero _))
theorem aux_sym_5270 : B D.L x (S aux_sym_4629 x) ≠ 0 := fun z => by
  obtain ⟨l, aux_sym_7933⟩ := complex_ne_zero_lem_76 (p.P j) v0
  refine x0 (aux_sym_115 D.mem (W := span ℂ (Set.range (aux_decl_48 x))) (fun w => mem_of_submodule_ring_hom_lem (S aux_sym_4629) (aux_sym_3946 h v0 x0 aux_sym_4629 fun _ _ => id))
    (fun w => mem_of_submodule_ring_hom_lem (B D.L (aux_sym_135 D.y₀)) fun i => ?_) x (subset_span ⟨0, rfl⟩) fun w a => ?_)
  · obtain ⟨c, e : B D.L _ (aux_decl_48 x i) = c • aux_decl_48 x i⟩ := aux_decl_35 h (aux_mem_lem_2515 p) (.refl ℂ) i
    rw [e]
    exact smul_mem _ c (subset_span ⟨i, rfl⟩)
  rw [← toBilin'_apply']
  refine mem_of_submodule_ring_hom_lem (toBilin' (aux_sym_9261 D.L ℂ) x) (N := ⊥) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) a <;> rw [mem_bot, toBilin'_apply']
  · exact aux_lem_7358 (h.2 l) (h.2 l) (add_self_eq_zero.not.2 aux_sym_7933)
  · have := aux_eq_lem_8861 (L := D.L) x (aux_sym_231 (p.P j) l) (S aux_sym_4629 x)
    rw [← complex_eq_lem_416, ← complex_eq_lem_416, aux_sym_144, h.2, z, mulVec_zero, dotProduct_zero, neg_dotProduct, neg_inj, smul_dotProduct] at this
    exact (smul_eq_zero.1 this).resolve_left aux_sym_7933
theorem aux_sym_9768 : finrank ℂ ↥(aux_sym_5471 x ⊔ aux_sym_8729 x) = 3 * finrank ℂ ↥((aux_sym_5471 x ⊔ aux_sym_8729 x) ⊓ T p) := by
  obtain ⟨q, R⟩ := aux_sym_676 D.mem (aux_mem_lem_925 p j)
  obtain ⟨d, aux_sym_3558⟩ := R.dim D.mem (p.aux_sym_7902 j).1 p.cm
  obtain ⟨l, aux_sym_7933⟩ := complex_ne_zero_lem_76 (p.P j) v0
  have d2 := aux_sym_3558 2 (aux_decl_48 x) (LinearIndependent.pair_iff.2 fun a b e => by
    have := congrArg (B D.L (aux_sym_231 (p.P j) l)) e
    rw [map_add, map_smul, map_smul, h.2, h.aux_sym_4629.2, map_zero, smul_comm a, smul_comm b, eq_neg_of_add_eq_zero_right e, smul_neg,
      ← neg_smul, ← add_smul, smul_smul, smul_eq_zero_iff_left x0, mul_eq_zero] at this
    obtain rfl := this.resolve_left (by simpa [neg_vecMul] using aux_sym_7933)
    exact ⟨rfl, Or.resolve_right (by simpa using e) (aux_ne_zero_lem_852 (σ := aux_sym_4629) x0)⟩) (aux_sym_7426 h) (aux_sym_3946 h v0 x0)
  have d1 := aux_sym_3558 1 (aux_decl_137 x) (linearIndependent_unique_iff.2 (aux_sym_5270 h v0 x0)) (aux_lem_126 h) fun σ a _ => by
    rw [aux_decl_137, aux_eq_lem_8101]; exact aux_sym_157 (aux_sym_3946 h v0 x0 σ a 0) (aux_sym_3946 h v0 x0 σ a 1)
  have := finrank_sup_add_finrank_inf_eq (aux_sym_5471 x) (aux_sym_8729 x)
  rw [eq_bot_iff.2 ((inf_le_inf_left _ (aux_sym_1691 h)).trans (aux_sym_8253 h v0).le), finrank_bot, d1, d2] at this
  rw [sup_comm, sup_inf_assoc_of_le _ (aux_sym_1691 h), aux_sym_8253 h v0, sup_bot_eq, sup_comm, d1]
  omega
theorem aux_sym_6222 {q} (R : AuxNs2394 (p.P j) q) (z : v ⬝ᵥ (p.P j).μ σ = 0) (a : y ∈ aux_sym_5471 x ⊔ aux_sym_8729 x) : B D.L (S σ.symm (aux_sym_135 D.y₀)) (q *ᵥ y) = 0 := by
  have o : ∀ {ι : Type} {g : ι → _} {y}, (∀ i, g i ∈ W (p.P j)) → (∀ ρ, A.aux_sym_360 E ρ (.refl ℂ) → ∀ i,
      B D.L (S σ.symm (aux_sym_135 D.y₀)) (S ρ (g i)) = 0) → y ∈ aux_sym_6407 (Set.range g) → B D.L (S σ.symm (aux_sym_135 D.y₀)) (q *ᵥ y) = 0 := fun a b =>
    mem_of_submodule_linear_map_lem_6 (B D.L (S σ.symm (aux_sym_135 D.y₀)) ∘ₗ q.mulVecLin) (N := ⊥) fun ρ i => by
      rw [mem_bot, LinearMap.comp_apply, mulVecLin_apply]
      by_cases e : A.aux_sym_360 E ρ (.refl ℂ)
      · rw [R.id _ ((aux_sym_9805 _).mem_of_complex_lem_135 p.cm e (a i)), b ρ e]
      · rw [R.aux_sym_90 D.mem (p.aux_sym_7902 j).1 e (a i), map_zero]
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 a
  rw [mulVec_add, map_add, o (aux_lem_126 h) (fun ρ _ i => aux_eq_zero_lem_263 (aux_lem_16898 p _ _ (aux_mem_lem_2515 p)) (aux_sym_1691 h (aux_mem_lem_1939 ρ ⟨i, rfl⟩))) e, add_zero]
  refine o (aux_sym_7426 h) (fun ρ e i => mem_of_submodule_ring_hom_lem (B D.L _) (N := ⊥) (fun i => ?_) (aux_sym_3946 h v0 x0 ρ e i)) c
  obtain ⟨u, b, c⟩ := aux_sym_10449 h i
  rw [mem_bot, ← aux_eq_lem_4070 σ (aux_decl_48 x i), ← aux_eq_lem_8101, c.aux_sym_4448 p.cm, show u ⬝ᵥ (p.P j).μ σ = 0 by rcases b with rfl | rfl <;> simp [z], Int.cast_zero,
    mul_zero, zero_smul, map_zero]
omit v0 in
theorem aux_sym_1588 (al : p.AuxNs366) (aux_sym_638 : AuxNs153 (p.A j) v) : ∃ τ, v ⬝ᵥ (p.P j).μ τ = 0 := by
  obtain ⟨_, ⟨τ, rfl⟩, c, e⟩ := aux_lem_368 (𝓜 := Set.range (p.P j).μ) (p.P j).aux_sym_1814.1 (p.aux_sym_7902 j).2.1 (p.aux_sym_7902 j).2.2.1 ⟨_, aux_sym_4629, rfl⟩
    (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩) aux_sym_638
  obtain ⟨m, m1, aux_sym_1112⟩ := aux_sym_7358 D.mem (aux_ne_zero_lem_852 x0) (h.aux_sym_4448 p.cm τ)
  have := Int.cast_injective (mul_left_cancel₀ I_ne_zero aux_sym_1112)
  have := abs_le.1 m1
  exact ⟨τ, by omega⟩
end
theorem aux_eq_zero_lem_2088 {q u} (R : AuxNs2394 (p.P j) q) (z : B D.L (S σ.symm (aux_sym_135 D.y₀)) (q *ᵥ A.aux_decl_38 u) = 0) (a : u ∈ p.U j)
    (aux_sym_1545 : IsNilpotent (ad D.L ℚ u)) : u = 0 := by
  have aux_sym_7014 : ∀ w ∈ W (p.P j), B D.L (A.aux_decl_38 u - q *ᵥ A.aux_decl_38 u) w = 0 := fun w b => by
    rw [aux_sym_144, map_sub, ← R.aux_sym_1126, R.id _ (by rw [aux_sym_144]; exact neg_mem (aux_mem_lem_925 p j _ w b)), sub_self, neg_zero]
  have pl : A.aux_sym_360 E ((σ.trans aux_sym_4629).trans σ.symm) (.refl ℂ) := fun c d e => σ.symm_apply_eq.2
    (((p.cm.2.2 σ c d).2.symm.trans (congrArg σ e) :))
  obtain ⟨w, hw⟩ := aux_lem_29 (x := S σ (q *ᵥ A.aux_decl_38 u)) (by
    have := R.aux_decl_178 D.mem (x := S ((σ.trans aux_sym_4629).trans σ.symm) (A.aux_decl_38 u - q *ᵥ A.aux_decl_38 u)) fun w b => by
      rw [← aux_eq_lem_4214 ((σ.trans aux_sym_4629).trans σ.symm) w, ← aux_eq_lem_8101, aux_sym_7014 _ ((aux_sym_9805 _).mem_of_complex_lem_135 p.cm (σ := ((σ.trans aux_sym_4629).trans σ.symm).symm)
        (fun c d e => (RingEquiv.symm_apply_eq _).2 (pl c d e).symm) b), map_zero]
    rw [map_sub, aux_sym_1555, mulVec_sub, R.id _ ((aux_sym_9805 _).mem_of_complex_lem_135 p.cm pl (R.mem _)), sub_eq_zero, ← aux_eq_lem_10052, ← aux_eq_lem_10052] at this
    exact ((congrArg (S σ) this).trans (aux_eq_lem_4214 _ _)).symm)
  have aux_sym_6480 : ad D.L ℂ (q *ᵥ A.aux_decl_38 u) = q * ad D.L ℂ (A.aux_decl_38 u) := ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, ← complex_eq_lem_416, ← complex_eq_lem_416, aux_sym_144, ← R.aux_sym_1126, aux_sym_144 (A.aux_decl_38 u), mulVec_neg]
  have n0 : IsNilpotent (ad D.L ℂ (A.aux_decl_38 u)) := (congrArg IsNilpotent (aux_sym_10566 u)).mpr (aux_sym_1545.map (algebraMap ℚ ℂ).mapMatrix)
  have n1 : IsNilpotent (ad D.L ℂ (q *ᵥ A.aux_decl_38 u)) := by
    rw [aux_sym_6480]
    exact Commute.isNilpotent_mul_left (ext_iff_mulVec.2 fun w => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact R.aux_sym_1126 _ w) n0
  have aux_sym_3055 : ad D.L ℝ D.y₀ *ᵥ w = 0 := aux_injective_lem_170 (by rw [aux_eq_lem_7569, hw, eq_of_complex_lem_834, z, map_zero]; exact funext fun _ => rfl)
  have aux_sym_2416 : w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w = 0 := ofReal_eq_zero.1 (by
    rw [complex_eq_lem_756, hw, complex_eq_lem_94, trace_eq_lem_82, (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left n1)).eq_zero, map_zero])
  obtain rfl := aux_sym_2902.aux_sym_8566.aux_eq_zero_lem_1652 (mem_connectedComponentIn D.mem) aux_sym_3055 aux_sym_2416.ge
  rw [show q *ᵥ A.aux_decl_38 u = 0 from by_contra fun z => aux_ne_zero_lem_852 z (hw.symm.trans (funext fun _ => rfl)), sub_zero] at aux_sym_7014
  refine aux_lem_29068 ((aux_lem_4078 p fun i ρ c => ?_).trans aux_eq_zero_lem_612.symm)
  obtain rfl | e := eq_or_ne j i
  · rw [eq_of_complex_lem_834, aux_sym_1555, aux_sym_7014 _ (aux_mem_lem_1976 c), map_zero]
  · exact aux_decl_24 p e (aux_sym_8779.2 a) (aux_sym_1384 p i ρ c)
theorem aux_sym_10299 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (al : p.AuxNs366) {v} (v0 : v ≠ 0) (aux_sym_638 : AuxNs153 (p.A j) v) (h : aux_sym_9454 (p.P j) v x) (x0 : x ≠ 0)
    (m0 : v ⬝ᵥ (p.P j).μ σ ≠ 0) : ∃ U, finrankDef_2 D.y₀ (aux_sym_816 (T p)) U ∧ S σ x ∈ aux_sym_13 U := by
  have e1 := aux_eq_lem_11059 a2 (aux_lem_32244 (x := x))
  have aux_sym_10903 : S σ x ∈ aux_sym_13 (aux_sym_816 (aux_sym_5471 x ⊔ aux_sym_8729 x)) := e1.ge (mem_sup_left (aux_mem_lem_1939 σ ⟨0, rfl⟩))
  have aux_sym_4131 : ∀ u ∈ aux_sym_816 (aux_sym_5471 x ⊔ aux_sym_8729 x), ad D.L ℝ D.y₀ *ᵥ aux_sym_8218 u ∈ aux_sym_4713 (aux_sym_816 (aux_sym_5471 x ⊔ aux_sym_8729 x)) := fun u a => by
    rw [← aux_lem_1289, e1, aux_eq_lem_7569]; exact aux_sym_1990 h _ (aux_mem_lem_2515 p) _ a
  refine ⟨_, ⟨⟨⟨mem_connectedComponentIn D.mem, mem_of_submodule_complex_lem_8 (aux_sym_1357 h v0 x0), aux_sym_4131⟩, fun U s le u a => ?_⟩, mem_of_submodule_complex_lem_8 (aux_sym_1990 h), ?_, fun u a aux_sym_1545 => ?_⟩, aux_sym_10903⟩
  · have := mem_of_linear_map_complex_lem_3 (B D.L (aux_sym_135 D.y₀)) (V := aux_sym_13 U) (fun u a =>
      (congrArg (· ∈ aux_sym_13 U) (aux_eq_lem_7569 D.y₀ (aux_sym_8218 u))).mp (aux_lem_1289.2 (le ⟨aux_sym_4131 u a, _, rfl⟩))) aux_sym_10903
    rw [h.aux_sym_4448 p.cm, smul_mem_iff _ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0))] at this
    have xU := aux_mem_lem_754 σ.symm _ this
    rw [aux_eq_lem_4070] at xU
    exact aux_sym_8779.1 (aux_sym_1437 aux_mem_lem_754 xU (aux_lem_9387 (fun u a w b => by rw [← aux_eq_lem_12169]; exact aux_sym_8779.2 (s u a w b)) xU (aux_mem_lem_754 aux_sym_4629 x xU)) a)
  · rw [← finrank_complex_eq_lem_9, ← finrank_complex_eq_lem_9, aux_eq_lem_4102, e1, aux_eq_lem_11059 a2 (aux_lem_16898 p), aux_sym_9768 h v0 x0]
  · obtain ⟨q, R⟩ := aux_sym_676 D.mem (aux_mem_lem_925 p j)
    obtain ⟨τ, z⟩ := aux_sym_1588 h x0 al aux_sym_638
    exact aux_eq_zero_lem_2088 R (aux_sym_6222 h v0 x0 R z a) (aux_sym_8779.1 (aux_sym_1437 aux_mem_lem_754 (aux_le_lem_3582 _ h.1) (aux_le_lem_3582 _ (aux_lem_126 h 0)) a)) aux_sym_1545
theorem i_sup_le_lem_29 {n : ℕ} {Q : aux_sym_5898 n → Prop} : aux_sym_4713 (⨆ U, ⨆ _ : Q U, U) ≤ ⨆ U, ⨆ _ : Q U, aux_sym_4713 U := by
  have : (⨆ U, ⨆ _ : Q U, U) ≤ ((⨆ U, ⨆ _ : Q U, aux_sym_4713 U).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) :=
    iSup₂_le fun U b u c => show aux_sym_8218 u ∈ (⨆ U, ⨆ _ : Q U, aux_sym_4713 U) from mem_iSup_of_mem U (mem_iSup_of_mem b (aux_sym_7515 c))
  exact aux_lem_31391.2 this
theorem aux_lem_31975 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (a) : a ∈ aux_sym_816 (T p) ↔ ∀ b ∈ aux_sym_816 (T p), ad D.L ℚ a *ᵥ b = 0 := by
  refine ⟨fun c b d => aux_lem_29068 ?_, fun h => aux_iff_lem_1331.2 (aux_mem_lem_1925 fun t c => ?_)⟩
  · rw [aux_eq_lem_12169, aux_eq_zero_lem_612, aux_eq_zero_lem_263 (aux_iff_lem_1331.1 c) (aux_iff_lem_1331.1 d)]
  · rw [← aux_eq_lem_11059 a2 (aux_lem_16898 p)] at c
    rw [aux_sym_144, neg_eq_zero, ← mem_bot ℂ]
    exact mem_of_linear_map_complex_lem_3 (B D.L (A.aux_decl_38 a)) (fun b d => aux_sym_4150 (by rw [← aux_eq_lem_12169, h b d, aux_eq_zero_lem_612])) c
theorem aux_lem_17084 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (al : p.AuxNs366) {U₀} (h₀ : ∀ U, finrankDef_2 D.y₀ (aux_sym_816 (T p)) U → U ≤ U₀) (m : x ∈ W (p.P j)) :
    x ∈ ((aux_sym_13 U₀).comap (B D.L (aux_sym_135 D.y₀))).comap (S σ) := by
  obtain ⟨q, R⟩ := aux_sym_676 D.mem (aux_mem_lem_925 p j)
  refine R.span.trans (span_le.2 fun x a => ?_) m
  rw [SetLike.mem_coe, mem_comap, mem_comap]
  obtain ⟨i, rfl⟩ | ⟨x0, v, v0, aux_sym_638, h⟩ := a
  · exact aux_sym_4150 (aux_eq_zero_lem_263 (aux_mem_lem_2515 p) (aux_lem_16898 p σ _ (aux_mem_lem_1744 p j i)))
  rw [h.aux_sym_4448 p.cm]
  by_cases z : v ⬝ᵥ (p.P j).μ σ = 0
  · exact aux_sym_4150 (by rw [z, Int.cast_zero, mul_zero, zero_smul])
  obtain ⟨U, a, b⟩ := aux_sym_10299 a2 al v0 aux_sym_638 h x0 z
  exact smul_mem _ _ (mem_of_linear_map_complex_lem_3 .id (fun u c => aux_sym_8779.2 (h₀ U a c)) b)
theorem aux_sym_7269 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) : auxDef_10264 := fun D ⟨E, p, al⟩ => by
  refine ⟨aux_sym_816 (T p), ⟨mem_connectedComponentIn D.mem, fun a c b d => ?_, ?_⟩, aux_lem_31975 a2, le_trans ?_ i_sup_le_lem_29⟩
  · rw [(aux_lem_31975 a2 a).1 c b d]; exact zero_mem _
  · rw [← aux_lem_1289, aux_eq_lem_11059 a2 (aux_lem_16898 p)]; exact aux_mem_lem_2515 p
  rintro _ ⟨w, rfl⟩
  rw [← aux_lem_1289, mulVecLin_apply, aux_eq_lem_7569, ← mem_comap]
  exact all p (fun j σ x m => mem_comap.1 (aux_lem_17084 a2 al (fun U a => le_iSup₂_of_le U a le_rfl) m)) _
end aux_sym_6671.AuxNs6498.AuxNs6648
