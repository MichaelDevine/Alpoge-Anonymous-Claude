module

public import Proofs.Measure.MeasureMatrixZmodLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

abbrev aux_sym_9334 (p j a b : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := aux_sym_352 (aux_sym_7866 p j a) (aux_sym_7866 p j b)
def aux_sym_7406 (p j a b : ℕ) [Fact p.Prime] : aux_sym_1797 → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (aux_sym_7883 p (j + 1)) (aux_sym_7883 p (j + 1)) ∘ aux_sym_9334 p j a b
def auxDef_1906 (W : zmodPrimeDef_17 p) (j m m' : ℕ) : W.M.F :=
  finsetDef_306 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m') (aux_sym_9334 p j 0 1) (aux_sym_9334 p j m m')
def auxDef_7207 (W : zmodPrimeDef_17 p) (j m m' : ℕ) : W.M.F :=
  finsetDef_306 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m') (aux_sym_7406 p j 0 1) (aux_sym_7406 p j m m')
def nnrealDef_220 (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • auxDef_1906 W j (2 * i + 2) (2 * i + 3)
def auxDef_1815 (W : zmodPrimeDef_17 p) (j : ℕ) : W.M.F := aux_sym_6141 W (j + 1) (aux_sym_7866 p j 0) ⊞₂ aux_sym_6141 W (j + 1) (aux_sym_7866 p j 1)

theorem aux_lem_6561 {a b : ℕ} (h : a ≠ b) : AuxStruct27 (aux_sym_1563 p j a b) (aux_sym_7406 p j a b) :=
  (aux_lem_31127 h).aux_lem_472 ((aux_sym_7883 p (j + 1)).prodCongr (aux_sym_7883 p (j + 1))).bijective
theorem of_nnreal_lem_71 (D : AuxNs413 W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : aux_decl_828 (aux_sym_8429 D γ) (aux_sym_8429 D γ') (aux_sym_7406 p j a b) =
    nnreal_aux_3 D (j + 1) γ (aux_sym_7866 p j a) ⊞₂ nnreal_aux_3 D (j + 1) γ' (aux_sym_7866 p j b) := by
  rw [aux_decl_828, aux_sym_8429, aux_sym_8429]
  congr 2 <;> exact funext fun ω => (aux_sym_7883 p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem aux_subset_lem_124 {a b d : ℕ} (ha : a < d) (hb : b < d) : aux_sym_1563 p j a b ⊆ finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem aux_lem_3356 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 e e')) :
    AuxNs2909 (aux_sym_352 (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := aux_sym_3104.1 h
  have sh := Indep.aux_sym_4519 u i fun z => Equiv.addRight z
  aux_sym_3104.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ h_step_14826 : W.M.F}
theorem AuxNs465.aux_lem_19108 (R : AuxNs465 W j d Ξ h_step_14826) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_9505 W (aux_sym_68 1 1 (aux_sym_7866 p j a) (aux_sym_7866 p j b))) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  have u := (aux_sym_3104.1 (of_zmod_lem_124 one_ne_zero 1 (aux_lem_31127 (p := p) (j := j) hab).aux_sym_4795)).1
  rw [← aux_sym_10185 (D := D) u]
  refine R.aux_sym_1611 D _ (fun _ => aux_sym_5666.const 1) _ u fun i hi ω ω' e => ?_
  rw [eq_of_zmod_lem_198 _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem AuxNs465.of_nnreal_lem_182 (R : AuxNs465 W j d Ξ h_step_14826) (D : AuxNs413 W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) {a : ℕ}
    (ha : a < d) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (nnreal_aux_3 D (j + 1) γ (aux_sym_7866 p j a)) :=
  R.aux_sym_1611 D γ hγ _ (aux_lem_10079 a).aux_sym_4795 fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem AuxNs465.aux_lem_9986 (R : AuxNs465 W j d Ξ h_step_14826) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    aux_sym_7087 Ξ (aux_sym_9505 W fun ω => aux_sym_7866 p j a ω + aux_sym_7866 p j b ω) (aux_sym_9505 W (aux_sym_68 1 1 (aux_sym_7866 p j a) (aux_sym_7866 p j b))) := by
  have g := aux_lem_31127 (p := p) (j := j) hab
  have on : ∀ {Z : aux_sym_1797 → ZMod (p ^ (j + 1))}, auxDef_10189 Z (aux_sym_9334 p j a b) → AuxNs6681 (aux_sym_1563 p j a b) (aux_sym_9505 W Z) := fun f =>
    g.aux_sym_7447 ((aux_sym_9660 (g.aux_sym_4795.1.aux_decl_1006 f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (aux_lem_24822 (aux_sym_9334 p j a b) fun x => x.1 + x.2))
    (on (aux_lem_24822 (aux_sym_9334 p j a b) fun x => (aux_sym_7883 p _).symm (1 • aux_sym_7883 p _ x.1 + 1 • aux_sym_7883 p _ x.2)))).trans
    (aux_lem_17566 hp g.aux_sym_4795)

theorem AuxNs465.of_nnreal_lem_187 (R : AuxNs465 W j d Ξ h_step_14826) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : aux_sym_34 (aux_sym_9334 p j 0 1) u) (hb : aux_sym_34 (aux_sym_9334 p j 0 1) b) (aux_sym_1352 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 b)
    (aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) u b) (θ : ℝ≥0) :
    aux_sym_7087 Ξ (u ⊞₂ θ • auxDef_1906 W j m m') (b ⊞₂ θ • auxDef_7207 W j m m') ∧ aux_sym_6440.AuxNs5301 Ξ h_step_14826 (b ⊞₂ θ • auxDef_7207 W j m m') := by
  have g₀ := aux_lem_31127 (p := p) (j := j) zero_ne_one
  have g₁ := aux_lem_31127 (p := p) (j := j) hm.2.2
  have aux_sym_9193 : Disjoint (aux_sym_1563 p j 0 1) (aux_sym_1563 p j m m') := aux_lem_10111 (by omega)
  have g := g₀.aux_sym_352 g₁ aux_sym_9193
  have cone := aux_lem_18574 R.aux_sym_2786
  let A : aux_sym_1797 → _ := fun ω => aux_sym_9334 p j 0 1 ω + aux_sym_9334 p j m m' ω
  let A' : aux_sym_1797 → _ := fun ω => aux_sym_7406 p j 0 1 ω + aux_sym_7406 p j m m' ω
  obtain ⟨aux_sym_9707, -, iA⟩ := aux_sym_3104.1 (aux_lem_3356 (aux_lem_5798 g.aux_sym_4795))
  obtain ⟨h_step_17841, -, h_step_46060⟩ := aux_sym_3104.1 (aux_lem_3356 (aux_lem_5798 ((aux_lem_6561 zero_ne_one).aux_sym_352 (aux_lem_6561 hm.2.2) aux_sym_9193).aux_sym_4795))
  simp only [add_comm (aux_sym_9334 p j m m' _)] at aux_sym_9707 iA
  simp only [add_comm (aux_sym_7406 p j m m' _)] at h_step_17841 h_step_46060
  replace h_step_46060 : Indep A' (aux_sym_9334 p j 0 1) := h_step_46060.mono (fun _ _ e => e) fun _ _ e =>
    ((aux_sym_7883 p (j + 1)).prodCongr (aux_sym_7883 p (j + 1))).injective e
  have eA := aux_sym_9780 (W := W) (aux_lem_16389 aux_sym_9707).2.2
  have h_step_51756 : AuxNs2909 (aux_sym_352 (aux_sym_68 1 1 (aux_sym_7866 p j 0) (aux_sym_7866 p j m)) (aux_sym_68 1 1 (aux_sym_7866 p j 1) (aux_sym_7866 p j m'))) := by
    convert h_step_17841.comp (aux_lem_18682 ((aux_sym_7883 p (j + 1)).symm.prodCongr (aux_sym_7883 p (j + 1)).symm)) using 1
    funext ω
    simp [aux_sym_68, aux_sym_7406]
  have eB := aux_sym_9780 (W := W) (aux_sym_3104.1 h_step_51756).2.2
  have aux_sym_1064 : aux_sym_9505 W A' = aux_sym_9505 W (aux_sym_68 1 1 (aux_sym_7866 p j 0) (aux_sym_7866 p j m)) ⊞₂ aux_sym_9505 W (aux_sym_68 1 1 (aux_sym_7866 p j 1) (aux_sym_7866 p j m')) := by
    rw [← eB.1]
    refine aux_eq_lem_12077 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', aux_sym_68, aux_sym_7406] using e
  have k₀ := R.aux_lem_19108 (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.aux_lem_19108 (a := 1) (by omega) hd.2 (by omega)
  have aux_sym_5822 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (θ • aux_sym_9505 W A') := cone.smul θ _ (aux_sym_1064 ▸ cone.box _ k₀ _ k₁)
  have aux_sym_4 : aux_sym_7087 Ξ (aux_sym_9505 W A) (aux_sym_9505 W A') := by
    rw [aux_sym_1064, show aux_sym_9505 W A = _ from eA.1]
    exact (aux_le_lem_9550 R.aux_sym_2786 k₀ k₁ (R.aux_lem_9986 hp (by omega) hd.1 (by omega)) (R.aux_lem_9986 hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : aux_sym_7087 Ξ u b := by
    rw [aux_sym_7087, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.aux_sym_7447 hu) (g₀.aux_sym_7447 hb)]
    exact aux_sym_3679
  have n₁ : aux_sym_7087 Ξ (u ⊞₂ θ • aux_sym_9505 W A) (b ⊞₂ θ • aux_sym_9505 W A') := (aux_le_lem_9550 R.aux_sym_2786 aux_sym_1352 aux_sym_5822 nu (aux_lem_9340 aux_sym_4 θ)).2 (by
    rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_876, aux_sym_876 u, aux_eq_zero_lem_338 iA (aux_lem_13361 aux_sym_9707.1) (aux_sym_9660 aux_sym_9707.1) hu,
      aux_eq_zero_lem_338 h_step_46060 (aux_lem_13361 h_step_17841.1) (aux_sym_9660 h_step_17841.1) hb])
  set B := aux_sym_788.aux_decl_51 (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m')
  have aux_sym_5055 : auxDef_10189 A (aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_9334 p j m m')) := aux_lem_24822 (aux_sym_352 _ _) fun x => x.1 + x.2
  have h_step_34794 : auxDef_10189 A' (aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_9334 p j m m')) :=
    aux_lem_24822 (aux_sym_352 _ _) fun x => Prod.map (aux_sym_7883 p _) (aux_sym_7883 p _) x.1 + Prod.map (aux_sym_7883 p _) (aux_sym_7883 p _) x.2
  have ou : B.aux_sym_7508 u := aux_lem_19688 g.is (hu.mono (aux_sym_10186 _ _))
  have aux_sym_6407 : B.aux_sym_7508 b := aux_lem_19688 g.is (hb.mono (aux_sym_10186 _ _))
  have h_step_37086 : B.aux_sym_7508 (aux_sym_9505 W A) := aux_lem_19688 g.is ((aux_sym_9660 aux_sym_9707.1).mono aux_sym_5055)
  have h_step_2785 : B.aux_sym_7508 (aux_sym_9505 W A') := aux_lem_19688 g.is ((aux_sym_9660 h_step_17841.1).mono h_step_34794)
  have aux_sym_3546 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (B.aux_sym_191 W) := by
    rw [eq_of_finset_lem_426]
    exact R.neg _ (Finset.union_subset (aux_subset_lem_124 (by omega) (by omega)) (aux_subset_lem_124 hd.1 hd.2))
  have kt : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (B.top W) := by
    obtain ⟨D⟩ := aux_lem_16472 (W := W)
    have h_step_28570 : ∀ a < d, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_9505 W (aux_sym_7866 p j a)) := fun a ha =>
      aux_sym_10185 (D := D) (aux_lem_10079 (p := p) (j := j) a).aux_sym_4795 ▸ R.of_nnreal_lem_182 D (fun _ => aux_sym_5666.const 1) ha
    rw [g.is.top, (aux_sym_9780 (g₀.aux_lem_150 g₁ aux_sym_9193)).1, (aux_sym_9780 (aux_sym_3104.1 g₀.aux_sym_4795).2.2).1,
      (aux_sym_9780 (aux_sym_3104.1 g₁.aux_sym_4795).2.2).1]
    exact cone.box _ (cone.box _ (h_step_28570 0 (by omega)) _ (h_step_28570 1 (by omega))) _ (cone.box _ (h_step_28570 m hd.1) _ (h_step_28570 m' hd.2))
  have k₂ := cone.box _ aux_sym_1352 _ aux_sym_5822
  rw [auxDef_1906, auxDef_7207, finsetDef_306, finsetDef_306, ← eq_of_finset_lem_426, eq_of_nnreal_lem_64 ou h_step_37086, eq_of_nnreal_lem_64 aux_sym_6407 h_step_2785]
  refine ⟨(aux_le_lem_9550 R.aux_sym_2786 k₂ (cone.smul θ _ aux_sym_3546) n₁ (aux_lem_9468 _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ aux_sym_3546)⟩
  have h₁ := aux_le_lem_7215 (x := u ⊞₂ θ • aux_sym_9505 W A) R.aux_sym_2786 k₂ kt
  have h₂ : _ + _ = _ := aux_lem_2025 ((aux_sym_6925 B).1.box _ ou _ ((aux_sym_6925 B).1.smul θ _ h_step_37086))
  have h₃ : _ + _ = _ := aux_lem_2025 ((aux_sym_6925 B).1.box _ aux_sym_6407 _ ((aux_sym_6925 B).1.smul θ _ h_step_2785))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem of_nnreal_lem_148 {u : W.M.F} (hu : aux_sym_34 (aux_sym_9334 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    AuxNs6681 (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) (nnrealDef_220 j θ u i) :=
  (of_finset_lem_31 _).1.box _ (((aux_lem_31127 zero_ne_one).aux_sym_7447 hu).mono Finset.subset_union_left) _
    ((of_finset_lem_31 _).1.smul θ _
      (aux_lem_12544 (aux_lem_31127 zero_ne_one) (aux_lem_31127 (by omega)) (aux_lem_10111 (by omega))))

theorem aux_decl_293 (D : AuxNs413 W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : aux_sym_34 (aux_sym_9334 p j 0 1) u)
    (aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) u (nnreal_aux_3 D (j + 1) γ (aux_sym_7866 p j 0) ⊞₂ nnreal_aux_3 D (j + 1) γ' (aux_sym_7866 p j 1)))
    (hξ : ξ = nnreal_aux_3 D (j + 1) (γ - fun _ _ => θ) (aux_sym_7866 p j 0) ⊞₂ nnreal_aux_3 D (j + 1) (γ' - fun _ _ => θ) (aux_sym_7866 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ aux_sym_2804 (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ aux_sym_2804 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, AuxNs6681 (aux_sym_1563 p j 0 1) x →
        distNnrealIInfDef (auxDef_1815 W j) x ξ ≤ dist x (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := aux_lem_31127 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := aux_sym_3104.1 g₀.aux_sym_4795
  have data := (of_nnreal_lem_208 (n := j + 1) D hγ θ).aux_decl_828 (of_nnreal_lem_208 (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (γ i)) → ∀ i, aux_sym_5666 p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).aux_sym_60 measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (γ i)) → ∀ i, aux_sym_5666 p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have h_step_44968 : aux_sym_34 (aux_sym_9334 p j 0 1) ξ := hξ ▸ aux_lem_10403 (of_nnreal_lem_153 (pos hγ)).eqv (of_nnreal_lem_153 (pos hγ')).eqv g₀.aux_sym_4795
  have aux_sym_8738 := (aux_lem_18576 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.aux_sym_4795).1
  rw [split, split, ← hξ, ← of_nnreal_lem_71 D (γ ⊓ _)] at aux_sym_8738
  have hip : θ * aux_sym_6129 ξ (aux_sym_9505 W (aux_sym_7406 p j 0 1)) ≤
      aux_sym_6129 ξ (aux_decl_828 (aux_sym_8429 D (γ ⊓ fun _ _ => θ)) (aux_sym_8429 D (γ' ⊓ fun _ _ => θ)) (aux_sym_7406 p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (γ i)) → ∀ {L : aux_sym_1797 → ZMod (p ^ (j + 1))}, AuxNs2909 L →
        aux_sym_6129 (nnreal_aux_3 D _ (γ - fun _ _ => θ) L) (nnreal_aux_3 D _ (fun _ _ => θ) L) =
          aux_sym_6129 (nnreal_aux_3 D _ (γ - fun _ _ => θ) L) (nnreal_aux_3 D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(integral_finset_eq_of_zmod_lem (pos hγ) (fun _ => aux_sym_5666.const θ) 1 hL).2.2, (integral_finset_eq_of_zmod_lem (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← eq_of_nnreal_lem_359, aux_eq_lem_12077 (Z := aux_sym_7406 p j 0 1) (Z' := aux_sym_9334 p j 0 1) (aux_lem_24822 _ _) fun _ _ e =>
        ((aux_sym_7883 p (j + 1)).prodCongr (aux_sym_7883 p (j + 1))).injective e,
      (aux_sym_9780 (aux_sym_3104.1 g₀.aux_sym_4795).2.2).1, aux_sym_7451, ← eq_of_nnreal_lem_123 D θ u₀, ← eq_of_nnreal_lem_123 D θ u₁, of_nnreal_lem_71, hξ,
      (aux_lem_18576 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.aux_sym_4795).2,
      (aux_lem_18576 D (pos hγ) (pos hγ') (fun _ => aux_sym_5666.const θ) (fun _ => aux_sym_5666.const θ) g₀.aux_sym_4795).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨aux_sym_2804 (aux_decl_828 (aux_sym_8429 D ((fun _ _ => θ) - γ)) (aux_sym_8429 D ((fun _ _ => θ) - γ')) (aux_sym_7406 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_step_14826, R⟩ := aux_exists_lem_588 W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.aux_sym_2528 (aux_lem_6561 zero_ne_one) (J := fun i => aux_sym_1563 p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => aux_lem_6561 (by omega)) (fun i => aux_lem_10111 (by omega)) (fun i i' h => aux_lem_10111 (by omega))
    (h_step_44968.mono fun _ _ e => ((aux_sym_7883 p (j + 1)).prodCongr (aux_sym_7883 p (j + 1))).injective e) hip N
  rw [← aux_sym_8738] at b₁ b₂
  have cone := aux_lem_18574 R.aux_sym_2786
  have step := fun i => R.of_nnreal_lem_187 hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (aux_lem_10403 (of_nnreal_lem_153 hγ).eqv (of_nnreal_lem_153 hγ').eqv g₀.aux_sym_4795)
    (cone.box _ (R.of_nnreal_lem_182 D hγ (by omega)) _ (R.of_nnreal_lem_182 D hγ' (by omega))) aux_sym_3679 θ
  have d3 := aux_le_lem_8444 R.aux_sym_2786 (fun i => (step i).2) (fun i => (step i).1) N
  rw [aux_eq_lem_10742 (v := fun i => nnrealDef_220 j θ u (m + i)) fun i hi => by rw [min_eq_left hi, nnrealDef_220],
    aux_eq_lem_10742 (u := fun i => _ ⊞₂ θ • auxDef_7207 W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, aux_le_lem_8617 _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [auxDef_1815, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.aux_sym_7447 h_step_44968), add_assoc]
  exact (aux_le_lem_4739 _ _ _ _).trans (add_le_add (dist_le_lem_277 _ _ _) ((aux_le_lem_4739 _ _ _ _).trans
    (add_le_add le_rfl ((dist_le_lem_277 _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end aux_sym_4249.aux_sym_1256.AuxNs2796
