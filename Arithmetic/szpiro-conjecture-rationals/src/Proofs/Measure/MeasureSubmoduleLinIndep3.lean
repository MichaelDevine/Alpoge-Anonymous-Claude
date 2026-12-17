module

public import Proofs.Measure.MeasurableMeasureIntegralLe6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ} {D : AuxNs413 W} {G : aux_sym_6687 W j}

section AuxNs857
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {B : AuxNs857 p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : auxDef_270 p}
theorem finsupp_lem_57 (i : ℕ) : AuxNs5229 p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem finsupp_lem_22 (hγ : aux_sym_5666 p γ) (hy : B.AuxNs3975 y) {i : ℕ} (hd : d i ≠ 0) :
    aux_sym_10020.aux_sym_5591 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  aux_lem_2137 (B.aux_sym_2786 hγ (finsupp_lem_57 i) hd) ((hy.aux_sym_8338 hγ).2.2 d _ (finsupp_lem_57 i) hd)
theorem aux_eq_lem_6120 (hγ : aux_sym_5666 p γ) (hy : B.AuxNs3975 y) (hy' : B.AuxNs3975 y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [aux_sym_7494 _ y', aux_sym_7494 y y', aux_sym_10020.aux_sym_5591.aux_lem_58 (B.aux_sym_2786 hγ (finsupp_lem_57 i) hi) (finsupp_lem_22 hγ hy' hi)
    (finsupp_lem_22 hγ hy hi)]
theorem eq_of_lin_indep_zmod_lem_3 (hγ : aux_sym_5666 p γ) (hy : B.AuxNs3975 y) (hy' : B.AuxNs3975 y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have aux_sym_2786 := B.aux_sym_2786 hγ (finsupp_lem_57 i) hd
  have par : aux_sym_10020.aux_sym_5591 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [aux_sym_10020.aux_sym_5591, aux_sym_876, B.aux_sym_2729 hγ hγ ind, B.aux_eq_zero_lem_1381 hγ hγ (finsupp_lem_57 i) ne hd', add_zero]
  rw [aux_sym_7494, ← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 (aux_sym_10020.aux_sym_5591.box aux_sym_2786 (finsupp_lem_22 hγ hy' hd) par) (finsupp_lem_22 hγ hy hd),
    aux_eq_lem_6120 hγ hy' hy ne, aux_sym_7494 y' y, aux_sym_7494 (B.F γ d),
    aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 (finsupp_lem_22 hγ (B.aux_lem_11811.cone.box _ hy _ hy') hd) par]
end AuxNs857

omit [Fact p.Prime] in
theorem of_finset_lem_163 {γ : auxDef_4947} {I J : Finset aux_sym_247} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : aux_sym_1797}
    (h : aux_sym_90 J a b) : aux_sym_90 J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem AuxNs6770.aux_sym_3123 (hΦ : AuxNs6770 O u Φ) : AuxNs3846 Φ := by
  obtain ⟨Ξ, h_step_14826, R⟩ := aux_exists_lem_588 W j 2
  have p₁ := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η l) (aux_lem_4157 (p := p) η l)
  have p₂ := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η l) (aux_sym_5666.const (p := p) 0)
  have g₀ := aux_lem_31127 (p := p) (j := j) zero_ne_one
  have aux_sym_3679 : aux_sym_7087 Ξ Φ (auxDef_13791 D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.aux_sym_7447 (aux_lem_10403 (of_nnreal_lem_153 p₁).eqv (of_nnreal_lem_153 p₂).eqv g₀.aux_sym_4795))).trans hΦ.aux_sym_3679
  simpa using aux_sym_3679.aux_sym_3123 R.aux_sym_2786 ((aux_lem_18574 R.aux_sym_2786).box _ (R.of_nnreal_lem_182 D p₁ two_pos) _ (R.of_nnreal_lem_182 D p₂ one_lt_two))
    (aux_lem_32603 (of_nnreal_lem_153 p₁) (of_nnreal_lem_153 p₂) g₀.aux_sym_4795) R.inv 0

include h hG
theorem aux_eq_lem_8060 (g : aux_sym_2902 p j) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : O.T.b.aux_sym_4638 g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.aux_eq_lem_4487, aux_eq_lem_8247, (aux_lem_8198 h hG).eqv _ _ (aux_lem_17204 ha), aux_eq_lem_9780]
theorem AuxNs6770.move (hΦ : AuxNs6770 O u Φ) (g : aux_sym_2902 p j) : aux_sym_7793 _ aux_sym_5913 g • Φ ∈ aux_sym_7765 G g {0, 1} (aux_sym_5292 η l) ∧
    O.aux_sym_8744 (aux_sym_7793 _ aux_sym_5913 g • Φ) = auxDef_8028 O (aux_sym_53 g 0) (aux_sym_53 g 1) ∧ (auxDef_4650 g 0 1).aux_sym_7508 (aux_sym_7793 _ aux_sym_5913 g • Φ) := by
  refine ⟨by simpa using aux_sym_7765.move h hG hΦ.aux_sym_1945 g, ?_, by simpa [aux_sym_788.aux_sym_7508, auxDef_4650] using hΦ.on⟩
  rw [AuxNs5555.aux_sym_8744, ← aux_eq_lem_8247, ← O.T.aux_eq_lem_4487, ← AuxNs5555.aux_sym_8744, hΦ.aux_sym_8744, auxDef_8028, auxDef_8028, ← aux_eq_lem_8060 h hG g (aux_ne_zero_lem_203 0),
    ← aux_eq_lem_8060 h hG g (aux_ne_zero_lem_203 1), ← O.aux_sym_9433 h hG (aux_lem_4157 η l) g (aux_ne_zero_lem_203 0)]
  simp only [AuxStruct247.aux_sym_4638, aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_sym_10195]

theorem aux_mem_lem_437 (O : AuxNs5555 D η l G) (g : aux_sym_2902 p j) (a : ℕ) : G.up (j + 1) (aux_sym_9634 (aux_sym_53 g a)) ∈ auxDef_14229 G g :=
  aux_mem_lem_1884 ((O.aux_lem_27726 h hG).aux_sym_4902 h hG g a)
theorem aux_lem_11307 (g : aux_sym_2902 p j) (a b c d : ℕ) : (O.G' (aux_sym_53 g a) ⊞₂ O.G' (aux_sym_53 g b)) ⊞₂ (O.G' (aux_sym_53 g c) ⊞₂ O.G' (aux_sym_53 g d)) =
    O.aux_sym_8744 ((G.up (j + 1) (aux_sym_9634 (aux_sym_53 g a)) ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_53 g b))) ⊞₂
      (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g c)) ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_53 g d)))) := by
  have mem := aux_mem_lem_437 h hG O g
  have cone := (aux_lem_18337 h hG g).1
  rw [AuxNs5555.aux_sym_8744, (dist_eq_lem_82 h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (dist_eq_lem_82 h hG O.T (mem a) (mem b)).2.1, (dist_eq_lem_82 h hG O.T (mem c) (mem d)).2.1]

theorem aux_lem_20170 (i : ℕ) :
    auxDef_8028 O (aux_sym_253 0 + aux_sym_253 (2 * i + 2)) (aux_sym_253 1 + aux_sym_253 (2 * i + 3)) ⊞₂ auxDef_8028 O (aux_sym_253 (2 * i + 2)) (aux_sym_253 (2 * i + 3)) =
      auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1) ⊞₂ auxDef_8028 O (aux_sym_253 (2 * i + 2)) (aux_sym_253 (2 * i + 3)) := by
  have hψ := aux_lem_4157 (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := aux_ne_zero_lem_973 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have aux_sym_4773 : ∀ {a b : aux_sym_7019 p j}, zmodDef_53 a ≠ 0 → zmodDef_53 b ≠ 0 → O.Z.AuxNs3975 (aux_sym_5292 η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.aux_lem_11811.cone.smul _ _ (aux_lem_3968 O h hG ha hb)
  have ind := aux_lem_21082 (auxDef_6922 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have aux_sym_6283 : LinearIndependent (ZMod p) ![zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j), zmodDef_53 (aux_sym_253 (2 * i + 2) : aux_sym_7019 p j)] :=
    aux_lem_21082 1 (by omega)
  have V := aux_lem_11307 (O := O) h hG (auxDef_6922 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := aux_lem_11307 (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.zmod_lt_lem_8 h j.le_succ).2.1
  have e := aux_lem_21478 (aux_lem_8198 h hG) (aux_lem_8198 h hG) (aux_lem_8198 h hG).eqv (aux_lem_8198 h hG).eqv flat flat _ _
    ((aux_lem_31127 zero_ne_one).aux_sym_352 (aux_lem_31127 (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (aux_lem_10111 (by omega))).aux_sym_4795
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, aux_sym_9634, aux_sym_9634, aux_lem_32335, aux_lem_32335] at V
  rw [auxDef_8028, auxDef_8028, auxDef_8028, eq_of_lin_indep_zmod_lem_3 hψ (aux_sym_4773 (b₀ ▸ aux_ne_zero_lem_581 _ 0) (b₁ ▸ aux_ne_zero_lem_581 _ 1))
      (aux_sym_4773 (aux_ne_zero_lem_203 _) (aux_ne_zero_lem_203 _)) ind (i := 0) (by simp [aux_eq_lem_8300, finsupp_eq_lem_118]) (by simp [finsupp_eq_lem_118]),
    eq_of_lin_indep_zmod_lem_3 hψ (aux_sym_4773 (aux_ne_zero_lem_203 _) (aux_ne_zero_lem_203 _)) (aux_sym_4773 (aux_ne_zero_lem_203 _) (aux_ne_zero_lem_203 _)) aux_sym_6283 (i := 0)
      (by simp [finsupp_eq_lem_118]) (by simp [finsupp_eq_lem_118]), aux_eq_lem_8300, O.Z.aux_sym_4246 hψ aux_sym_6283, ← aux_sym_7451, ← aux_sym_7451, V]
  exact congrArg₂ (fun x y => aux_sym_5292 η l • x ⊞₂ y) ((congrArg O.aux_sym_8744 e).trans V'.symm) rfl

theorem AuxNs6770.flat (hΦ : AuxNs6770 O u Φ) (i : ℕ) : aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i * auxDef_14117 p j i) • Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ =
    Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := aux_ne_lem_69 (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := aux_ne_zero_lem_973 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := aux_ne_zero_lem_183 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) 0 = aux_sym_253 0 + aux_sym_253 (2 * i + 2) := by rw [aux_eq_lem_14646, c₀, ← a₀]
  have e₁ : aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) 1 = aux_sym_253 1 + aux_sym_253 (2 * i + 3) := by rw [aux_eq_lem_14646, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (auxDef_3582 p j i * auxDef_14117 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (auxDef_14117 p j i)
  have aux_sym_9193 : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have h_step_46514 := aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (g' := 1) c₀ c₁) m₂
  have sp : aux_sym_5458 (auxDef_6922 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = aux_sym_5458 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => aux_sym_1381 (1 : aux_sym_2902 p j) hl
    have aux_sym_1707 := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => aux_sym_1381 (auxDef_6922 p j i) hl
    refine aux_eq_lem_7846 ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one aux_sym_1707 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at aux_sym_1707
      exact ⟨⟨(Submodule.add_mem_iff_left _ aux_sym_1707.2.1).1 aux_sym_1707.1.1,
        (Submodule.add_mem_iff_left _ aux_sym_1707.2.2).1 aux_sym_1707.1.2⟩, aux_sym_1707.2⟩
  rw [← dist_eq_zero, ← (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.aux_sym_251 h hG sp (aux_sym_7765.box h hG aux_sym_9193 m₃ m₄)))
      (aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.box h hG aux_sym_9193 hΦ.aux_sym_1945 h_step_46514))).1, (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 m₃) (aux_sym_7765.aux_mem_lem_920 m₄)).2.1,
    (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) (aux_sym_7765.aux_mem_lem_920 h_step_46514)).2.1, dist_eq_zero]
  change O.aux_sym_8744 _ ⊞₂ O.aux_sym_8744 _ = O.aux_sym_8744 _ ⊞₂ O.aux_sym_8744 _
  rw [g₁, g₂, hΦ.aux_sym_8744, e₀, e₁, c₀, c₁, aux_lem_20170 h hG]

theorem AuxNs6770.aux_sym_35 (hΦ : AuxNs6770 O u Φ) : aux_sym_34 (aux_sym_9334 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, aux_sym_3399⟩ := aux_lem_3416 (p := p) (j := j) I
  replace aux_sym_3399 := aux_sym_3399 i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := aux_ne_lem_69 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := aux_ne_zero_lem_183 (p := p) (j := j) i
  have aux_sym_5761 := aux_lem_31127 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ}, aux_decl_574 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.eq_of_finset_lem_117 hI aux_sym_3399.symm aux_sym_5761.aux_sym_242)
  have aux_sym_5928 := aux_eq_lem_11798 (g := auxDef_14117 p j i) (by omega) c₂ c₃ c₄
  have cov' := aux_eq_lem_11798 (g := auxDef_3582 p j i * auxDef_14117 p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [aux_eq_lem_14646, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [aux_eq_lem_14646, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [aux_eq_lem_14646, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := aux_lem_12105 (auxDef_14117 p j i) zero_ne_one
  have is' := aux_lem_12105 (auxDef_3582 p j i * auxDef_14117 p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [aux_eq_lem_14646, aux_eq_lem_14646, c₀, c₁, ← aux_sym_53, ← aux_sym_53, a₀, a₁, aux_sym_9634, aux_sym_9634, aux_lem_32335, aux_lem_32335] at is'
  have on : AuxNs6681 (aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) (aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ) :=
    iff_of_finset_lem_6.1 ((aux_sym_788.aux_iff_lem_860 (is.symm.trans aux_sym_5761.is) aux_sym_5928 _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i * auxDef_14117 p j i) • Φ = aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i * auxDef_14117 p j i) • Φ :=
    aux_eq_lem_11363 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ of_finset_lem_163 hI aux_sym_3399 (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [aux_sym_5795] at e
  rw [fixed, on γ I hI aux_sym_3399, hΦ.flat h hG i] at e
  have off := hΦ.on.aux_sym_90 (W := W) (aux_lem_10111 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (dist_eq_lem_138 (hΦ.aux_sym_3123.g _) (iff_of_finset_lem_6.2 on) (iff_of_finset_lem_50.2 (off.g hI aux_sym_3399)) (iff_of_finset_lem_50.2 off)).1,
    aux_sym_7494, ← e, aux_sym_7494, dist_self]

end aux_sym_4249.aux_sym_1256.AuxNs2796
