module

public import Proofs.Measure.MeasurableMeasureIntegral128

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs2763
open _root_.aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_1256.AuxNs2796
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l η' l' : ℝ} {D : AuxNs413 W}
  {G : aux_sym_6687 W j}

variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem AuxNs6770.aux_sym_3123 (hΦ : AuxNs6770 O η' l' u Φ) : AuxNs3846 Φ := by
  obtain ⟨Ξ, h_step_14826, R⟩ := aux_exists_lem_588 W j 2
  have a := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η' l') (aux_lem_4157 (p := p) η' l')
  have b := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η' l') (aux_sym_5666.const (p := p) 0)
  have two := aux_lem_31127 (p := p) (j := j) zero_ne_one
  have aux_sym_3679 : aux_sym_7087 Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.aux_sym_7447 (aux_lem_10403 (of_nnreal_lem_153 a).eqv (of_nnreal_lem_153 b).eqv two.aux_sym_4795))).trans hΦ.aux_sym_3679
  simpa using aux_sym_3679.aux_sym_3123 R.aux_sym_2786 ((aux_lem_18574 R.aux_sym_2786).box _ (R.of_nnreal_lem_182 D a two_pos) _
    (R.of_nnreal_lem_182 D b one_lt_two)) (aux_lem_32603 (of_nnreal_lem_153 a) (of_nnreal_lem_153 b) two.aux_sym_4795) R.inv 0
private theorem aux_lem_7869 (i : ℕ) : aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) 0 = aux_sym_253 0 + aux_sym_253 (2 * i + 2) ∧
    aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) 1 = aux_sym_253 1 + aux_sym_253 (2 * i + 3) := by
  rw [aux_eq_lem_14646, aux_eq_lem_14646, (aux_ne_zero_lem_183 i).1, (aux_ne_zero_lem_183 i).2.1]
  exact ⟨(aux_ne_lem_69 i).1, (aux_ne_lem_69 i).2.1⟩
include h hG
theorem AuxNs6770.move (hΦ : AuxNs6770 O η' l' u Φ) (g : aux_sym_2902 p j) :
    aux_sym_7793 _ aux_sym_5913 g • Φ ∈ aux_sym_7765 G g {0, 1} (aux_sym_5292 η' l') ∧
    O.aux_sym_8744 (aux_sym_7793 _ aux_sym_5913 g • Φ) = auxDef_8028 O η' l' (aux_sym_53 g 0) (aux_sym_53 g 1) ∧
      (auxDef_4650 g 0 1).aux_sym_7508 (aux_sym_7793 _ aux_sym_5913 g • Φ) := by
  refine ⟨by simpa using aux_sym_7765.move h hG hΦ.aux_sym_1945 g, ?_, by simpa [aux_sym_788.aux_sym_7508, auxDef_4650] using hΦ.on⟩
  rw [AuxNs5555.aux_sym_8744, ← aux_eq_lem_8247, ← O.T.aux_eq_lem_4487, ← AuxNs5555.aux_sym_8744, hΦ.aux_sym_8744, auxDef_8028, auxDef_8028,
    ← aux_eq_lem_8060 h hG g (aux_ne_zero_lem_203 0), ← aux_eq_lem_8060 h hG g (aux_ne_zero_lem_203 1),
    ← O.aux_sym_9433 h hG (aux_lem_4157 η' l') g (aux_ne_zero_lem_203 0)]
  simp only [AuxStruct247.aux_sym_4638, aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_sym_10195]
theorem aux_lem_20170 (i : ℕ) :
    auxDef_8028 O η' l' (aux_sym_253 0 + aux_sym_253 (2 * i + 2)) (aux_sym_253 1 + aux_sym_253 (2 * i + 3)) ⊞₂
            auxDef_8028 O η' l' (aux_sym_253 (2 * i + 2)) (aux_sym_253 (2 * i + 3)) =
      auxDef_8028 O η' l' (aux_sym_253 0) (aux_sym_253 1) ⊞₂ auxDef_8028 O η' l' (aux_sym_253 (2 * i + 2)) (aux_sym_253 (2 * i + 3)) := by
  have hψ := aux_lem_4157 (p := p) η' l'
  have aux_sym_4773 : ∀ {a b : aux_sym_7019 p j}, zmodDef_53 a ≠ 0 → zmodDef_53 b ≠ 0 →
      O.Z.AuxNs3975 (aux_sym_5292 η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.aux_lem_11811.cone.smul _ _ (aux_lem_3968 O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := aux_ne_zero_lem_973 (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j), zmodDef_53 (aux_sym_253 (2 * i + 2) : aux_sym_7019 p j)] := aux_lem_21082 1 (by omega)
  have aux_sym_4519 := aux_lem_21082 (auxDef_6922 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := aux_lem_11307 (O := O) h hG (auxDef_6922 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at aux_sym_4519
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), aux_sym_9634, aux_sym_9634, aux_lem_32335,
    aux_lem_32335] at sh
  rw [auxDef_8028, auxDef_8028, auxDef_8028, eq_of_lin_indep_zmod_lem_3 hψ (aux_sym_4773 (b₀ ▸ aux_ne_zero_lem_581 _ 0) (b₁ ▸ aux_ne_zero_lem_581 _ 1))
      (aux_sym_4773 (aux_ne_zero_lem_203 _) (aux_ne_zero_lem_203 _)) aux_sym_4519 (i := 0) (by simp [aux_eq_lem_8300, finsupp_eq_lem_118])
      (by simp [finsupp_eq_lem_118]),
    eq_of_lin_indep_zmod_lem_3 hψ (aux_sym_4773 (aux_ne_zero_lem_203 _) (aux_ne_zero_lem_203 _)) (aux_sym_4773 (aux_ne_zero_lem_203 _) (aux_ne_zero_lem_203 _))
      base (i := 0) (by simp [finsupp_eq_lem_118]) (by simp [finsupp_eq_lem_118]), aux_eq_lem_8300, O.Z.aux_sym_4246 hψ base,
    ← aux_sym_7451, ← aux_sym_7451, sh]
  have up := (hG.zmod_lt_lem_8 h j.le_succ).2.1
  have e := aux_lem_21478 (aux_lem_8198 h hG) (aux_lem_8198 h hG) (aux_lem_8198 h hG).eqv (aux_lem_8198 h hG).eqv up up _ _
    ((aux_lem_31127 zero_ne_one).aux_sym_352 (aux_lem_31127 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (aux_lem_10111 (by omega))).aux_sym_4795
  congr 2
  exact (congrArg O.aux_sym_8744 e).trans (aux_lem_11307 h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem AuxNs6770.flat (hΦ : AuxNs6770 O η' l' u Φ) (i : ℕ) :
    aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i * auxDef_14117 p j i) • Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ =
      Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := aux_ne_zero_lem_973 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := aux_ne_zero_lem_183 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := aux_lem_7869 (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (auxDef_3582 p j i * auxDef_14117 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (auxDef_14117 p j i)
  have pB := aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have aux_sym_6050 := aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : aux_sym_5458 (auxDef_6922 p j i) s = aux_sym_5458 1 s := by
    refine aux_eq_lem_7846 (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (aux_sym_1381 1 z₀) (aux_sym_1381 1 w₀)
    · rw [b₁]; exact add_mem (aux_sym_1381 1 z₁) (aux_sym_1381 1 w₁)
    · rw [B₂]; exact aux_sym_1381 1 w₀
    · rw [B₃]; exact aux_sym_1381 1 w₁
    · have m := sub_mem (aux_sym_1381 (auxDef_6922 p j i) z₀) (aux_sym_1381 _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (aux_sym_1381 (auxDef_6922 p j i) z₁) (aux_sym_1381 _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ aux_sym_1381 (auxDef_6922 p j i) w₀ :)
    · exact (B₃ ▸ aux_sym_1381 (auxDef_6922 p j i) w₁ :)
  have L := aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.aux_sym_251 h hG sp (aux_sym_7765.box h hG (by simp) pB aux_sym_6050))
  rw [← dist_eq_zero, ← (dist_eq_lem_82 h hG O.T L (aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.box h hG (by simp) hΦ.aux_sym_1945 n₁))).1,
    (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 pB) (aux_sym_7765.aux_mem_lem_920 aux_sym_6050)).2.1,
    (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) (aux_sym_7765.aux_mem_lem_920 n₁)).2.1, dist_eq_zero]
  change O.aux_sym_8744 _ ⊞₂ O.aux_sym_8744 _ = O.aux_sym_8744 _ ⊞₂ O.aux_sym_8744 _
  rw [g₁, g₂, hΦ.aux_sym_8744, f₀, f₁, c₀, c₁, aux_lem_20170 h hG]
theorem AuxNs6770.aux_sym_35 (hΦ : AuxNs6770 O η' l' u Φ) : aux_sym_34 (aux_sym_9334 p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, h_step_54295⟩ := aux_lem_3416 (p := p) (j := j) I
  have aux_sym_3399 := h_step_54295 i le_rfl
  obtain ⟨-, -, a₂⟩ := aux_ne_lem_69 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := aux_ne_zero_lem_183 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := aux_lem_7869 (p := p) (j := j) i
  have aux_sym_3884 := aux_lem_31127 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ}, aux_decl_574 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have h_step_24209 := keep hγ
  have aux_sym_6175 := keep (Renaming.eq_of_finset_lem_117 hI aux_sym_3399.symm aux_sym_3884.aux_sym_242)
  have h_step_49758 := aux_lem_12105 (auxDef_14117 p j i) zero_ne_one
  rw [c₀, c₁] at h_step_49758
  have h_step_38911 : AuxNs6681 (aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) (aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ) :=
    iff_of_finset_lem_6.1 ((aux_sym_788.aux_iff_lem_860 (h_step_49758.symm.trans aux_sym_3884.is) (aux_eq_lem_11798 (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have h_step_29887 := aux_lem_12105 (auxDef_3582 p j i * auxDef_14117 p j i) zero_ne_one
  rw [f₀, f₁, aux_sym_9634, aux_sym_9634, aux_lem_32335, aux_lem_32335] at h_step_29887
  have h_step_3728 := aux_eq_lem_11798 (g := auxDef_3582 p j i * auxDef_14117 p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [aux_eq_lem_14646, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [aux_eq_lem_14646, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [aux_eq_lem_14646, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have aux_sym_8221 := aux_eq_lem_11363 (hΦ.move h hG _).2.2 (fun ω => h_step_29887 ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (h_step_24209 ω)) (congrArg Prod.fst (aux_sym_6175 ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (h_step_24209 ω)) (congrArg Prod.snd (aux_sym_6175 ω))))
    fun a b e => h_step_3728 ▸ of_finset_lem_163 hI aux_sym_3399 (h_step_3728 ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [aux_sym_5795] at e
  rw [aux_sym_8221, h_step_38911 γ I hI aux_sym_3399, hΦ.flat h hG i] at e
  have off := hΦ.on.aux_sym_90 (W := W) (aux_lem_10111 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (dist_eq_lem_138 (hΦ.aux_sym_3123.g _) (iff_of_finset_lem_6.2 h_step_38911) (iff_of_finset_lem_50.2 (off.g hI aux_sym_3399))
    (iff_of_finset_lem_50.2 off)).1
  rw [aux_sym_7494 _ (γ • Φ), aux_sym_7494 _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs2763
