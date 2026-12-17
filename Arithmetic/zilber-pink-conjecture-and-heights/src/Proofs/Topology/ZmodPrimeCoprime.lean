module
public import Proofs.Matrix.MatrixCoprimeTendstoLe
import Proofs.ZMod.ZmodNnrealFinsetNonempty

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

variable {R : AuxNs6363} {δ : ℝ} {a b c : ℕ → ℕ} (h : aux_sym_9380 R δ a b c) {k : aux_sym_584} (hk : k.AuxNs2103)
  (ha : (aux_sym_360.fin a).depth R < k.aux_sym_2856) (F : AuxNs1455 R k.r₀ a b c)

private def logNnrealDef_6 (R : AuxNs6363) (t : ℝ≥0) (u : auxDef_283) : Prop :=
  R.AuxNs408 u ∧ R.aux_decl_53 (fun i => Real.log (max 1 |(u i : ℝ)|)) < t

private theorem of_nnreal_lem_381 {t : ℝ≥0} (ht : 0 < t) : logNnrealDef_6 R t 0 := by
  simpa [logNnrealDef_6] using of_nnreal_lem_374 R (τ := fun _ => t) (fun _ => ht) 0 0

include h in
private theorem of_nnreal_lem_391 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : (aux_sym_360.fin u).depth R < t) :
    logNnrealDef_6 R t (aux_sym_2745 u) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.aux_sym_5834 hu
  exact ⟨h₁, h₂ ▸ ht⟩

include h in
private theorem of_nnreal_lem_176 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : 1 / 2 < t) :
    logNnrealDef_6 R t (aux_sym_2745 u) :=
  of_nnreal_lem_391 h hu ((h.aux_sym_5834 hu).2.2.1.trans_lt (by exact_mod_cast ht))

include h in
private theorem aux_le_lem_4285 (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have h₁ := h.pos i
  have h₂ := h.add i
  fin_cases v <;> simp <;> omega

include h in
private theorem aux_le_lem_6490 (f : F.ι) :
    (∀ i, 0 < F.u f i ∧ F.u f i ≤ c i) ∧ ∀ i, 0 < F.u' f i ∧ F.u' f i ≤ c i := by
  have key : ∀ i, 0 < F.u f i ∧ F.u f i ≤ c i ∧ 0 < F.u' f i ∧ F.u' f i ≤ c i := fun i => by
    obtain ⟨aux_sym_6589, hc⟩ := aux_le_lem_4285 h (F.v f) i
    rw [F.eq f i] at aux_sym_6589 hc
    have he : F.e f ≠ 0 := by have := (F.he f).1; omega
    have hu' := Nat.pos_of_mul_pos_left aux_sym_6589
    have hu := Nat.pos_of_mul_pos_right aux_sym_6589
    exact ⟨Nat.pos_of_ne_zero fun h₀ => by simp [h₀, he] at hu,
      (Nat.le_self_pow he _).trans ((Nat.le_mul_of_pos_right _ hu').trans hc), hu', (Nat.le_mul_of_pos_left _ hu).trans hc⟩
  exact ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2⟩

private theorem aux_lem_9491 {k : aux_sym_584} {x : aux_sym_3628 auxDef_283} (h₀ : logNnrealDef_6 R k.aux_sym_2856 (x 0)) (h₁ : logNnrealDef_6 R k.aux_sym_7745 (x 1))
    (h₂ : logNnrealDef_6 R k.aux_sym_2856 (x 2)) (h₃ : logNnrealDef_6 R k.aux_sym_7745 (x 3)) (h₄ : logNnrealDef_6 R 1 (x 4)) (h₅ : logNnrealDef_6 R 1 (x 5))
    (h₆ : logNnrealDef_6 R (3 / 2) (x 6)) : aux_sym_7570 R k.τ x := by
  intro l
  fin_cases l
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

include h hk ha in
theorem aux_lem_2862 : aux_sym_7570 R k.τ (z₁ a b) ∧ aux_sym_7570 R k.τ (z₂ a b) ∧ (∀ f, aux_sym_7570 R k.τ (aux_sym_8275 a b (F.u f) (F.u' f))) ∧
    ∀ v, aux_sym_7570 R k.τ (aux_sym_529 a b (![a, b, c] v)) := by
  have hA : logNnrealDef_6 R k.aux_sym_2856 (aux_sym_2745 a) := of_nnreal_lem_391 h (aux_le_lem_4285 h 0) ha
  have hB : logNnrealDef_6 R k.aux_sym_7745 (aux_sym_2745 b) := of_nnreal_lem_176 h (aux_le_lem_4285 h 1) hk.aux_sym_7745.1
  have hb : 0 < k.aux_sym_7745 := lt_trans (by norm_num) hk.aux_sym_7745.1
  refine ⟨aux_lem_9491 hA hB (of_nnreal_lem_381 hk.aux_sym_2856.1) (of_nnreal_lem_381 hb) (of_nnreal_lem_381 one_pos) (of_nnreal_lem_381 one_pos)
      (of_nnreal_lem_381 (by norm_num)), aux_lem_9491 hA hB hA hB (of_nnreal_lem_381 one_pos) (of_nnreal_lem_381 one_pos)
      (of_nnreal_lem_381 (by norm_num)), fun f => ?_, fun v => ?_⟩
  · obtain ⟨hu, hu'⟩ := aux_le_lem_6490 h F f
    exact aux_lem_9491 hA hB (of_nnreal_lem_381 hk.aux_sym_2856.1) (of_nnreal_lem_381 hb) (of_nnreal_lem_176 h hu (by norm_num))
      (of_nnreal_lem_176 h hu' (by norm_num)) (of_nnreal_lem_176 h hu (by norm_num))
  · exact aux_lem_9491 hA hB hA hB (of_nnreal_lem_381 one_pos) (of_nnreal_lem_381 one_pos) 
      (of_nnreal_lem_176 h (aux_le_lem_4285 h v) (by norm_num))

private theorem aux_iff_lem_701 {α : Type} {q : α → Prop} {x y : aux_sym_7815 α} : (x ⊔ y).AuxNs366 q ↔ x.AuxNs366 q ∧ y.AuxNs366 q := Iff.rfl

private theorem aux_lem_24545 {P : auxDef_1038 (aux_sym_3628 auxDef_283) → Prop} (h₁ : ∀ f, 0 < k.g (F.e f) → ∀ q ∈ k.listDef_13 F f, P q)
    (h₂ : ∀ v, ∀ q ∈ k.finsetListDef_4 a b c v, P q) : ∀ q ∈ k.aux_sym_1882 F, P q := by
  intro q hq
  simp only [aux_sym_584.aux_sym_1882, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with (⟨f, ⟨-, hf⟩, hq⟩ | hq) | hq
  exacts [h₁ f hf q hq, h₂ 1 q hq, h₂ 2 q hq]

include h hk ha in
theorem aux_mem_lem_619 : ∀ q ∈ k.aux_decl_348 a b :: k.aux_sym_1882 F,
    (q.1.AuxNs366 fun x => x.AuxNs149 ∧ x.aux_sym_7570 R k.τ) ∧ q.2.AuxNs366 fun x => x.AuxNs149 ∧ x.aux_sym_7570 R k.τ := by
  obtain ⟨h₁, h₂, hf, aux_sym_6589⟩ := aux_lem_2862 h hk ha F
  have hθ := hk.θ.le
  have aux_sym_5931 : ∀ {z T θ}, aux_sym_7570 R k.τ z → T.Nonempty → 0 ≤ θ →
      (aux_sym_7815.atom (AuxNs4792.t z T θ)).AuxNs366 fun x : AuxNs4792 (aux_sym_3628 auxDef_283) => x.AuxNs149 ∧ x.aux_sym_7570 R k.τ :=
    fun hz hT hθ => (aux_sym_7815.aux_iff_lem_1905 _ _).2 ⟨⟨hT, hθ⟩, hz⟩
  have hH : (k.h : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283))).AuxNs366 fun x => x.AuxNs149 ∧ x.aux_sym_7570 R k.τ :=
    (aux_sym_7815.aux_iff_lem_1905 _ _).2 ⟨aux_sym_584.aux_lem_21817 hθ, trivial⟩
  have hU := Finset.univ_nonempty (α := Fin 7)
  refine List.forall_mem_cons.2 ⟨⟨aux_sym_5931 h₂ hU hθ, hk.aux_lem_1158 R hk.aux_lem_14990⟩, aux_lem_24545 F (fun f _ q hq => ?_) (fun v q hq => ?_)⟩
  · simp only [aux_sym_584.listDef_13, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨aux_sym_5931 h₁ aux_sym_4285 (by linarith), aux_iff_lem_701.2 ⟨aux_sym_5931 (hf f) aux_sym_4285 (by linarith), hH⟩⟩
    · exact ⟨aux_sym_5931 (hf f) aux_sym_4285 (by linarith), hk.aux_lem_1158 R (hk.aux_sym_2448 _ _)⟩
    · exact ⟨aux_sym_5931 (hf f) aux_sym_4285 (by linarith), aux_sym_5931 (hf f) (Finset.singleton_nonempty _) (by linarith)⟩
  · simp only [aux_sym_584.finsetListDef_4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨aux_sym_5931 h₂ hU hθ, aux_iff_lem_701.2 ⟨aux_sym_5931 (aux_sym_6589 v) hU (by linarith), hH⟩⟩
    · exact ⟨aux_sym_5931 (aux_sym_6589 v) hU (by linarith), aux_iff_lem_701.2 ⟨aux_sym_5931 h₁ aux_sym_4285 (by linarith), hH⟩⟩
    · exact ⟨aux_sym_5931 (aux_sym_6589 v) hU (by linarith), hk.aux_lem_1158 R (hk.aux_lem_31811 v)⟩
    · exact ⟨aux_sym_5931 (aux_sym_6589 v) hU (by linarith), aux_sym_5931 (aux_sym_6589 v) (Finset.singleton_nonempty _) (by linarith)⟩

variable {D : zmodPrimeDef_10} {p : ℕ} [Fact p.Prime] {N : ℝ} (hF : k.AuxStruct299 D p N) (i : ℕ)

include h hk hF in
private theorem aux_eq_zero_lem_1597 (f : F.ι) (hf : 0 < k.g (F.e f)) : ∀ q ∈ k.listDef_13 F f,
    D p k.n N (q.1.map (AuxNs4792.map (aux_sym_81 i _))) (q.2.map (AuxNs4792.map (aux_sym_81 i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [aux_sym_584.listDef_13, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hF.zmod_finset_fld_3 _ _ aux_sym_62 aux_sym_62 _ subset_rfl
      (fun l _ hl => by simp only [aux_sym_81, aux_eq_lem_7611 a b (F.u f) (F.u' f) hl]) (by linarith)
  · show D p k.n N (.atom (.t (aux_sym_81 i _ (aux_sym_8275 a b (F.u f) (F.u' f))) aux_sym_62 (3 * k.θ + k.θ)))
      ((up auxDef_283 (k.a (F.v f) (F.e f))).map (AuxNs4792.map (aux_sym_81 i _))) = 0
    rw [zmod_eq_lem_240, zmod_eq_lem_58 i _ (h.add i) (F.eq f i), show 3 * k.θ + k.θ = 4 * k.θ by ring]
    exact hF.aux_sym_3587 (F.v f, F.e f) (aux_sym_584.aux_mem_lem_516 (F.he f) hf) _
  · exact hF.free _ _ {6} aux_sym_62 _ (by decide) (fun _ _ => rfl) (by linarith)

include h hk hF in
private theorem aux_eq_zero_lem_542 (v : Fin 3) : ∀ q ∈ k.finsetListDef_4 a b c v,
    D p k.n N (q.1.map (AuxNs4792.map (aux_sym_81 i _))) (q.2.map (AuxNs4792.map (aux_sym_81 i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [aux_sym_584.finsetListDef_4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hF.zmod_finset_fld_3 _ _ _ _ _ subset_rfl
      (fun l _ hl => by simp only [aux_sym_81, aux_eq_lem_14940 a b (![a, b, c] v) hl]) hθ
  · exact hF.zmod_finset_fld_3 _ _ aux_sym_62 _ _ (Finset.subset_univ _)
      (fun l hl h4 => by simp only [aux_sym_81, aux_eq_lem_15360 a b (![a, b, c] v) hl h4]) (by linarith)
  · show D p k.n N (.atom (.t (aux_sym_81 i _ (aux_sym_529 a b (![a, b, c] v))) Finset.univ (k.θ + k.θ)))
      ((up auxDef_283 (k.d v)).map (AuxNs4792.map (aux_sym_81 i _))) = 0
    rw [zmod_eq_lem_240, zmod_eq_lem_231 i _ (h.add i) v, show k.θ + k.θ = 2 * k.θ by ring]
    exact hF.finset_fld_2 v _
  · exact hF.free _ _ {6} _ _ (Finset.subset_univ _) (fun _ _ => rfl) (by linarith)

include h hk hF in
theorem aux_eq_zero_lem_2112 : ∀ q ∈ k.aux_sym_1882 F,
    D p k.n N (q.1.map (AuxNs4792.map (aux_sym_81 i _))) (q.2.map (AuxNs4792.map (aux_sym_81 i _))) = 0 :=
  aux_lem_24545 F (fun f hf => aux_eq_zero_lem_1597 h hk F hF i f hf) (fun v => aux_eq_zero_lem_542 h hk hF i v)

private theorem aux_sym_6528 {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : IsUnit (x : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime x (p ^ n)).2
    (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)).symm

include h hF in
theorem aux_le_lem_5741 (hb : ¬ p ∣ b i) (hc : ¬ p ∣ c i) : k.aux_sym_4184 ≤
    D p k.n N ((k.aux_decl_348 a b).1.map (AuxNs4792.map (aux_sym_81 i _))) ((k.aux_decl_348 a b).2.map (AuxNs4792.map (aux_sym_81 i _))) := by
  show k.aux_sym_4184 ≤ D p k.n N (.atom (.t (aux_sym_81 i _ (z₂ a b)) Finset.univ k.θ)) ((up auxDef_283 k.k₂).map (AuxNs4792.map (aux_sym_81 i _)))
  rw [zmod_eq_lem_240, zmod_eq_lem_259]
  have hab : (a i : ZMod (p ^ k.n)) + b i = (c i : ℕ) := by rw [← h.add i]; push_cast; rfl
  exact hF.zmod_fld_10 _ _ (aux_sym_6528 hb k.n) (hab ▸ aux_sym_6528 hc k.n)

end aux_sym_4249.AuxNs4096
